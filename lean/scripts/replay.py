#!/usr/bin/env python3
"""Replay the pinned OAI dependency closure and the local Skolem import graph."""

import argparse
from concurrent.futures import ThreadPoolExecutor, FIRST_COMPLETED, wait
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tomllib

LEAN = "5045d0056413266e57c625dcd7c365b10e377c52"  # 4.34.1
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
UPSTREAM = "0a7d702ba75db81ba09de7600adeefcd637588c1"
# Exact postimages of oai/replay/lightweight-vojta-replay.patch on UPSTREAM.
PATCHED = {
    "OAI.NumberTheory.Transcendence.Geo.Topos.Rpush": "8ea0929b8387d17133a1e31e4fa9bb72f8417a49951ddb043437e79cc741914e",
    "OAI.NumberTheory.EffectiveVojta.SolverTheorems": "60993e11a493f784988407cecd4e01a65b73186ccfbc6a5368f8d80a9c1c5728",
}
SMOKE = {
    "SkolemEffectiveResolutionFieldGrid": ("OSP.Skolem.solverChartCover_of_check",),
    "SkolemDescentPrincipal": ("OSP.Skolem.solver_exception_hits_numerator",),
    "SkolemVojtaSolver": ("OSP.Skolem.certifiedVojtaSolver",),
}
HEIGHT = {
    "SkolemHeightMachineGeometry": (
        "OSP.Skolem.HeightMachine.pr_verifyHeight",
        "OSP.Skolem.HeightMachine.bound_read",
        "OSP.Skolem.HeightMachine.split_write",
    ),
}
FINAL = {
    **HEIGHT,
    "SkolemConcreteResolves": ("OSP.Skolem.OrbitTree.concrete_resolvesBlocks",),
    "SkolemConcreteZeroSet": (
        "OSP.Skolem.FinalAssembly.computable_computeZeroSet",
        "OSP.Skolem.FinalAssembly.computeZeroSet_correct",
        "OSP.Skolem.FinalAssembly.computable_decideSkolem",
        "OSP.Skolem.FinalAssembly.decideSkolem_correct",
    ),
}

# These assert the exported theorem types, not merely presence of names.
FINAL_TYPES = """
open OSP.Skolem OSP.Skolem.FinalAssembly in
example {k : Nat} (d : RationalRecurrence k) :
    decideSkolem (encodeInput d) = true ↔ ∃ n, d.value n = 0 :=
  decideSkolem_correct d

open OSP.Skolem OSP.Skolem.FinalAssembly in
example {k : Nat} (d : RationalRecurrence k) :
    ∃ z, computeZeroSet (encodeInput d) = some z ∧
      ∀ n, z.Contains n ↔ d.value n = 0 :=
  computeZeroSet_correct d
"""

CHECK_AXIOMS = """
open Lean Elab Command
private def checkAxioms (decl : Name) : CommandElabM Unit := do
  let deps ← collectAxioms decl
  let allowed : Array Name := #[{namequote}propext, {namequote}Classical.choice, {namequote}Quot.sound]
  let extra := deps.filter (fun d => !allowed.contains d)
  unless extra.isEmpty do
    throwError "{decl}: unexpected axioms {extra.toList}"
  logInfo m!"PASS axioms {decl}: {deps.toList}"
""".replace("{namequote}", chr(96) * 2)


def command(*args, **kwargs):
    r = subprocess.run(args, capture_output=True, text=True, **kwargs)
    if r.returncode:
        raise ValueError(f"{' '.join(map(str, args))}: {r.stderr.strip() or r.stdout.strip()}")
    return r.stdout.strip()


def git(root, *args):
    return command("git", "-C", root, *args)


def module_path(module, suffix=".lean"):
    return Path(*module.split(".")).with_suffix(suffix)


def upstream(module):
    return module == "OAI" or module.startswith("OAI.")


def read_imports(paths):
    # Lean's own header parser; resolves no .olean files and elaborates nothing.
    # In particular a nested comment is not treated as an import.
    reply = json.loads(command("lean", "--deps-json", "--stdin",
                               input="".join(f"{p}\n" for p in paths)))["imports"]
    if len(reply) != len(paths):
        raise ValueError("Lean returned the wrong number of import lists")
    ans = []
    for path, row in zip(paths, reply):
        if row["errors"] or row["result"] is None:
            raise ValueError(f"{path}: {'; '.join(row['errors']) or 'cannot parse imports'}")
        ans.append({i["module"] for i in row["result"]["imports"]})
    return ans


def build_graph(targets, sources, oai, library_paths):
    graph, files, missing, libraries = {}, {}, {}, set()
    callers = {m: {"target"} for m in targets}
    batch = set(targets)
    while batch:
        names, paths = [], []
        for m in sorted(batch):
            f = sources.get(m)
            if f is None and upstream(m):
                f = oai / module_path(m)
            if f is None or not f.is_file():
                # Do not let a stale ambient .olean stand in for Skolem/OAI sources.
                if m not in targets and not (upstream(m) or m.startswith("Skolem")) and any(
                    (d / module_path(m, ".olean")).is_file() for d in library_paths
                ):
                    libraries.add(m)
                else:
                    missing[m] = callers[m]
            else:
                names.append(m)
                paths.append(f)
        batch = set()
        for m, f, imports in zip(names, paths, read_imports(paths)):
            files[m] = f
            graph[m] = imports
            for dep in imports:
                callers.setdefault(dep, set()).add(m)
                if dep not in graph and dep not in missing and dep not in libraries:
                    batch.add(dep)
        batch -= set(graph)
    return graph, files, missing, libraries


def pinned_library_paths(root, syslib, *, dry_run):
    if dry_run:
        # The dry run only inventories sources using the selected environment's
        # dependencies. It never accepts .oleans for a proof module or runs Lean proofs.
        return list(dict.fromkeys([
            *(Path(d).resolve() for d in os.environ.get("LEAN_PATH", "").split(os.pathsep) if d),
            syslib,
        ]))
    pkgs = root / ".lake/packages"
    mathlib = pkgs / "mathlib"
    root_manifest = json.loads((root / "lake-manifest.json").read_text())
    math_manifest = json.loads((mathlib / "lake-manifest.json").read_text())
    expected = {"mathlib": MATHLIB}
    for m in math_manifest["packages"]:
        expected[m["name"]] = m["rev"]
    locked = {m["name"]: m["rev"] for m in root_manifest["packages"]}
    for name, rev in expected.items():
        d = pkgs / name
        if locked.get(name) != rev or git(d, "rev-parse", "HEAD") != rev:
            raise ValueError(f"{name}: local Lake checkout does not match the pinned revision {rev}")
        if git(d, "status", "--porcelain", "--untracked-files=no"):
            raise ValueError(f"{name}: modified tracked package sources")
    return [*(pkgs / n / ".lake/build/lib/lean" for n in expected), syslib]


def verify_upstream(oai, files):
    checkout = Path(git(oai, "rev-parse", "--show-toplevel"))
    if checkout / "lean" != oai or git(checkout, "rev-parse", "HEAD") != UPSTREAM:
        raise ValueError(f"--oai-lean must point at the lean/ of openai/math commit {UPSTREAM}")
    tree = {}
    for entry in git(checkout, "ls-tree", "-r", "-z", UPSTREAM, "--", "lean/OAI", "lean/OAI.lean").split("\0"):
        if entry:
            info, path = entry.split("\t", 1)
            tree[path] = info.split()[-1]
    for m, f in files.items():
        if not upstream(m):
            continue
        path = f.relative_to(checkout).as_posix()
        b = f.read_bytes()
        if m in PATCHED:
            if hashlib.sha256(b).hexdigest() != PATCHED[m]:
                raise ValueError(f"{path}: does not match published lightweight-vojta-replay.patch")
        elif hashlib.sha1(f"blob {len(b)}\0".encode() + b).hexdigest() != tree.get(path):
            raise ValueError(f"{path}: differs from pinned upstream")


def axioms_file(targets, final):
    quote = chr(96) * 2
    return (
        "import Lean\n" + "".join(f"import {m}\n" for m in targets) + CHECK_AXIOMS +
        (FINAL_TYPES if final else "") +
        "".join(f"\nrun_cmd checkAxioms {quote}{n}" for names in targets.values() for n in names) + "\n"
    )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--oai-lean", type=Path, required=True, help="patched upstream lean source directory")
    p.add_argument("--out", type=Path, help="build output (must be fresh with --final)")
    p.add_argument("--jobs", type=int, default=1)
    modes = p.add_mutually_exclusive_group()
    modes.add_argument("--all", action="store_true", help="build all local sources and run the original solver smoke")
    modes.add_argument("--height", action="store_true", help="focus the axiom audit on the geometry-bound height checker")
    modes.add_argument("--final", action="store_true", help="rebuild the full Skolem decision theorem and enforce its axiom budget")
    p.add_argument("--dry-run", action="store_true", help="report the import closure; do not check or build any proof")
    p.add_argument("--manifest", type=Path, help="write the discovered source paths, imports and hashes as JSON")
    p.add_argument("--prebuilt-oai", type=Path, help="reuse independently replayed pinned OAI outputs (not allowed with --final)")
    args = p.parse_args()
    if args.jobs < 1:
        p.error("jobs must be positive")
    if args.final and args.prebuilt_oai:
        p.error("--final must replay upstream from source")
    if not args.dry_run and args.out is None:
        p.error("--out is required for a build")
    root = Path(__file__).resolve().parents[1]
    oai = args.oai_lean.resolve()
    if not (oai / "OAI").is_dir():
        p.error("--oai-lean must contain OAI/")
    if command("lean", "--githash") != LEAN:
        p.error("run inside the pinned Lean 4.34.1 environment")
    config = tomllib.loads((root / "lakefile.toml").read_text())
    if not any(m.get("name") == "mathlib" and m.get("rev") == MATHLIB for m in config["require"]):
        p.error("lakefile.toml does not pin the expected mathlib revision")
    syslib = Path(command("lean", "--print-libdir"))
    paths = pinned_library_paths(root, syslib, dry_run=args.dry_run or not args.final)
    sources = {}
    for directory in (root, root / "oai"):
        for f in sorted(directory.glob("*.lean")):
            if f.stem in sources:
                p.error("duplicate local module: " + f.stem)
            sources[f.stem] = f
    profile = FINAL if args.final else HEIGHT if args.height else SMOKE
    targets = list(sources) if args.all else list(profile)
    graph, files, missing, libraries = build_graph(targets, sources, oai, paths)
    report = {
        "targets": targets,
        "audited_declarations": [n for ds in profile.values() for n in ds],
        "pins": {"lean_commit": LEAN, "mathlib_commit": MATHLIB, "openai_math_commit": UPSTREAM},
        "modules": {},
        "library_imports": sorted(libraries),
        "missing": {m: sorted(ds) for m, ds in sorted(missing.items())},
        "proof_checked": False,
    }
    for m, f in sorted(files.items()):
        report["modules"][m] = {
            "path": f.relative_to(oai if upstream(m) else root).as_posix(),
            "source": "openai/math" if upstream(m) else "local",
            "sha256": hashlib.sha256(f.read_bytes()).hexdigest(),
            "imports": sorted(graph[m]),
        }

    def write_report():
        if args.manifest:
            args.manifest.write_text(json.dumps(report, indent=2) + "\n")

    write_report()
    oai_count = sum(upstream(x) for x in graph)
    print(f"Dependency graph: {len(graph)} sources ({len(graph) - oai_count} local, {oai_count} upstream)", flush=True)
    if missing:
        for m, ds in sorted(missing.items()):
            print(f"PENDING: {m} (required by {', '.join(sorted(ds))})", file=sys.stderr)
        print("Import closure incomplete; no proof was checked.", file=sys.stderr)
        return 1
    if args.dry_run:
        print("Import closure present. Dry run only; no proof was checked.")
        return 0

    if args.final:
        verify_upstream(oai, files)
    out = args.out.resolve()
    reserved = (root / "oai", root / "scripts", oai)
    if out == root or any(d == out or d in out.parents for d in reserved):
        p.error("--out must not overwrite either source tree")
    if args.final and out.exists() and (not out.is_dir() or any(out.iterdir())):
        p.error("--final requires a fresh or empty output directory")
    out.mkdir(parents=True, exist_ok=True)
    log_dir = out / "log"
    log_dir.mkdir(exist_ok=True)
    oai_cache = args.prebuilt_oai.resolve() if args.prebuilt_oai else None
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(map(str, [out, *([oai_cache] if oai_cache else []), *paths]))
    graph_hash = hashlib.sha256(json.dumps(report["modules"], sort_keys=True).encode()).hexdigest()
    print("Input graph hash:", graph_hash, flush=True)
    deps = {m: ds - libraries for m, ds in graph.items()}

    def build(m):
        f = files[m]
        is_oai = upstream(m)
        relative = module_path(m, ".olean")
        if is_oai and oai_cache:
            if not (oai_cache / relative).is_file():
                raise ValueError(f"prebuilt OAI output missing: {relative}")
            return
        res = out / relative
        res.parent.mkdir(parents=True, exist_ok=True)
        source_root = oai if is_oai else f.parent
        flag = ["-DautoImplicit=false"] if is_oai else []
        stamp = log_dir / (m + ".sha")
        digest = hashlib.sha256(
            "\0".join([LEAN, MATHLIB, graph_hash, str(source_root), env["LEAN_PATH"], m, *flag]).encode()
        ).hexdigest()
        if not args.final and res.is_file() and stamp.is_file() and stamp.read_text() == digest:
            return
        log = log_dir / (m + ".log")
        with log.open("wb") as fd:
            r = subprocess.run(
                ["lean", "-j1", "-E", "hasSorry", *flag, f"--root={source_root}", "-o", res, f],
                env=env, stdout=fd, stderr=subprocess.STDOUT,
            )
        if r.returncode:
            print(log.read_text(errors="replace"), file=sys.stderr)
            raise ValueError(f"{m} failed (see {log})")
        stamp.write_text(digest)

    pending, done, running = set(graph), set(), {}
    with ThreadPoolExecutor(args.jobs) as pool:
        while pending or running:
            for m in sorted(pending):
                if len(running) >= args.jobs:
                    break
                if deps[m] <= done:
                    pending.remove(m)
                    running[pool.submit(build, m)] = m
            if not running:
                raise ValueError(f"dependency cycle: {sorted(pending)}")
            ready, _ = wait(running, return_when=FIRST_COMPLETED)
            for job in ready:
                m = running.pop(job)
                job.result()
                done.add(m)
                if not upstream(m):
                    print("PASS", m, flush=True)
    smoke = out / "SkolemReplayAudit.lean"
    smoke.write_text(axioms_file(profile, args.final))
    result = subprocess.run(
        ["lean", "-j1", "-E", "hasSorry", f"--root={out}", smoke],
        env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    (log_dir / "SkolemReplayAudit.log").write_text(result.stdout)
    print(result.stdout, end="", flush=True)
    if result.returncode:
        raise ValueError("Lean axiom or type audit failed")
    for m, f in files.items():
        if hashlib.sha256(f.read_bytes()).hexdigest() != report["modules"][m]["sha256"]:
            raise ValueError(f"{m}: source changed during replay; retry with stable source trees")
    report["proof_checked"] = True
    write_report()
    print("Final Skolem theorem replayed and axiom-audited." if args.final else "Selected Lean axioms audited.")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError) as ex:
        print(f"replay: {ex}", file=sys.stderr)
        sys.exit(1)

