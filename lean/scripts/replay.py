#!/usr/bin/env python3
"""Replay the pinned OAI dependency closure and the local Skolem import graph.

Invoke inside a Lake environment for the repository's pinned mathlib. Supply
the patched upstream lean source directory. Outputs never go in source trees.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor, FIRST_COMPLETED, wait
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

IMPORT = re.compile(r"^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?([A-Za-z_][\w'.]*)",re.M)
SMOKE = ("SkolemEffectiveResolutionFieldGrid", "SkolemDescentPrincipal", "SkolemVojtaSolver")


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--oai-lean",type=Path,required=True, help="patched upstream lean source directory")
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--jobs",type=int,default=1)
    p.add_argument("--all",action="store_true",help="check all local proof sources rather than only the integration smoke")
    p.add_argument("--prebuilt-oai",type=Path,help="reuse an independently replayed pinned OAI tree; smoke still recompiles local files")
    args=p.parse_args()
    if args.jobs<1: p.error("jobs must be positive")
    local_root=Path(__file__).resolve().parents[1]
    oai=args.oai_lean.resolve()
    out=args.out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    log_dir=out/"log";log_dir.mkdir(exist_ok=True)
    oai_cache=args.prebuilt_oai.resolve() if args.prebuilt_oai else None
    if not (oai/"OAI").is_dir():p.error("--oai-lean must contain OAI/")
    upstream_roots=(local_root,local_root/"oai")
    sources={}
    for root in upstream_roots:
        for f in root.glob("*.lean"):
            if f.stem in sources:p.error("duplicate local module: "+f.stem)
            sources[f.stem]=(f,root,False)
    graph={}
    version = subprocess.check_output(["lean","--version"])
    if b"4.34.1" not in version:p.error("run inside the pinned Lean 4.34.1 environment")
    env=os.environ.copy()
    env["LEAN_PATH"]=os.pathsep.join([str(out),*( [str(oai_cache)] if oai_cache else []),env.get("LEAN_PATH","")])

    def find(m):
        if m in sources:return sources[m]
        if m.startswith("OAI."):
            f=oai.joinpath(*m.split(".")).with_suffix(".lean")
            if not f.is_file():raise FileNotFoundError(m)
            return f,oai,True
        raise KeyError(m)

    def visit(m):
        if m in graph:return
        f,_,_=find(m)
        ds={d for d in IMPORT.findall(f.read_text()) if d in sources or d.startswith("OAI.")}
        graph[m]=ds
        for d in sorted(ds):visit(d)

    targets=list(sources) if args.all else list(SMOKE)
    for m in targets:visit(m)
    print(f"Dependency graph: {len(graph)} modules (including {sum(x.startswith('OAI.') for x in graph)} upstream)",flush=True)
    keys={}

    def build(m):
        f,root,is_oai=find(m)
        relative=Path(*m.split(".")).with_suffix(".olean")
        if is_oai and oai_cache:
            if not (oai_cache/relative).is_file():raise FileNotFoundError(oai_cache/relative)
            return
        res=out/relative
        res.parent.mkdir(parents=True,exist_ok=True)
        flag=["-DautoImplicit=false"] if is_oai else []
        h=hashlib.sha256()
        for part in [version,fp.encode(),str(root).encode(),env["LEAN_PATH"].encode(),str(flag).encode(),f.read_bytes(),
                     *(keys[x].encode() for x in sorted(graph[m]))]:
            h.update(part);h.update(b"\0")
        digest=h.hexdigest()
        stamp=log_dir/(m+".sha")
        if res.is_file() and stamp.is_file() and stamp.read_text()==digest:return
        log=log_dir/(m+".log")
        with log.open("wb") as fd:
            r=subprocess.run(["lean","-j1",*flag,f"--root={root}","-o",str(res),str(f)],env=env,stdout=fd,stderr=subprocess.STDOUT)
        if r.returncode:
            print(log.read_text(errors="replace"),file=sys.stderr)
            raise RuntimeError(f"{m} failed (see {log})")
        stamp.write_text(digest)

    for m in graph:
        f,_,_=find(m)
        keys[m]=hashlib.sha256(f.read_bytes()).hexdigest()
    # Hash the whole graph as well: a changed transitive import invalidates cached outputs.
    fp=hashlib.sha256("".join(m+keys[m] for m in sorted(keys)).encode()).hexdigest()
    env["LEAN_PATH"]=env["LEAN_PATH"].rstrip(os.pathsep)
    print("Input graph hash:",fp,flush=True)
    pending=set(graph);done=set();running={}
    with ThreadPoolExecutor(args.jobs) as pool:
        while pending or running:
            for m in sorted(pending):
                if len(running)>=args.jobs:break
                if graph[m]<=done:
                    pending.remove(m)
                    running[pool.submit(build,m)]=m
            if not running:raise RuntimeError(f"Dependency cycle: {sorted(pending)}")
            ready,_=wait(running,return_when=FIRST_COMPLETED)
            for job in ready:
                m=running.pop(job);job.result();done.add(m)
                if not m.startswith("OAI."):print("PASS",m,flush=True)
    smoke=out/"SkolemReplaySmoke.lean"
    smoke.write_text("".join("import "+m+"\n" for m in SMOKE)+
                     "\n#print axioms OSP.Skolem.certifiedVojtaSolver\n"+
                     "#print axioms OSP.Skolem.solverChartCover_of_check\n"+
                     "#print axioms OSP.Skolem.solver_exception_hits_numerator\n")
    subprocess.run(["lean","-j1",f"--root={out}",str(smoke)],env=env,check=True)
    print("Integration smoke passed.",flush=True)


if __name__=="__main__":main()
