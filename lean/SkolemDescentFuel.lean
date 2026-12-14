import Mathlib.Computability.PartrecCode

namespace OSP.Skolem

open Encodable

/-- Verify a claimed output by running one fixed machine for the supplied fuel.
The witness supplies neither the machine nor its encoded input. -/
def checkBoundedRun {A B : Type} [Primcodable A] [Primcodable B]
    (machine : Nat.Partrec.Code) (fuel : Nat) (input : A) (output : B) : Bool :=
  decide (machine.evaln fuel (encode input) = some (encode output))

theorem checkBoundedRun_sound {A B : Type} [Primcodable A] [Primcodable B]
    (machine : Nat.Partrec.Code) {f : A →. B}
    (hMachine : machine.eval = fun n => Part.bind (decode (α := A) n)
      (fun a => (f a).map encode))
    {fuel : Nat} {input : A} {output : B}
    (h : checkBoundedRun machine fuel input output = true) : output ∈ f input := by
  have he : encode output ∈ machine.evaln fuel (encode input) := by
    simpa [checkBoundedRun, Option.mem_def] using h.symm
  have he' := Nat.Partrec.Code.evaln_sound he
  rw [hMachine] at he'
  simpa [Part.mem_bind_iff, Part.mem_map_iff] using he'

theorem checkBoundedRun_complete {A B : Type} [Primcodable A] [Primcodable B]
    (machine : Nat.Partrec.Code) {f : A →. B}
    (hMachine : machine.eval = fun n => Part.bind (decode (α := A) n)
      (fun a => (f a).map encode))
    {input : A} {output : B} (h : output ∈ f input) :
    ∃ fuel, checkBoundedRun machine fuel input output = true := by
  have he : encode output ∈ machine.eval (encode input) := by
    rw [hMachine]
    simpa [Part.mem_bind_iff, Part.mem_map_iff] using h
  obtain ⟨fuel, hfuel⟩ := Nat.Partrec.Code.evaln_complete.mp he
  refine ⟨fuel, ?_⟩
  simpa [checkBoundedRun, Option.mem_def] using hfuel

/-- A machine chosen once by partial recursiveness, outside the verified input. -/
theorem exists_bounded_run_checker {A B : Type} [Primcodable A] [Primcodable B]
    (f : A →. B) (hf : Partrec f) :
    ∃ machine : Nat.Partrec.Code, ∀ (input : A) (output : B),
      (∃ fuel, checkBoundedRun machine fuel input output = true) ↔ output ∈ f input := by
  obtain ⟨machine, hm⟩ := Nat.Partrec.Code.exists_code.mp hf
  exact ⟨machine, fun _ _ => ⟨fun ⟨_, h⟩ => checkBoundedRun_sound machine hm h,
    checkBoundedRun_complete machine hm⟩⟩

/--
info: true
-/
#guard_msgs in
#eval checkBoundedRun Nat.Partrec.Code.succ 10 (3 : Nat) (4 : Nat)

/--
info: false
-/
#guard_msgs in
#eval checkBoundedRun Nat.Partrec.Code.succ 10 (3 : Nat) (5 : Nat)

/--
info: false
-/
#guard_msgs in
#eval checkBoundedRun Nat.Partrec.Code.succ 0 (3 : Nat) (4 : Nat)

#print axioms exists_bounded_run_checker

end OSP.Skolem
