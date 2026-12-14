import SkolemRecurrenceFieldRealize
import SkolemRecurrenceIrreducibleCheck

open Polynomial
namespace OSP.Skolem.RecurrenceFieldCode
variable {n : Nat}

/-- A candidate is finite. Repeated entries in roots encode multiplicities. -/
structure SplitCandidate (n : Nat) where
  lower : Fin (n+1) → ℤ
  roots : List (Elt n)

def SplitCandidate.fieldCode (w : SplitCandidate n) : RecurrenceFieldCode n :=
  ⟨fun i => (w.lower i : ℚ)⟩

theorem SplitCandidate.modulus_eq (w : SplitCandidate n) :
    w.fieldCode.modulus = (monicInt (List.ofFn w.lower)).map (algebraMap ℤ ℚ) := by
  let l := List.ofFn w.lower
  have hl : l.length = n+1 := List.length_ofFn
  have hd : (monicInt l).natDegree = n+1 := (monicInt_monic_degree l).2.trans hl
  change w.fieldCode.modulus = (monicInt l).map (algebraMap ℤ ℚ)
  ext i
  rw [coeff_map]
  rcases lt_trichotomy i (n+1) with hi | rfl | hi
  · have hli : i < l.length := hl.symm ▸ hi
    rw [monicInt_coeff_of_lt hli]
    have hget : l[i] = w.lower ⟨i,hi⟩ := by exact List.getElem_ofFn ..
    rw [hget]
    simp [modulus, coeff_X_pow, Nat.ne_of_lt hi, hi, SplitCandidate.fieldCode]
  · have h1 : w.fieldCode.modulus.coeff (n+1) = 1 := by
      conv_lhs => rw [← w.fieldCode.modulus_natDegree]
      exact coeff_natDegree.trans w.fieldCode.modulus_monic.leadingCoeff
    have h2 : (monicInt l).coeff (n+1) = 1 := by
      rw [← hd, coeff_natDegree, (monicInt_monic_degree l).1.leadingCoeff]
    rw [h1,h2,map_one]
  · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi), map_zero]
    exact coeff_eq_zero_of_natDegree_lt (w.fieldCode.modulus_natDegree.trans_lt hi)

/-- Embed the coefficients of the recurrence polynomial in the candidate field. -/
def liftCoefficients (p : List ℚ) : List (Elt n) :=
  p.map fun a => addConst a (fun _ => 0)

/-- One bounded test for irreducibility and the entire factor list. -/
def SplitCandidate.verify (w : SplitCandidate n) (p : List ℚ) : Bool :=
  checkIntModulusIrreducible (List.ofFn w.lower) &&
    w.fieldCode.checkFactorList w.roots (liftCoefficients p)

theorem SplitCandidate.verify_iff (w : SplitCandidate n) (p : List ℚ) :
    w.verify p = true ↔
      ∃ h : Irreducible w.fieldCode.modulus,
        let : Fact (Irreducible w.fieldCode.modulus) := ⟨h⟩
        decodedPoly w.fieldCode.generator (liftCoefficients (n := n) p) =
          (w.roots.map fun r => X - C (evaluate w.fieldCode.generator r)).prod := by
  have hi : checkIntModulusIrreducible (List.ofFn w.lower) = true ↔
      Irreducible w.fieldCode.modulus := by
    rw [w.modulus_eq, checkIntModulusIrreducible_iff]
  rw [SplitCandidate.verify, Bool.and_eq_true, hi]
  constructor
  · rintro ⟨h,hf⟩
    let : Fact (Irreducible w.fieldCode.modulus) := ⟨h⟩
    exact ⟨h, (w.fieldCode.generator_factor_iff _ _).mp hf⟩
  · rintro ⟨h,hf⟩
    let : Fact (Irreducible w.fieldCode.modulus) := ⟨h⟩
    exact ⟨h, (w.fieldCode.generator_factor_iff _ _).mpr hf⟩

def goldenCandidate : SplitCandidate 1 :=
  ⟨![-1,-1], [![0,1], ![1,-1]]⟩

/--
info: true
-/
#guard_msgs in
#eval goldenCandidate.verify [-1,-1,1]

/--
info: false
-/
#guard_msgs in
#eval ({goldenCandidate with roots := [![0,1], ![0,1]]}).verify [-1,-1,1]

/--
info: false
-/
#guard_msgs in
#eval ({goldenCandidate with roots := [![0,1]]}).verify [-1,-1,1]

/--
info: false
-/
#guard_msgs in
#eval ({goldenCandidate with lower := ![-1,0], roots := [![0,1], ![0,-1]]}).verify [-1,0,1]

#print axioms SplitCandidate.verify_iff
end OSP.Skolem.RecurrenceFieldCode
