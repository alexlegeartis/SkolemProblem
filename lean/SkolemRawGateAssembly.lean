import SkolemGateException

/-! One shared certificate makes the fixed descent machine both terminating
and correct on an eligible normalized block. This module composes the
interfaces; it does not assume the geometric checks are already proved. -/

open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Transcendence

namespace OSP.Skolem.OrbitTree
open DescentTree.Postorder

variable {A K : Type} [Primcodable A] [Field K] [NumberField K] [DecidableEq K]
variable {d : ℕ} {c : Coeff} {x : K}

theorem findBound_of_shared_gate
    (geo integral height : LocalCheck A) (control : ControlCheck A) (lift : LocalCheck A)
    (hgeo : Primrec₂ geo) (hi : Primrec₂ integral) (hh : Primrec₂ height)
    (hc : Primrec₂ control) (hl : Primrec₂ lift)
    (hx : c.Represents x) (a : A) (t : HeightOrbitData K (d+1))
    (hprime : PrimeReady heightSolverMachine x [rootBase d] (rootGuard d)
      (asGate (layoutGate geo integral height control lift (d,c,a))) d)
    (hopen : ∀ G r w, receiptOK heightSolverMachine d x
        (asGate (layoutGate geo integral height control lift (d,c,a))) G r w = true →
      ∀ n, Hit x (rootGuard d) t.tailColumn (eligibleColumn t) G n → r.bound ≤ n →
        MvPolynomial.eval (t.tailColumn n) (r.denominator.val x d) ≠ 0 →
        MvPolynomial.eval (t.tailColumn n) (r.numerator.val x d) = 0) :
    Partrec (findBound (layoutGate geo integral height control lift)) ∧
      ∃ b ∈ findBound (layoutGate geo integral height control lift) (d,c,a),
        ∀ n, IsMinimal t n → n < b := by
  let gate := layoutGate geo integral height control lift
  have hg : Primrec₂ gate := pr_layoutGate hgeo hi hh hc hl
  have hs := gateSound_of_open_numerator hopen
  obtain ⟨b,hb⟩ := Part.dom_iff_mem.mp (findBound_dom gate hx a d hprime)
  exact ⟨partrec_findBound hg,b,hb,findBound_sound gate hx a t hs hb⟩

#print axioms findBound_of_shared_gate
end OSP.Skolem.OrbitTree
