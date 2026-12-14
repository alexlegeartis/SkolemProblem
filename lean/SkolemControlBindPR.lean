import SkolemControlBind
open Polynomial NumberField OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.OrbitArithmetic
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

namespace UPoly
section Primitive
open Primrec
attribute [local irreducible] Primrec

theorem pr_get : Primrec₂ get := list_getD []
theorem pr_add : Primrec₂ add := by
  have dim : Primrec (fun p : UPoly × UPoly => p.1.length + (p.2.length - p.1.length)) :=
    nat_add.comp (list_length.comp fst)
      (nat_sub.comp (list_length.comp snd) (list_length.comp fst))
  exact .mk (Primrec.list_map (g := fun (p : UPoly × UPoly) i =>
    FieldWire.add (get p.1 i) (get p.2 i)) (list_range.comp dim)
      (.mk (FieldWire.pr_add.comp (pr_get.comp (fst.comp fst) snd)
        (pr_get.comp (snd.comp fst) snd))))
theorem pr_scale : Primrec₂ scale :=
  .mk (Primrec.list_map (g := fun p a => FieldWire.mul p.1 a) snd
    (.mk (FieldWire.pr_mul.comp (fst.comp fst) snd)))
private theorem pr_product (a : UPoly → UPoly → UPoly) (s : FieldWire → UPoly → UPoly)
    (ha : Primrec₂ a) (hs : Primrec₂ s) :
    Primrec₂ (fun (p q : UPoly) =>
      p.foldr (fun b z => a (s b q) (([] : FieldWire) :: z)) ([] : UPoly)) :=
  .mk (list_foldr (h := fun (p : UPoly × UPoly) (t : FieldWire × UPoly) =>
      a (s t.1 p.2) (([] : FieldWire) :: t.2)) fst
    (const ([] : UPoly)) (.mk (ha.comp (hs.comp (fst.comp snd) (snd.comp fst))
      (list_cons.comp (const ([] : FieldWire)) (snd.comp snd)))))

theorem pr_mul : Primrec₂ mul := pr_product add scale pr_add pr_scale
theorem pr_extent : Primrec₂ extent :=
  .mk (list_foldr (h := fun (q : Coeff × UPoly) (p : FieldWire × ℕ) =>
      if p.2 = 0 then (if FieldWire.isZero q.1 p.1 then 0 else 1) else p.2+1)
    snd (const 0) (.mk (Primrec.ite (Primrec.eq.comp (snd.comp snd) (const 0))
      (Primrec.ite (Primrec.eq.comp
        (FieldWire.pr_isZero.comp (fst.comp fst) (fst.comp snd)) (const true))
        (const 0) (const 1)) (succ.comp (snd.comp snd)))))
theorem pr_deg : Primrec₂ deg := .mk (nat_sub.comp (pr_extent.comp fst snd) (const 1))
theorem pr_trim : Primrec₂ trim :=
  .mk (Primrec.list_map (g := fun (q : Coeff × UPoly) i => get q.2 i)
    (list_range.comp (succ.comp (pr_deg.comp fst snd))) (.mk (pr_get.comp (snd.comp fst) snd)))
end Primitive
end UPoly
section Primitive
open Primrec
attribute [local irreducible] Primrec

theorem pr_den : Primrec den :=
  list_foldr (h := fun (_ : FieldWire) (t : RatWire × ℕ) => (t.1.2.2+1)*t.2) .id
    (const 1) (.mk (nat_mul.comp (succ.comp (snd.comp (snd.comp (fst.comp snd))))
      (snd.comp snd)))
theorem pr_rowDen : Primrec rowDen :=
  list_foldr (h := fun (_ : RawTerm) (p : Coeff × ℕ) =>
      den (FieldWire.ofCoeff p.1) * p.2) (list_cons.comp fst snd)
    (const 1) (.mk (nat_mul.comp (pr_den.comp (FieldWire.pr_ofCoeff.comp (fst.comp snd)))
      (snd.comp snd)))
theorem pr_common : Primrec common :=
  list_foldr (h := fun (_ : RawRows) (p : RawTerm × ℕ) => rowDen p.1 * p.2)
    .id (const 1) (.mk (nat_mul.comp (pr_rowDen.comp (fst.comp snd)) (snd.comp snd)))
theorem pr_cleared : Primrec₂ cleared :=
  .mk (FieldWire.pr_scale.comp (RatWire.pr_nat.comp fst) (FieldWire.pr_ofCoeff.comp snd))
theorem pr_clearedPoly : Primrec₂ clearedPoly :=
  .mk (list_map (g := fun (p : ℕ × List Coeff) c => cleared p.1 c) snd
    (.mk (pr_cleared.comp (fst.comp fst) snd)))
end Primitive

section Primitive
open Primrec
attribute [local irreducible] Primrec

theorem pr_rowBase : Primrec₂ rowBase :=
  .mk (pr_cleared.comp (pr_common.comp fst) (fst.comp ((list_getD ([],[])).comp fst snd)))
theorem pr_rowPoly : Primrec₂ rowPoly :=
  .mk (pr_clearedPoly.comp (pr_common.comp fst) (snd.comp ((list_getD ([],[])).comp fst snd)))
theorem pr_rates : Primrec₂ rates :=
  .mk (list_map (g := fun (q : Coeff × RawRows) (a : RawTerm) =>
      UPoly.deg q.1 (clearedPoly (common q.2) a.2) + UPoly.deg q.1 (rowPoly q.2 0))
    snd (.mk (nat_add.comp
      (UPoly.pr_deg.comp (fst.comp fst)
        (pr_clearedPoly.comp (pr_common.comp (snd.comp fst)) (snd.comp snd)))
      (UPoly.pr_deg.comp (fst.comp fst) (pr_rowPoly.comp (snd.comp fst) (const 0))))))
theorem pr_block : Primrec₂ block :=
  .mk (UPoly.pr_scale.comp
    (FieldWire.pr_mul.comp (pr_cleared.comp (pr_common.comp fst) (fst.comp snd))
      (pr_rowBase.comp fst (const 0)))
    (UPoly.pr_mul.comp (pr_clearedPoly.comp (pr_common.comp fst) (snd.comp snd))
      (pr_rowPoly.comp fst (const 0))))
theorem pr_contact : Primrec contact :=
  list_foldr (h := fun l t => UPoly.mul (block l t.1) t.2) .id (const [FieldWire.one])
    (.mk (UPoly.pr_mul.comp (pr_block.comp fst (fst.comp snd)) (snd.comp snd)))
end Primitive

#print axioms UPoly.pr_trim
#print axioms pr_contact
#print axioms pr_rates
end OSP.Skolem.OrbitArithmetic
