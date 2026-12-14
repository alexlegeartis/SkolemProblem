import SkolemModelDiscrWire
import SkolemDescentPolyTest
import SkolemModelHeightSparse

/-!
# The arithmetic data of a specific phase

The numerical checker may not choose its own polynomial coefficients.
Clear the denominators of every input row by one common positive integer.
Recompute both the two pivot polynomials and the full product controlling
contact.  Trim the coefficient lists by equality in the actual field,
including the cases of cancellation and the zero polynomial.
-/

open Polynomial NumberField OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.OrbitArithmetic

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

abbrev RawTerm := Coeff × List Coeff
abbrev RawRows := List RawTerm
abbrev UPoly := List FieldWire

namespace UPoly

def get (p : UPoly) (i : ℕ) : FieldWire := p.getD i []
def add (p q : UPoly) : UPoly :=
  (List.range (p.length + (q.length - p.length))).map fun i =>
    FieldWire.add (get p i) (get q i)
def scale (a : FieldWire) (p : UPoly) : UPoly := p.map (FieldWire.mul a)
def mul (p q : UPoly) : UPoly :=
  p.foldr (fun a z => add (scale a q) ([] :: z)) []
def extent (c : Coeff) (p : UPoly) : ℕ :=
  p.foldr (fun a i => if i = 0 then (if FieldWire.isZero c a then 0 else 1) else i+1) 0
def deg (c : Coeff) (p : UPoly) : ℕ := extent c p - 1
def trim (c : Coeff) (p : UPoly) : UPoly := (List.range (deg c p + 1)).map (get p)



variable {K : Type} [Field K] [NumberField K] {x : K} {c : Coeff}

noncomputable def value (x : K) (p : UPoly) : Polynomial K :=
  p.foldr (fun a z => C (FieldWire.eval x a) + X*z) 0

theorem get_tab (m : ℕ) (f : ℕ → FieldWire) (i : ℕ) (hi : i < m) :
    get ((List.range m).map f) i = f i := by
  have h : i < ((List.range m).map f).length := by simpa using hi
  rw [get,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,
    Option.getD_some,List.getElem_map,List.getElem_range]

theorem get_empty (p : UPoly) (i : ℕ) (h : p.length ≤ i) : get p i = [] := by
  rw [get,List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
  rfl

theorem value_coeff (x : K) (p : UPoly) (i : ℕ) :
    (value x p).coeff i = FieldWire.eval x (get p i) := by
  induction p generalizing i with
  | nil => simp [value,get,List.getD_eq_getElem?_getD]
  | cons a p ih =>
    change (C (FieldWire.eval x a) + X * value x p).coeff i = _
    cases i with
    | zero => simp [get,List.getD_eq_getElem?_getD]
    | succ i =>
      rw [coeff_add,coeff_C_succ,zero_add,coeff_X_mul,ih]
      simp [get,List.getD_eq_getElem?_getD]

theorem value_add (x : K) (p q : UPoly) : value x (add p q) = value x p + value x q := by
  ext i
  rw [coeff_add,value_coeff,value_coeff,value_coeff,add]
  by_cases h : i < p.length + (q.length - p.length)
  · rw [get_tab _ _ _ h,FieldWire.eval_add]
  · rw [get_empty _ _ (by simp; omega),get_empty p _ (by omega),get_empty q _ (by omega)]
    simp

theorem value_scale (x : K) (a : FieldWire) (p : UPoly) :
    value x (scale a p) = C (FieldWire.eval x a) * value x p := by
  induction p with
  | nil => simp [scale,value]
  | cons b p ih =>
    change C (FieldWire.eval x (FieldWire.mul a b)) + X * value x (scale a p) =
      C (FieldWire.eval x a) * (C (FieldWire.eval x b) + X * value x p)
    rw [FieldWire.eval_mul,map_mul,ih]
    ring

theorem value_mul (x : K) (p q : UPoly) : value x (mul p q) = value x p * value x q := by
  induction p with
  | nil => simp [mul,value]
  | cons a p ih =>
    change value x (add (scale a q) ([] :: mul p q)) =
      (C (FieldWire.eval x a) + X * value x p) * value x q
    rw [value_add,value_scale]
    change _ + (C (FieldWire.eval x []) + X * value x (mul p q)) = _
    rw [ih,FieldWire.eval_nil,map_zero]
    ring

theorem extent_spec (hx : c.Represents x) (p : UPoly) :
    (value x p = 0 ∧ extent c p = 0) ∨
    (value x p ≠ 0 ∧ extent c p = (value x p).natDegree + 1) := by
  induction p with
  | nil => exact Or.inl ⟨rfl,rfl⟩
  | cons a p ih =>
    rw [show value x (a::p) = C (FieldWire.eval x a) + X * value x p from rfl,
      show extent c (a::p) =
        (if extent c p = 0 then (if FieldWire.isZero c a then 0 else 1)
          else extent c p + 1) from rfl]
    rcases ih with ⟨h0,hs⟩|⟨h0,hs⟩
    · by_cases ha : FieldWire.eval x a = 0
      · left; simp [h0,hs,FieldWire.isZero_iff hx,ha]
      · right; simp [h0,hs,FieldWire.isZero_iff hx,ha]
    · right
      have hd : (C (FieldWire.eval x a) + X * value x p).natDegree =
          (value x p).natDegree + 1 := by rw [natDegree_C_add,natDegree_X_mul h0]
      refine ⟨?_,by simp [hs,hd]⟩
      intro hz
      rw [hz,natDegree_zero] at hd
      omega

theorem deg_eq (hx : c.Represents x) (p : UPoly) :
    deg c p = (value x p).natDegree := by
  rw [deg]
  rcases extent_spec hx p with ⟨h0,hs⟩|⟨_,hs⟩
  · rw [h0,natDegree_zero,hs]
  · rw [hs,Nat.add_sub_cancel]

def Reads (x : K) (p : UPoly) (P : Polynomial (𝓞 K)) : Prop :=
  value x p = P.map (algebraMap (𝓞 K) K)

theorem Reads.deg {p : UPoly} {P : Polynomial (𝓞 K)} (h : Reads x p P)
    (hx : c.Represents x) : UPoly.deg c p = P.natDegree := by
  unfold Reads at h
  rw [deg_eq hx,h,natDegree_map_eq_of_injective (IsFractionRing.injective (𝓞 K) K)]

end UPoly

def den (p : FieldWire) : ℕ := p.foldr (fun a m => (a.2.2+1) * m) 1
def rowDen (a : RawTerm) : ℕ :=
  (a.1 :: a.2).foldr (fun b m => den (FieldWire.ofCoeff b) * m) 1
def common (l : RawRows) : ℕ := l.foldr (fun a m => rowDen a * m) 1

def cleared (m : ℕ) (c : Coeff) : FieldWire :=
  FieldWire.scale (RatWire.nat m) (FieldWire.ofCoeff c)
def clearedPoly (m : ℕ) (l : List Coeff) : UPoly := l.map (cleared m)



private theorem fold_pos {A : Type} (v : A → ℕ) (h : ∀ a, 0 < v a) (l : List A) :
    0 < l.foldr (fun a m => v a * m) 1 := by
  induction l with
  | nil => exact Nat.one_pos
  | cons a l ih => exact Nat.mul_pos (h a) ih

private theorem dvd_fold {A : Type} (v : A → ℕ) {a : A} {l : List A} (h : a ∈ l) :
    v a ∣ l.foldr (fun a m => v a * m) 1 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih h') _

theorem common_pos (l : RawRows) : 0 < common l :=
  fold_pos rowDen (fun _ => fold_pos (fun b => den (FieldWire.ofCoeff b))
    (fun _ => fold_pos (fun q : RatWire => q.2.2+1) (fun _ => Nat.succ_pos _) _) _) l

theorem common_dvd {a : RawTerm} {l : RawRows} (ha : a ∈ l)
    {b : Coeff} (hb : b ∈ a.1 :: a.2) : den (FieldWire.ofCoeff b) ∣ common l :=
  (dvd_fold (fun u => den (FieldWire.ofCoeff u)) hb).trans (dvd_fold rowDen ha)

variable {K : Type} [Field K] [NumberField K] {x : K} {n d : ℕ}
open RecurrenceFieldCode

theorem integral_generator (w : SplitCandidate n) (hx : w.solverField.Represents x) :
    IsIntegral ℤ x := by
  let p := monicInt (List.ofFn w.lower)
  refine ⟨p,(monicInt_monic_degree _).1,?_⟩
  have he : aeval x (p.map (algebraMap ℤ ℚ)) = 0 := by
    rw [← w.modulus_eq,← w.solverField_val,hx.1]
    exact minpoly.aeval _ _
  simpa only [aeval_def,eval₂_map,← IsScalarTower.algebraMap_eq] using he

theorem eval_cleared (x : K) (m : ℕ) (b : Coeff) :
    FieldWire.eval x (cleared m b) = (m : K) * b.eval x := by
  rw [cleared,FieldWire.eval_scale,RatWire.val_nat,map_natCast,FieldWire.eval_ofCoeff]

private theorem scaled_integral (hx : IsIntegral ℤ x) (p : FieldWire) (m : ℕ)
    (h : den p ∣ m) : ∃ a : 𝓞 K, (a : K) = m * FieldWire.eval x p := by
  induction p with
  | nil => exact ⟨0,by simp⟩
  | cons b p ih =>
    change (b.2.2+1) * den p ∣ m at h
    obtain ⟨a,ha⟩ := ih ((dvd_mul_left _ _).trans h)
    obtain ⟨r,hr⟩ := (dvd_mul_right (b.2.2+1) _).trans h
    let y : 𝓞 K := ⟨x,hx⟩
    refine ⟨(r : 𝓞 K) * ((b.1 : 𝓞 K) - b.2.1) + y * a,?_⟩
    change algebraMap (𝓞 K) K ((r : 𝓞 K) * ((b.1 : 𝓞 K) - b.2.1) + y * a) = _
    change algebraMap (𝓞 K) K a = _ at ha
    rw [map_add,map_mul,map_mul,map_sub,map_natCast,map_natCast,map_natCast,ha]
    change _ + x * _ = _
    rw [FieldWire.eval_cons,RatWire.val,map_div₀,map_sub,map_natCast,map_natCast,map_natCast,hr,
      Nat.cast_mul]
    have hden : ((b.2.2 + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    field_simp
    <;> ring

private theorem cleared_integral (hx : IsIntegral ℤ x) {m : ℕ} {b : Coeff}
    (h : den (FieldWire.ofCoeff b) ∣ m) : ∃ a : 𝓞 K, (a : K) = FieldWire.eval x (cleared m b) := by
  rw [eval_cleared,← FieldWire.eval_ofCoeff]
  exact scaled_integral hx _ _ h

private theorem clearedPoly_reads (hx : IsIntegral ℤ x) {m : ℕ} {l : List Coeff}
    (h : ∀ b ∈ l, den (FieldWire.ofCoeff b) ∣ m) :
    ∃ p : Polynomial (𝓞 K), UPoly.Reads x (clearedPoly m l) p := by
  induction l with
  | nil => exact ⟨0,by simp [UPoly.Reads,UPoly.value,clearedPoly]⟩
  | cons a l ih =>
    obtain ⟨z,hz⟩ := cleared_integral hx (h a List.mem_cons_self)
    obtain ⟨p,hp⟩ := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    refine ⟨C z + X * p,?_⟩
    change C (FieldWire.eval x (cleared m a)) + X * UPoly.value x (clearedPoly m l) = _
    unfold UPoly.Reads at hp
    rw [hp,← hz,Polynomial.map_add,Polynomial.map_mul,map_X,map_C]

/-- The exact arithmetic projection of the raw phase, not an extra
certificate. All equalities are over the given field. -/
structure Cleared (x : K) (l : Fin (d+1) → RawTerm) (t : HeightOrbitData K (d+1)) : Prop where
  roots : ∀ i, (t.A i : K) = FieldWire.eval x (cleared (common (List.ofFn l)) (l i).1)
  refRoot : ∀ i, t.B i = t.A 0
  polys : ∀ i, UPoly.Reads x (clearedPoly (common (List.ofFn l)) (l i).2) (t.p i)
  refPoly : ∀ i, t.q i = t.p 0

theorem exists_cleared (hx : IsIntegral ℤ x) (l : Fin (d+1) → RawTerm)
    (hb : ∀ i, (l i).1.eval x ≠ 0) (j : Fin (d+1)) :
    ∃ t : HeightOrbitData K (d+1), t.j = j ∧ Cleared x l t := by
  have hd (i : Fin (d+1)) (b : Coeff) (h : b ∈ (l i).1 :: (l i).2) :=
    common_dvd (List.mem_ofFn.mpr ⟨i,rfl⟩ : l i ∈ List.ofFn l) h
  choose a ha using fun i => cleared_integral hx (hd i _ List.mem_cons_self)
  choose p hp using fun i => clearedPoly_reads hx
    (fun b h => hd i b (List.mem_cons_of_mem (l i).1 h))
  have hne (i) : a i ≠ 0 := by
    apply RingOfIntegers.coe_ne_zero_iff.mp
    change (a i : K) ≠ 0
    rw [ha,eval_cleared]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (common_pos _).ne') (hb i)
  exact ⟨⟨a,fun _ => a 0,hne,fun _ => hne 0,p,fun _ => p 0,j⟩,rfl,
    ha,fun _ => rfl,hp,fun _ => rfl⟩

#print axioms UPoly.value_mul
#print axioms integral_generator
#print axioms exists_cleared
end OSP.Skolem.OrbitArithmetic

namespace OSP.Skolem.OrbitArithmetic
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000
variable {σ : Type} {P : Solvers.Problem}

def sparse (d : ℕ) (idx : σ → ℕ) (r : ℕ → HeightRow σ) : List (HeightRow ℕ) :=
  List.ofFn fun j : Fin (d+1) =>
    (r j.val).map fun a => (a.1,a.2.map fun b => (idx b.1,b.2))

theorem sparse_bounds (d : ℕ) (idx : σ → ℕ) (r : ℕ → HeightRow σ) :
    relationSlope d (fun i => HeightRow.polynomial (r i)) ≤ (heightRowBounds (sparse d idx r)).1 ∧
    relationOffset d (fun i => HeightRow.polynomial (r i)) ≤ (heightRowBounds (sparse d idx r)).2 := by
  have he : heightRowBounds (sparse d idx r) =
      heightRowBounds (List.ofFn fun j : Fin (d+1) => r j.val) := by
    simp only [sparse,heightRowBounds,HeightRow.slope,HeightRow.offset,List.map_ofFn,
      Function.comp_def,List.map_map,List.length_map]
  rw [he]
  exact HeightRow.relation_bounds d r

theorem bound_mono (field : Coeff) (rates : List ℕ) (tr : RatCode) (C : ℤ)
    (rows : RecurrenceFieldCode.ControlRows) {a b : List (HeightRow ℕ)}
    (hs : (heightRowBounds a).1 ≤ (heightRowBounds b).1)
    (ho : (heightRowBounds a).2 ≤ (heightRowBounds b).2) :
    orbitCutoffBound ((field,rates,a,tr,C),rows) ≤
      orbitCutoffBound ((field,rates,b,tr,C),rows) := by
  simp only [orbitCutoffBound,wireLogBound]
  gcongr

theorem cutoff_le_sparse {α : P.K} {c : PortalCode} (M : ModelRealization P α c)
    (o : ModelOrbit P σ) (idx : σ → ℕ) (r : ℕ → HeightRow σ)
    (hF : o.F = fun i => HeightRow.polynomial (r i))
    (t : o.Controls) (hs : t.slope = (orbitSlopeCode c.field.length).val)
    (trace : RatCode) (htr : ((NumberField.discr P.K).natAbs : ℚ) ≤ |trace.val|) (C : ℤ) :
    o.cutoff t C ≤ orbitCutoffBound
      ((c.field,o.degreeRows,sparse o.d idx r,trace,C),t.num.wire,t.den.wire,t.product.wire) := by
  apply (o.cutoff_le_wire M t hs trace htr C).trans
  unfold ModelOrbit.cutoffWire
  apply bound_mono
  · rw [wireRows_correct,hF]
    exact (sparse_bounds o.d idx r).1
  · rw [wireRows_correct,hF]
    exact (sparse_bounds o.d idx r).2

#print axioms sparse_bounds
#print axioms cutoff_le_sparse
end OSP.Skolem.OrbitArithmetic

namespace OSP.Skolem.OrbitArithmetic
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 700000

def rowBase (l : RawRows) (i : ℕ) : FieldWire := cleared (common l) (l.getD i ([],[])).1
def rowPoly (l : RawRows) (i : ℕ) : UPoly := clearedPoly (common l) (l.getD i ([],[])).2
def rates (c : Coeff) (l : RawRows) : List ℕ :=
  l.map fun a => UPoly.deg c (clearedPoly (common l) a.2) + UPoly.deg c (rowPoly l 0)
def block (l : RawRows) (a : RawTerm) : UPoly :=
  UPoly.scale (FieldWire.mul (cleared (common l) a.1) (rowBase l 0))
    (UPoly.mul (clearedPoly (common l) a.2) (rowPoly l 0))
def contact (l : RawRows) : UPoly :=
  l.foldr (fun a p => UPoly.mul (block l a) p) [FieldWire.one]



variable {K : Type} [Field K] [NumberField K] {x : K} {c : Coeff} {d : ℕ}
    {l : Fin (d+1) → RawTerm} {t : HeightOrbitData K (d+1)}

namespace Cleared

theorem base (h : Cleared x l t) (i : Fin (d+1)) :
    FieldWire.eval x (rowBase (List.ofFn l) i.val) = (t.A i : K) := by
  have hi : i.val < (List.ofFn l).length := by simpa using i.isLt
  rw [rowBase,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
    Option.getD_some,List.getElem_ofFn]
  exact (h.roots i).symm

theorem pol (h : Cleared x l t) (i : Fin (d+1)) :
    UPoly.Reads x (rowPoly (List.ofFn l) i.val) (t.p i) := by
  have hi : i.val < (List.ofFn l).length := by simpa using i.isLt
  rw [rowPoly,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
    Option.getD_some,List.getElem_ofFn]
  exact h.polys i

theorem rates_eq (h : Cleared x l t) (hx : c.Represents x) :
    rates c (List.ofFn l) = List.ofFn fun i => (t.p i).natDegree + (t.q i).natDegree := by
  rw [rates,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply,(h.polys i).deg hx,h.refPoly i]
  exact congrArg ((t.p i).natDegree + ·) ((h.pol 0).deg hx)

theorem ratio (h : Cleared x l t) (i : Fin (d+1)) :
    (t.A i : K) / (t.B i : K) = (l i).1.eval x / (l 0).1.eval x := by
  rw [h.refRoot,h.roots,h.roots,eval_cleared,eval_cleared]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (common_pos _).ne')

private theorem fold_eval (x : K) (a u : RawRows) :
    UPoly.value x (u.foldr (fun b p => UPoly.mul (block a b) p) [FieldWire.one]) =
      (u.map fun b => UPoly.value x (block a b)).prod := by
  induction u with
  | nil => simp [UPoly.value]
  | cons b u ih => rw [List.foldr_cons,UPoly.value_mul,ih,List.map_cons,List.prod_cons]

theorem contact_reads (h : Cleared x l t) :
    UPoly.Reads x (contact (List.ofFn l)) (segreOrbitProduct t.A t.B t.p t.q) := by
  unfold UPoly.Reads contact segreOrbitProduct
  rw [fold_eval,List.map_ofFn,List.prod_ofFn,Polynomial.map_prod]
  apply Finset.prod_congr rfl
  intro i _
  have hb : FieldWire.eval x (rowBase (List.ofFn l) 0) = (t.A 0 : K) := h.base 0
  have hp : UPoly.Reads x (rowPoly (List.ofFn l) 0) (t.p 0) := h.pol 0
  have hpi := h.polys i
  unfold UPoly.Reads at hp hpi
  simp only [Function.comp_apply,block,UPoly.value_scale,FieldWire.eval_mul,
    ← h.roots,hb,UPoly.value_mul,hpi,hp,h.refRoot,h.refPoly,
    Polynomial.map_mul,Polynomial.map_C,map_mul]

end Cleared
#print axioms Cleared.contact_reads
#print axioms Cleared.rates_eq
end OSP.Skolem.OrbitArithmetic
