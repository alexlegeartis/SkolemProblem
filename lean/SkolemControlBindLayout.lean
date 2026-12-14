import SkolemControlBindCheck
import SkolemModelPhaseNormalizationCore

/-!
# Binding the arithmetic test to the shared node
The second code of the projected payload is the actual height code, whose
first projections are the sparse relation rows and chosen column. The third
is arithmetic evidence. The equation list, receipt and phase are never
obtained from a second existential witness.
-/

open OAI.NumberTheory.EffectiveVojta
namespace OSP.Skolem.OrbitArithmetic
open RecurrenceFieldCode
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

abbrev Input := ℕ × Coeff × RawRows
abbrev Job := OrbitTree.GateJob (ℕ × ℕ × ℕ)
abbrev HeightCode := List (HeightRow ℕ) × ℕ

def decodeCheck {A : Type} [Encodable A] (k : ℕ) (f : A → Bool) : Bool :=
  Option.casesOn (Encodable.decode k) false f

theorem decodeCheck_iff {A : Type} [Encodable A] (k : ℕ) (f : A → Bool) :
    decodeCheck k f = true ↔ ∃ a, Encodable.decode k = some a ∧ f a = true := by
  unfold decodeCheck
  cases hd : Encodable.decode (α := A) k <;> simp

def valid (q : Input) : Bool :=
  decide (q.2.2.length = q.1 + 1) &&
    q.2.2.all (fun a => !(FieldWire.isZero q.2.1 (FieldWire.ofCoeff a.1)))

def accept (q : Input) (s : Job) : Bool :=
  valid q &&
    decodeCheck s.2.2.2.1 fun h : HeightCode =>
      decodeCheck h.2 fun z : ℕ × ℕ =>
        decodeCheck s.2.2.2.2 fun v : Evidence =>
          check (q.2.1,q.2.2,h.1,z.1) (s.1,s.2.1,v)

def heightCode (rs : List (HeightRow ℕ)) (j rest : ℕ) : ℕ :=
  Encodable.encode (rs,Encodable.encode (j,rest))

theorem accept_decoded_iff (q : Input) (G : List Poly) (R : OrbitTree.Receipt)
    (geo k : ℕ) {hs z : ℕ} {rs : List (HeightRow ℕ)} {j rest : ℕ}
    (hh : Encodable.decode hs = some (rs,z)) (hj : Encodable.decode z = some (j,rest)) :
    accept q (G,R,geo,hs,k) = true ↔ valid q = true ∧
      ∃ v : Evidence, Encodable.decode k = some v ∧
        check (q.2.1,q.2.2,rs,j) (G,R,v) = true := by
  rw [accept,Bool.and_eq_true]
  apply and_congr_right
  intro _
  simp only [decodeCheck,hh,hj]
  cases hd : Encodable.decode (α := Evidence) k <;> simp

theorem accept_iff (q : Input) (G : List Poly) (R : OrbitTree.Receipt)
    (geo : ℕ) (rs : List (HeightRow ℕ)) (j rest k : ℕ) :
    accept q (G,R,geo,heightCode rs j rest,k) = true ↔ valid q = true ∧
      ∃ v : Evidence, Encodable.decode k = some v ∧
        check (q.2.1,q.2.2,rs,j) (G,R,v) = true :=
  accept_decoded_iff q G R geo k (Encodable.encodek (rs,Encodable.encode (j,rest)))
    (Encodable.encodek (j,rest))

variable {K : Type} [Field K] [NumberField K] {x : K} {c : Coeff} {n d : ℕ}
    {l : Fin (d+1) → RawTerm} {t : HeightOrbitData K (d+1)}

theorem valid_iff (hx : c.Represents x) :
    valid (d,c,List.ofFn l) = true ↔ ∀ i, (l i).1.eval x ≠ 0 := by
  simp only [valid,List.length_ofFn,decide_true,Bool.true_and,List.all_eq_true,
    List.forall_mem_ofFn_iff,Bool.not_eq_true',Bool.eq_false_iff,
    FieldWire.isZero_iff hx,FieldWire.eval_ofCoeff,Ne]

theorem accept_clears (w : SplitCandidate n) (hx : w.solverField.Represents x)
    (s : Job) (ok : accept (d,w.solverField,List.ofFn l) s = true) (j : Fin (d+1)) :
    ∃ t : HeightOrbitData K (d+1), t.j = j ∧ Cleared x l t := by
  exact exists_cleared (integral_generator w hx) l
    ((valid_iff hx).mp (Bool.and_eq_true_iff.mp ok).1) j

/-- Different nodes in one and the same search tree can use different
height columns. Replacing the selected index never changes the orbit. -/
def select (t : HeightOrbitData K (d+1)) (j : Fin (d+1)) : HeightOrbitData K (d+1) :=
  {t with j := j}

theorem Cleared.select (h : Cleared x l t) (j : Fin (d+1)) :
    Cleared x l (OrbitArithmetic.select t j) := ⟨h.roots,h.refRoot,h.polys,h.refPoly⟩

theorem select_column (t : HeightOrbitData K (d+1)) (j : Fin (d+1)) :
    (select t j).column = t.column := rfl

theorem select_good (t : HeightOrbitData K (d+1)) (j : Fin (d+1)) :
    (select t j).Good = t.Good := rfl

section Portal
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta

variable {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp K} [IsProper π] [Smooth π]
    {r : ℕ} {E : X.IdealSheafData} {e : ProjectiveEmbedding π}
    {idx : Fin e.n ≃ Fin r × Fin (d+1)} {a b : X.Raw} {σ : Type}
    (u : LogSelfPortal E e idx x a b σ) (w : SplitCandidate n)

theorem accept_sound_decoded (h : Cleared x l t) (f : σ → ℕ) (rs : ℕ → HeightRow σ)
    (hF : u.F = fun k => HeightRow.polynomial (rs k))
    {G : List Poly} {R : OrbitTree.Receipt} (hc : R.packet = u.code)
    {geo rest k hs z : ℕ} (hh : Encodable.decode hs = some (sparse u.d f rs,z))
    (hj : Encodable.decode z = some (t.j.val,rest))
    (ok : accept (d,w.solverField,List.ofFn l)
      (G,R,geo,hs,k) = true) :
    ∃ z : (u.orbit t).Controls, (u.orbit t).cutoff z R.constant ≤ R.bound := by
  obtain ⟨_,v,_,hv⟩ := (accept_decoded_iff _ _ _ _ _ hh hj).mp ok
  exact check_sound u w h f rs hF hc hv

theorem accept_sound (h : Cleared x l t) (f : σ → ℕ) (rs : ℕ → HeightRow σ)
    (hF : u.F = fun k => HeightRow.polynomial (rs k))
    {G : List Poly} {R : OrbitTree.Receipt} (hc : R.packet = u.code)
    {geo rest k : ℕ}
    (ok : accept (d,w.solverField,List.ofFn l)
      (G,R,geo,heightCode (sparse u.d f rs) t.j.val rest,k) = true) :
    ∃ z : (u.orbit t).Controls, (u.orbit t).cutoff z R.constant ≤ R.bound := by
  obtain ⟨_,v,_,hv⟩ := (accept_iff _ _ _ _ _ _ _ _).mp ok
  exact check_sound u w h f rs hF hc hv

theorem accept_sound_at (h : Cleared x l t) (f : σ → ℕ) (rs : ℕ → HeightRow σ)
    (hF : u.F = fun k => HeightRow.polynomial (rs k))
    {G : List Poly} {R : OrbitTree.Receipt} (hc : R.packet = u.code)
    {geo rest k hs z j : ℕ} (hh : Encodable.decode hs = some (sparse u.d f rs,z))
    (hj : Encodable.decode z = some (j,rest))
    (ok : accept (d,w.solverField,List.ofFn l) (G,R,geo,hs,k) = true) :
    ∃ hj' : j < d+1, ∃ z : (u.orbit (select t ⟨j,hj'⟩)).Controls,
      (u.orbit (select t ⟨j,hj'⟩)).cutoff z R.constant ≤ R.bound := by
  obtain ⟨_,v,_,hv⟩ := (accept_decoded_iff _ _ _ _ _ hh hj).mp ok
  have hj' : j < d+1 := by
    have hh' : ratioTest w.solverField (List.ofFn l) j v.1 = true :=
      (Bool.and_eq_true_iff.mp hv).1
    simp only [ratioTest,Bool.and_eq_true,decide_eq_true_eq,List.length_ofFn] at hh'
    exact hh'.1.1
  exact ⟨hj',check_sound u w (h.select ⟨j,hj'⟩) f rs hF hc hv⟩

theorem accept_complete (h : Cleared x l t) (hf : u.code.field = w.solverField)
    (f : σ → ℕ) (rs : ℕ → HeightRow σ)
    (hnt : ¬ IsOfFinOrder ((l t.j).1.eval x / (l 0).1.eval x)) :
    ∃ k : ℕ, ∀ (G : List Poly) (R : OrbitTree.Receipt), R.packet = u.code →
      ∃ B : ℕ, ∀ geo rest, accept (d,w.solverField,List.ofFn l)
        (G,{R with bound := B},geo,heightCode (sparse u.d f rs) t.j.val rest,k) = true := by
  have hx : w.solverField.Represents x := hf ▸ u.realization.field_represents
  obtain ⟨v,hv⟩ := check_complete u w h hf f rs hnt
  refine ⟨Encodable.encode v,fun G R hc => ?_⟩
  let p : PhaseInput := (w.solverField,List.ofFn l,sparse u.d f rs,t.j.val)
  refine ⟨bound w.solverField R.constant (reconstruct p v),fun geo rest =>
    (accept_iff _ _ _ _ _ _ _ _).mpr ?_⟩
  exact ⟨(valid_iff hx).mpr h.base_ne,v,Encodable.encodek _,hv G R hc⟩

end Portal
#print axioms accept_iff
#print axioms accept_clears
#print axioms accept_sound
#print axioms accept_sound_at
#print axioms accept_complete
end OSP.Skolem.OrbitArithmetic
