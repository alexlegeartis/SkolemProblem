import SkolemIntegralCheck
import Mathlib.Logic.Encodable.Pi

/-!
# Numeric certificates for projective integrality and marked atlases

All matrices and finite families, including those indexed by a list of
principal opens, are serialized as finite values. In particular, the decoder
checks the injection specifying the Jacobian minor. No field element, ring,
ideal, morphism, or proposition has to be supplied by a search.

The equivalences below concern actual computable Lean decoders. An
arithmetization of these algorithms in the partial-recursion library is a
separate step.
-/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta

namespace OSP.Skolem
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

variable {m n k d l r : ℕ}

namespace GraphCheck

instance : Encodable (FactorRows d) :=
  Encodable.ofLeftInverse
    (α := Σ D : ℕ, ℤ × ℕ × (GraphInterpolation.Grid d D → List ℤ))
    (fun w => ⟨w.D,w.r,w.B,w.s⟩)
    (fun ⟨D,r,B,s⟩ => ⟨r,D,B,s⟩)
    (by rintro ⟨_,_,_,_⟩; rfl)

instance : Encodable (IsoData n m k l) :=
  Encodable.ofLeftInverse
    (α := (Fin n → Poly) × (Fin k → Poly) × (Fin m → Fin l → Poly) ×
      (Fin l → Fin m → Poly) × (Fin n → Fin m → Poly) × (Fin k → Fin l → Poly))
    (fun w => ⟨w.f,w.g,w.fRel,w.gRel,w.left,w.right⟩)
    (fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩)
    (by rintro ⟨_,_,_,_,_,_⟩; rfl)

instance : Encodable (PortalData n m) :=
  Encodable.ofLeftInverse
    (α := Σ d t : ℕ, (Fin (t+1) → Poly) × (Fin (t+1) → Poly) ×
      FactorRows d × IsoData n m (d+2) 2)
    (fun w => ⟨w.d,w.degree,w.f,w.q,w.cert,w.iso⟩)
    (fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩)
    (by rintro ⟨_,_,_,_,_,_⟩; rfl)

instance : Encodable (ReducedData n m) :=
  Encodable.ofLeftInverse
    (α := Σ l : ℕ, (Fin l → Poly) × (Fin l → ℕ) ×
      (Fin m → Fin l → Poly) × (Fin l → Fin m → Poly) × PortalData n l)
    (fun w => ⟨w.l,w.G,w.powers,w.forward,w.backward,w.portal⟩)
    (fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩)
    (by rintro ⟨_,_,_,_,_,_⟩; rfl)

end GraphCheck

instance : Encodable (PortalPowerRow r) :=
  Encodable.ofLeftInverse (α := ℕ × (Fin r → Poly))
    (fun w => (w.power,w.coeff)) (fun v => ⟨v.1,v.2⟩) (fun _ => rfl)

instance : Encodable (AtlasSubst m n d) :=
  Encodable.ofLeftInverse (α := (Fin n → Poly) × (Fin d → Poly) × (Fin m → Poly))
    (fun w => (w.vars,w.params,w.rev)) (fun v => ⟨v.1,v.2.1,v.2.2⟩) (fun _ => rfl)

private instance : Encodable (Fin m ↪ Fin n) :=
  Encodable.ofLeftInverse (α := { f : Fin m → Fin n // Function.Injective f })
    (fun w => ⟨w.toFun,w.inj'⟩) (fun v => ⟨v.1,v.2⟩) (fun _ => rfl)

instance : Encodable (AtlasWire m r) :=
  Encodable.ofLeftInverse
    (α := Σ n d : ℕ, Σ full chosen : List Poly,
      List (List Poly) × List (List Poly) × (Fin chosen.length ↪ Fin n) ×
      Poly × AtlasSubst m n d × AtlasRow full.length × (Fin r → AtlasRow full.length) ×
      (Fin full.length → PortalPowerRow r) × (Fin m → PortalPowerRow r) ×
      (Fin n → AtlasRow full.length) × (Fin d → AtlasRow full.length))
    (fun w => ⟨w.n,w.d,w.full,w.chosen,w.forward,w.backward,w.minor,w.inverse,w.sub,
      w.jac,w.orig,w.image,w.left,w.rightVar,w.rightParam⟩)
    (fun ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o⟩ => ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o⟩)
    (by rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩; rfl)

instance {G B : List Poly} : Encodable (MarkedWire m G B) :=
  Encodable.ofLeftInverse
    (α := Σ w : AtlasWire m G.length, Σ p : Poly, Finset (Fin w.d) ×
      PortalPowerRow (G ++ B).length × (Fin B.length → PortalPowerRow (G ++ [p]).length))
    (fun x => ⟨x.wire,x.product,x.mark,x.toProduct,x.fromProduct⟩)
    (fun ⟨a,c,b,d,e⟩ => ⟨a,b,c,d,e⟩)
    (by rintro ⟨_,_,_,_,_⟩; rfl)

/-- Encoding the family by position and using the first occurrence on
decoding works even when a chart occurs multiple times. -/
@[instance_reducible] private def encMem {A : Type} [DecidableEq A] (L : List A)
    (P : A → Type) [∀ i, Encodable (P i)] : Encodable (∀ z, z ∈ L → P z) :=
  Encodable.ofLeftInverse (α := ∀ i : Fin L.length, P L[i])
    (fun f i => f L[i] (List.getElem_mem _))
    (fun g z h => cast (congrArg P (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h)))
      (g ⟨L.idxOf z, List.idxOf_lt_length_iff.mpr h⟩))
    (by
      intro f
      have aux (a : A) (ha : a ∈ L) (z : A) (h : z ∈ L) (e : a = z) :
          cast (congrArg P e) (f a ha) = f z h := by subst z; rfl
      funext z h
      apply aux
      exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h))

variable {Q : EqProjective} {B : List Poly}

private def chartTable (Q : EqProjective) (B : List Poly)
    (u : Fin Q.1 → List (Poly × Poly)) :=
  ∀ i (z : Poly × Poly), z ∈ u i →
    MarkedWire (Q.1+1) (portalCode (Q.chart i) z.1).2 (portalBoundary Q.1 B)

private instance {u : Fin Q.1 → List (Poly × Poly)} : Encodable (chartTable Q B u) :=
  @Encodable.finPi Q.1 (fun i => ∀ z, z ∈ u i →
    MarkedWire (Q.1+1) (portalCode (Q.chart i) z.1).2 (portalBoundary Q.1 B))
    (fun i => encMem (u i) (fun z =>
      MarkedWire (Q.1+1) (portalCode (Q.chart i) z.1).2 (portalBoundary Q.1 B)))

instance : Encodable (WireAtlas Q B) :=
  Encodable.ofLeftInverse
    (α := Σ u : Fin Q.1 → List (Poly × Poly),
      (Fin Q.1 → List (Poly × Poly)) × chartTable Q B u)
    (fun w => ⟨w.opens,w.eqs,w.charts⟩)
    (fun ⟨a,b,c⟩ => ⟨a,b,c⟩)
    (by rintro ⟨_,_,_⟩; rfl)

namespace ProjectiveGraph

open GraphCheck

instance : Encodable (DensityWire m r) :=
  Encodable.ofLeftInverse (α := AtlasWire m r × Poly × Poly × PortalPowerRow r)
    (fun w => ⟨w.chart,w.parameter,w.cofactor,w.row⟩)
    (fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩)
    (by rintro ⟨_,_,_,_⟩; rfl)

instance : Encodable (IntegralData n Q) :=
  Encodable.ofLeftInverse
    (α := Σ i : Fin n, Σ p : Poly, Σ u : Fin n → List (Poly × Poly),
      ReducedData (n+1+1) ((portalCode (Q.chart i) p).2.length+1) ×
      (Fin n → List (Poly × Poly)) ×
      (∀ j (t : Fin (u j).length), DensityWire (n+1) (portalCode (Q.chart j) (u j)[t].1).2.length))
    (fun w => ⟨w.i,w.p,w.opens,w.portal,w.eqs,w.density⟩)
    (fun ⟨a,b,d,c,e,f⟩ => ⟨a,b,c,d,e,f⟩)
    (by rintro ⟨_,_,_,_,_,_⟩; rfl)

end ProjectiveGraph

def runCode {W : Type} [Encodable W] (test : W → Bool) (a : ℕ) : Bool :=
  match Encodable.decode (α := W) a with
  | some w => test w
  | none => false

theorem exists_runCode_iff {W : Type} [Encodable W] (test : W → Bool) :
    (∃ a, runCode test a = true) ↔ ∃ w, test w = true := by
  constructor
  · rintro ⟨a,ha⟩
    unfold runCode at ha
    split at ha
    · exact ⟨_,ha⟩
    · contradiction
  · rintro ⟨w,hw⟩
    exact ⟨Encodable.encode w, by simp [runCode,hw]⟩

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

def WireAtlas.checkNat (α : K) (Q : EqProjective) (B : List Poly) (k : ℕ) : ℕ → Bool :=
  runCode (fun w : WireAtlas Q B => w.checkFull α k)

theorem WireAtlas.exists_checkNat_iff [NumberField K]
    {X : Scheme.{0}} {π : X ⟶ Sp K} [IsProper π] [IsIntegral X]
    {S : Set X} {e : ProjectiveEmbedding π} {α : K} {c : Coeff}
    (hα : c.Represents α) (hq : Q.Encodes α e)
    (hB : e.CutsOut S (B.map (fun p => p.val α e.n))) (hc : IsClosed S) (k : ℕ) :
    (∃ a, WireAtlas.checkNat α Q B k a = true) ↔
      Geometry.SNC π S ∧ ∀ x, π.rdim x = k := by
  rw [checkNat, exists_runCode_iff]
  exact exists_checkFull_iff hα hq hB hc k

namespace ProjectiveGraph

def IntegralData.checkNat (α : K) (k : Coeff) (Q : EqProjective) : ℕ → Bool :=
  runCode (fun w : IntegralData Q.1 Q => w.check α k)

theorem integral_iff_checkNat [NumberField K] {X : Scheme.{0}} {π : X ⟶ Sp K}
    [Smooth π] {e : ProjectiveEmbedding π} {α : K} {k : Coeff}
    (hα : k.Represents α) (hQ : Q.Encodes α e) :
    IsIntegral X ↔ ∃ a, IntegralData.checkNat α k Q a = true := by
  rw [IntegralData.checkNat, exists_runCode_iff]
  exact integral_iff_check hα hQ

/- A purported integral chart on zero available indices must be rejected. -/
/-- info: false -/
#guard_msgs in
#eval IntegralData.checkNat (0 : ℚ) [] (0,[]) 0

#print axioms integral_iff_checkNat
#print axioms WireAtlas.exists_checkNat_iff

end ProjectiveGraph
end OSP.Skolem

