import SkolemIntegralCodec
import SkolemModelGeometryCheck

/-!
# Natural number witnesses for a Segre geometry packet

One integer now encodes the projective dimensions, labelling bijection,
equations, atlas, integrality certificate and rational inverse. The
decoder rejects a labelling unless the two tables are actual inverses.
The final theorem quantifies over numeric codes rather than arbitrary
families of geometric data.
-/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.SegreDecode

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {K F : Type} [Field K] [Field F] {r s d N : ℕ}
    {α : K} {c : Coeff} {ps : List Poly} {idx : Fin N ≃ Fin r × Fin s}

instance : Encodable (GenerationWire idx ps) :=
  Encodable.ofLeftInverse
    (α := Σ i : Fin N, (Fin N → Poly) × (Fin N → Poly) ×
      PortalPowerRow (EqProjective.chart (N,ps) i).2.length ×
      (Fin N → PortalPowerRow (EqProjective.chart (N,ps) i).2.length))
    (fun w => ⟨w.i,w.num,w.den,w.sum,w.row⟩)
    (fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩)
    (by rintro ⟨_,_,_,_,_⟩; rfl)

instance : Encodable (GeometryData idx ps) :=
  Encodable.ofLeftInverse
    (α := ℕ × WireAtlas (N,ps) (boundaryEquations idx) ×
      ProjectiveGraph.IntegralData N (N,ps) × GenerationWire idx ps)
    (fun w => ⟨w.rank,w.atlas,w.integral,w.gen⟩)
    (fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩)
    (by rintro ⟨_,_,_,_⟩; rfl)

private instance : Encodable (Fin N ≃ Fin r × Fin s) :=
  Encodable.ofLeftInverse
    (α := { p : (Fin N → Fin r × Fin s) × (Fin r × Fin s → Fin N) //
        (∀ i, p.2 (p.1 i) = i) ∧ (∀ j, p.1 (p.2 j) = j) })
    (fun e => ⟨(e.toFun,e.invFun),e.left_inv,e.right_inv⟩)
    (fun e => ⟨e.1.1,e.1.2,e.2.1,e.2.2⟩)
    (by rintro ⟨_,_,_,_⟩; rfl)

structure GeometryPacket (d : ℕ) where
  r : ℕ
  N : ℕ
  idx : Fin N ≃ Fin r × Fin (d+1)
  ps : List Poly
  w : GeometryData idx ps

instance : Encodable (GeometryPacket d) :=
  Encodable.ofLeftInverse
    (α := Σ r N : ℕ, Σ idx : Fin N ≃ Fin r × Fin (d+1), Σ ps : List Poly,
      GeometryData idx ps)
    (fun p => ⟨p.r,p.N,p.idx,p.ps,p.w⟩)
    (fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩)
    (by rintro ⟨_,_,_,_,_⟩; rfl)

namespace GeometryPacket

variable [DecidableEq K]

def check [CharZero K] (α : K) (c : Coeff) (d : ℕ) (a : ℕ) : Bool :=
  runCode (fun p : GeometryPacket d =>
    p.w.check α c && decide ((p.idx p.w.gen.i).2 = 0)) a

theorem check_iff [CharZero K] (α : K) (c : Coeff) (d a : ℕ) :
    check α c d a = true ↔
      ∃ p : GeometryPacket d, Encodable.decode a = some p ∧
        p.w.check α c = true ∧ (p.idx p.w.gen.i).2 = 0 := by
  unfold check runCode
  cases he : Encodable.decode (α := GeometryPacket d) a <;> simp

variable [NumberField K]

theorem realize [DecidableEq F] {u : ℕ} (hα : c.Represents α)
    (hc : check α c d u = true) :
    ∃ p : GeometryPacket d, Encodable.decode u = some p ∧
      (p.idx p.w.gen.i).2 = 0 ∧
      ∀ (a : K →+* F) (v : Fin p.N → F),
      p.w.checkSample (a α) v = true → ∀ j : Fin (d+1),
      ∃ (X : Scheme.{0}) (_ : IsIntegral X) (π : X ⟶ Sp K)
        (_ : IsProper π) (_ : Smooth π) (Z : X ⟶ PSpace (Fin (d+1)))
        (T : MatchedPortal π Z α (p.idx p.w.gen.i).2 j),
        (∀ x, π.rdim x = p.w.rank) ∧ T.u.fieldCode = c ∧
        T.u.eqns = (p.N,p.ps) ∧ T.u.k.val = p.w.gen.i.val ∧
        Nonempty (ModelRealization T.u.problem α T.u.code) ∧
        T.u.problem.Encoded α T.u.code.input := by
  obtain ⟨p,hp,hw,hi⟩ := (check_iff _ _ _ _).mp hc
  exact ⟨p,hp,hi,fun a v hv j => p.w.realize hα hw a v hv j⟩

theorem exists_of_prime (hα : c.Represents α)
    (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]
    (hH : (1 + ∑ j, MvPolynomial.X j) ∈ I) (hG : primeOrbitGuard K d ∉ I) :
    ∃ (u : ℕ) (p : GeometryPacket d) (g : MvPolynomial (Fin d) K),
      Encodable.decode u = some p ∧ check α c d u = true ∧ g ∉ I ∧
      ∀ {L : Type} [Field L] [DecidableEq L] (δ : MvPolynomial (Fin d) K →+* L),
        (∀ f ∈ I, δ f = 0) → δ g ≠ 0 →
        (∀ t : Finset (Fin (d+1)), 0 ∉ t → t.Nonempty →
          (∑ j ∈ t, normalizedOrbitTuple δ j) ≠ 0) →
        ∃ v : Fin p.N → L, p.w.checkSample (δ (MvPolynomial.C α)) v = true ∧
          v ∘ col p.idx p.w.gen.i = normalizedOrbitTuple δ := by
  obtain ⟨r,N,idx,ps,w,g,hw,hi,hg,hs⟩ := GeometryData.exists_of_prime hα I hH hG
  let p : GeometryPacket d := ⟨r,N,idx,ps,w⟩
  exact ⟨Encodable.encode p,p,g,Encodable.encodek p,
    (check_iff _ _ _ _).mpr ⟨p,Encodable.encodek p,hw,hi⟩,hg,hs⟩

#print axioms check_iff
#print axioms realize
#print axioms exists_of_prime

end GeometryPacket
end OSP.Skolem.SegreDecode

