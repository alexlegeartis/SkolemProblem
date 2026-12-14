import SkolemGeometryCodec
import SkolemModelPacket
import SkolemModelSegrePR
import SkolemAtlasHeight

/-!
# Checking the projective coordinates of a geometry witness

The inverse permutation is a list of natural numbers, indexed by `j+s*i`.
The checker recovers *all* the Segre equations from this list. In particular
no input list of allegedly complete minors is trusted. A second check ties
the geometric witness to the exact solver receipt.
-/

open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.SegreDecode

open OrbitTree DescentTree.Postorder
set_option maxHeartbeats 155000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 3072

variable {K : Type} [Field K] [NumberField K] [DecidableEq K]
    {r s N d : ℕ} {α : K} {c : Coeff}

def labelling (idx : Fin N ≃ Fin r × Fin s) : List ℕ :=
  List.ofFn fun t : Fin (r*s) => (idx.symm (finProdFinEquiv.symm t)).val

theorem labelling_get (idx : Fin N ≃ Fin r × Fin s) (i : Fin r) (j : Fin s) :
    (labelling idx).getD (j.val + s*i.val) 0 = (idx.symm (i,j)).val := by
  let t : Fin (r*s) := finProdFinEquiv (i,j)
  change (labelling idx).getD t.val 0 = _
  have ht : t.val < (labelling idx).length := by simp [labelling]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
  simp only [labelling, List.getElem_ofFn, Fin.eta, t, Equiv.symm_apply_apply]

abbrev Shape := ℕ × ℕ × ℕ × List ℕ

def validShape (u : Shape) : Bool :=
  decide (u.1*u.2.1 = u.2.2.1) && decide (u.2.2.2.length = u.2.2.1) &&
  u.2.2.2.all (fun k => decide (k < u.2.2.1)) &&
  (List.range u.2.2.1).all (fun i => u.2.2.2.any (fun k => decide (k = i)))

theorem validShape_iff (L : List ℕ) :
    validShape (r,s,N,L) = true ↔ ∃ idx : Fin N ≃ Fin r × Fin s, L = labelling idx := by
  simp only [validShape, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨⟨hN,hL⟩,hmem⟩,hall⟩
    have hl : L.length = r*s := hL.trans hN.symm
    let f : Fin (r*s) → Fin N := fun j =>
      ⟨L[j.val]'(lt_of_lt_of_eq j.isLt hl.symm), hmem _ (List.getElem_mem (lt_of_lt_of_eq j.isLt hl.symm))⟩
    have hf : Function.Surjective f := by
      intro i
      obtain ⟨k,hk,e⟩ := hall i.val i.isLt
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hk
      exact ⟨⟨j,hl ▸ hj⟩,Fin.ext e⟩
    let e := Equiv.ofBijective f
      ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf,by simpa using hN⟩)
    refine ⟨(finProdFinEquiv.trans e).symm,?_⟩
    apply List.ext_getElem
    · simpa only [labelling,List.length_ofFn] using hl
    · intro i hi hj
      simp only [labelling, List.getElem_ofFn, Equiv.symm_symm, Equiv.trans_apply,
        Equiv.apply_symm_apply]
      rfl
  · rintro ⟨idx,rfl⟩
    have hN : r*s = N := by simpa using Fintype.card_congr idx.symm
    refine ⟨⟨⟨hN,by simpa [labelling] using hN⟩,?_⟩,?_⟩
    · intro k hk
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hk
      exact (idx.symm (finProdFinEquiv.symm i)).isLt
    · intro k hk
      refine ⟨k,List.mem_ofFn.mpr ⟨finProdFinEquiv (idx ⟨k,hk⟩),?_⟩,rfl⟩
      simp

def rawMinor (lab : ℕ × List ℕ) (t : (ℕ × ℕ) × ℕ × ℕ) : Poly :=
  let x (i j : ℕ) := lab.2.getD (j + lab.1*i) 0
  [([x t.1.1 t.2.1,x t.1.2 t.2.2],[(1,1)]),
   ([x t.1.1 t.2.2,x t.1.2 t.2.1],[(-1,1)])]

def rawMinors (v : ℕ × ℕ × List ℕ) : List Poly :=
  (List.range v.1).flatMap fun i => (List.range v.1).flatMap fun k =>
    (List.range v.2.1).flatMap fun j => (List.range v.2.1).map fun l =>
      rawMinor v.2 ((i,k),j,l)

theorem rawMinors_eq (idx : Fin N ≃ Fin r × Fin s) :
    rawMinors (r,s,labelling idx) = minorTable idx := by
  have hi (m : ℕ) : List.range m = (List.finRange m).map Fin.val := by
    apply List.ext_getElem <;> simp
  simp only [rawMinors,hi,List.flatMap_map,List.map_map,Function.comp_def,
    rawMinor,labelling_get,minorTable,minorCode]

/-- A pivot makes both factor sets nonempty. The verifier itself
constructs the entire table, including the diagonal positions. -/
theorem rawMinors_ne_nil (idx : Fin N ≃ Fin r × Fin s) (i : Fin N) :
    rawMinors (r,s,labelling idx) ≠ [] := by
  rw [rawMinors_eq]
  let a := (idx i).1
  let b := (idx i).2
  have hm : minorCode idx a a b b ∈ minorTable idx := by
    simp only [minorTable,List.mem_flatMap,List.mem_map,List.mem_finRange]
    exact ⟨a,trivial,a,trivial,b,trivial,b,trivial,rfl⟩
  exact List.ne_nil_of_mem hm

abbrev ProjectiveInput := Shape × ℕ × List Poly

def projective (c : Coeff) (v : ProjectiveInput) : Bool :=
  validShape v.1 && decide (v.2.1 < v.1.2.2.1) &&
    (List.range v.1.1).any (fun t => decide (v.1.2.2.2.getD (v.1.2.1*t) 0 = v.2.1)) &&
    equationsWire c (v.1.2.2.1,v.2.2,rawMinors (v.1.1,v.1.2.1,v.1.2.2.2))

theorem projective_iff (hα : c.Represents α) (L : List ℕ) (k : ℕ) (ps : List Poly) :
    projective c ((r,d+1,N,L),k,ps) = true ↔
      ∃ (idx : Fin N ≃ Fin r × Fin (d+1)) (i : Fin N),
        L = labelling idx ∧ i.val = k ∧ (idx i).2 = 0 ∧ Valid idx α ps := by
  simp only [projective,Bool.and_eq_true,validShape_iff,decide_eq_true_eq,
    List.any_eq_true,List.mem_range]
  constructor
  · rintro ⟨⟨⟨⟨idx,rfl⟩,hk⟩,⟨t,ht,h⟩⟩,hp⟩
    rw [rawMinors_eq,equationsWire_iff hα] at hp
    have e := labelling_get idx ⟨t,ht⟩ 0
    simp only [Fin.val_zero,zero_add] at e
    rw [e] at h
    refine ⟨idx,idx.symm (⟨t,ht⟩,0),rfl,h,?_,hp⟩
    simp
  · rintro ⟨idx,i,rfl,rfl,hi,hp⟩
    rw [rawMinors_eq,equationsWire_iff hα]
    refine ⟨⟨⟨⟨idx,rfl⟩,i.isLt⟩,⟨(idx i).1.val,(idx i).1.isLt,?_⟩⟩,hp⟩
    have h := labelling_get idx (idx i).1 (idx i).2
    rw [Prod.mk.eta,Equiv.symm_apply_apply,hi,Fin.val_zero,zero_add] at h
    exact h

section Primitive
open Primrec
attribute [local irreducible] Primrec equationsWire

private theorem pr_existsIn {A D : Type} [Primcodable A] [Primcodable D]
    {f : A → List D} {g : A → D → Bool} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec (fun a => (f a).any (g a)) := by
  have h := list_foldr (h := fun a (p : D × Bool) => g a p.1 || p.2) hf (const false)
    (.mk (Primrec.or.comp (hg.comp fst (fst.comp snd)) (snd.comp snd)))
  apply h.of_eq
  intro a
  induction f a <;> simp [*]

theorem pr_validShape : Primrec validShape := by
  have hn : Primrec (fun u : Shape => u.2.2.1) := fst.comp (snd.comp snd)
  have hl : Primrec (fun u : Shape => u.2.2.2) := snd.comp (snd.comp snd)
  unfold validShape
  refine Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.eq.decide.comp (nat_mul.comp fst (fst.comp snd)) hn)
    (Primrec.eq.decide.comp (list_length.comp hl) hn))
    (pr_all (g := fun (u : Shape) k => decide (k < u.2.2.1)) hl
      (.mk (nat_lt.decide.comp snd (hn.comp fst)))))
    (pr_all (g := fun (u : Shape) i => u.2.2.2.any (fun k => decide (k = i)))
      (list_range.comp hn) ?_)
  exact .mk (pr_existsIn (g := fun (u : Shape × ℕ) k => decide (k = u.2))
    (hl.comp fst) (.mk (Primrec.eq.decide.comp snd (snd.comp fst))))

theorem pr_rawMinor : Primrec₂ rawMinor := by
  let A := (ℕ × List ℕ) × (ℕ × ℕ) × ℕ × ℕ
  have hx {i j : A → ℕ} (hi : Primrec i) (hj : Primrec j) :
      Primrec (fun u : A => u.1.2.getD (j u + u.1.1*i u) 0) :=
    (list_getD 0).comp (snd.comp fst) (nat_add.comp hj (nat_mul.comp (fst.comp fst) hi))
  have hi : Primrec (fun u : A => u.2.1.1) := fst.comp (fst.comp snd)
  have hk : Primrec (fun u : A => u.2.1.2) := snd.comp (fst.comp snd)
  have hj : Primrec (fun u : A => u.2.2.1) := fst.comp (snd.comp snd)
  have hl : Primrec (fun u : A => u.2.2.2) := snd.comp (snd.comp snd)
  exact .mk (list_cons.comp
    (pair (list_cons.comp (hx hi hj) (list_cons.comp (hx hk hl) (const []))) (const [(1,1)]))
    (list_cons.comp
      (pair (list_cons.comp (hx hi hl) (list_cons.comp (hx hk hj) (const []))) (const [(-1,1)]))
      (const [])))

attribute [local irreducible] rawMinor

theorem pr_rawMinors : Primrec rawMinors := by
  let A := ℕ × ℕ × List ℕ
  refine list_flatMap (g := fun (v : A) i => (List.range v.1).flatMap fun k =>
    (List.range v.2.1).flatMap fun j => (List.range v.2.1).map fun l =>
      rawMinor v.2 ((i,k),j,l)) (list_range.comp fst) ?_
  refine .mk (list_flatMap (g := fun (a : A × ℕ) k =>
    (List.range a.1.2.1).flatMap fun j => (List.range a.1.2.1).map fun l =>
      rawMinor a.1.2 ((a.2,k),j,l)) (list_range.comp (fst.comp fst)) ?_)
  refine .mk (list_flatMap (g := fun (b : (A × ℕ) × ℕ) j =>
    (List.range b.1.1.2.1).map fun l =>
      rawMinor b.1.1.2 ((b.1.2,b.2),j,l))
    (list_range.comp (fst.comp (snd.comp (fst.comp fst)))) ?_)
  refine .mk (list_map (g := fun (b : ((A × ℕ) × ℕ) × ℕ) l =>
    rawMinor b.1.1.1.2 ((b.1.1.2,b.1.2),b.2,l))
    (list_range.comp (fst.comp (snd.comp (fst.comp (fst.comp fst))))) ?_)
  exact .mk (pr_rawMinor.comp (snd.comp (fst.comp (fst.comp (fst.comp fst))))
    (pair (pair (snd.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst)))
      (pair (snd.comp fst) snd)))

attribute [local irreducible] rawMinors validShape

theorem pr_projective : Primrec₂ projective := by
  let A := Coeff × ProjectiveInput
  have hr : Primrec (fun v : A => v.2.1.1) := fst.comp (fst.comp snd)
  have hs : Primrec (fun v : A => v.2.1.2.1) := fst.comp (snd.comp (fst.comp snd))
  have hn : Primrec (fun v : A => v.2.1.2.2.1) := fst.comp (snd.comp (snd.comp (fst.comp snd)))
  have hl : Primrec (fun v : A => v.2.1.2.2.2) := snd.comp (snd.comp (snd.comp (fst.comp snd)))
  have hk : Primrec (fun v : A => v.2.2.1) := fst.comp (snd.comp snd)
  refine .mk (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
      (pr_validShape.comp (fst.comp snd)) (nat_lt.decide.comp hk hn))
    (pr_existsIn (g := fun (v : A) t => decide (v.2.1.2.2.2.getD (v.2.1.2.1*t) 0 = v.2.2.1))
      (list_range.comp hr) (.mk (Primrec.eq.decide.comp
        ((list_getD 0).comp (hl.comp fst) (nat_mul.comp (hs.comp fst) snd)) (hk.comp fst)))))
    (pr_equationsWire.comp fst (pair hn (pair (snd.comp (snd.comp snd))
      (pr_rawMinors.comp (pair hr (pair hs hl)))))))

end Primitive

#print axioms validShape_iff
#print axioms rawMinors_eq
#print axioms rawMinors_ne_nil
#print axioms projective_iff
#print axioms pr_projective

end OSP.Skolem.SegreDecode

namespace OSP.Skolem.SegreDecode

open OrbitTree DescentTree.Postorder

set_option maxHeartbeats 155000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 3072

variable {K : Type} [Field K] [NumberField K] [DecidableEq K]
    {r s N d : ℕ} {α : K} {c : Coeff}

/-- Indices in the original projective space, never the final inverse register. -/
def rowPositions (v : ℕ × List ℕ × ℕ) : List ℕ :=
  (List.range v.1).map fun j => v.2.1.getD (j + v.2.1.idxOf v.2.2) 0

theorem labelling_idxOf (idx : Fin N ≃ Fin r × Fin s) (i : Fin N) :
    (labelling idx).idxOf i.val = (idx i).2.val + s*(idx i).1.val := by
  let t : Fin (r*s) := finProdFinEquiv (idx i)
  have ht : t.val < (labelling idx).length := by simp [labelling]
  have hd : (labelling idx).Nodup := by
    apply List.nodup_ofFn_ofInjective
    intro x y h
    exact finProdFinEquiv.symm.injective (idx.symm.injective (Fin.ext h))
  have he : (labelling idx)[t.val] = i.val := by
    simp only [labelling,List.getElem_ofFn,Fin.eta,t,Equiv.symm_apply_apply]
  exact (congrArg (fun x => (labelling idx).idxOf x) he).symm.trans
    (hd.idxOf_getElem t.val ht)

theorem rowPositions_eq (idx : Fin N ≃ Fin r × Fin (d+1)) (i : Fin N)
    (hi : (idx i).2 = 0) :
    rowPositions (d+1,labelling idx,i.val) =
      List.ofFn fun j => (col idx i j).val := by
  have he : List.range (d+1) = (List.finRange (d+1)).map Fin.val := by
    apply List.ext_getElem <;> simp
  simp only [rowPositions,he,labelling_idxOf,hi,Fin.val_zero,zero_add,List.map_map,
    Function.comp_def,labelling_get,List.ofFn_eq_map,col]

/-- Row count, ambient dimension, inverse permutation, equations, pivot and
localization. The final list contains one entry for each actual atlas slot. -/
abbrev GeoBase := ℕ × ℕ × List ℕ × List Poly × ℕ × Poly
abbrev GeoHeader := GeoBase × List (ℕ × Poly)
abbrev GeoRaw := GeoHeader × ℕ
abbrev GeoBody := ℕ × List Poly × ℕ
abbrev RawView := EqPatch × ℕ × List ℕ × List Poly

def GeometryPacket.origins (p : GeometryPacket d) : List (ℕ × Poly) :=
  (List.finRange p.N).flatMap fun i =>
    (p.w.atlas.opens i).map (fun z => (i.val,z.1))

def GeometryPacket.header (p : GeometryPacket d) (g : Poly) : GeoHeader :=
  ((p.r,p.N,labelling p.idx,p.ps,p.w.gen.i.val,g),p.origins)

def GeometryPacket.body (p : GeometryPacket d) : GeoBody :=
  (d+1,List.ofFn p.w.gen.den,Encodable.encode p)

def GeometryPacket.code (p : GeometryPacket d) (g : Poly) : ℕ :=
  Encodable.encode (p.header g,Encodable.encode p.body)

noncomputable section

def rawPortal (b : GeoBase) : EqPatch :=
  portalCode (EqProjective.chart (b.2.1,b.2.2.2.1) b.2.2.2.2.1) b.2.2.2.2.2

def contactRows (v : ℕ × ℕ × List ℕ) : List Poly :=
  (List.range v.1).map fun i =>
    [((List.range v.2.1).map (fun j => v.2.2.getD (j + v.2.1*i) 0),[(1,1)])]

theorem contactRows_eq (idx : Fin N ≃ Fin r × Fin s) :
    contactRows (r,s,labelling idx) = List.ofFn (segreRowCode idx) := by
  have hi (m : ℕ) : List.range m = (List.finRange m).map Fin.val := by
    apply List.ext_getElem <;> simp
  simp only [contactRows,hi,List.map_map,Function.comp_def,labelling_get,List.ofFn_eq_map]
  apply congrArg (fun f : Fin r → Poly => List.map f (List.finRange r))
  funext x
  simp only [segreRowCode,List.ofFn_eq_map]

def rawRecipes (t : (ℕ × GeoBase) × HeightCode) : Recipes :=
  (rawPortal t.1.2,t.2,ContactCode.homogeneous []
    (ProjectiveEmbedding.chartRecipe t.1.2.2.1)
    (contactRows (t.1.2.1,t.1.1,t.1.2.2.2.1)))

theorem rawRecipes_eq (p : GeometryPacket d) (g : Poly) (h : HeightCode) :
    rawRecipes ((d+1,(p.header g).1),h) = recipes p.idx p.ps p.w.gen.i g h := by
  simp only [rawRecipes,rawPortal,GeometryPacket.header,recipes,segreContactCode,
    contactRows_eq]

def geoRaw (a : ℕ) : GeoRaw := (Encodable.decode a).getD default
def geoBody (a : ℕ) : GeoBody := (Encodable.decode (geoRaw a).2).getD default

def liftParts (b : GeoBase) (v : GeoBody) : RawView :=
  (rawPortal b,0,rowPositions (v.1,b.2.2.1,b.2.2.2.2.1),v.2.1)

def liftView (a : ℕ) : RawView :=
  liftParts (geoRaw a).1.1 (geoBody a)

theorem liftView_code (p : GeometryPacket d) (g : Poly) (hi : (p.idx p.w.gen.i).2 = 0) :
    liftView (p.code g) =
      (portalCode (EqProjective.chart (p.N,p.ps) p.w.gen.i) g,0,
        List.ofFn (fun j => (col p.idx p.w.gen.i j).val),List.ofFn p.w.gen.den) := by
  simp only [liftView,liftParts,geoBody,geoRaw,GeometryPacket.code,Encodable.encodek,Option.getD_some,
    GeometryPacket.header,GeometryPacket.body,rawPortal,rowPositions_eq _ _ hi]

section Primitive
open Primrec
attribute [local irreducible] Primrec

theorem pr_rowPositions : Primrec rowPositions := by
  refine list_map (g := fun (v : ℕ × List ℕ × ℕ) j =>
    v.2.1.getD (j + v.2.1.idxOf v.2.2) 0) (list_range.comp fst) ?_
  let A := ℕ × List ℕ × ℕ
  have hl : Primrec (fun u : A × ℕ => u.1.2.1) := fst.comp (snd.comp fst)
  exact .mk ((list_getD 0).comp hl (nat_add.comp snd
    (list_idxOf.comp (snd.comp (snd.comp fst)) hl)))

theorem pr_rawPortal : Primrec rawPortal :=
  primrec_portalCode.comp
    (EqProjective.primrec_chart.comp (pair (fst.comp snd) (fst.comp (snd.comp (snd.comp snd))))
      (fst.comp (snd.comp (snd.comp (snd.comp snd)))))
    (snd.comp (snd.comp (snd.comp (snd.comp snd))))

theorem pr_contactRows : Primrec contactRows := by
  let A := ℕ × ℕ × List ℕ
  refine list_map (g := fun (v : A) i =>
    ([((List.range v.2.1).map (fun j => v.2.2.getD (j + v.2.1*i) 0),[(1,1)])] : Poly))
      (list_range.comp fst) ?_
  have hs : Primrec (fun u : A × ℕ => u.1.2.1) := fst.comp (snd.comp fst)
  exact .mk (list_cons.comp (pair
    (list_map (g := fun (u : A × ℕ) j => u.1.2.2.getD (j + u.1.2.1*u.2) 0)
      (list_range.comp hs) (.mk ((list_getD 0).comp (snd.comp (snd.comp (fst.comp fst)))
        (nat_add.comp snd (nat_mul.comp (hs.comp fst) (snd.comp fst))))))
    (const [(1,1)])) (const []))

attribute [local irreducible] rawPortal contactRows

theorem pr_rawRecipes : Primrec rawRecipes := by
  let A := (ℕ × GeoBase) × HeightCode
  have hb : Primrec (fun u : A => u.1.2) := snd.comp fst
  exact pair (pr_rawPortal.comp hb) (pair snd (ContactCode.primrec_homogeneous.comp
    (pair (const []) (pair (ProjectiveEmbedding.primrec_chartRecipe.comp
      (fst.comp (snd.comp hb))) (pr_contactRows.comp (pair (fst.comp hb)
        (pair (fst.comp fst) (fst.comp (snd.comp (snd.comp hb))))))))))

attribute [local irreducible] rowPositions

theorem pr_geoRaw : Primrec geoRaw :=
  option_getD.comp Primrec.decode (const _)

theorem pr_geoBody : Primrec geoBody :=
  option_getD.comp (Primrec.decode.comp (snd.comp pr_geoRaw)) (const _)


theorem pr_liftParts : Primrec₂ liftParts := by
  let A := GeoBase × GeoBody
  have hl : Primrec (fun u : A => u.1.2.2.1) := fst.comp (snd.comp (snd.comp fst))
  have hi : Primrec (fun u : A => u.1.2.2.2.2.1) :=
    fst.comp (snd.comp (snd.comp (snd.comp (snd.comp fst))))
  exact .mk (pair (pr_rawPortal.comp fst) (pair (const 0)
    (pair (pr_rowPositions.comp (pair (fst.comp snd) (pair hl hi))) (fst.comp (snd.comp snd)))))

attribute [local irreducible] liftParts geoRaw geoBody

theorem pr_liftView : Primrec liftView :=
  pr_liftParts.comp (fst.comp (fst.comp pr_geoRaw)) pr_geoBody

end Primitive
end
#print axioms rowPositions_eq
#print axioms liftView_code
#print axioms pr_liftParts
#print axioms pr_liftView
#print axioms rawRecipes_eq
#print axioms pr_rawRecipes

end OSP.Skolem.SegreDecode

namespace OSP.Skolem.SegreDecode

open OrbitTree DescentTree.Postorder

set_option maxHeartbeats 155000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 3072

variable {K A : Type} [Field K] [NumberField K] [DecidableEq K]
    {r N d : ℕ} {α : K} {c : Coeff}

noncomputable section

def geoOpen (a : ℕ) : Poly := (geoRaw a).1.1.2.2.2.2.2

@[simp] theorem geoRaw_code (p : GeometryPacket d) (g : Poly) :
    geoRaw (p.code g) = (p.header g,Encodable.encode p.body) := by
  simp only [geoRaw, GeometryPacket.code, Encodable.encodek, Option.getD_some]

@[simp] theorem geoBody_code (p : GeometryPacket d) (g : Poly) :
    geoBody (p.code g) = p.body := by
  simp only [geoBody, geoRaw_code, Encodable.encodek, Option.getD_some]

@[simp] theorem geoOpen_code (p : GeometryPacket d) (g : Poly) :
    geoOpen (p.code g) = g := by simp only [geoOpen,geoRaw_code,GeometryPacket.header]

def headerInput (v : ℕ × GeoBase) : ProjectiveInput :=
  ((v.2.1,v.1,v.2.2.1,v.2.2.2.1),v.2.2.2.2.2.1,v.2.2.2.2.1)

def checkHeader (q : Request A) (j : GateJob (ℕ × ℕ)) : Bool :=
  let b := (geoRaw j.2.2.1).1.1
  decide (j.2.2.1 = j.2.2.2) &&
    projective q.2.1 (headerInput (q.1+1,b)) &&
    checkPacket q.2.1 (j.2.1,rawRecipes ((q.1+1,b),j.2.1.packet.height))

/-- The non-header part of the checker uses the full dependent decoder.
The primitive-recursive theorem below is for the header, **not** for this
decoder.  Canonical re-encoding binds every chart, denominator and pivot
seen by later components to the actual witness. -/
def checkGeo (α : K) (q : Request A) (j : GateJob (ℕ × ℕ)) : Bool :=
  checkHeader q j &&
  runCode (fun p : GeometryPacket q.1 =>
    decide (j.2.2.1 = p.code (geoOpen j.2.2.1)) &&
    p.w.check α q.2.1 && decide ((p.idx p.w.gen.i).2 = 0))
    (geoBody j.2.2.1).2.2

section Primitive
open Primrec
attribute [local irreducible] Primrec

theorem pr_headerInput : Primrec headerInput := by
  let A := ℕ × GeoBase
  have h : Primrec (fun q : A => q.2.2.2) := snd.comp (snd.comp snd)
  exact pair (pair (fst.comp snd) (pair fst (pair (fst.comp (snd.comp snd)) (fst.comp h))))
    (pair (fst.comp (snd.comp (snd.comp h))) (fst.comp (snd.comp h)))

attribute [local irreducible] projective rawRecipes checkPacket headerInput geoRaw

theorem pr_checkHeader [Primcodable A] : Primrec₂ (checkHeader (A := A)) := by
  let T := Request A × GateJob (ℕ × ℕ)
  have ha : Primrec (fun v : T => v.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have hv : Primrec (fun v : T => (v.1.1+1,(geoRaw v.2.2.2.1).1.1)) :=
    pair (succ.comp (fst.comp fst)) (fst.comp (fst.comp (pr_geoRaw.comp ha)))
  have hr : Primrec (fun v : T => v.2.2.1) := fst.comp (snd.comp snd)
  have hc : Primrec (fun v : T => v.1.2.1) := fst.comp (snd.comp fst)
  have hh : Primrec (fun v : T => v.2.2.1.packet.height) :=
    fst.comp (snd.comp (snd.comp (fst.comp (pr_receipt.comp hr))))
  exact .mk (Primrec.and.comp (Primrec.and.comp
    (Primrec.eq.decide.comp ha (snd.comp (snd.comp (snd.comp snd))))
    (pr_projective.comp hc (pr_headerInput.comp hv)))
    (pr_checkPacket.comp hc (pair hr (pr_rawRecipes.comp (pair hv hh)))))

end Primitive

theorem checkHeader_code (q : Request A) (hα : q.2.1.Represents α)
    (G : List Poly) (t : Receipt) (p : GeometryPacket q.1) (g : Poly) (a : ℕ)
    (hw : p.w.check α q.2.1 = true) (hi : (p.idx p.w.gen.i).2 = 0) :
    checkHeader q (G,t,p.code g,a) = true ↔
      p.code g = a ∧ t.packet = packet q.2.1 (recipes p.idx p.ps p.w.gen.i g t.packet.height) := by
  have hp : projective q.2.1 (headerInput (q.1+1,(p.header g).1)) = true := by
    simp only [GeometryData.check,Bool.and_eq_true] at hw
    exact (projective_iff (r := p.r) (d := q.1) (N := p.N) hα
      (labelling p.idx) p.w.gen.i.val p.ps).mpr
      ⟨p.idx,p.w.gen.i,rfl,rfl,hi,(checkEquations_iff ..).mp hw.1.1.1⟩
  simp only [checkHeader,geoRaw_code,hp,rawRecipes_eq,Bool.and_true,Bool.and_eq_true,
    decide_eq_true_eq,checkPacket_iff]

theorem checkGeo_raw_iff (q : Request A) (hα : q.2.1.Represents α)
    (j : GateJob (ℕ × ℕ)) :
    checkGeo α q j = true ↔
      ∃ (p : GeometryPacket q.1) (g : Poly),
        j.2.2.1 = p.code g ∧ j.2.2.1 = j.2.2.2 ∧ p.w.check α q.2.1 = true ∧
        (p.idx p.w.gen.i).2 = 0 ∧
        j.2.1.packet = packet q.2.1 (recipes p.idx p.ps p.w.gen.i g j.2.1.packet.height) := by
  rcases j with ⟨G,t,u,a⟩
  rw [checkGeo,Bool.and_eq_true]
  constructor
  · rintro ⟨hc,hr⟩
    unfold runCode at hr
    cases hd : Encodable.decode (α := GeometryPacket q.1) (geoBody u).2.2 with
    | none => simp [hd] at hr
    | some p =>
      simp only [hd,Bool.and_eq_true,decide_eq_true_eq] at hr
      obtain ⟨⟨he,hw⟩,hi⟩ := hr
      have hj : checkHeader q (G,t,p.code (geoOpen u),a) = true := by
        simpa only [← he] using hc
      obtain ⟨ha,ht⟩ := (checkHeader_code q hα _ _ _ _ _ hw hi).mp hj
      exact ⟨p,geoOpen u,he,he.trans ha,hw,hi,ht⟩
  · rintro ⟨p,g,hu,ha,hw,hi,ht⟩
    change u = p.code g at hu
    change u = a at ha
    subst a u
    refine ⟨(checkHeader_code q hα _ _ _ _ _ hw hi).mpr ⟨rfl,ht⟩,?_⟩
    simp only [runCode,geoBody_code,GeometryPacket.body,Encodable.encodek,geoOpen_code,
      hw,hi,decide_true,Bool.and_true]

theorem reject_omitted_chart (q : Request A) (hα : q.2.1.Represents α)
    (j : GateJob (ℕ × ℕ)) (p : GeometryPacket q.1)
    (hd : Encodable.decode (geoBody j.2.2.1).2.2 = some p)
    (hm : (geoRaw j.2.2.1).1.2 ≠ p.origins) : checkGeo α q j = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨p',g,he,_⟩ := (checkGeo_raw_iff _ hα j).mp h
  rw [he,geoBody_code,GeometryPacket.body,Encodable.encodek] at hd
  have hp := Option.some.inj hd
  apply hm
  rw [he,geoRaw_code,hp]
  rfl

theorem reject_mismatched_receipt (q : Request A) (hα : q.2.1.Represents α)
    (j : GateJob (ℕ × ℕ))
    (hm : j.2.1.packet.field ≠ q.2.1 ∨ j.2.1.packet.equations ≠ rawPortal (geoRaw j.2.2.1).1.1) :
    checkGeo α q j = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨p,g,he,_,_,_,ht⟩ := (checkGeo_raw_iff _ hα j).mp h
  rcases hm with hf|hg
  · exact hf (congrArg PortalCode.field ht)
  · apply hg
    rw [he,geoRaw_code]
    exact congrArg PortalCode.equations ht

theorem reject_empty_equations (q : Request A) (hα : q.2.1.Represents α)
    (j : GateJob (ℕ × ℕ)) (hm : (geoRaw j.2.2.1).1.1.2.2.2.1 = []) :
    checkGeo α q j = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨p,g,he,_,hw,_⟩ := (checkGeo_raw_iff _ hα j).mp h
  rw [he,geoRaw_code] at hm
  change p.ps = [] at hm
  simp only [GeometryData.check,Bool.and_eq_true] at hw
  have hmem := ((checkEquations_iff ..).mp hw.1.1.1).2
    (p.idx p.w.gen.i).1 (p.idx p.w.gen.i).1 0 0
  simp [equations,hm] at hmem

end
#print axioms pr_checkHeader
#print axioms checkGeo_raw_iff
#print axioms reject_empty_equations
#print axioms reject_omitted_chart
#print axioms reject_mismatched_receipt

end OSP.Skolem.SegreDecode

namespace OSP.Skolem.SegreDecode

open OrbitTree

set_option maxHeartbeats 155000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 3072

variable {K A : Type} [Field K] [NumberField K] [DecidableEq K]
    {r N d : ℕ} {α : K} {c : Coeff}

theorem checkGeo_code_iff (q : Request A) (hα : q.2.1.Represents α)
    (G : List Poly) (t : Receipt) (p : GeometryPacket q.1) (g : Poly) :
    checkGeo α q (G,t,p.code g,p.code g) = true ↔
      p.w.check α q.2.1 = true ∧ (p.idx p.w.gen.i).2 = 0 ∧
        t.packet = packet q.2.1 (recipes p.idx p.ps p.w.gen.i g t.packet.height) := by
  constructor
  · intro h
    rw [checkGeo,Bool.and_eq_true] at h
    obtain ⟨hh,hp⟩ := h
    simp only [runCode,geoBody_code,GeometryPacket.body,Encodable.encodek,geoOpen_code,
      decide_true,Bool.true_and,Bool.and_eq_true,decide_eq_true_eq] at hp
    exact ⟨hp.1,hp.2,((checkHeader_code q hα G t p g _ hp.1 hp.2).mp hh).2⟩
  · rintro ⟨hw,hi,ht⟩
    exact (checkGeo_raw_iff q hα _).mpr ⟨p,g,rfl,rfl,hw,hi,ht⟩

/-- This direction starts with the *original* geometric presentation.
It transports only the finite tables and makes no identification of the
original scheme with a scheme reconstructed by the decoder. -/
theorem checkGeo_complete (q : Request A) (hα : q.2.1.Represents α)
    (G : List Poly) (t : Receipt) {ps : List Poly}
    {idx : Fin N ≃ Fin r × Fin (q.1+1)} {v : GeometryWire idx ps}
    (hv : v.Valid α q.2.1) (hi : (idx v.gen.i).2 = 0) (g : Poly)
    (ht : t.packet = packet q.2.1 (recipes idx ps v.gen.i g t.packet.height)) :
    ∃ w : GeometryData idx ps, v.gen = w.gen ∧ v.rank = w.rank ∧ v.atlas = w.atlas ∧
      let p : GeometryPacket q.1 := ⟨r,N,idx,ps,w⟩
      checkGeo α q (G,t,p.code g,p.code g) = true := by
  obtain ⟨w,hw,hgen,hr,ha⟩ := GeometryData.complete hv
  let p : GeometryPacket q.1 := ⟨r,N,idx,ps,w⟩
  refine ⟨w,hgen,hr,ha,(checkGeo_code_iff q hα G t p g).mpr ⟨hw,?_,?_⟩⟩
  · change (idx w.gen.i).2 = 0
    rwa [← hgen]
  · change t.packet = packet q.2.1 (recipes idx ps w.gen.i g t.packet.height)
    rwa [← hgen]

#print axioms checkGeo_code_iff
#print axioms checkGeo_complete

end OSP.Skolem.SegreDecode

namespace OSP.Skolem.SegreDecode

open OrbitTree DescentTree.Postorder
set_option maxHeartbeats 155000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 3072

variable {K : Type} [Field K] [NumberField K] [DecidableEq K] {α : K} {c : Coeff}

abbrev OpenRow := List (Poly × Poly) × List (Poly × Poly)
abbrev CoverageJob := EqProjective × List OpenRow

def coverRow (v : (Coeff × EqProjective) × ℕ) (u : OpenRow) : Bool :=
  u.2.all (fun z => known (EqProjective.chart v.1.2 v.2).2 z.1) &&
    ideals v.1.2.1 v.1.1 ([([],[(1,1)])],u.1 ++ u.2)

def coverAll (c : Coeff) (v : CoverageJob) : Bool :=
  decide (v.2.length = v.1.1) &&
    (List.range v.1.1).all fun i => coverRow ((c,v.1),i) (v.2.getD i ([],[]))

def rawCover {Q : EqProjective} {B : List Poly} (w : WireAtlas Q B) : List OpenRow :=
  List.ofFn fun i => (w.opens i,w.eqs i)

theorem coverRow_iff (hα : c.Represents α) (Q : EqProjective) (i : ℕ) (u : OpenRow) :
    coverRow ((c,Q),i) u = true ↔
      (∀ z ∈ u.2, z.1 ∈ (Q.chart i).2) ∧
      checkSolverChartCover Q.1 α (u.1 ++ u.2) = true := by
  simp only [coverRow,Bool.and_eq_true,List.all_eq_true,known_iff,ideals,
    idealTest_eq α Q.1 (fieldEq c) (FieldWire.equal_iff hα),checkIdealRow_iff,
    checkSolverChartCover_iff]
  simp [Poly.val,OAI.NumberTheory.Transcendence.Effective.decodePoly,Coeff.eval]

theorem coverAll_iff (hα : c.Represents α) {Q : EqProjective} {B : List Poly}
    (w : WireAtlas Q B) : coverAll c (Q,rawCover w) = true ↔
      (∀ i z, z ∈ w.eqs i → z.1 ∈ (Q.chart i).2) ∧
      (∀ i, checkSolverChartCover Q.1 α (w.opens i ++ w.eqs i) = true) := by
  have he (i : Fin Q.1) : (rawCover w).getD i.val ([],[]) = (w.opens i,w.eqs i) := by
    simp [rawCover,List.getD_eq_getElem?_getD]
  have hl : (rawCover w).length = Q.1 := List.length_ofFn
  simp only [coverAll,hl,decide_true,Bool.true_and,List.all_eq_true,List.mem_range,
    coverRow_iff hα]
  constructor
  · intro h
    have hh (i : Fin Q.1) := h i.val i.isLt
    simp only [he] at hh
    exact ⟨fun i => (hh i).1,fun i => (hh i).2⟩
  · rintro ⟨hu,hc⟩ i hi
    rw [he ⟨i,hi⟩]
    exact ⟨hu ⟨i,hi⟩,hc ⟨i,hi⟩⟩

theorem coverAll_sound (hα : c.Represents α) {Q : EqProjective} {B : List Poly}
    (w : WireAtlas Q B) (hw : WireAtlas.Valid α w) : coverAll c (Q,rawCover w) = true :=
  (coverAll_iff hα w).mpr ⟨hw.uses,hw.cover⟩

section Primitive
open Primrec
attribute [local irreducible] Primrec ideals known

theorem pr_coverRow : Primrec₂ coverRow := by
  let A := ((Coeff × EqProjective) × ℕ) × OpenRow
  have hq : Primrec (fun u : A => u.1.1.2) := snd.comp (fst.comp fst)
  have hg : Primrec (fun u : A => (EqProjective.chart u.1.1.2 u.1.2).2) :=
    snd.comp (EqProjective.primrec_chart.comp hq (snd.comp fst))
  exact .mk (Primrec.and.comp
    (pr_all (g := fun (u : A) z => known (EqProjective.chart u.1.1.2 u.1.2).2 z.1)
      (snd.comp snd) (.mk (primrec_known.comp (hg.comp fst) (fst.comp snd))))
    (pr_ideals.comp (pair (fst.comp hq) (fst.comp (fst.comp fst)))
      (pair (const [([],[(1,1)])]) (list_append.comp (fst.comp snd) (snd.comp snd)))))

theorem pr_coverAll : Primrec₂ coverAll := by
  let A := Coeff × CoverageJob
  have hn : Primrec (fun u : A => u.2.1.1) := fst.comp (fst.comp snd)
  have hw : Primrec (fun u : A => u.2.2) := snd.comp snd
  exact .mk (Primrec.and.comp (Primrec.eq.decide.comp (list_length.comp hw) hn)
    (pr_all (g := fun (u : A) i => coverRow ((u.1,u.2.1),i) (u.2.2.getD i ([],[])))
      (list_range.comp hn) (.mk (pr_coverRow.comp
        (pair (pair (fst.comp fst) (fst.comp (snd.comp fst))) snd)
        ((list_getD ([],[])).comp (hw.comp fst) snd)))))

end Primitive

#print axioms coverAll_iff
#print axioms pr_coverAll

end OSP.Skolem.SegreDecode


namespace OSP.Skolem.SegreDecode
open OrbitTree DescentTree.Postorder
set_option maxHeartbeats 240000
set_option synthInstance.maxSize 4096

variable {K : Type} [Field K] [NumberField K] [DecidableEq K] {α : K} {c : Coeff}

/-- Check that every generator of the first ideal is a certified linear
combination of the generators of the second. Both lengths are checked. -/
abbrev ContainmentJob := ℕ × List Poly × List Poly × List (List Poly)

def containment (c : Coeff) (u : ContainmentJob) : Bool :=
  (List.zip u.2.1 u.2.2.2).all (fun p =>
    decide (p.2.length = u.2.2.1.length) &&
      ideals u.1 c (p.1,List.zip u.2.2.1 p.2)) &&
  decide (u.2.1.length = u.2.2.2.length)

theorem containment_eq (hα : c.Represents α) (n : ℕ) (G H : List Poly)
    (rows : List (List Poly)) :
    containment c (n,G,H,rows) = checkIdealContainment n α G H rows := by
  simp only [containment,checkIdealContainment,ideals,
    idealTest_eq α n (fieldEq c) (FieldWire.equal_iff hα)]

section Primitive
open Primrec
attribute [local irreducible] Primrec ideals

theorem pr_containment : Primrec₂ containment := by
  let A := Coeff × ContainmentJob
  have hn : Primrec (fun v : A => v.2.1) := fst.comp snd
  have hg : Primrec (fun v : A => v.2.2.1) := fst.comp (snd.comp snd)
  have hh : Primrec (fun v : A => v.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have hr : Primrec (fun v : A => v.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  exact .mk (Primrec.and.comp
    (pr_all (g := fun (v : A) (p : Poly × List Poly) => decide (p.2.length = v.2.2.2.1.length) &&
      ideals v.2.1 v.1 (p.1,List.zip v.2.2.2.1 p.2))
      (pr_zip.comp hg hr)
      (.mk (Primrec.and.comp
        (Primrec.eq.decide.comp (list_length.comp (snd.comp snd)) (list_length.comp (hh.comp fst)))
        (pr_ideals.comp (pair (hn.comp fst) (fst.comp fst))
          (pair (fst.comp snd) (pr_zip.comp (hh.comp fst) (snd.comp snd)))))))
    (Primrec.eq.decide.comp (list_length.comp hg) (list_length.comp hr)))

end Primitive
#print axioms containment_eq
#print axioms pr_containment
end OSP.Skolem.SegreDecode


namespace OSP.Skolem.SegreDecode
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry
open OrbitTree
set_option maxHeartbeats 280000
set_option synthInstance.maxSize 4096
variable {A K F : Type} [Field K] [NumberField K] [DecidableEq K]
    [Field F] [DecidableEq F] {α : K}

/-- The solver runs on this particular principal open of the reconstructed
scheme, not merely on an unspecified birational model. -/
theorem checkGeo_on_portal (q : Request A) (hα : q.2.1.Represents α)
    (j : GateJob (ℕ × ℕ)) (hj : checkGeo α q j = true) :
    ∃ (p : GeometryPacket q.1) (g : Poly),
      j.2.2.1 = p.code g ∧ p.w.check α q.2.1 = true ∧
      (p.idx p.w.gen.i).2 = 0 ∧
      j.2.1.packet = packet q.2.1 (recipes p.idx p.ps p.w.gen.i g j.2.1.packet.height) ∧
      ∀ (a : K →+* F) (v : Fin p.N → F), p.w.checkSample (a α) v = true →
        evaluateSolverPoly g (a α) (List.ofFn v) ≠ 0 →
        ∃ (X : Scheme.{0}) (_ : IsIntegral X) (π : X ⟶ Sp K) (_ : IsProper π) (_ : Smooth π)
          (B : X ⟶ PSpace (Fin p.r)) (Z : X ⟶ PSpace (Fin (q.1+1)))
          (cl : IsClosedImmersion (prod.lift π
            (prod.lift B Z ≫ PSpace.segre (Fin p.r) (Fin (q.1+1))))),
          SNC π (projectiveCoordinateBoundary Z) ∧
          (∀ x, π.rdim x = p.w.rank) ∧
          EqProjective.Encodes (p.N,p.ps) α (segreGraph p.idx B Z cl) ∧
          (segreGraph p.idx B Z cl).CutsOut (projectiveCoordinateBoundary Z)
            (equations p.N α (boundaryEquations p.idx)) ∧
          ((portalPatch ((segreGraph p.idx B Z cl).patch p.w.gen.i) α g).U : Set X).Nonempty ∧
          ResolvedOrbitData π Z := by
  obtain ⟨p,g,hu,_,hw,hi,ht⟩ := (checkGeo_raw_iff q hα j).mp hj
  exact ⟨p,g,hu,hw,hi,ht,fun a v hv hg => p.w.on_portal hα hw a v hv g hg⟩

#print axioms checkGeo_on_portal
end OSP.Skolem.SegreDecode


namespace OSP.Skolem.SegreDecode.GeometryPacket

set_option maxHeartbeats 220000
set_option synthInstance.maxSize 4096
variable {d : ℕ}

/-- Order atlas slots by the projective chart first, and then by the position
in its list of principal opens. Repeated principal opens still have distinct
indices, even if their localization polynomials coincide. -/
def slots (p : GeometryPacket d) : List p.w.atlas.Index :=
  (List.finRange p.N).flatMap fun i =>
    (List.finRange (p.w.atlas.opens i).length).map (fun j => ⟨i,j⟩)

theorem slots_bijective (p : GeometryPacket d) : Function.Bijective p.slots.get := by
  constructor
  · apply List.nodup_iff_injective_get.mp
    unfold slots
    apply List.nodup_flatMap.mpr
    constructor
    · intro i _
      apply (List.nodup_finRange _).map
      intro j k e
      exact eq_of_heq (Sigma.mk.inj e).2
    · exact (List.nodup_finRange p.N).imp fun {i j} h x hi hj => by
        obtain ⟨a,_,ha⟩ := List.mem_map.mp hi
        obtain ⟨b,_,hb⟩ := List.mem_map.mp hj
        exact h (congrArg Sigma.fst (ha.trans hb.symm))
  · rintro ⟨i,j⟩
    apply List.mem_iff_get.mp
    unfold slots
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr
      ⟨j,List.mem_finRange _,rfl⟩⟩

noncomputable def order (p : GeometryPacket d) : Fin p.slots.length ≃ p.w.atlas.Index :=
  Equiv.ofBijective p.slots.get p.slots_bijective

theorem origins_order (p : GeometryPacket d) :
    p.origins = List.ofFn fun j => ((p.order j).1.val,(p.w.atlas.slot (p.order j)).1) := by
  let f (x : p.w.atlas.Index) := (x.1.val,(p.w.atlas.slot x).1)
  change p.origins = List.ofFn (f ∘ p.slots.get)
  rw [← List.map_ofFn,List.ofFn_get,slots,List.map_flatMap]
  unfold origins
  apply congrArg (fun b => (List.finRange p.N).flatMap b)
  funext i
  rw [List.map_map,← List.ofFn_eq_map]
  exact (List.ofFn_getElem_eq_map (p.w.atlas.opens i)
    (fun z => (i.val,z.1))).symm

#print axioms slots_bijective
#print axioms origins_order

end OSP.Skolem.SegreDecode.GeometryPacket


namespace OSP.Skolem.SegreDecode

open OrbitTree
set_option maxHeartbeats 260000
set_option synthInstance.maxSize 4096
variable {d : ℕ} {K : Type} [Field K] [NumberField K] [DecidableEq K]
  {α : K} {c : Coeff}

def rawOrigins (rows : List OpenRow) : List (ℕ × Poly) :=
  (List.range rows.length).flatMap fun i =>
    (rows.getD i ([],[])).1.map (fun z => (i,z.1))

theorem rawOrigins_eq (p : GeometryPacket d) :
    rawOrigins (rawCover p.w.atlas) = p.origins := by
  have hl : (rawCover p.w.atlas).length = p.N := List.length_ofFn
  have he (i : Fin p.N) :
      (rawCover p.w.atlas).getD i.val ([],[]) =
      (p.w.atlas.opens i,p.w.atlas.eqs i) := by
    simp [rawCover,List.getD_eq_getElem?_getD]
  have hi : List.range p.N = (List.finRange p.N).map Fin.val := by
    apply List.ext_getElem <;> simp
  simp only [rawOrigins,hl,hi,List.flatMap_map,he,GeometryPacket.origins]

def atlasHeader (c : Coeff) (v : GeoHeader × List OpenRow) : Bool :=
  decide (Encodable.encode (rawOrigins v.2) = Encodable.encode v.1.2) &&
    coverAll c ((v.1.1.2.1,v.1.1.2.2.2.1),v.2)

theorem atlasHeader_iff (hc : c.Represents α) (p : GeometryPacket d) (g : Poly)
    (s : List (ℕ × Poly)) :
    atlasHeader c (((p.header g).1,s),rawCover p.w.atlas) = true ↔
      p.origins = s ∧
      (∀ i z, z ∈ p.w.atlas.eqs i → z.1 ∈ (EqProjective.chart (p.N,p.ps) i).2) ∧
      (∀ i, checkSolverChartCover p.N α (p.w.atlas.opens i ++ p.w.atlas.eqs i) = true) := by
  simp only [atlasHeader,GeometryPacket.header,rawOrigins_eq,Bool.and_eq_true,
    decide_eq_true_eq,Encodable.encode_injective.eq_iff,coverAll_iff hc p.w.atlas]

theorem atlasHeader_of_valid (hc : c.Represents α) (p : GeometryPacket d) (g : Poly)
    (hw : p.w.check α c = true) :
    atlasHeader c (p.header g,rawCover p.w.atlas) = true := by
  simp only [GeometryData.check,Bool.and_eq_true,WireAtlas.checkFull_iff] at hw
  exact (atlasHeader_iff hc p g p.origins).mpr ⟨rfl,hw.1.1.2.1.uses,hw.1.1.2.1.cover⟩

section Primitive
open Primrec
attribute [local irreducible] Primrec coverAll

theorem pr_rawOrigins : Primrec rawOrigins := by
  let A := List OpenRow × ℕ
  have h : Primrec (fun u : A => (u.1.getD u.2 ([],[])).1) :=
    fst.comp ((list_getD ([],[])).comp fst snd)
  exact list_flatMap (g := fun (rows : List OpenRow) i =>
    (rows.getD i ([],[])).1.map (fun z => (i,z.1))) (list_range.comp list_length)
    (.mk (list_map (g := fun (u : A) (z : Poly × Poly) => (u.2,z.1))
      h (.mk (pair (snd.comp fst) (fst.comp snd)))))

theorem pr_atlasHeader : Primrec₂ atlasHeader := by
  let A := Coeff × GeoHeader × List OpenRow
  have hb : Primrec (fun u : A => u.2.1.1) := fst.comp (fst.comp snd)
  exact .mk (Primrec.and.comp
    (Primrec.eq.decide.comp (Primrec.encode.comp (pr_rawOrigins.comp (snd.comp snd)))
      (Primrec.encode.comp (snd.comp (fst.comp snd))))
    (pr_coverAll.comp fst (pair
      (pair (fst.comp (snd.comp hb)) (fst.comp (snd.comp (snd.comp (snd.comp hb)))))
      (snd.comp snd))))

end Primitive

#print axioms atlasHeader_iff
#print axioms atlasHeader_of_valid
#print axioms pr_atlasHeader
end OSP.Skolem.SegreDecode

