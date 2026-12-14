import SkolemGeometryAtlas
import SkolemHeightMachineJac

/-!
# Uniform local atlas verification

The chart header is shared with the height computation. Both the substitution
tuples and every entry of the full Jacobian minor are read from that same
header. Its proof payload contains only the remaining ideal identities.
-/
open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.SegreDecode

open OrbitTree HeightMachine
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 4096
variable {K : Type} [Field K] [NumberField K] [DecidableEq K] {α : K} {c : Coeff}
    {m n d : ℕ}

/-- Substitution followed by subtraction of the original variable, including
the offset of the parameter block in the reverse direction. -/
def verifyRound (c : Coeff) (u : ℕ × PullJob) : Bool :=
  let t := u.2
  decide (t.2.2.2.2.length = t.2.2.2.1.length) &&
    (List.range t.2.2.2.1.length).all (fun i => checkRow c t.1 t.2.1
      (applyAndSubtract t.2.2.1 (t.2.2.2.1.getD i []) (u.1+i))
      (t.2.2.2.2.getD i (0,[])))

theorem verifyRound_iff (hc : c.Represents α) (G : List Poly)
    (l : Fin m → Poly) (P : Fin d → Poly) (f : Fin d → PortalPowerRow G.length)
    (offset : ℕ) (F : Fin d → Fin n) (hF : ∀ i, (F i).val = offset+i.val) :
    verifyRound c (offset,n,G,List.ofFn l,List.ofFn P,List.ofFn fun i => raw (f i)) = true ↔
      ∀ i : Fin d, PortalPowerRow.check α G
        (((GridPoly.ofCode α m (P i)).bind (fun j => GridPoly.ofCode α n (l j))).sub
          (GridPoly.X (F i))) (f i) = true := by
  have hr : List.range d = (List.finRange d).map Fin.val := by
    apply List.ext_getElem <;> simp
  simp only [verifyRound,List.length_ofFn,decide_true,Bool.true_and,hr,List.all_map,
    List.all_eq_true,List.mem_finRange,forall_true_left,Function.comp_def]
  apply forall_congr'
  intro i
  simp only [get_reg,← hF]
  rw [row_eq hc G (applyAndSubtract_runs α (F i) l _) (f i)]

def plain {r : ℕ} (w : AtlasRow r) : PortalPowerRow r := ⟨1,w⟩

omit [NumberField K] in
theorem plain_eq (α : K) (G : List Poly) (p : GridPoly K n)
    (w : AtlasRow G.length) :
    PortalPowerRow.check α G p (plain w) = AtlasRow.check α G p w := by
  have he : p.pow 1 = p := by simp [GridPoly.pow]
  simp only [PortalPowerRow.check,plain,he,AtlasRow.check]

def ordinary (l : List (List Poly)) : List HeightMachine.Row :=
  l.map (fun w => (1,w))

theorem ordinary_eq {r : ℕ} (v : Fin d → AtlasRow r) :
    ordinary (List.ofFn fun i => List.ofFn (v i)) =
    List.ofFn fun i => raw (plain (v i)) := by
  rw [ordinary,List.map_ofFn]
  rfl

theorem verifyRound_plain (hc : c.Represents α) (G : List Poly)
    (l : Fin m → Poly) (P : Fin d → Poly) (f : Fin d → AtlasRow G.length)
    (offset : ℕ) (F : Fin d → Fin n) (hF : ∀ i, (F i).val = offset+i.val) :
    verifyRound c (offset,n,G,List.ofFn l,List.ofFn P,
      ordinary (List.ofFn fun i => List.ofFn (f i))) = true ↔
      ∀ i : Fin d, AtlasRow.check α G
        (((GridPoly.ofCode α m (P i)).bind (fun j => GridPoly.ofCode α n (l j))).sub
          (GridPoly.X (F i))) (f i) = true := by
  rw [ordinary_eq,verifyRound_iff hc G l P _ offset F hF]
  simp only [plain_eq]

theorem verifySubstitution_plain (hc : c.Represents α) (n : ℕ) (G : List Poly)
    (l : Fin m → Poly) (P : List Poly) (f : Fin P.length → AtlasRow G.length) :
    verifySubstitution c (n,G,List.ofFn l,P,
      ordinary (List.ofFn fun i => List.ofFn (f i))) = true ↔
      ∀ i : Fin P.length, AtlasRow.check α G
        ((GridPoly.ofCode α m P[i]).bind (fun j => GridPoly.ofCode α n (l j))) (f i) = true := by
  rw [ordinary_eq,verifySubstitution_iff hc]
  simp only [plain_eq]

section Primitive
open Primrec
attribute [local irreducible] Primrec checkRow applyAndSubtract

theorem pr_ordinary : Primrec ordinary :=
  list_map (g := fun (_ : List (List Poly)) (x : List Poly) => ((1:ℕ),x))
    Primrec.id (.mk (pair (const 1) snd))

theorem pr_verifyRound : Primrec₂ verifyRound := by
  let A := Coeff × ℕ × PullJob
  let B := A × ℕ
  have hx : Primrec (fun v : A => v.2.2) := snd.comp snd
  have hn := fst.comp hx
  have hg := fst.comp (snd.comp hx)
  have hl := fst.comp (snd.comp (snd.comp hx))
  have hu := snd.comp (snd.comp (snd.comp hx))
  have hp := fst.comp hu
  have hr := snd.comp hu
  have hh : Primrec (fun v : B => v.1.2.2.2.2.2.1.getD v.2 []) :=
    (list_getD []).comp (hp.comp fst) snd
  have ht : Primrec₂ (fun v : B => applyAndSubtract v.1.2.2.2.2.1
      (v.1.2.2.2.2.2.1.getD v.2 []) (v.1.2.1+v.2)) :=
    .mk (pr_applyAndSubtract.comp (pair (pair (hl.comp (fst.comp fst)) (hh.comp fst))
      (nat_add.comp (fst.comp (snd.comp (fst.comp fst))) (snd.comp fst))) snd)
  exact .mk (Primrec.and.comp
    (Primrec.eq.decide.comp (list_length.comp hr) (list_length.comp hp))
    (pr_all (g := fun (a : A) i => checkRow a.1 a.2.2.1 a.2.2.2.1
      (applyAndSubtract a.2.2.2.2.1 (a.2.2.2.2.2.1.getD i []) (a.2.1+i))
      (a.2.2.2.2.2.2.getD i (0,[]))) (list_range.comp (list_length.comp hp))
      (.mk (pr_checkRow (fst.comp fst) (hn.comp fst) (hg.comp fst) ht
        ((list_getD (0,[])).comp (hr.comp fst) snd)))))

end Primitive
#print axioms verifyRound_iff
#print axioms verifyRound_plain
#print axioms verifySubstitution_plain
#print axioms pr_verifyRound
end OSP.Skolem.SegreDecode


namespace OSP.Skolem.SegreDecode
open OrbitTree HeightMachine
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 4096
variable {K : Type} [Field K] [NumberField K] [DecidableEq K] {α : K} {c : Coeff}
    {m n d : ℕ}

abbrev JacData := (ℕ × MinorColumns) × Poly

def chartJacobian (a : JacData) (z : List ℕ) : Point :=
  let xs := (List.range a.1.1).map (varAt z)
  let l := a.1.2
  let matrix := l.map fun i => l.map fun j => deriv xs i.1 j.2
  sub (mul (det l.length matrix) (code z a.2)) unit

omit [DecidableEq K] in
theorem chartJacobian_runs (α : K) (n d : ℕ) (H : List Poly)
    (f : Fin H.length ↪ Fin n) (inv : Poly) :
    Runs α (chartJacobian ((n+d,columns H f),inv))
      (((gridAtlasDet n d α H f).mul (GridPoly.ofCode α (n+d) inv)).sub (GridPoly.C 1)) := by
  intro z x hz
  let a := fun i : Fin (n+d) => varAt z i.val
  have h (i : Fin (n+d)) : FieldWire.eval α (a i).2 = x i := (sim_var hz i).2
  have hmatrix := sim_det (x := x) (α := α) (m := H.length)
    (p := fun i j => GridPoly.deriv α (Fin.castAdd d (f i)) H[j])
    (a := fun i j => deriv (List.ofFn a) (f i).val H[j])
    (fun i j => sim_deriv h (Fin.castAdd d (f i)) H[j])
  simp only [chartJacobian,columns,List.length_ofFn,List.map_ofFn,Function.comp_def,tabulate]
  exact (hmatrix.mul (sim_code hz inv)).sub sim_unit

section Primitive
open Primrec
attribute [local irreducible] Primrec HeightMachine.det HeightMachine.deriv HeightMachine.sub HeightMachine.mul
  HeightMachine.code HeightMachine.varAt

theorem pr_chartJacobian : Primrec₂ chartJacobian := by
  let A := JacData × List ℕ
  let B := A × ℕ × Poly
  have hs : Primrec (fun u : A => (List.range u.1.1.1).map (varAt u.2)) :=
    list_map (g := fun u : A => varAt u.2) (list_range.comp (fst.comp (fst.comp fst)))
      (.mk (pr_varAt.comp (snd.comp fst) snd))
  have hl : Primrec (fun u : A => u.1.1.2) := snd.comp (fst.comp fst)
  have hm : Primrec (fun u : A => u.1.1.2.map fun i => u.1.1.2.map fun j =>
      deriv ((List.range u.1.1.1).map (varAt u.2)) i.1 j.2) :=
    list_map (g := fun (u : A) (i : ℕ × Poly) => u.1.1.2.map fun j =>
        deriv ((List.range u.1.1.1).map (varAt u.2)) i.1 j.2) hl
      (.mk (list_map (g := fun (v : B) (j : ℕ × Poly) =>
        deriv ((List.range v.1.1.1.1).map (varAt v.1.2)) v.2.1 j.2) (hl.comp fst)
        (.mk (pr_deriv.comp (pair (hs.comp (fst.comp fst))
          (fst.comp (snd.comp fst))) (snd.comp snd)))))
  exact .mk (pr_sub.comp (pr_mul.comp (pr_det.comp (list_length.comp hl) hm)
    (pr_code.comp snd (snd.comp fst))) (const unit))
end Primitive
#print axioms chartJacobian_runs
#print axioms pr_chartJacobian
end OSP.Skolem.SegreDecode


namespace OSP.Skolem.SegreDecode
open OrbitTree HeightMachine
set_option maxHeartbeats 460000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
variable {K : Type} [Field K] [NumberField K] [DecidableEq K] {α : K} {c : Coeff}
    {m n d r : ℕ}

abbrev Rows := List (List Poly)
abbrev DirectPart := List Poly × Rows × Rows
abbrev JacobianPart := List Poly × List Poly × Poly × List Poly
abbrev ForwardPart := Rows × List HeightMachine.Row × List HeightMachine.Row
abbrev ReturnPart := Rows × Rows
abbrev ChartData := (DirectPart × JacobianPart) × ForwardPart × ReturnPart
abbrev ChartSize := ℕ × ℕ × ℕ
abbrev ChartLayout := ChartSize × ChartHead × ChartData
abbrev ChartInput := (ℕ × ℕ × List Poly) × ChartHead × ChartData
abbrev ChartJob := (ℕ × ℕ × List Poly) × ChartHead × ℕ

def matrixRows (w : Fin n → AtlasRow m) : Rows := List.ofFn fun i => List.ofFn (w i)
def vectorRows (w : Fin n → PortalPowerRow m) := List.ofFn fun i => raw (w i)

def chartData (a : AtlasWire m r) : ChartData :=
  (((a.full,a.forward,a.backward),
      (List.ofFn a.sub.vars,List.ofFn a.sub.rev,a.inverse,List.ofFn a.jac)),
    (matrixRows a.orig,vectorRows a.image,vectorRows a.left),
    matrixRows a.rightVar,matrixRows a.rightParam)

def chartStore (a : AtlasWire m r) : ℕ := Encodable.encode (chartData a)
def chartRetrieve (k : ℕ) : ChartData := (Encodable.decode k).getD default

def rowShape (t : ℕ × ℕ × Rows) : Bool :=
  decide (t.2.2.length = t.1) && t.2.2.all fun w => decide (w.length = t.2.1)

def portalShape (t : ℕ × ℕ × List HeightMachine.Row) : Bool :=
  decide (t.2.2.length = t.1) && t.2.2.all fun w => decide (w.2.length = t.2.1)

private theorem list_shape {T : Type} (l : List T) (n : ℕ) :
    l.length = n ↔ ∃ u : Fin n → T, l = List.ofFn u := by
  constructor
  · rintro rfl
    exact ⟨l.get,List.ofFn_get _ |>.symm⟩
  · rintro ⟨f,rfl⟩
    exact List.length_ofFn

theorem rowShape_iff (n m : ℕ) (l : Rows) :
    rowShape (n,m,l) = true ↔ ∃ a : Fin n → AtlasRow m, l = matrixRows a := by
  simp only [rowShape,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨hl,h⟩
    obtain ⟨u,rfl⟩ := (list_shape l n).mp hl
    have hu (i : Fin n) := (list_shape (u i) m).mp
      (h _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
    choose a ha using hu
    exact ⟨a,congrArg List.ofFn (funext ha)⟩
  · rintro ⟨a,rfl⟩
    simp only [matrixRows,List.length_ofFn,List.forall_mem_ofFn_iff,
      implies_true,and_self]

theorem portalShape_iff (n m : ℕ) (l : List HeightMachine.Row) :
    portalShape (n,m,l) = true ↔
      ∃ a : Fin n → PortalPowerRow m, l = vectorRows a := by
  simp only [portalShape,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨hl,h⟩
    obtain ⟨u,rfl⟩ := (list_shape l n).mp hl
    have hu (i : Fin n) := raw_unpack m (u i) (h _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
    exact ⟨fun i => unpack m (u i),congrArg List.ofFn (funext fun i => (hu i).symm)⟩
  · rintro ⟨a,rfl⟩
    simp only [vectorRows,raw,List.length_ofFn,List.forall_mem_ofFn_iff,
      implies_true,and_self]

def chartShape (t : ChartLayout) : Bool :=
  let s := t.1
  let h := t.2.1
  let n := h.1.1
  let a := t.2.2.1.2
  let b := t.2.2.2.1
  let u := t.2.2.2.2
  let e := t.2.2.1.1.1.length
  (decide (a.1.length = n) && decide (h.2.length = s.1) &&
    decide (a.2.1.length = s.2.1) &&
    decide (Encodable.encode h.1.2.1 = Encodable.encode (a.1 ++ h.2))) &&
  (minorShape (n,h.1.2.2) && decide (a.2.2.2.length = e)) &&
  (rowShape (s.2.2,e,b.1) && portalShape (e,s.2.2,b.2.1) &&
    portalShape (s.2.1,s.2.2,b.2.2)) &&
  (rowShape (n,e,u.1) && rowShape (s.1,e,u.2))

theorem chartShape_iff (d m r : ℕ) (h : ChartHead) (x : ChartData) :
    chartShape ((d,m,r),h,x) = true ↔
      ∃ a : AtlasWire m r, a.d = d ∧ h = chartHead a ∧ x = chartData a := by
  rcases h with ⟨⟨n,l,h⟩,p⟩
  rcases x with ⟨⟨⟨F,fo,ba⟩,v,z,e,j⟩,⟨o,I,L⟩,V,P⟩
  simp only [chartShape,Bool.and_eq_true,decide_eq_true_eq,Encodable.encode_injective.eq_iff,
    minorShape_iff,rowShape_iff,portalShape_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hv,hp⟩,hz⟩,hl⟩,⟨⟨H,f,hf⟩,hj⟩⟩,
      ⟨⟨⟨oo,ho⟩,⟨ii,hi⟩⟩,⟨ll,hL⟩⟩⟩,⟨⟨vv,hV⟩,⟨pp,hP⟩⟩⟩
    obtain ⟨vars,hv'⟩ := (list_shape v n).mp hv
    obtain ⟨params,hp'⟩ := (list_shape p d).mp hp
    obtain ⟨rev,hz'⟩ := (list_shape z m).mp hz
    obtain ⟨jac,hj'⟩ := (list_shape j F.length).mp hj
    subst l h o I L V P v p z j
    let w : AtlasWire m r :=
      ⟨n,d,F,H,fo,ba,f,e,⟨vars,params,rev⟩,jac,oo,ii,ll,vv,pp⟩
    refine ⟨w,rfl,?_,rfl⟩
    simp only [chartHead,w,AtlasWire.pointCode,List.ofFn_fin_append,columns]
  · rintro ⟨a,ha,b,y⟩
    have hc : chartShape ((a.d,m,r),chartHead a,chartData a) = true := by
      simp only [chartShape,chartHead,chartData,AtlasWire.pointCode,List.ofFn_fin_append,
        Bool.and_eq_true,decide_eq_true_eq,List.length_ofFn,minorShape_iff,
        rowShape_iff,portalShape_iff]
      exact ⟨⟨⟨⟨⟨⟨by trivial,by trivial⟩,by trivial⟩,by trivial⟩,⟨⟨a.chosen,a.minor,rfl⟩,by trivial⟩⟩,
        ⟨⟨⟨a.orig,rfl⟩,⟨a.image,rfl⟩⟩,⟨a.left,rfl⟩⟩⟩,
        ⟨⟨a.rightVar,rfl⟩,⟨a.rightParam,rfl⟩⟩⟩
    rw [ha,← b,← y] at hc
    simpa only [chartShape,Bool.and_eq_true,decide_eq_true_eq,Encodable.encode_injective.eq_iff,
      minorShape_iff,rowShape_iff,portalShape_iff] using hc


section Primitive
open Primrec
attribute [local irreducible] Primrec minorShape

theorem pr_rowShape : Primrec rowShape :=
  Primrec.and.comp
    (Primrec.eq.decide.comp (list_length.comp (snd.comp snd)) fst)
    (pr_all (g := fun (t : ℕ × ℕ × Rows) (w : List Poly) => decide (w.length = t.2.1))
      (snd.comp snd) (.mk (Primrec.eq.decide.comp (list_length.comp snd)
        (fst.comp (snd.comp fst)))))

theorem pr_portalShape : Primrec portalShape :=
  Primrec.and.comp
    (Primrec.eq.decide.comp (list_length.comp (snd.comp snd)) fst)
    (pr_all (g := fun (t : ℕ × ℕ × List HeightMachine.Row) (w : HeightMachine.Row) =>
      decide (w.2.length = t.2.1)) (snd.comp snd)
      (.mk (Primrec.eq.decide.comp (list_length.comp (snd.comp snd))
        (fst.comp (snd.comp fst)))))

attribute [local irreducible] rowShape portalShape

theorem pr_chartShape : Primrec chartShape := by
  have hs : Primrec (fun u : ChartLayout => u.1) := fst
  have hh : Primrec (fun u : ChartLayout => u.2.1) := fst.comp snd
  have hx : Primrec (fun u : ChartLayout => u.2.2) := snd.comp snd
  have hn := fst.comp (fst.comp hh)
  have ha := snd.comp (fst.comp hx)
  have hb := fst.comp (snd.comp hx)
  have hu := snd.comp (snd.comp hx)
  have he := list_length.comp (fst.comp (fst.comp (fst.comp hx)))
  have hr := snd.comp (snd.comp hs)
  have hm := fst.comp (snd.comp hs)
  have hv := fst.comp ha
  have hp := snd.comp hh
  have hpoint := fst.comp (snd.comp (fst.comp hh))
  have hl := snd.comp (snd.comp (fst.comp hh))
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
      (Primrec.eq.decide.comp (list_length.comp hv) hn)
      (Primrec.eq.decide.comp (list_length.comp hp) (fst.comp hs)))
      (Primrec.eq.decide.comp (list_length.comp (fst.comp (snd.comp ha))) hm))
      (Primrec.eq.decide.comp (Primrec.encode.comp hpoint)
        (Primrec.encode.comp (list_append.comp hv hp))))
    (Primrec.and.comp (pr_minorShape.comp (pair hn hl))
      (Primrec.eq.decide.comp (list_length.comp (snd.comp (snd.comp (snd.comp ha)))) he)))
    (Primrec.and.comp (Primrec.and.comp
      (pr_rowShape.comp (pair hr (pair he (fst.comp hb))))
      (pr_portalShape.comp (pair he (pair hr (fst.comp (snd.comp hb))))))
      (pr_portalShape.comp (pair hm (pair hr (snd.comp (snd.comp hb)))))))
    (Primrec.and.comp
      (pr_rowShape.comp (pair hn (pair he (fst.comp hu))))
      (pr_rowShape.comp (pair (fst.comp hs) (pair he (snd.comp hu)))))

theorem pr_chartRetrieve : Primrec chartRetrieve :=
  option_getD.comp Primrec.decode (const _)

end Primitive
#print axioms chartShape_iff
#print axioms pr_chartShape
#print axioms pr_chartRetrieve
end OSP.Skolem.SegreDecode


namespace OSP.Skolem.SegreDecode
open OrbitTree HeightMachine
set_option maxHeartbeats 540000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
variable {K : Type} [Field K] [NumberField K] [DecidableEq K] {α : K} {c : Coeff}
    {m n d r : ℕ}

/-- Only members of the selected minor are differentiated. The entire ideal
is tested in both directions, irrespective of its number of generators. -/
def checkSmooth (c : Coeff) (u : ChartInput) : Bool :=
  let h := u.2.1
  let l := h.1.2.2
  let w := u.2.2.1
  let e := h.1.1 + u.1.1
  let H := l.map Prod.snd
  containment c (e,w.1.1,H,w.1.2.1) &&
  containment c (e,H,w.1.1,w.1.2.2) &&
  checkRow c e w.1.1 (chartJacobian ((e,l),w.2.2.2.1)) (1,w.2.2.2.2)

def checkChartsInverse (c : Coeff) (u : ChartInput) : Bool :=
  let h := u.2.1
  let w := u.2.2
  let F := w.1.1.1
  let e := h.1.1 + u.1.1
  let rev := w.1.2.2.1
  let b := w.2.1
  let p := h.1.2.1
  let m := u.1.2.1
  let G := u.1.2.2
  verifySubstitution c (e,F,rev,G,ordinary b.1) &&
  verifySubstitution c (m,G,p,F,b.2.1) &&
  verifyRound c (0,m,G,p,rev,b.2.2) &&
  verifyRound c (0,e,F,rev,w.1.2.1,ordinary w.2.2.1) &&
  verifyRound c (h.1.1,e,F,rev,h.2,ordinary w.2.2.2)

def atlasChart (c : Coeff) (u : ChartJob) : Bool :=
  let w := chartRetrieve u.2.2
  chartShape ((u.1.1,u.1.2.1,u.1.2.2.length),u.2.1,w) &&
  checkSmooth c (u.1,u.2.1,w) &&
  checkChartsInverse c (u.1,u.2.1,w)

private theorem chosen_list (a : AtlasWire m r) :
    (chartHead a).1.2.2.map Prod.snd = a.chosen := by
  simp only [chartHead,List.map_ofFn,Function.comp_def]
  exact List.ofFn_get _

omit [NumberField K] [DecidableEq K] in
private theorem bind_to (α : K) (a : AtlasWire m r) (p : GridPoly K (a.n+a.d)) :
    a.sub.gridTo α p = p.bind (fun j => GridPoly.ofCode α m (a.pointCode j)) := by
  unfold AtlasSubst.gridTo AtlasWire.pointCode
  apply congrArg p.bind
  funext j
  refine Fin.addCases ?_ ?_ j <;> intro k <;> simp

theorem checkChartData_iff (hc : c.Represents α) (G : List Poly)
    (a : AtlasWire m G.length) :
    checkSmooth c ((a.d,m,G),chartHead a,chartData a) = true ∧
    checkChartsInverse c ((a.d,m,G),chartHead a,chartData a) = true ↔
      a.Valid α G := by
  have hf := containment_eq hc (a.n+a.d) a.full a.chosen a.forward
  have hb := containment_eq hc (a.n+a.d) a.chosen a.full a.backward
  have hj := atlasRow_eq hc a.full
    (chartJacobian_runs α a.n a.d a.chosen a.minor a.inverse) a.jac
  have ho := verifySubstitution_plain hc (a.n+a.d) a.full a.sub.rev G a.orig
  have hi := verifySubstitution_iff hc m G a.pointCode a.full a.image
  have hl := verifyRound_iff hc G a.pointCode a.sub.rev a.left 0
    (fun i => i) (fun i => (zero_add _).symm)
  have hv := verifyRound_plain hc a.full a.sub.rev a.sub.vars a.rightVar 0
    (Fin.castAdd a.d) (fun i => (zero_add _).symm)
  have hp := verifyRound_plain hc a.full a.sub.rev a.sub.params a.rightParam a.n
    (Fin.natAdd a.n) (fun _ => rfl)
  rw [← AtlasWire.check_iff α G a]
  simp only [checkSmooth,chosen_list,checkChartsInverse,chartData,matrixRows,vectorRows]
  simp only [chartHead,columns] at hj ⊢
  simp only [AtlasWire.check,Bool.and_eq_true,decide_eq_true_eq]
  simp only [hf,hb,hj,ho,hi,hl,hv,hp,bind_to,AtlasSubst.gridFrom]
  exact ⟨fun ⟨h,⟨⟨⟨⟨o,i⟩,l⟩,v⟩,p⟩⟩ => ⟨⟨⟨⟨⟨h,o⟩,i⟩,l⟩,v⟩,p⟩,
    fun ⟨⟨⟨⟨⟨h,o⟩,i⟩,l⟩,v⟩,p⟩ => ⟨h,⟨⟨⟨⟨o,i⟩,l⟩,v⟩,p⟩⟩⟩

theorem atlasChart_iff (hc : c.Represents α) (d m : ℕ) (G : List Poly)
    (h : ChartHead) (t : ℕ) :
    atlasChart c ((d,m,G),h,t) = true ↔ ∃ a : AtlasWire m G.length,
      a.d = d ∧ h = chartHead a ∧ chartRetrieve t = chartData a ∧ a.Valid α G := by
  simp only [atlasChart,Bool.and_eq_true,chartShape_iff]
  constructor
  · rintro ⟨⟨⟨a,hd,hh,hw⟩,hu⟩,hv⟩
    refine ⟨a,hd,hh,hw,(checkChartData_iff hc G a).mp ?_⟩
    rw [← hd,hh,hw] at hu hv
    exact ⟨hu,hv⟩
  · rintro ⟨a,hd,hh,hw,hv⟩
    obtain ⟨hs,hi⟩ := (checkChartData_iff hc G a).mpr hv
    exact ⟨⟨⟨a,hd,hh,hw⟩,by rw [← hd,hh,hw]; exact hs⟩,by rw [← hd,hh,hw]; exact hi⟩

theorem atlasChart_complete (hc : c.Represents α) (G : List Poly)
    (a : AtlasWire m G.length) (hv : a.Valid α G) :
    atlasChart c ((a.d,m,G),chartHead a,chartStore a) = true :=
  (atlasChart_iff hc _ _ _ _ _).mpr
    ⟨a,rfl,rfl,by simp only [chartRetrieve,chartStore,Encodable.encodek,Option.getD_some],hv⟩


section Primitive
open Primrec
attribute [local irreducible] Primrec containment chartJacobian checkRow verifySubstitution
  verifyRound ordinary chartShape chartRetrieve

theorem pr_checkSmooth : Primrec₂ checkSmooth := by
  let A := Coeff × ChartInput
  have hh : Primrec (fun u : A => u.2.2.1) := fst.comp (snd.comp snd)
  have hl := snd.comp (snd.comp (fst.comp hh))
  have hw : Primrec (fun u : A => u.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have he := nat_add.comp (fst.comp (fst.comp hh)) (fst.comp (fst.comp snd))
  have hH := list_map (g := fun (_ : A) (q : ℕ × Poly) => q.2) hl (.mk (snd.comp snd))
  have hF := fst.comp (fst.comp hw)
  have hf := fst.comp (snd.comp (fst.comp hw))
  have hb := snd.comp (snd.comp (fst.comp hw))
  have hj := snd.comp (snd.comp (snd.comp hw))
  have ht : Primrec₂ (fun u : A =>
      chartJacobian ((u.2.2.1.1.1 + u.2.1.1,u.2.2.1.1.2.2),u.2.2.2.1.2.2.2.1)) :=
    .mk (pr_chartJacobian.comp
      ((pair (pair he hl) (fst.comp hj)).comp fst) snd)
  exact .mk (Primrec.and.comp (Primrec.and.comp
    (pr_containment.comp fst (pair he (pair hF (pair hH hf))))
    (pr_containment.comp fst (pair he (pair hH (pair hF hb)))))
    (pr_checkRow fst he hF ht (pair (const 1) (snd.comp hj))))

theorem pr_checkChartsInverse : Primrec₂ checkChartsInverse := by
  let A := Coeff × ChartInput
  have hh : Primrec (fun u : A => u.2.2.1) := fst.comp (snd.comp snd)
  have hw : Primrec (fun u : A => u.2.2.2) := snd.comp (snd.comp snd)
  have hF := fst.comp (fst.comp (fst.comp hw))
  have hn := fst.comp (fst.comp hh)
  have he := nat_add.comp hn (fst.comp (fst.comp snd))
  have hv := snd.comp (fst.comp hw)
  have hr := fst.comp (snd.comp hv)
  have hb := fst.comp (snd.comp hw)
  have hp := fst.comp (snd.comp (fst.comp hh))
  have hm := fst.comp (snd.comp (fst.comp (snd : Primrec (@Prod.snd Coeff ChartInput))))
  have hg := snd.comp (snd.comp (fst.comp (snd : Primrec (@Prod.snd Coeff ChartInput))))
  have hback := snd.comp (snd.comp hw)
  exact .mk (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (pr_verifySubstitution.comp fst
      (pair he (pair hF (pair hr (pair hg (pr_ordinary.comp (fst.comp hb)))))))
    (pr_verifySubstitution.comp fst
      (pair hm (pair hg (pair hp (pair hF (fst.comp (snd.comp hb))))))))
    (pr_verifyRound.comp fst
      (pair (const 0) (pair hm (pair hg (pair hp (pair hr (snd.comp (snd.comp hb)))))))))
    (pr_verifyRound.comp fst (pair (const 0)
      (pair he (pair hF (pair hr (pair (fst.comp hv) (pr_ordinary.comp (fst.comp hback)))))))))
    (pr_verifyRound.comp fst (pair hn
      (pair he (pair hF (pair hr (pair (snd.comp hh) (pr_ordinary.comp (snd.comp hback)))))))))

attribute [local irreducible] checkSmooth checkChartsInverse

theorem pr_atlasChart : Primrec₂ atlasChart := by
  let A := Coeff × ChartJob
  have hs : Primrec (fun u : A => u.2.1) := fst.comp snd
  have hh : Primrec (fun u : A => u.2.2.1) := fst.comp (snd.comp snd)
  have hw : Primrec (fun u : A => chartRetrieve u.2.2.2) :=
    pr_chartRetrieve.comp (snd.comp (snd.comp snd))
  have h := pair hs (pair hh hw)
  exact .mk (Primrec.and.comp (Primrec.and.comp
    (pr_chartShape.comp (pair (pair (fst.comp hs)
      (pair (fst.comp (snd.comp hs)) (list_length.comp (snd.comp (snd.comp hs)))))
      (pair hh hw)))
    (pr_checkSmooth.comp fst h)) (pr_checkChartsInverse.comp fst h))

end Primitive
#print axioms checkChartData_iff
#print axioms atlasChart_iff
#print axioms atlasChart_complete
#print axioms pr_atlasChart
end OSP.Skolem.SegreDecode


namespace OSP.Skolem.SegreDecode
open OrbitTree HeightMachine DescentTree.Postorder
set_option maxHeartbeats 470000
set_option synthInstance.maxSize 4096
variable {K : Type} [Field K] [NumberField K] [DecidableEq K] {α : K} {c : Coeff}
    {m d : ℕ} {G B : List Poly}

abbrev CodeRow := (ℕ × List Poly) × Poly × HeightMachine.Row
def checkCodeRow (c : Coeff) (t : CodeRow) : Bool :=
  checkRow c t.1.1 t.1.2 (fun z => code z t.2.1) t.2.2

theorem checkCodeRow_iff (hc : c.Represents α) (n : ℕ) (G : List Poly)
    (p : Poly) (r : HeightMachine.Row) :
    checkCodeRow c ((n,G),p,r) = true ↔
      ∃ w : PortalPowerRow G.length, raw w = r ∧ PortalPowerRow.Valid α G (p.val α n) w := by
  have ht : Runs α (fun z => code z p) (GridPoly.ofCode α n p) :=
    fun _ _ hz => sim_code hz p
  rw [checkCodeRow,row_iff hc G ht,PortalPowerRow.check_iff α G _ (GridPoly.Rep.ofCode ..)]
  constructor
  · rintro ⟨hl,hp⟩
    exact ⟨_,raw_unpack _ _ hl,hp⟩
  · rintro ⟨w,rfl,hw⟩
    exact ⟨List.length_ofFn,by rw [unpack_raw]; exact hw⟩

theorem checkCodeRow_raw (hc : c.Represents α) (n : ℕ) (G : List Poly)
    (p : Poly) (w : PortalPowerRow G.length) :
    checkCodeRow c ((n,G),p,raw w) = true ↔ PortalPowerRow.Valid α G (p.val α n) w := by
  rw [checkCodeRow_iff hc]
  constructor
  · rintro ⟨v,hv,h⟩
    have e : v = w := by simpa only [unpack_raw] using congrArg (unpack G.length) hv
    exact e ▸ h
  · exact fun h => ⟨w,rfl,h⟩

abbrev ManyCodeRows := (ℕ × List Poly) × List Poly × List HeightMachine.Row
def checkCodeRows (c : Coeff) (t : ManyCodeRows) : Bool :=
  portalShape (t.2.1.length,t.1.2.length,t.2.2) &&
  (t.2.1.zip t.2.2).all fun q => checkCodeRow c (t.1,q)

theorem checkCodeRows_iff (hc : c.Represents α) (n : ℕ) (G B : List Poly)
    (l : List HeightMachine.Row) :
    checkCodeRows c ((n,G),B,l) = true ↔
    ∃ w : Fin B.length → PortalPowerRow G.length,
      l = vectorRows w ∧ ∀ i : Fin B.length, PortalPowerRow.Valid α G (B[i].val α n) (w i) := by
  have hz (w : Fin B.length → PortalPowerRow G.length) :
      (B.zip (vectorRows w)).all (fun q => checkCodeRow c ((n,G),q)) = true ↔
        ∀ i : Fin B.length, PortalPowerRow.Valid α G (B[i].val α n) (w i) := by
    have he : B.zip (vectorRows w) = List.ofFn (fun i : Fin B.length => (B[i],raw (w i))) := by
      apply List.ext_getElem <;> simp [vectorRows]
    simp only [he,List.all_eq_true,List.forall_mem_ofFn_iff,checkCodeRow_raw hc]
  simp only [checkCodeRows,Bool.and_eq_true,portalShape_iff]
  constructor
  · rintro ⟨⟨w,rfl⟩,h⟩
    exact ⟨w,rfl,(hz w).mp h⟩
  · rintro ⟨w,rfl,h⟩
    exact ⟨⟨w,rfl⟩,(hz w).mpr h⟩

theorem product_iff (hc : c.Represents α) (m : ℕ) (p : Poly) (l : List Poly) :
    powers m c (p,l,1) = true ↔ p.val α m = (l.map (fun u => u.val α m)).prod := by
  rw [powers,powerTest_eq α m (fieldEq c) (FieldWire.equal_iff hc)]
  constructor
  · intro h
    simpa only [pow_one] using checkPowerProduct_sound m α p l 1 h
  · intro h
    unfold checkPowerProduct
    apply List.all_eq_true.mpr
    intro z _
    apply decide_eq_true
    simp only [evaluateSolverPoly_spec,h,map_list_prod,List.map_map,Function.comp_def,pow_one]

abbrev MarkData := ℕ × Poly × HeightMachine.Row × List HeightMachine.Row
abbrev MarkJob := (ℕ × ℕ × List Poly × List Poly) × ChartHead × ℕ

def markData (a : MarkedWire m G B) : MarkData :=
  (chartStore a.wire,a.product,raw a.toProduct,vectorRows a.fromProduct)
def markStore (a : MarkedWire m G B) : ℕ := Encodable.encode (markData a)
def markRetrieve (t : ℕ) : MarkData := (Encodable.decode t).getD default

/-- On a full marked chart all parameters occur in the divisor. The ideal
test must hold both for their product and conversely for every boundary
generator. No support implication is assumed. -/
def localChart (c : Coeff) (t : MarkJob) : Bool :=
  let d := t.1.1
  let m := t.1.2.1
  let G := t.1.2.2.1
  let B := t.1.2.2.2
  let h := t.2.1
  let w := markRetrieve t.2.2
  let p := w.2.1
  atlasChart c ((d,m,G),h,w.1) &&
  decide (h.1.1 = h.1.2.2.length) &&
  powers m c (p,h.2,1) &&
  checkCodeRow c ((m,G++B),p,w.2.2.1) &&
  checkCodeRows c ((m,G++[p]),B,w.2.2.2)

theorem localChart_sound (hc : c.Represents α) (d m : ℕ) (G B : List Poly)
    (h : ChartHead) (u : ℕ) (hw : localChart c ((d,m,G,B),h,u) = true) :
    ∃ a : MarkedWire m G B, h = chartHead a.wire ∧ a.Valid α ∧ a.Full d := by
  simp only [localChart,Bool.and_eq_true,atlasChart_iff hc,decide_eq_true_eq,
    product_iff hc,checkCodeRow_iff hc,checkCodeRows_iff hc] at hw
  obtain ⟨⟨⟨⟨⟨a,hd,hh,_,ha⟩,hn⟩,hp⟩,⟨w,_,hw⟩⟩,⟨r,_,hr⟩⟩ := hw
  subst h
  simp only [chartHead,List.length_ofFn] at hn
  simp only [chartHead,List.map_ofFn,Function.comp_def,Fin.prod_ofFn] at hp
  exact ⟨⟨a,Finset.univ,(markRetrieve u).2.1,w,r⟩,rfl,⟨ha,hp,hw,hr⟩,hn,rfl,hd⟩

theorem localChart_complete (hc : c.Represents α) (a : MarkedWire m G B)
    (hv : a.Valid α) (hf : a.Full d) :
    localChart c ((d,m,G,B),chartHead a.wire,markStore a) = true := by
  have hs := atlasChart_complete hc G a.wire hv.chart
  rw [hf.2.2] at hs
  have hp := hv.product
  rw [hf.2.1] at hp
  have he : markRetrieve (markStore a) = markData a := by
    simp only [markRetrieve,markStore,Encodable.encodek,Option.getD_some]
  simp only [localChart,he,markData,Bool.and_eq_true,decide_eq_true_eq,
    product_iff hc,checkCodeRow_raw hc,checkCodeRows_iff hc]
  refine ⟨⟨⟨⟨hs,?_⟩,?_⟩,hv.toProduct⟩,a.fromProduct,rfl,hv.fromProduct⟩
  · simpa only [chartHead,List.length_ofFn] using hf.1
  · simpa only [chartHead,List.map_ofFn,Function.comp_def,Fin.prod_ofFn] using hp


section Primitive
open Primrec
attribute [local irreducible] Primrec checkRow HeightMachine.code portalShape
  atlasChart powers

theorem pr_checkCodeRow : Primrec₂ checkCodeRow := by
  let A := Coeff × CodeRow
  have hp : Primrec (fun u : A => u.2.2.1) := fst.comp (snd.comp snd)
  have ht : Primrec₂ (fun u : A => fun z => code z u.2.2.1) :=
    .mk (pr_code.comp snd (hp.comp fst))
  exact .mk (pr_checkRow fst (fst.comp (fst.comp snd)) (snd.comp (fst.comp snd))
    ht (snd.comp (snd.comp snd)))

attribute [local irreducible] checkCodeRow

theorem pr_checkCodeRows : Primrec₂ checkCodeRows := by
  let A := Coeff × ManyCodeRows
  have hv : Primrec (fun u : A => u.2.1) := fst.comp snd
  have hb : Primrec (fun u : A => u.2.2.1) := fst.comp (snd.comp snd)
  have hr : Primrec (fun u : A => u.2.2.2) := snd.comp (snd.comp snd)
  exact .mk (Primrec.and.comp
    (pr_portalShape.comp (pair (list_length.comp hb)
      (pair (list_length.comp (snd.comp hv)) hr)))
    (pr_all (g := fun (u : A) q => checkCodeRow u.1 (u.2.1,q))
      (pr_zip.comp hb hr) (.mk (pr_checkCodeRow.comp (fst.comp fst)
        (pair (hv.comp fst) snd)))))

theorem pr_markRetrieve : Primrec markRetrieve :=
  option_getD.comp Primrec.decode (const _)

attribute [local irreducible] markRetrieve checkCodeRows

theorem pr_localChart : Primrec₂ localChart := by
  let A := Coeff × MarkJob
  have hs : Primrec (fun u : A => u.2.1) := fst.comp snd
  have hd := fst.comp hs
  have hm := fst.comp (snd.comp hs)
  have hg := fst.comp (snd.comp (snd.comp hs))
  have hb := snd.comp (snd.comp (snd.comp hs))
  have hh : Primrec (fun u : A => u.2.2.1) := fst.comp (snd.comp snd)
  have hw : Primrec (fun u : A => markRetrieve u.2.2.2) :=
    pr_markRetrieve.comp (snd.comp (snd.comp snd))
  have hp := fst.comp (snd.comp hw)
  have hr := snd.comp (snd.comp hw)
  exact .mk (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (pr_atlasChart.comp fst (pair (pair hd (pair hm hg)) (pair hh (fst.comp hw))))
    (Primrec.eq.decide.comp (fst.comp (fst.comp hh))
      (list_length.comp (snd.comp (snd.comp (fst.comp hh))))))
    (pr_powers.comp (pair hm fst) (pair hp (pair (snd.comp hh) (const 1)))))
    (pr_checkCodeRow.comp fst (pair (pair hm (list_append.comp hg hb))
      (pair hp (fst.comp hr)))))
    (pr_checkCodeRows.comp fst (pair (pair hm (list_append.comp hg
      (list_cons.comp hp (const [])))) (pair hb (snd.comp hr)))))

end Primitive
#print axioms checkCodeRows_iff
#print axioms product_iff
#print axioms localChart_sound
#print axioms localChart_complete
#print axioms pr_localChart
end OSP.Skolem.SegreDecode

