import SkolemIntegralMachinePoly

/-!
# Integral graph certificate: rational presentation replay

IsoWire keeps the forward and inverse polynomial substitutions and
both relation matrices. The same raw rows are interpreted by the existing
semantic checker; neither the presented ideals nor an ambient field is
given to the arithmetic verifier.
-/

open OAI.NumberTheory.EffectiveVojta

namespace OSP.Skolem.IntegralMachine
open GraphCheck OrbitTree
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

abbrev MatrixWire := List (List Poly)
abbrev IsoWire := List Poly × List Poly × MatrixWire × MatrixWire × MatrixWire × MatrixWire

def rawIso {n m k l : ℕ} (w : IsoData n m k l) : IsoWire :=
  (List.ofFn w.f,List.ofFn w.g,List.ofFn fun i => List.ofFn (w.fRel i),
   List.ofFn fun i => List.ofFn (w.gRel i),List.ofFn fun i => List.ofFn (w.left i),
   List.ofFn fun i => List.ofFn (w.right i))

def box (n m : ℕ) (p : MatrixWire) : Bool :=
  decide (p.length = n) && p.all fun r => decide (r.length = m)

def multiple (p q : List Poly) : Poly :=
  rsum (indexed q.length fun i => rmul (p.getD i []) (q.getD i []))

def iso (n k : ℕ) (I J : List Poly) (w : IsoWire) : Bool :=
  let f := w.1
  let g := w.2.1
  let a := w.2.2.1
  let b := w.2.2.2.1
  let c := w.2.2.2.2.1
  let d := w.2.2.2.2.2
  decide (f.length = n) && decide (g.length = k) &&
  box I.length J.length a && box J.length I.length b &&
  box n I.length c && box k J.length d &&
  (List.range I.length).all (fun i => rcheck k (multiple (a.getD i []) J) (rbind (I.getD i []) f)) &&
  (List.range J.length).all (fun i => rcheck n (multiple (b.getD i []) I) (rbind (J.getD i []) g)) &&
  (List.range n).all (fun i => rcheck n (multiple (c.getD i []) I) (rsub (rbind (f.getD i []) g) (Poly.X i))) &&
  (List.range k).all (fun i => rcheck k (multiple (d.getD i []) J) (rsub (rbind (g.getD i []) f) (Poly.X i)))

@[simp] theorem get_ofFn {A : Type} {n : ℕ} (f : Fin n → A) (i : Fin n) (a : A) :
    (List.ofFn f).getD i.val a = f i := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simpa using i.isLt),
    Option.getD_some,List.getElem_ofFn]

theorem indexed_ofFn {A : Type} (n : ℕ) (f : ℕ → A) :
    indexed n f = List.ofFn (fun i : Fin n => f i.val) := by
  apply List.ext_getElem
  · simp [indexed]
  · simp [indexed]

theorem range_all (n : ℕ) (f : ℕ → Bool) :
    ((List.range n).all f = true) ↔ ∀ i : Fin n, f i.val = true := by
  simp only [List.all_eq_true,List.mem_range]
  exact ⟨fun h i => h i.val i.isLt,fun h i hi => h ⟨i,hi⟩⟩

theorem val_multiple {n m : ℕ} (a p : Fin m → Poly) :
    read n (multiple (List.ofFn a) (List.ofFn p)) =
      ∑ i, read n (a i) * read n (p i) := by
  rw [multiple,read_rsum,List.length_ofFn,indexed_ofFn,List.map_ofFn,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply,get_ofFn,read_rmul]

@[simp] theorem box_ofFn {n m : ℕ} (x : Fin n → Fin m → Poly) :
    box n m (List.ofFn fun i => List.ofFn (x i)) = true := by
  simp [box,List.all_eq_true,List.mem_ofFn]

theorem iso_eq_of_rep {n m k l : ℕ} (i : Fin m → Poly) (j : Fin l → Poly)
    (w : IsoData n m k l) {I : Fin m → GP n} {J : Fin l → GP k}
    (hI : ∀ a, (I a).Rep (read n (i a))) (hJ : ∀ b, (J b).Rep (read k (j b))) :
    iso n k (List.ofFn i) (List.ofFn j) (rawIso w) = w.check I J := by
  apply Bool.eq_iff_iff.mpr
  simp only [iso,rawIso,List.length_ofFn,box_ofFn,eq_self,decide_true,Bool.true_and,
    Bool.and_true,Bool.and_eq_true,range_all,get_ofFn,rcheck_iff,val_multiple,
    read_rbind,read_rsub,read_X, IsoData.check,decide_eq_true_eq,true_and,and_true,and_assoc]
  refine and_congr (forall_congr' fun a => ?_) (and_congr (forall_congr' fun b => ?_)
    (and_congr (forall_congr' fun a => ?_) (forall_congr' fun b => ?_)))
  · exact ((multiples_rep (w.fRel a) hJ).checkEq
      ((hI a).bind (fun x => run_rep k (w.f x)))).symm
  · exact ((multiples_rep (w.gRel b) hI).checkEq
      ((hJ b).bind (fun x => run_rep n (w.g x)))).symm
  · exact ((multiples_rep (w.left a) hI).checkEq
      (((run_rep k (w.f a)).bind (fun x => run_rep n (w.g x))).sub (GridPoly.Rep.X a))).symm
  · exact ((multiples_rep (w.right b) hJ).checkEq
      (((run_rep n (w.g b)).bind (fun x => run_rep k (w.f x))).sub (GridPoly.Rep.X b))).symm

theorem iso_eq {n m k l : ℕ} (i : Fin m → Poly) (j : Fin l → Poly)
    (w : IsoData n m k l) :
    iso n k (List.ofFn i) (List.ofFn j) (rawIso w) =
      w.check (fun a => run n (i a)) (fun b => run k (j b)) :=
  iso_eq_of_rep i j w (fun a => run_rep _ _) (fun b => run_rep _ _)

/-- Read a validated finite table at the dimensions named by the input
equations. No dependence on unchecked user-supplied dimensions. -/
def isoData (n m k l : ℕ) (w : IsoWire) : IsoData n m k l where
  f i := w.1.getD i.val []
  g i := w.2.1.getD i.val []
  fRel i j := (w.2.2.1.getD i.val []).getD j.val []
  gRel i j := (w.2.2.2.1.getD i.val []).getD j.val []
  left i j := (w.2.2.2.2.1.getD i.val []).getD j.val []
  right i j := (w.2.2.2.2.2.getD i.val []).getD j.val []

theorem ofFn_getD {A : Type} (l : List A) (a : A) :
    (List.ofFn fun i : Fin l.length => l.getD i.val a) = l := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_ofFn,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]

theorem ofFn_get_eq {A : Type} {n : ℕ} (l : List A) (a : A) (h : l.length = n) :
    (List.ofFn fun i : Fin n => l.getD i.val a) = l := by
  subst n
  exact ofFn_getD l a

private theorem ofFn_matrix {A : Type} {n m : ℕ} (p : List (List A)) (a : A)
    (h : p.length = n) (h' : ∀ l ∈ p, l.length = m) :
    (List.ofFn fun i : Fin n => List.ofFn fun j : Fin m =>
      (p.getD i.val []).getD j.val a) = p := by
  conv_rhs => rw [← ofFn_get_eq p [] h]
  apply congrArg List.ofFn
  funext i
  have hi : i.val < p.length := h.symm ▸ i.isLt
  have hp : p.getD i.val [] ∈ p := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
    exact List.getElem_mem _
  exact ofFn_get_eq _ a (h' _ hp)

theorem iso_roundtrip {n k : ℕ} {I J : List Poly} {w : IsoWire}
    (h : iso n k I J w = true) :
    rawIso (isoData n I.length k J.length w) = w := by
  simp only [iso,box,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hf,hg⟩,ha⟩,hb⟩,hc⟩,hd⟩,_⟩,_⟩,_⟩,_⟩
  simp only [rawIso,isoData,ofFn_get_eq _ _ hf,ofFn_get_eq _ _ hg,
    ofFn_matrix _ _ ha.1 ha.2,ofFn_matrix _ _ hb.1 hb.2,
    ofFn_matrix _ _ hc.1 hc.2,ofFn_matrix _ _ hd.1 hd.2]

section Recursive
open Primrec
attribute [local irreducible] Primrec

theorem pr_box : Primrec (fun u : ℕ × ℕ × MatrixWire => box u.1 u.2.1 u.2.2) := by
  apply Primrec.and.comp
  · exact Primrec.eq.decide.comp (list_length.comp (snd.comp snd)) fst
  · exact pr_all (g := fun (u : ℕ × ℕ × MatrixWire) l => decide (l.length = u.2.1))
      (snd.comp snd) (.mk (Primrec.eq.decide.comp (list_length.comp snd) (fst.comp (snd.comp fst))))

theorem pr_multiple : Primrec₂ multiple := by
  exact .mk (pr_rsum.comp (pr_indexed (list_length.comp snd)
    (.mk (pr_rmul.comp ((list_getD []).comp (fst.comp fst) snd)
      ((list_getD []).comp (snd.comp fst) snd)))))

theorem pr_iso :
    Primrec (fun u : ℕ × ℕ × List Poly × List Poly × IsoWire =>
      iso u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2) := by
  let A := ℕ × ℕ × List Poly × List Poly × IsoWire
  have N : Primrec (fun u : A => u.1) := fst
  have K : Primrec (fun u : A => u.2.1) := fst.comp snd
  have I : Primrec (fun u : A => u.2.2.1) := fst.comp (snd.comp snd)
  have J : Primrec (fun u : A => u.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have W : Primrec (fun u : A => u.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  have F : Primrec (fun u : A => u.2.2.2.2.1) := fst.comp W
  have G : Primrec (fun u : A => u.2.2.2.2.2.1) := fst.comp (snd.comp W)
  have B₁ : Primrec (fun u : A => u.2.2.2.2.2.2.1) := fst.comp (snd.comp (snd.comp W))
  have B₂ : Primrec (fun u : A => u.2.2.2.2.2.2.2.1) := fst.comp (snd.comp (snd.comp (snd.comp W)))
  have B₃ : Primrec (fun u : A => u.2.2.2.2.2.2.2.2.1) :=
    fst.comp (snd.comp (snd.comp (snd.comp (snd.comp W))))
  have B₄ : Primrec (fun u : A => u.2.2.2.2.2.2.2.2.2) :=
    snd.comp (snd.comp (snd.comp (snd.comp (snd.comp W))))
  have lenI := list_length.comp I
  have lenJ := list_length.comp J
  have sz {m n : A → ℕ} {w : A → MatrixWire}
      (hm : Primrec m) (hn : Primrec n) (hw : Primrec w) :
      Primrec (fun u => box (m u) (n u) (w u)) := pr_box.comp (pair hm (pair hn hw))
  have row {m : A → ℕ} {t f j : A → List Poly} {w : A → MatrixWire}
      (hm : Primrec m) (ht : Primrec t) (hf : Primrec f) (hj : Primrec j) (hw : Primrec w) :
      Primrec₂ (fun u i => rcheck (m u) (multiple ((w u).getD i []) (j u))
        (rbind ((t u).getD i []) (f u))) :=
    .mk (pr_rcheck.comp (pair (hm.comp fst)
      (pair (pr_multiple.comp ((list_getD []).comp (hw.comp fst) snd) (hj.comp fst))
        (pr_rbind.comp ((list_getD []).comp (ht.comp fst) snd) (hf.comp fst)))))
  have back {m : A → ℕ} {t f j : A → List Poly} {w : A → MatrixWire}
      (hm : Primrec m) (ht : Primrec t) (hf : Primrec f) (hj : Primrec j) (hw : Primrec w) :
      Primrec₂ (fun u i => rcheck (m u) (multiple ((w u).getD i []) (j u))
        (rsub (rbind ((t u).getD i []) (f u)) (Poly.X i))) :=
    .mk (pr_rcheck.comp (pair (hm.comp fst)
      (pair (pr_multiple.comp ((list_getD []).comp (hw.comp fst) snd) (hj.comp fst))
        (pr_rsub.comp (pr_rbind.comp ((list_getD []).comp (ht.comp fst) snd) (hf.comp fst))
          (Poly.primrec_X.comp snd)))))
  exact Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
      (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
        (Primrec.and.comp (Primrec.eq.decide.comp (list_length.comp F) N)
          (Primrec.eq.decide.comp (list_length.comp G) K))
        (sz lenI lenJ B₁)) (sz lenJ lenI B₂))
        (sz N lenI B₃)) (sz K lenJ B₄))
        (pr_all (list_range.comp lenI) (row K I F J B₁)))
        (pr_all (list_range.comp lenJ) (row N J G I B₂)))
        (pr_all (list_range.comp N) (back N F G I B₃)))
        (pr_all (list_range.comp K) (back K G F J B₄))

end Recursive

/-- info: (true, false) -/
#guard_msgs in
#eval (iso 1 1 [Poly.X 0] [Poly.X 0]
  ([Poly.X 0],[Poly.X 0],[[one]],[[one]],[[[]]],[[[]]]),
 iso 1 1 [Poly.X 0] [Poly.X 0]
  ([Poly.X 0],[Poly.X 0],[],[[one]],[[[]]],[[[]]]))

#print axioms iso_eq
#print axioms iso_roundtrip
#print axioms pr_iso
end OSP.Skolem.IntegralMachine
