import SkolemEventualZeroOutput
import Mathlib.Computability.Partrec

/-! The report is a finite computation on the original zero test, one
offset, one common cutoff and the ordered eventual bits for all phases.
It does not use or inspect the geometric certificates. -/

namespace OSP.Skolem.FinalAssembly
open Primrec

abbrev ReportData (I : Type) := I × ℕ × ℕ × List Bool

private def prefixIndices {I : Type} (q : ReportData I) := List.range q.2.1

private def phaseIndex {I : Type} (q : ReportData I) (a m : ℕ) :=
  q.2.1 + a + q.2.2.2.length * m

private def allEarlyIndices {I : Type} (q : ReportData I) :=
  prefixIndices q ++ (List.range q.2.2.2.length).flatMap
    (fun a => (List.range q.2.2.1).map (phaseIndex q a))

private def progressions {I : Type} (q : ReportData I) :=
  ((List.range q.2.2.2.length).filter fun a => q.2.2.2.getD a false).map
    (fun a => (phaseIndex q a q.2.2.1,q.2.2.2.length))

def rawReport {I : Type} (test : I → ℕ → Bool) (q : ReportData I) : ZeroOutput :=
  ((allEarlyIndices q).filter (test q.1), progressions q)

theorem rawReport_spec {I : Type} (test : I → ℕ → Bool) (i : I)
    (s B : ℕ) (bits : List Bool) (hpos : 0 < bits.length)
    (htail : ∀ a < bits.length, ∀ m ≥ B,
      test i (s+a+bits.length*m) = true ↔ bits.getD a false = true) (n : ℕ) :
    (rawReport test (i,s,B,bits)).Contains n ↔ test i n = true := by
  simp only [rawReport,allEarlyIndices,prefixIndices,phaseIndex,progressions,ZeroOutput.Contains,
    List.mem_filter,List.mem_append,List.mem_range,List.mem_flatMap,List.mem_map]
  constructor
  · rintro (⟨_,hz⟩ | ⟨b,⟨a,⟨ha,hb⟩,rfl⟩,m,he⟩)
    · exact hz
    · have hs := (htail a ha (B+m) (Nat.le_add_right _ _)).mpr hb
      have h : s+a+bits.length*(B+m)=n := by
        simpa only [Nat.mul_add,Nat.add_assoc] using he
      rwa [h] at hs
  · intro hz
    by_cases hs : n < s
    · exact Or.inl ⟨Or.inl hs,hz⟩
    · let a := (n-s)%bits.length
      let m := (n-s)/bits.length
      have ha : a < bits.length := Nat.mod_lt _ hpos
      have he : s+a+bits.length*m = n := by
        dsimp [a,m]
        have h := Nat.mod_add_div (n-s) bits.length
        omega
      by_cases hmb : m < B
      · exact Or.inl ⟨Or.inr ⟨a,ha,m,hmb,he⟩,hz⟩
      · have hb := (htail a ha m (le_of_not_gt hmb)).mp (he.symm ▸ hz)
        refine Or.inr ⟨(s+a+bits.length*B,bits.length),⟨a,⟨ha,hb⟩,rfl⟩,m-B,?_⟩
        change s+a+bits.length*B+bits.length*(m-B)=n
        calc
          _ = s+a+bits.length*(B+(m-B)) := by simp only [Nat.mul_add,Nat.add_assoc]
          _ = n := by rw [Nat.add_sub_of_le (le_of_not_gt hmb),he]

section Primitive
variable {I : Type} [Primcodable I]
private theorem pr_bits : Primrec (fun q : ReportData I => q.2.2.2) := snd.comp (snd.comp snd)
private theorem pr_offset : Primrec (fun q : ReportData I => q.2.1) := fst.comp snd
private theorem pr_bound : Primrec (fun q : ReportData I => q.2.2.1) := fst.comp (snd.comp snd)
private theorem pr_indices : Primrec (fun q : ReportData I => List.range q.2.2.2.length) :=
  list_range.comp (list_length.comp pr_bits)

private theorem pr_phaseIndex : Primrec (fun p : ReportData I × ℕ × ℕ => phaseIndex p.1 p.2.1 p.2.2) :=
  nat_add.comp (nat_add.comp (pr_offset.comp fst) (fst.comp snd))
    (nat_mul.comp ((list_length.comp pr_bits).comp fst) (snd.comp snd))

private theorem filterOf {A : Type} [Primcodable A] {f : A → List ℕ} {p : A → ℕ → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).filter (p a)) := by
  have h : PrimrecRel (fun n a => p a n = true) := by
    exact Primrec.eq.comp (hp.comp snd fst) (const true)
  have h' := h.listFilter
  exact (h'.comp hf Primrec.id).of_eq fun a => by simp only [Bool.decide_eq_true,id_eq]

private theorem pr_early : Primrec (@allEarlyIndices I) := by
  have h : Primrec₂ (fun (q : ReportData I) a =>
      (List.range q.2.2.1).map (phaseIndex q a)) := by
    apply Primrec₂.mk
    exact list_map ((list_range.comp pr_bound).comp fst) (.mk
      (pr_phaseIndex.comp (pair (fst.comp fst) (pair (snd.comp fst) snd))))
  exact list_append.comp (list_range.comp pr_offset) (list_flatMap pr_indices h)

private theorem pr_progressions : Primrec (@progressions I) := by
  have hb : Primrec₂ (fun (q : ReportData I) a => q.2.2.2.getD a false) :=
    .mk ((list_getD false).comp (pr_bits.comp fst) snd)
  have h := filterOf pr_indices hb
  exact list_map h (.mk (pair
    (pr_phaseIndex.comp (pair fst (pair snd (pr_bound.comp fst))))
    ((list_length.comp pr_bits).comp fst)))

theorem pr_rawReport {test : I → ℕ → Bool} (ht : Primrec₂ test) :
    Primrec (rawReport test) :=
  pair (filterOf pr_early (.mk (ht.comp (fst.comp fst) snd))) pr_progressions

/-- All phase analysis has already finished when this final map runs. -/
noncomputable def finishReport (test : I → ℕ → Bool)
    (run : I → Part (ℕ × ℕ × List Bool)) (i : I) : Part ZeroOutput :=
  (run i).map fun p => rawReport test (i,p)

theorem partrec_finishReport {test : I → ℕ → Bool}
    {run : I → Part (ℕ × ℕ × List Bool)} (ht : Primrec₂ test) (hr : Partrec run) :
    Partrec (finishReport test run) :=
  Partrec.map hr (pr_rawReport ht).to_comp.to₂

theorem finishReport_spec {test : I → ℕ → Bool}
    {run : I → Part (ℕ × ℕ × List Bool)} {i : I} {s B : ℕ} {bits : List Bool}
    (hr : (s,B,bits) ∈ run i) (hp : 0 < bits.length)
    (ht : ∀ a < bits.length, ∀ m ≥ B,
      test i (s+a+bits.length*m) = true ↔ bits.getD a false = true) :
    ∃ q ∈ finishReport test run i, ∀ n, q.Contains n ↔ test i n = true :=
  ⟨rawReport test (i,s,B,bits),Part.mem_map (fun p => rawReport test (i,p)) hr,
    rawReport_spec test i s B bits hp ht⟩

end Primitive

#print axioms rawReport_spec
#print axioms pr_rawReport
#print axioms partrec_finishReport
#print axioms finishReport_spec
end OSP.Skolem.FinalAssembly
