import Mathlib.Computability.Partrec

namespace OSP.Skolem

open Part

/-- Search over all finite certificate codes using the given Boolean verifier. -/
def searchCertificate {Input : Type} (verify : Input → ℕ → Bool) (x : Input) : Part ℕ :=
  Nat.rfind fun k => Part.some (verify x k)

theorem searchCertificate_partrec {Input : Type} [Primcodable Input]
    (verify : Input → ℕ → Bool) (hc : Computable₂ verify) :
    Partrec (searchCertificate verify) :=
  Partrec.rfind hc.partrec₂

theorem searchCertificate_dom {Input : Type} (verify : Input → ℕ → Bool) (x : Input) :
    (searchCertificate verify x).Dom ↔ ∃ k, verify x k = true := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Part.dom_iff_mem.mp h
    exact ⟨k, (Part.mem_some_iff.mp (Nat.rfind_spec hk)).symm⟩
  · rintro ⟨k, hk⟩
    obtain ⟨j, hj, _⟩ := Nat.rfind_min' (p := verify x) (m := k) hk
    exact Part.dom_iff_mem.mpr ⟨j, hj⟩

theorem verify_of_mem_searchCertificate {Input : Type} (verify : Input → ℕ → Bool)
    {x : Input} {k : ℕ} (h : k ∈ searchCertificate verify x) : verify x k = true :=
  (Part.mem_some_iff.mp (Nat.rfind_spec h)).symm

/-- Turn existence of *accepted codes*, not just existence of abstract
objects, into a total computable selection with a correctness certificate. -/
theorem exists_computable_accepted_code {Input : Type} [Primcodable Input]
    (verify : Input → ℕ → Bool) (hc : Computable₂ verify)
    (complete : ∀ x, ∃ k, verify x k = true) :
    ∃ choose : Input → ℕ, Computable choose ∧ ∀ x, verify x (choose x) = true := by
  let dom x := (searchCertificate_dom verify x).mpr (complete x)
  let choose x := (searchCertificate verify x).get (dom x)
  have hmem x : choose x ∈ searchCertificate verify x := Part.get_mem (dom x)
  exact ⟨choose, (searchCertificate_partrec verify hc).of_eq_tot hmem,
    fun x => verify_of_mem_searchCertificate verify (hmem x)⟩

#print axioms searchCertificate_partrec
#print axioms exists_computable_accepted_code

end OSP.Skolem
