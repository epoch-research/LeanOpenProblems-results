import Submission.PolyBase

/-! # Selecting a common nonexceptional partner -/

namespace Erdos126.Poly

open Classical in
lemma exists_good (A S X : Finset ℕ) (M K : ℕ) (_hX : X ⊆ A)
    (hXcard : X.card ≤ S.card+1)
    (hb : ∀ p∈S, ∀ x∈X, (A.filter (Exc M K p x)).card ≤ S.card*K)
    (hc : (S.card+1)*(1+S.card*(S.card*K)) < A.card) :
    ∃ c ∈ A, c ∉ X ∧ ∀ x∈X, ∀ p∈S, ¬ Exc M K p x c := by
  classical
  let F (x : ℕ) := S.biUnion (fun p ↦ A.filter (Exc M K p x))
  have hcF (x : ℕ) (hx : x ∈ X) : (F x).card ≤ S.card * (S.card * K) :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun p hp ↦ hb p hp x hx)
  have hcU := Finset.card_union_le X (X.biUnion F)
  have hlim : (X ∪ X.biUnion F).card ≤ (S.card+1)*(1+S.card*(S.card*K)) := by
    calc
      _ ≤ X.card + (X.biUnion F).card := hcU
      _ ≤ X.card + X.card * (S.card * (S.card*K)) :=
        Nat.add_le_add_left (Finset.card_biUnion_le_card_mul _ _ _ hcF) _
      _ = X.card * (1+S.card*(S.card*K)) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ _ := Nat.mul_le_mul_right _ hXcard
  obtain ⟨c, hca, hcU'⟩ := Finset.exists_mem_notMem_of_card_lt_card (hlim.trans_lt hc)
  refine ⟨c, hca, fun h ↦ hcU' (Finset.mem_union_left _ h), ?_⟩
  intro x hx p hp he
  exact hcU' (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx,
    Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hca,he⟩⟩⟩))

end Erdos126.Poly
