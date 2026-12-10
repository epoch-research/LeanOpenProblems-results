import Submission.Algebraic.BCRoots
/-! # A fractional allocation certificate for balancedness -/
namespace BC
open SimpleGraph Finset
noncomputable section
open Classical

/-- Give each edge `a` tokens, distributed to its nonroot endpoints. If every
nonroot receives at least `b`, every subset touches the required number of
edges. `e` can be any injectively indexed subfamily of the graph's edges. -/
theorem balanced_of_credits {r a b : ℕ} {J : Type} [Fintype J] (T : SimpleGraph (Vertex r a))
    (e : J ↪ Sym2 (Vertex r a)) (he : ∀ j, e j ∈ T.edgeFinset) (w : J → Fin a → ℕ)
    (hsupp : ∀ j i, w j i ≠ 0 → Sum.inr i ∈ e j) (hcap : ∀ j, ∑ i, w j i ≤ a)
    (hdem : ∀ i, b ≤ ∑ j, w j i) : Balanced T b := by
  intro S
  let B := univ.filter fun j ↦ e j ∈ incident T S
  have hb : B.card ≤ (incident T S).card := by
    rw [← card_image_of_injective B e.injective]
    exact card_le_card (by rintro x hx; obtain ⟨j,hj,rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hj).2)
  calc
    b*S.card = ∑ _ ∈ S, b := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ S, ∑ j, w j i := sum_le_sum fun i _ ↦ hdem i
    _ = ∑ j, ∑ i ∈ S, w j i := sum_comm
    _ = ∑ j ∈ B, ∑ i ∈ S, w j i := by
      symm
      apply sum_subset (subset_univ _)
      intro j _ hj
      apply sum_eq_zero
      intro i hi
      by_contra hn
      exact hj (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨he j,i,hi,hsupp j i hn⟩⟩)
    _ ≤ ∑ _ ∈ B, a := sum_le_sum fun j _ ↦ (sum_le_sum_of_subset (subset_univ S)).trans (hcap j)
    _ = a*B.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hb
end
end BC
