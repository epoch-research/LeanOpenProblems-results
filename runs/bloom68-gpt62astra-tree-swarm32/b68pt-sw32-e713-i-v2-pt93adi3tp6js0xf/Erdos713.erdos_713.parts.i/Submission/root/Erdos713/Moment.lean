import Submission.Erdos713.EarCover
/-! # Second degree moment in a graph with sparse edge links -/
open Finset SimpleGraph
namespace Erdos713.BoolNet
section
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
local notation "A" => G.adjMatrix ℕ
private lemma adjSum (x : V) : (∑ z, A x z) = G.degree x := by
  simpa [adjMatrix_apply] using (G.degree_eq_sum_if_adj (R := ℕ) x).symm
private lemma sumTwo : (∑ x : V, ∑ z : V, (A ^ 2) x z) = ∑ x : V, G.degree x ^ 2 := by
  simp only [pow_two, Matrix.mul_apply]
  calc
    _ = ∑ x : V, ∑ y : V, A x y * G.degree y := by
      apply sum_congr rfl; intro x hx
      rw [sum_comm]; apply sum_congr rfl; intro y hy
      rw [← mul_sum, adjSum]
    _ = _ := by
      rw [sum_comm]; apply sum_congr rfl; intro y hy
      rw [← sum_mul]
      simp only [(G.isSymm_adjMatrix (α := ℕ)).apply y, adjSum]
private lemma sumTwoSq : (∑ x : V, ∑ z : V, (A ^ 2) x z ^ 2) = (A ^ 4).trace := by
  have h : A ^ 4 = (A ^ 2) * (A ^ 2) := pow_add A 2 2
  rw [h, Matrix.trace]
  apply sum_congr rfl; intro x hx
  rw [Matrix.diag_apply, Matrix.mul_apply]
  apply sum_congr rfl; intro z hz
  rw [((G.isSymm_adjMatrix (α := ℕ)).pow 2).apply x z, sq]
private lemma three_le_ear (x y : V) :
    (A ^ 3) x y ≤ (earFinset G x y).card + (G.degree x + G.degree y) := by
  classical
  let P : Finset (V × V) := (G.neighborFinset x ×ˢ G.neighborFinset y).filter
    fun p => G.Adj p.1 p.2
  have heq : (A ^ 3) x y = P.card := by
    have hw : A ^ 3 = A * (A * A) := by noncomm_ring
    rw [hw, adjMatrix_mul_apply]
    change _ = ((G.neighborFinset x ×ˢ G.neighborFinset y).filter _).card
    rw [card_filter, sum_product]
    apply sum_congr rfl; intro z hz
    rw [mul_adjMatrix_apply]
    simp [adjMatrix_apply]
  rw [heq]
  have hsub : P ⊆ earFinset G x y ∪ ((G.neighborFinset x ×ˢ {x}) ∪ ({y} ×ˢ G.neighborFinset y)) := by
    rintro ⟨u, w⟩ hP
    obtain ⟨⟨hx, hy⟩, h⟩ := by simpa [P] using hP
    by_cases h₁ : u = y
    · subst u; simp_all
    by_cases h₂ : w = x
    · subst w; simp_all
    · simp [earFinset, h₁, h₂, hx, hy, h]
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left (card_union_le _ _) _
    _ = _ := by simp
/-- If every edge link has a cover of multiplicity `K`, then the second degree moment
is at most `(4*K + 2) n²`. Does not require bipartiteness or degree regularity. -/
theorem degree_moment_of_earCount (K : ℕ)
    (hK : ∀ x y, G.Adj x y → (earFinset G x y).card ≤ 2*K*(G.degree x + G.degree y)) :
    ∑ v : V, G.degree v ^ 2 ≤ (4*K+2) * Fintype.card V ^ 2 := by
  classical
  let S := ∑ v : V, G.degree v ^ 2
  have ht (x y : V) (hxy : G.Adj x y) : (A ^ 3) x y ≤ (2*K+1)*(G.degree x+G.degree y) := by
    calc
      _ ≤ _ := three_le_ear G _ _
      _ ≤ _ := Nat.add_le_add_right (hK _ _ hxy) _
      _ = _ := by ring
  have hh : (A ^ 4).trace ≤ (4*K+2)*S := by
    have h : A ^ 4 = (A ^ 3) * A := by rw [pow_succ]
    rw [h, Matrix.trace]
    calc
      _ = ∑ x : V, ∑ y : V, (A ^ 3) x y * A y x := by simp [Matrix.mul_apply]
      _ ≤ ∑ x : V, ∑ y : V, (2*K+1)*((G.degree x+G.degree y) * A y x) := by
        apply sum_le_sum; intro x _
        apply sum_le_sum; intro y _
        by_cases ha : G.Adj x y
        · simpa [adjMatrix_apply, ha.symm] using ht x y ha
        · simp [adjMatrix_apply, (G.adj_comm ..).not.mp ha]
      _ = (2*K+1) * ((∑ x : V, ∑ y : V, G.degree x * A y x) +
          ∑ x : V, ∑ y : V, G.degree y * A y x) := by
        simp only [mul_sum, add_mul, mul_add, sum_add_distrib]
      _ = (2*K+1) * (S+S) := by
        congr 2
        · apply sum_congr rfl; intro x hx
          rw [← mul_sum]; simp only [(G.isSymm_adjMatrix (α := ℕ)).apply x, adjSum, sq]
        · rw [sum_comm]; apply sum_congr rfl; intro x hx
          rw [← mul_sum, adjSum, sq]
      _ = _ := by ring
  have hcs := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun p : V × V => (A ^ 2) p.1 p.2)
  simp only [Fintype.sum_prod_type, card_univ, Fintype.card_prod, sumTwo, sumTwoSq, Nat.cast_id] at hcs
  by_cases hS : S = 0
  · change S ≤ _; omega
  · apply Nat.le_of_mul_le_mul_right (c := S) _ (Nat.pos_of_ne_zero hS)
    calc
      _ = S ^ 2 := by rw [sq]
      _ ≤ _ := hcs
      _ ≤ _ := Nat.mul_le_mul_left _ hh
      _ = _ := by ring
end
end Erdos713.BoolNet
