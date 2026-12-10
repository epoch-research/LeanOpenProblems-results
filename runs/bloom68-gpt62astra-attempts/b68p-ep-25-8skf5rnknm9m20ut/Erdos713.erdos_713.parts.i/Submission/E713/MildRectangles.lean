import Submission.E713.MildIncidence

/-! # Reversing and selecting square incidences on the other side -/
namespace E713.MildProof
open Finset SimpleGraph MixedLink
open scoped Classical
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- `A` and `P` are opposite ordered diagonals of a rectangle. -/
def crosses (R : X → Y → Prop) (A : X × X) (P : Y × Y) :=
  P.1 ∈ both R A.1 A.2 ∧ P.2 ∈ both R A.1 A.2

lemma crosses_flip (R : X → Y → Prop) (A : X × X) (P : Y × Y) :
    crosses R A P ↔ crosses (tr R) P A := by simp [crosses,both,tr]; tauto

def rectangles (R : X → Y → Prop) (ps : Finset (Y × Y)) (A : X × X) :=
  (ps.filter (crosses R A)).card

omit [Fintype X] in
lemma rectangles_le (R : X → Y → Prop) (ps : Finset (Y × Y)) (A : X × X) :
    rectangles R ps A ≤ code R A ^ 2 := by
  rw [code,sq,← card_product]; exact card_le_card fun P h ↦ mem_product.mpr (mem_filter.mp h).2

/-- Count the same rectangles by either diagonal, for arbitrary restrictions. -/
lemma rectangles_reverse (R : X → Y → Prop) (ws : Finset (X × X)) (ps : Finset (Y × Y)) :
    ∑ A ∈ ws, rectangles R ps A = ∑ P ∈ ps, rectangles (tr R) ws P := by
  unfold rectangles; rw [sum_card_filter_swap]; simp_rw [crosses_flip R]

omit [Fintype X] in
lemma rectangles_all (R : X → Y → Prop) (A : X × X) :
    rectangles R univ.offDiag A = code R A * code R A - code R A := by
  unfold rectangles; rw [← offDiag_card]; congr 1; ext P; simp [crosses,and_comm,and_left_comm]

/-- A witness layer retaining a `1/levels n` share of the square count. -/
theorem opposite_layer (R : X → Y → Prop) {n : ℕ} (hn : 0 < n) (hy : Fintype.card Y ≤ n) (k : ℕ) :
    ∃ K, 0 < K ∧ K ≤ n ∧ k * mass (tr R) k ≤ mass (tr R) k +
        levels n * ∑ A ∈ pool R K, rectangles R (pool (tr R) k) A := by
  let ps := pool (tr R) k
  obtain ⟨K,hK,hKn,hs⟩ := select_band univ.offDiag (code R) (rectangles R ps) hn
    (fun A _ ↦ (card_le_univ _).trans hy) (fun A _ hz ↦ by
      have h := rectangles_le R ps A; simpa [hz] using h)
  refine ⟨K,hK,hKn,?_⟩
  calc
    _ ≤ ∑ P ∈ ps, (code (tr R) P + rectangles (tr R) univ.offDiag P) := by
      unfold mass; rw [mul_sum]; apply sum_le_sum; intro P hP
      have h := Nat.mul_le_mul_right (code (tr R) P) (mem_pool.mp hP).2.1
      rw [rectangles_all]; omega
    _ = mass (tr R) k + ∑ A ∈ univ.offDiag, rectangles R ps A := by rw [sum_add_distrib,rectangles_reverse R]; rfl
    _ ≤ _ := Nat.add_le_add_left hs _

/-- On a low opposite layer the raw turn count is bounded independently of degrees. -/
lemma small_layer (R : X → Y → Prop) (ps : Finset (Y × Y)) {K : ℕ} (hK : K < 29) :
    ∑ A ∈ pool R K, rectangles R ps A ≤ 3600 * Fintype.card X^2 := by
  calc
    _ ≤ ∑ _A ∈ pool R K, 60^2 := by
      apply sum_le_sum; intro A hA; apply (rectangles_le R ps A).trans
      exact Nat.pow_le_pow_left (by have := (mem_pool.mp hA).2.2; omega) _
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul,Nat.cast_id]; rw [mul_comm 3600]; apply Nat.mul_le_mul_right
      simpa [sq] using card_le_univ (pool R K)

/-- Total witness slots: dyadic lower endpoint times number of witnesses. -/
lemma slots_cap (R : X → Y → Prop) {D : ℕ} (hD : ∀ y, deg (tr R) y ≤ D) (K : ℕ) :
    K * (pool R K).card ≤ Fintype.card Y * D^2 := by
  calc
    _ = ∑ _A ∈ pool R K, K := by simp [mul_comm]
    _ ≤ ∑ A ∈ pool R K, code R A := sum_le_sum fun A hA ↦ (mem_pool.mp hA).2.1
    _ ≤ ∑ A, code R A := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp)
    _ = _ := sum_code R
    _ ≤ _ := by simpa using sum_le_sum (s := univ) fun y _ ↦ Nat.pow_le_pow_left (hD y) 2

end
end E713.MildProof
