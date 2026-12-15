import Submission.GPY.LocalFactorVariation

/-!
# A division-free estimate for differences of finite products

If all subproducts of two complex sequences are bounded, a telescoping
argument bounds their product difference by the product of the two bounds
times the sum of the factor differences.  No factor is required to be
nonzero, which is important for inadmissible GPY tuples.
-/

open Complex Real Finset Filter
open scoped Topology BigOperators
set_option maxHeartbeats 5000000
namespace GPY.ProductVariation

/-- A division-free product-difference estimate, with uniform bounds for
arbitrary subproducts of each sequence. -/
theorem norm_prod_sub_prod_le {α : Type*} [DecidableEq α]
    (P : Finset α) (f g : α → ℂ) (Bf Bg : ℝ)
    (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    (hf : ∀ Q ⊆ P, ‖∏ a ∈ Q, f a‖ ≤ Bf)
    (hg : ∀ Q ⊆ P, ‖∏ a ∈ Q, g a‖ ≤ Bg) :
    ‖(∏ a ∈ P, f a) - ∏ a ∈ P, g a‖ ≤
      (Bf * Bg) * ∑ a ∈ P, ‖f a - g a‖ := by
  have haux (Q : Finset α) : ∀ T : Finset α, Q ⊆ P → T ⊆ P → Disjoint Q T →
      ‖(∏ a ∈ T, g a) * ((∏ a ∈ Q, f a) - ∏ a ∈ Q, g a)‖ ≤
        (Bf * Bg) * ∑ a ∈ Q, ‖f a - g a‖ := by
    induction Q using Finset.induction_on with
    | empty =>
      intro T hQ hT hdisj
      simp
    | @insert a Q ha ih =>
      intro T hQP hTP hdisj
      have haP : a ∈ P := hQP (Finset.mem_insert_self _ _)
      have hQP' : Q ⊆ P := (Finset.subset_insert a Q).trans hQP
      have haT : a ∉ T := (Finset.disjoint_insert_left.mp hdisj).1
      have hQT : Disjoint Q T := (Finset.disjoint_insert_left.mp hdisj).2
      have hQT' : Disjoint Q (insert a T) :=
        Finset.disjoint_insert_right.mpr ⟨ha, hQT⟩
      have hTP' : insert a T ⊆ P := Finset.insert_subset haP hTP
      have hrec := ih (insert a T) hQP' hTP' hQT'
      have hprodT := hg T hTP
      have hprodQ := hf Q hQP'
      let A : ℂ := ∏ b ∈ T, g b
      let F : ℂ := ∏ b ∈ Q, f b
      let G : ℂ := ∏ b ∈ Q, g b
      have hfirst : ‖(A * F) * (f a - g a)‖ ≤
          (Bf * Bg) * ‖f a - g a‖ := by
        rw [norm_mul, norm_mul]
        have hAF : ‖A‖ * ‖F‖ ≤ Bf * Bg := by
          have h := mul_le_mul hprodT hprodQ (norm_nonneg _) hBg
          dsimp [A, F]
          nlinarith
        exact mul_le_mul_of_nonneg_right hAF (norm_nonneg _)
      have hrec' : ‖(A * g a) * (F - G)‖ ≤
          (Bf * Bg) * ∑ b ∈ Q, ‖f b - g b‖ := by
        rw [Finset.prod_insert haT] at hrec
        simpa only [A, F, G, mul_comm (g a)] using hrec
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
      change ‖A * (f a * F - g a * G)‖ ≤
        (Bf * Bg) * (‖f a - g a‖ + ∑ b ∈ Q, ‖f b - g b‖)
      have heq : A * (f a * F - g a * G) =
          (A * F) * (f a - g a) + (A * g a) * (F - G) := by ring
      rw [heq, mul_add]
      exact (norm_add_le _ _).trans (add_le_add hfirst hrec')
  have h := haux P ∅ Subset.rfl (Finset.empty_subset P) (Finset.disjoint_empty_right P)
  simpa using h

#print axioms norm_prod_sub_prod_le
end GPY.ProductVariation
