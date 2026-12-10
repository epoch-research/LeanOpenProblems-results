import Submission.Curve
import Submission.Signs

/-! # Averaging graph representation counts over one label sum

With an arithmetic progression of curvature labels, the discrepancy for a
fixed ordinary label sum is precisely a character times the signed
coefficient of the label word. -/

namespace Erdos66.LabelMean

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Ordered pairs of labels with the indicated integer sum. -/
def fiber (T h : ℕ) : Finset (ℕ × ℕ) :=
  ((range T) ×ˢ (range T)).filter (fun p ↦ p.1+p.2=h)

lemma full_as_fiber (σ : ℕ → ℤ) (T h : ℕ) :
    Signs.full σ T h = ∑ p ∈ fiber T h, σ p.1*σ p.2 := by
  rw [fiber, sum_filter, sum_product]
  rfl

/-- The exact mean formula for a fixed integer label sum `h`. `s` is the
corresponding sum of curvatures in `F`. -/
theorem fiber_mean (hF : ringChar F ≠ 2) {T h : ℕ} (a : ℕ → F) (σ : ℕ → ℤ) (s u v : F)
    (hzero : ∀ i < T, a i ≠ 0) (hχ : ∀ i < T, quadraticChar F (a i) = σ i)
    (hsum : ∀ i < T, ∀ j < T, i+j=h → a i+a j=s) (hs : s ≠ 0) :
    (∑ p ∈ fiber T h, (Aux.curveCount (a p.1) (a p.2) u v : ℤ)) =
      (fiber T h).card + Signs.full σ T h * quadraticChar F (s*v-u^2) := by
  rw [full_as_fiber, sum_mul]
  calc
    _ = ∑ p ∈ fiber T h, (1 + (σ p.1 * σ p.2) * quadraticChar F (s*v-u^2)) := by
      apply sum_congr rfl
      rintro ⟨i,j⟩ hp
      have h := mem_filter.mp hp
      obtain ⟨hi, hj⟩ := mem_product.mp h.1
      have hi' := mem_range.mp hi
      have hj' := mem_range.mp hj
      have hs' := hsum _ hi' _ hj' h.2
      dsimp only
      rw [Aux.curveCount_eq hF (hzero i hi') (hzero j hj') (hs' ▸ hs), hs', hχ _ hi', hχ _ hj']
    _ = _ := by rw [sum_add_distrib]; simp

lemma fiber_mean_err (hF : ringChar F ≠ 2) {T h : ℕ} (a : ℕ → F) (σ : ℕ → ℤ) (s u v : F)
    (hzero : ∀ i < T, a i ≠ 0) (hχ : ∀ i < T, quadraticChar F (a i) = σ i)
    (hsum : ∀ i < T, ∀ j < T, i+j=h → a i+a j=s) (hs : s ≠ 0) :
    |(∑ p ∈ fiber T h, (Aux.curveCount (a p.1) (a p.2) u v : ℤ)) - (fiber T h).card| ≤
      |Signs.full σ T h| := by
  rw [fiber_mean hF a σ s u v hzero hχ hsum hs]
  by_cases hz : s*v-u^2 = 0
  · rw [hz, MulChar.map_zero]; simp
  · rcases quadraticChar_dichotomy hz with h|h <;> rw [h] <;> simp

end Erdos66.LabelMean
