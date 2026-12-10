import Submission.TableFinite

/-! Upper tails for rows of weights at most two. -/

namespace VDW.TableProof

open Finset
open scoped BigOperators Classical

variable {α : Type} [Fintype α] {p : ℕ} [NeZero p]

/-- For a positive weight, the exceptional table entry contributes at most `p` to the
exponential moment, and all other entries contribute one. For zero weight the mean is one. -/
private lemma upper_coordinate (hp : 2 ≤ p) {d : ℕ} (hd : d ≤ 2) :
    (𝔼 j : Fin p, if flip j = true then Real.exp (Real.log p / 2 * d) else 1) ≤ (2 : ℝ)^d := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
  simp only [flip, decide_eq_true_eq, expect_exception]
  by_cases hz : d = 0
  · simp [hz, hp'.ne']
  have hd' : (d : ℝ) ≤ 2 := by exact_mod_cast hd
  have hq : Real.exp (Real.log p / 2 * d) ≤ p := calc
    _ ≤ Real.exp (Real.log p) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hl (sub_nonneg.mpr hd')]
    _ = _ := Real.exp_log hp'
  calc
    _ ≤ 2 := (div_le_iff₀ hp').2 (by linarith)
    _ = (2 : ℝ)^1 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

private lemma upper_moment (hp : 2 ≤ p) {k : ℕ} (w : α → ℕ)
    (ht : total w ≤ k) (hw : ∀ x, w x ≤ 2) :
    (𝔼 a : α → Fin p, Real.exp (Real.log p / 2 * hits w (fun x ↦ flip (a x)) true)) ≤
      (2 : ℝ)^k := by
  rw [expect_exp_hits w (fun _ j ↦ flip j) true]
  calc
    _ ≤ ∏ x, (2 : ℝ)^(w x) := by
      apply prod_le_prod
      · intro x _
        apply expect_nonneg
        intro j _
        split <;> positivity
      · exact fun x _ ↦ upper_coordinate hp (hw x)
    _ = (2 : ℝ)^(total w) := prod_pow_eq_pow_sum univ w 2
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) ht

/-- Markov's inequality at exponent `log p / 2` gives the upper-row failure bound. -/
lemma upper_loss (hp : 2 ≤ p) {k : ℕ} (budget : ℕ) (w : α → ℕ)
    (ht : total w ≤ k) (hw : ∀ x, w x ≤ 2) :
    (𝔼 a : α → Fin p, loss (hits w (fun x ↦ flip (a x)) true ≤ budget)) ≤
      (2 : ℝ)^k * Real.exp (-(budget : ℝ) * Real.log p / 2) := by
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
  let H (a : α → Fin p) := hits w (fun x ↦ flip (a x)) true
  calc
    _ ≤ Real.exp (-(budget : ℝ) * Real.log p / 2) * (𝔼 a, Real.exp (Real.log p / 2 * H a)) := by
      apply loss_le_exp_mean
      intro a ha
      change ¬ H a ≤ budget at ha
      have hh : (budget : ℝ) ≤ H a := by exact_mod_cast (lt_of_not_ge ha).le
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) hl]
    _ ≤ Real.exp (-(budget : ℝ) * Real.log p / 2) * (2 : ℝ)^k :=
      mul_le_mul_of_nonneg_left (upper_moment hp w ht hw) (Real.exp_nonneg _)
    _ = _ := mul_comm _ _

end VDW.TableProof
