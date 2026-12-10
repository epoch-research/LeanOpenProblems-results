import Submission.KG3Base

/-! # Unnormalized slice moments for the hole counts -/
namespace K3Flags.Hole
open Finset
noncomputable section
variable {n r : ℕ}

def total (f : Slice n r → ℝ) : ℝ := ∑ A, f A

def moment (f : Slice n r → ℝ) (i : Fin n) : ℝ := ∑ A, f A * inc i A

def rows (s : Finset (Fin n)) (f : Slice n r → ℝ) : ℝ :=
  ∑ A, if A.val ⊆ s then f A else 0

def pairs (s : Finset (Fin n)) (f : Slice n r → Slice n r → ℝ) : ℝ :=
  ∑ A, ∑ B, if A.val ⊆ s ∧ B.val ⊆ s ∧ Disjoint A.val B.val then f A B else 0

lemma rows_univ (f : Slice n r → ℝ) : rows univ f = total f := by simp [rows, total]

lemma rows_off (f : Slice n r → ℝ) (i : Fin n) : rows {i}ᶜ f = total f - moment f i := by
  unfold rows total moment
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun A _ ↦ ?_
  by_cases h : i ∈ A.val <;> simp [h, inc]

lemma total_one : total (fun _ : Slice n r ↦ 1) = (n.choose r : ℝ) := by simp [total]

lemma coef_diff (f : Slice n r → ℝ) (i j : Fin n) : coef f i - coef f j =
    (moment f i - moment f j) / ((n.choose r : ℝ) * rho n r) := by
  simp only [coef, dot, mean, moment, div_eq_mul_inv, mul_inv_rev]
  ring

lemma normalizer_pos (hr : 2 ≤ r) (hn : r < n) : 0 < (n.choose r : ℝ) * rho n r := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hn' : (r:ℝ) < n := by exact_mod_cast hn
  apply mul_pos (by exact_mod_cast Nat.choose_pos hn.le)
  unfold rho
  exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))

lemma gap_sub (f : Slice n r → ℝ) (A : Slice n r) :
    gap f A = f A - massPair f A / p r := by unfold gap massPair; ring

lemma mean_gap_eq (f : Slice n r → ℝ) : mean (gap f) = mean f - mean (massPair f) / p r := by
  simp only [mean, gap_sub, sum_sub_distrib, ← sum_div]
  ring

lemma moment_gap (f : Slice n r → ℝ) (i : Fin n) :
    moment (gap f) i = moment f i - moment (massPair f) i / p r := by
  simp only [moment, gap_sub, sub_mul, div_mul_eq_mul_div, sum_sub_distrib, ← sum_div]

end
end K3Flags.Hole
