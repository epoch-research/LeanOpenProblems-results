import Submission.Periods

/-! Elementary rules for the interval mean and the centered mask. -/

noncomputable section
namespace ET
open Finset

lemma avg_congr {X : ℕ} {f g : ℕ → ℝ} (h : ∀ n ∈ Ioc 0 X, f n = g n) : avg X f = avg X g := by
  unfold avg
  rw [sum_congr rfl h]

lemma avg_mono {X : ℕ} {f g : ℕ → ℝ} (h : ∀ n ∈ Ioc 0 X, f n ≤ g n) : avg X f ≤ avg X g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

lemma avg_nonneg {X : ℕ} {f : ℕ → ℝ} (h : ∀ n, 0 ≤ f n) : 0 ≤ avg X f :=
  div_nonneg (sum_nonneg fun n _ ↦ h n) (by positivity)

lemma avg_const {X : ℕ} (h : 0 < X) (c : ℝ) : avg X (fun _ ↦ c) = c := by
  rw [avg, sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero, mul_div_cancel_left₀]
  positivity

lemma avg_add (X : ℕ) (f g : ℕ → ℝ) :
    avg X (fun x ↦ f x + g x) = avg X f + avg X g := by
  rw [avg, avg, avg, sum_add_distrib, add_div]

lemma avg_sub (X : ℕ) (f g : ℕ → ℝ) :
    avg X (fun x ↦ f x - g x) = avg X f - avg X g := by
  rw [avg, avg, avg, sum_sub_distrib, sub_div]

lemma avg_mul (X : ℕ) (f : ℕ → ℝ) (c : ℝ) :
    avg X (fun x ↦ f x * c) = avg X f * c := by
  rw [avg, avg, ← sum_mul, div_mul_eq_mul_div]

lemma mul_avg (X : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    avg X (fun x ↦ c * f x) = c * avg X f := by
  rw [avg, avg, ← mul_sum, mul_div_assoc]

lemma avg_div (X : ℕ) (f : ℕ → ℝ) (c : ℝ) :
    avg X (fun x ↦ f x / c) = avg X f / c := by
  simp only [div_eq_mul_inv, avg_mul]

lemma avg_sum {ι : Type*} (X : ℕ) (s : Finset ι) (f : ι → ℕ → ℝ) :
    avg X (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, avg X (f i) := by
  simp only [avg, ← sum_div]
  rw [sum_comm]

lemma abs_avg_le (X : ℕ) (f : ℕ → ℝ) : |avg X f| ≤ avg X fun x ↦ |f x| := by
  rw [avg, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)

lemma mark_periodic (p : ℕ) : Function.Periodic (mark p) p := by
  intro n
  simp [mark]

lemma mark_add_mod (p x n : ℕ) : mark p (x + n%p) = mark p (x+n) := by
  exact ((mark_periodic p).const_add x).map_mod_nat n

end ET
