import Submission.AvParts

/-! # Total mass and pointwise bounds for the error at an active modulus -/

open Finset Real
namespace Erdos5.Av

/-- Both bounds on a test are subadditive, with the same cost. -/
private lemma sum_error_bounds {ι : Type*} {D : Finset ℕ} {T : ℕ} (S : Finset ι)
    (f : ι → ℕ → ℝ) (c : ι → ℝ)
    (h : ∀ i, Test D (f i) ∧ (∑ m ∈ range (md D), |f i m|) ≤ c i ∧
      ∀ m, |f i m| * sqrt T ≤ c i) :
    Test D (fun m => ∑ i ∈ S, f i m) ∧
    (∑ m ∈ range (md D), |∑ i ∈ S, f i m|) ≤ ∑ i ∈ S, c i ∧
    ∀ m, |∑ i ∈ S, f i m| * sqrt T ≤ ∑ i ∈ S, c i := by
  refine ⟨⟨Centered.sum S (g := f) (fun i _ => (h i).1.center), ?_⟩, ?_, fun m => ?_⟩
  · exact fun m hm => sum_eq_zero fun i _ => (h i).1.unit m hm
  · refine (sum_le_sum fun m _ => abs_sum_le_sum_abs (fun i => f i m) S).trans ?_
    rw [sum_comm]
    exact sum_le_sum fun i _ => (h i).2.1
  · refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (sqrt_nonneg _)).trans ?_
    rw [sum_mul]
    exact sum_le_sum fun i _ => (h i).2.2 m

theorem error_bounds {k l z : ℕ} {W : ℕ → ℕ} {R T : ℕ} {P D : Finset ℕ} {x : Chart k}
    (hp : Primes P) (hx : ∀ p ∈ P, Marks p k W (x p)) (ht : 0 < T)
    (r s : Levels k l) (j : Fin k) (hd : D.Nonempty) :
    Test D (delta x P z W R T r s j D) ∧
    (∑ m ∈ range (md D), |delta x P z W R T r s j D m|) ≤ expense x P z W R r s j D ∧
    ∀ m, |delta x P z W R T r s j D m| * sqrt T ≤ expense x P z W R r s j D := by
  let S := cut P k R
  let F (a b : Pick k) (m : ℕ) := drift (condM x z W r s j) (difM x z W r s j) P T a b D m
  let B (a b : Pick k) := bill (condM x z W r s j) P a b D
  refine sum_error_bounds (D := D) (T := T) S (fun a m => ∑ b ∈ S, F a b m)
    (fun a => ∑ b ∈ S, B a b) fun a => sum_error_bounds S (F a) (B a) fun b => ?_
  by_cases h : D ⊆ both P a b
  · have hu : Primes (both P a b) := fun p ha => hp p (sub_both P a b ha)
    have hz (p : ℕ) (ha : p ∈ D) := dif_bounds (hu p (h ha))
      (hx p (sub_both P a b (h ha))) z r s j (a p) (b p) (mem_both.mp (h ha)).2
    obtain ⟨htest, hsum, hmax⟩ := time_bounds (C := 4)
      (z := fun p => difM x z W r s j p (a p) (b p)) ht (by norm_num) hu h hd
      (fun p ha => (hz p ha).1) (fun p ha => (hz p ha).2.1)
      (fun p ha => (hz p ha).2.2.1) (fun p ha => (hz p ha).2.2.2)
    have hc : 0 ≤ ∏ p ∈ both P a b \ D, condM x z W r s j p (a p) (b p) := by
      refine prod_nonneg fun p ha => ?_
      have hP := sub_both P a b (mem_sdiff.mp ha).1
      obtain ⟨h₀, h₁⟩ := (cond_bounds (hp p hP) (hx p hP) z r s j).2.1 (a p) (b p)
      exact h₀.trans h₁
    have he : 1 ≤ ∏ p ∈ both P a b \ D, (1 + 1 / sqrt p) :=
      one_le_prod fun p _ => le_add_of_nonneg_right (by positivity)
    simp only [F, B, drift, bill, if_pos h, prod_mul_distrib, abs_mul, abs_of_nonneg hc]
    refine ⟨⟨htest.center.scale _, fun m hm => by rw [htest.unit m hm, mul_zero]⟩, ?_, fun m => ?_⟩
    · rw [← mul_sum, mul_left_comm (4 ^ D.card : ℝ)]
      exact mul_le_mul_of_nonneg_left (hsum.trans (le_mul_of_one_le_right (by positivity) he)) hc
    · rw [mul_assoc, mul_left_comm (4 ^ D.card : ℝ)]
      exact mul_le_mul_of_nonneg_left (hmax m) hc
  · simp only [F, B, drift, bill, if_neg h, abs_zero, sum_const_zero, zero_mul]
    exact ⟨⟨Centered.zero, fun _ _ => rfl⟩, le_rfl, fun _ => le_rfl⟩

end Erdos5.Av
