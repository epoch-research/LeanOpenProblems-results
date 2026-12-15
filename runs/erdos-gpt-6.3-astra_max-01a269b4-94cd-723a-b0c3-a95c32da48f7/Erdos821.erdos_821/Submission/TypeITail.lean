import Submission.RangeI
import Submission.Rough
import Submission.Diagonal

/-! Error from truncating both sieve weights in a Type I sum. -/
namespace E821.Frame
open Finset Real
variable {a : Frame} {D : Finset ℕ}

private lemma light_delta_bound (hD : a.Stock D) {n : ℕ} (hn : 0 < n-1) :
    |a.delta D n| ≤ 2 * ((a.K:ℝ)^3 * tau (n-1)^2) := by
  rw [delta, two_mul]
  refine (abs_sub ..).trans (add_le_add ?_ ?_)
  · exact a.val_bound D (fun _ => 1)
      (fun _ _ => by rw [abs_one]; exact one_le_pow₀ a.moments.pos) _ hn
  · rw [abs_of_nonneg (a.mass_nn D)]
    exact hD.mass_le.trans ((le_self_pow₀ a.moments.pos (by decide : 3 ≠ 0)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (tau_one_le hn))))

private lemma light_delta_error (hD : a.Stock D) {n : ℕ} (hn : 0 < n-1) :
    |a.delta D n - a.delta' D n| ≤ 2 * ((a.K:ℝ) * tau (n-1)^4 / a.K^100000) := by
  have ht : (a.K:ℝ)^100000 ≤ 2^a.t := by
    refine (pow_le_pow_right₀ a.moments.pos (by decide : 100000 ≤ 200000)).trans ?_
    exact_mod_cast a.kt
  rw [delta, delta', sub_sub_sub_comm, two_mul]
  refine (abs_sub ..).trans (add_le_add ?_ ?_)
  · exact (a.blank_error D hD.good _ hn).trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos a.kr _) ht)
  · exact hD.mass_error.trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right a.kr.le (one_le_pow₀ (tau_one_le hn))) (by positivity))

/-- The two replacements each cost at most a product of fourth powers, which
we separate into eighth moments at `n` and `n-1`. -/
private lemma light_term_error (hD : a.Stock D) (F : ℕ → ℕ → ℝ) (hf : a.Light F)
    (n : ℕ) (hn : 2 ≤ n) :
    |a.mask n * a.light F n * a.delta D n - a.mask' n * a.light F n * a.delta' D n| ≤
      (tau n^8 + tau (n-1)^8) / (a.K:ℝ)^90000 := by
  have hn₀ : 0 < n := by omega
  have hn₁ : 0 < n-1 := by omega
  have hx : 0 < tau n := zero_lt_one.trans_le (tau_one_le hn₀)
  have hy : 0 < tau (n-1) := zero_lt_one.trans_le (tau_one_le hn₁)
  have hk := a.kr
  have ht : (a.K:ℝ)^200000 ≤ 2^a.t := by exact_mod_cast a.kt
  have hl := a.light_bound F hf n hn₀
  let T := tau n^4 * tau (n-1)^4 / (a.K:ℝ)^90000
  calc
    _ = |(a.mask n - a.mask' n) * a.light F n * a.delta D n +
        a.mask' n * a.light F n * (a.delta D n - a.delta' D n)| := congrArg abs (by ring)
    _ ≤ T + T := by
      refine (abs_add_le ..).trans (add_le_add ?_ ?_) <;> rw [abs_mul, abs_mul]
      · grw [a.mask_error n hn₀, hl, light_delta_bound hD hn₁]
        unfold T
        grow [a.k2, ht, tau_one_le hn₁]
      · grw [a.mask'_bound n hn₀, hl, light_delta_error hD hn₁]
        unfold T
        grow [a.k2, tau_one_le hn₀]
    _ ≤ _ := by
      unfold T
      rw [← add_div, ← two_mul, ← mul_assoc, show 8 = 4*2 by rfl, pow_mul, pow_mul]
      exact div_le_div_of_nonneg_right (two_mul_le_add_sq ..) (by positivity)

/-- Uniform error of the truncated Type I sum on subintervals of the zone. -/
theorem light_error (hD : a.Stock D) (F : ℕ → ℕ → ℝ) (hf : a.Light F) (u v : ℕ)
    (hu : a.X/16 ≤ u) (hv : v ≤ a.X) :
    |a.lightSum D F u v - a.lightApprox D F u v| ≤ (a.X:ℝ)/a.K^2000 := by
  have hs : Ico u v ⊆ a.zone := Ico_subset_Ico hu hv
  have hm (k : ℕ) (hk : k ≤ 1) :
      (∑ n ∈ Ico u v, tau (n-k)^8) ≤ (a.X:ℝ) * a.K := by
    have him : (Ico u v).image (· - k) ⊆ Icc 1 a.X := by
      intro m hm
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
      have hl := a.zone_low (hs hn)
      have hh := a.zone_x (hs hn)
      rw [mem_Icc]
      omega
    have hb {n : ℕ} (hn : n ∈ Ico u v) : k ≤ n :=
      hk.trans (le_trans (by decide) (a.zone_low (hs hn)))
    refine le_trans ?_ (a.moments.sum a.X a.x8 8 (by decide))
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg him fun _ _ _ => pow_nonneg (tau_nonneg _) _)
    rw [sum_image (fun _ hx _ hy he => (tsub_left_inj (hb hx) (hb hy)).mp he)]
  rw [lightSum, lightApprox, ← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ Ico u v, (tau n^8 + tau (n-1)^8) / (a.K:ℝ)^90000 :=
      (abs_sum_le_sum_abs ..).trans (sum_le_sum fun n hn =>
        light_term_error hD F hf n (a.zone_low (hs hn)))
    _ ≤ 2 * ((a.X:ℝ) * a.K) / (a.K:ℝ)^90000 := by
      rw [← sum_div, sum_add_distrib, two_mul]
      exact div_le_div_of_nonneg_right (add_le_add (hm 0 (by decide)) (hm 1 le_rfl)) (by positivity)
    _ ≤ _ := by
      have hk := a.kr
      have hx := a.xpos
      grow [a.k2]

end E821.Frame
