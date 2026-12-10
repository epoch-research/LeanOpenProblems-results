import Submission.Proof.EdgeParityMoments

/-! # Elementary spline calibration for the two parity weights

`mass_bounds` is uniform in the real starting length `t ≥ 1` and the width
`h > 0`. Use `s = 1` for the even trial measure and `s = -1` for the odd
one. The finite sum in `mass` ends at exactly `⌊exp (3*h) * t⌋₊`.
-/

namespace Erdos970.Research.Brun.Edge.Parity
open Finset Real
noncomputable section

/-- Third forward difference of the positive-part quadratic, translated so
that the support in the variable `u = log (t/n)` lies to the left of zero. -/
def bump (h u : ℝ) : ℝ :=
  ((max 0 (u + 3*h))^2 - 3*(max 0 (u + 2*h))^2 + 3*(max 0 (u + h))^2 - (max 0 u)^2)/2

theorem continuous_bump (h : ℝ) : Continuous (bump h) := by unfold bump; fun_prop

theorem bump_zero_left {h u : ℝ} (hh : 0 ≤ h) (hu : u ≤ -(3*h)) : bump h u = 0 := by
  unfold bump
  rw [max_eq_left (by linarith : u + 3*h ≤ 0), max_eq_left (by linarith : u + 2*h ≤ 0),
    max_eq_left (by linarith : u + h ≤ 0), max_eq_left (by linarith : u ≤ 0)]
  norm_num

theorem bump_zero_right {h u : ℝ} (hh : 0 ≤ h) (hu : 0 ≤ u) : bump h u = 0 := by
  unfold bump
  rw [max_eq_right (by linarith : 0 ≤ u + 3*h), max_eq_right (by linarith : 0 ≤ u + 2*h),
    max_eq_right (by linarith : 0 ≤ u + h), max_eq_right hu]
  ring

theorem support_bump_subset {h : ℝ} (hh : 0 ≤ h) :
    Function.support (bump h) ⊆ Set.Ioo (-(3*h)) 0 := by
  intro u hu
  exact ⟨lt_of_not_ge (fun hl => hu (bump_zero_left hh hl)),
    lt_of_not_ge (fun hr => hu (bump_zero_right hh hr))⟩

theorem bump_nonneg {h : ℝ} (hh : 0 ≤ h) (u : ℝ) : 0 ≤ bump h u := by
  rcases le_or_gt 0 u with hu | hu
  · rw [bump_zero_right hh hu]
  unfold bump
  rw [max_eq_left hu.le]
  rcases le_or_gt 0 (u + h) with h₁ | h₁
  · rw [max_eq_right h₁, max_eq_right (by linarith : 0 ≤ u + 2*h),
      max_eq_right (by linarith : 0 ≤ u + 3*h)]
    nlinarith only [sq_nonneg u]
  rw [max_eq_left h₁.le]
  rcases le_or_gt 0 (u + 2*h) with h₂ | h₂
  · rw [max_eq_right h₂, max_eq_right (by linarith : 0 ≤ u + 3*h)]
    nlinarith only [sq_nonneg h, mul_nonneg h₂ (neg_nonneg.mpr h₁.le)]
  rw [max_eq_left h₂.le]
  nlinarith only [sq_nonneg (max 0 (u + 3*h))]

/-- Third forward difference at log height `u`, with step `h`. -/
def thirdDiff (h : ℝ) (f : ℝ → ℝ) (u : ℝ) := f (u + 3*h) - 3*f (u + 2*h) + 3*f (u + h) - f u

private def clippedQuad (v : ℝ) := (max 0 v)^2/2

private lemma moment_two_padded (a : ℕ → ℝ) {u U : ℝ} (hU : u ≤ U) :
    moment a 2 u = ∑ n ∈ upTo U, a n / n * clippedQuad (u - log n) := by
  calc
    _ = ∑ n ∈ upTo u, a n / n * clippedQuad (u - log n) := by
      refine sum_congr rfl fun n hn => ?_
      simp [clippedQuad, max_eq_right (sub_nonneg.mpr (mem_upTo.mp hn).2)]
    _ = _ := by
      apply sum_subset (fun n hn => mem_upTo.mpr ⟨(mem_upTo.mp hn).1, (mem_upTo.mp hn).2.trans hU⟩)
      intro n hn hnu
      have h : u < log n := lt_of_not_ge fun h => hnu (mem_upTo.mpr ⟨(mem_upTo.mp hn).1, h⟩)
      simp [clippedQuad, max_eq_left (sub_nonpos.mpr h.le)]

/-- All four moments are padded out to the largest cutoff before differencing. -/
theorem sum_bump_eq_thirdDiff (a : ℕ → ℝ) {h : ℝ} (hh : 0 ≤ h) (u : ℝ) :
    ∑ n ∈ upTo (u + 3*h), a n / n * bump h (u - log n) = thirdDiff h (moment a 2) u := by
  unfold thirdDiff
  rw [moment_two_padded a (le_refl (u + 3*h)), moment_two_padded a (by linarith : u + 2*h ≤ u + 3*h),
    moment_two_padded a (by linarith : u + h ≤ u + 3*h), moment_two_padded a (by linarith : u ≤ u + 3*h)]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  simp only [bump, clippedQuad, show ∀ k : ℝ, u + k - log n = u - log n + k by intro; ring]
  ring

private lemma thirdDiff_error {f g : ℝ → ℝ} {K h u : ℝ} (hK : ∀ v, 0 ≤ v → |f v - g v| ≤ K)
    (hh : 0 ≤ h) (hu : 0 ≤ u) : |thirdDiff h f u - thirdDiff h g u| ≤ 8*K := by
  have h₀ := abs_le.mp (hK u hu)
  have h₁ := abs_le.mp (hK (u + h) (by positivity))
  have h₂ := abs_le.mp (hK (u + 2*h) (by positivity))
  have h₃ := abs_le.mp (hK (u + 3*h) (by positivity))
  unfold thirdDiff
  rw [abs_le]
  constructor <;> linarith only [h₀.1, h₀.2, h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

theorem thirdDiff_H_two {h u : ℝ} (hh : 0 ≤ h) (hu : 0 ≤ u) :
    |thirdDiff h (H 2) u - h^3| ≤ 16 := by
  have hc : thirdDiff h harmonicCubic u = h^3 := by unfold thirdDiff harmonicCubic; ring
  simpa only [hc, show (8 : ℝ)*2 = 16 by norm_num] using thirdDiff_error (fun _ hv => H_two_error hv) hh hu

theorem thirdDiff_L_two {h u : ℝ} (hh : 0 ≤ h) (hu : 0 ≤ u) :
    |thirdDiff h (L 2) u| ≤ 8 * secondBudget := by
  have hc : thirdDiff h (fun v => C1*v) u = 0 := by unfold thirdDiff; ring
  simpa only [hc, sub_zero] using thirdDiff_error (fun _ hv => L_two_error hv) hh hu

/-- The unsigned trial weight. -/
def trialWeight (h t : ℝ) (n : ℕ) := t / h^3 * bump h (log (t / n)) / n

theorem trialWeight_nonneg {h t : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ trialWeight h t n :=
  div_nonneg (mul_nonneg (div_nonneg ht (pow_nonneg hh _)) (bump_nonneg hh _)) n.cast_nonneg

theorem trialWeight_zero_below {h t : ℝ} {n : ℕ} (hh : 0 ≤ h) (hnt : (n : ℝ) ≤ t) :
    trialWeight h t n = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [trialWeight]
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hl := log_nonneg ((one_le_div hnR).mpr hnt)
  simp [trialWeight, bump_zero_right hh hl]

theorem trialWeight_zero_above {h t : ℝ} {n : ℕ} (hh : 0 ≤ h) (ht : 0 < t)
    (htn : exp (3*h) * t ≤ n) : trialWeight h t n = 0 := by
  have hep := mul_pos (exp_pos (3*h)) ht
  have hnR := hep.trans_le htn
  have hl := log_le_log hep htn
  rw [log_mul (exp_pos _).ne' ht.ne', log_exp] at hl
  rw [trialWeight, log_div ht.ne' hnR.ne', bump_zero_left hh (by linarith)]
  simp

/-- Take `s=1` or `s=-1` for the two parity measures. -/
def parityWeight (s h t : ℝ) (n : ℕ) := trialWeight h t n * (1 + s * lam n)

theorem parityWeight_nonneg {s h t : ℝ} (hs : |s| ≤ 1) (hh : 0 ≤ h) (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ parityWeight s h t n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [parityWeight, trialWeight]
  have h : |s * lam n| ≤ 1 := by simpa only [abs_mul, abs_lam hn, mul_one] using hs
  exact mul_nonneg (trialWeight_nonneg hh ht n) (by linarith only [(abs_le.mp h).1])

/-- Dividing out an arbitrary conductor preserves the trial shape and twists
its sign by the conductor's Liouville value (no coprimality condition). -/
theorem parityWeight_mul (s h t : ℝ) (d n : ℕ) :
    parityWeight s h t (d*n) = parityWeight (s * lam d) h (t/d) n := by
  simp only [parityWeight, trialWeight, Nat.cast_mul, div_mul_eq_div_div, lam_mul, mul_assoc]
  ring

/-- Exact finite mass, not an infinite sum or a rounded approximation to it. -/
def mass (s h t : ℝ) := ∑ n ∈ Ioc 0 ⌊exp (3*h) * t⌋₊, parityWeight s h t n

/-- No tail is discarded by the finite endpoint in `mass`. -/
theorem tsum_parityWeight_eq_mass (s : ℝ) {h t : ℝ} (hh : 0 ≤ h) (ht : 0 < t) :
    (∑' n, parityWeight s h t n) = mass s h t := by
  apply tsum_eq_sum
  intro n hn
  rcases eq_or_ne n 0 with rfl | h0
  · simp [parityWeight, trialWeight]
  have hlt : ⌊exp (3*h) * t⌋₊ < n := lt_of_not_ge fun hc => hn (mem_Ioc.mpr ⟨Nat.pos_of_ne_zero h0, hc⟩)
  have htn := (Nat.floor_lt (mul_pos (exp_pos _) ht).le).mp hlt
  simp [parityWeight, trialWeight_zero_above hh ht htn.le]

theorem mass_identity (s : ℝ) {h t : ℝ} (hh : 0 ≤ h) (ht : 0 < t) :
    mass s h t = t / h^3 * (thirdDiff h (H 2) (log t) + s * thirdDiff h (L 2) (log t)) := by
  let a := fun n : ℕ => 1 + s * lam n
  have hcut : upTo (log t + 3*h) = Ioc 0 ⌊exp (3*h) * t⌋₊ := by rw [upTo, exp_add, exp_log ht, mul_comm]
  have hm (v : ℝ) : moment a 2 v = H 2 v + s * L 2 v := by
    simp only [H, L, moment, a, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  calc
    _ = t / h^3 * ∑ n ∈ upTo (log t + 3*h), a n / n * bump h (log t - log n) := by
      rw [hcut, mul_sum]
      refine sum_congr rfl fun n hn => ?_
      rw [parityWeight, trialWeight, log_div ht.ne' (Nat.cast_ne_zero.mpr (mem_Ioc.mp hn).1.ne')]
      dsimp [a]; ring
    _ = _ := by rw [sum_bump_eq_thirdDiff a hh]; simp only [thirdDiff, hm]; ring

/-- One absolute constant, independent of width, starting length, and sign. -/
def massBudget : ℝ := 16 + 8 * secondBudget

theorem massBudget_pos : 0 < massBudget := by
  have h := (abs_nonneg _).trans (L_two_error (u := 0) le_rfl)
  unfold massBudget
  linarith

theorem mass_error {s h t : ℝ} (hs : |s| ≤ 1) (hh : 0 < h) (ht : 1 ≤ t) :
    |mass s h t - t| ≤ t / h^3 * massBudget := by
  have ht0 := zero_lt_one.trans_le ht
  have hu := log_nonneg ht
  have hH := thirdDiff_H_two hh.le hu
  have hL := thirdDiff_L_two hh.le hu
  have hS : |s * thirdDiff h (L 2) (log t)| ≤ 8 * secondBudget := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans (by simpa using hL)
  rw [mass_identity s hh.le ht0]
  have hrep (x y : ℝ) : t/h^3 * (x + y) - t = t/h^3 * ((x - h^3) + y) := by field_simp; ring
  rw [hrep, abs_mul, abs_of_nonneg (div_nonneg ht0.le (pow_nonneg hh.le _))]
  exact mul_le_mul_of_nonneg_left ((abs_add_le ..).trans (add_le_add hH hS)) (by positivity)

theorem mass_relative_error {s h t : ℝ} (hs : |s| ≤ 1) (hh : 0 < h) (ht : 1 ≤ t) :
    |mass s h t / t - 1| ≤ massBudget / h^3 := by
  have ht0 := zero_lt_one.trans_le ht
  have hrep (x : ℝ) : x/t - 1 = (x-t)/t := by field_simp
  rw [hrep, abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
  exact (mass_error hs hh ht).trans_eq (by ring)

/-- Uniform two-sided calibration, valid in particular for each `1 ± λ` mass. -/
theorem mass_bounds {s h t : ℝ} (hs : |s| ≤ 1) (hh : 0 < h) (ht : 1 ≤ t) :
    t * (1 - massBudget / h^3) ≤ mass s h t ∧ mass s h t ≤ t * (1 + massBudget / h^3) := by
  have he := abs_le.mp (mass_error hs hh ht)
  simp only [div_eq_mul_inv] at he ⊢
  constructor <;> linarith only [he.1, he.2]

/-- The two sign choices share one calibration constant. -/
theorem both_parity_mass_bounds {h t : ℝ} (hh : 0 < h) (ht : 1 ≤ t) :
    (t * (1 - massBudget / h^3) ≤ mass 1 h t ∧ mass 1 h t ≤ t * (1 + massBudget / h^3)) ∧
    (t * (1 - massBudget / h^3) ≤ mass (-1) h t ∧ mass (-1) h t ≤ t * (1 + massBudget / h^3)) :=
  ⟨mass_bounds (by norm_num) hh ht, mass_bounds (by norm_num) hh ht⟩

end
end Erdos970.Research.Brun.Edge.Parity
