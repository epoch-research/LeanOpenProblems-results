import Submission.Common

/-!
# Logarithmic circle points and finite Fourier estimates

We use the chord distance on the circle. On an interval of ratio at most eight the
map `n ↦ exp(i log n)` separates the integers on the scale of the reciprocal length.
We also record the finite Gram matrix expansion and two geometric-sum estimates.
-/

noncomputable section
namespace ET.LF
open Finset Real
open scoped ComplexConjugate

/-- The point associated with `n` on the logarithmic circle. -/
def pt (n : ℕ) : ℂ := wave (log n)

@[simp] lemma norm_pt (n : ℕ) : ‖pt n‖ = 1 := norm_wave _

lemma chi_pt (t : ℤ) (n : ℕ) : chi t n = pt n ^ t := chi_eq_zpow t n

private lemma sep_aux {M x y : ℝ} (hM : 0 < M) (hy : M ≤ y) (hyx : y ≤ x)
    (hx : x ≤ 8*M) : x - y ≤ 16*M * ‖wave (log x) - wave (log y)‖ := by
  have hy₀ := hM.trans_le hy
  have hx₀ := hy₀.trans_le hyx
  have hlog : 0 ≤ log x - log y := sub_nonneg.mpr (log_le_log hy₀ hyx)
  have hlog' : log x - log y ≤ 3 := by
    rw [← log_div hx₀.ne' hy₀.ne']
    refine (log_le_log (div_pos hx₀ hy₀) (show x/y ≤ 2^3 from ?_)).trans ?_
    · rw [div_le_iff₀ hy₀]; linarith
    · rw [log_pow]; norm_num; linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hθ := Complex.angle_le_mul_norm_sub (norm_wave (log x)) (norm_wave (log y))
  have hm : log x - log y ∈ Set.Ioc (-π) (-π + 2 * π) := by
    constructor <;> linarith [pi_gt_three]
  unfold wave at hθ ⊢
  rw [Complex.angle_exp_exp, (toIocMod_eq_self _).mpr hm, abs_of_nonneg hlog] at hθ
  have h := log_le_sub_one_of_pos (div_pos hy₀ hx₀)
  rw [log_div hy₀.ne' hx₀.ne', le_sub_iff_add_le, le_div_iff₀ hx₀] at h
  calc
    x - y ≤ x * (log x - log y) := by linarith
    _ ≤ (8*M) * (2 * ‖Complex.exp (log x * Complex.I) - Complex.exp (log y * Complex.I)‖) :=
      mul_le_mul hx (hθ.trans (mul_le_mul_of_nonneg_right (by linarith [pi_lt_four])
        (norm_nonneg _))) hlog (by positivity)
    _ = _ := by ring

/-- No wrapping around the circle can spoil the logarithmic separation. -/
lemma sep {M : ℝ} (hM : 0 < M) {m n : ℕ} (hm : M ≤ (m:ℝ) ∧ (m:ℝ) ≤ 8*M)
    (hn : M ≤ (n:ℝ) ∧ (n:ℝ) ≤ 8*M) :
    |(m:ℝ) - n| ≤ 16*M * ‖pt m - pt n‖ := by
  rcases le_total (n:ℝ) (m:ℝ) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact sep_aux hM hn.1 h hm.2
  · rw [abs_sub_comm, norm_sub_rev, abs_of_nonneg (sub_nonneg.mpr h)]
    exact sep_aux hM hm.1 h hn.2

/-- A geometric sum without a normalization factor. -/
def geom (H : ℕ) (z : ℂ) := ∑ i ∈ range H, z^i

lemma geom_bound (H : ℕ) {z : ℂ} (hz : ‖z‖ = 1) : ‖geom H z‖ ≤ H :=
  (norm_sum_le _ _).trans (by simp [norm_pow, hz])

lemma geom_decay (H : ℕ) {z : ℂ} (hz : ‖z‖ = 1) : ‖z - 1‖ * ‖geom H z‖ ≤ 2 := by
  rw [← norm_mul, geom, mul_geom_sum]
  exact (norm_sub_le _ _).trans (by simp [norm_pow, hz]; norm_num)

lemma unit_sub_pow {z : ℂ} (hz : ‖z‖ = 1) (a b : ℕ) :
    z ^ ((a:ℤ) - b) = z^a * conj (z^b) := by
  have hz₀ : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; exact zero_lt_one)
  rw [zpow_sub₀ hz₀, zpow_natCast, zpow_natCast, div_eq_mul_inv,
    Complex.inv_eq_conj (by rw [norm_pow, hz, one_pow])]

lemma geom_sq (H : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ((‖geom H z‖^2 : ℝ) : ℂ) = ∑ i ∈ range H, ∑ j ∈ range H, z ^ ((i:ℤ) - j) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', geom, map_sum, sum_mul_sum]
  simp_rw [unit_sub_pow hz]

variable {ι κ : Type*}

/-- The Gram matrix of the columns of a finite matrix. -/
def gram (r : Finset ι) (A : ι → κ → ℂ) (m n : κ) := ∑ i ∈ r, A i m * conj (A i n)

lemma gram_norm_symm (r : Finset ι) (A : ι → κ → ℂ) (m n : κ) :
    ‖gram r A m n‖ = ‖gram r A n m‖ := by
  rw [← Complex.norm_conj (gram r A m n)]
  simp [gram, map_sum, mul_comm]

lemma gram_expand (r : Finset ι) (s : Finset κ) (A : ι → κ → ℂ) (f : κ → ℂ) :
    ((∑ i ∈ r, ‖∑ n ∈ s, f n * A i n‖^2 : ℝ) : ℂ) =
      ∑ m ∈ s, ∑ n ∈ s, f m * conj (f n) * gram r A m n := by
  simp_rw [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj', map_sum,
    sum_mul_sum, map_mul]
  rw [sum_comm]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [gram, mul_sum]
  exact sum_congr rfl fun i _ ↦ by ring

/-- A sum along a finite injection can be bounded by the sum over the target. -/
lemma sum_inj_le [DecidableEq κ] {s : Finset ι} {r : Finset κ} {F : κ → ℝ}
    (hF : ∀ b, 0 ≤ F b) (u : ι → κ) (hu : ∀ a ∈ s, u a ∈ r)
    (hi : Set.InjOn u s) : (∑ a ∈ s, F (u a)) ≤ ∑ b ∈ r, F b := by
  rw [← sum_image hi]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hu) fun b _ _ ↦ hF b

end ET.LF
