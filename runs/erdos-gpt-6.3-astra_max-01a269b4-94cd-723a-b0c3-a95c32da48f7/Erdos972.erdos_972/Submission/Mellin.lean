import Submission.PrimeBand
import Submission.PrimeIntervals

/-! A Mellin representation of a smoothed prime-pair count and its energy estimate. -/

noncomputable section
namespace Erdos972.Spectral
open Erdos972.Analytic Finset MeasureTheory
open scoped ComplexConjugate

variable {B T : ℕ} {H C : ℝ}

def poly (B T : ℕ) (t : ℝ) : ℂ :=
  ∑ p ∈ band B T, (w p : ℂ) * osc (t * Real.log p)

def energy (B T : ℕ) (t : ℝ) := ‖poly B T t‖^2

@[fun_prop] lemma continuous_energy (B T : ℕ) : Continuous (energy B T) := by
  unfold energy poly
  fun_prop

lemma energy_nonneg (B T : ℕ) (t : ℝ) : 0 ≤ energy B T t := sq_nonneg _

lemma energy_le (hT : 0 < T) (t : ℝ) : energy B T t ≤ (4*(B:ℝ))^2 := by
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (norm_sum_le _ _).trans (le_trans ?_ (total_weight hT))
  refine sum_le_sum fun p _ => ?_
  rw [norm_mul, norm_osc, mul_one, Complex.norm_of_nonneg (w_nonneg _)]

/-- Positive kernel count centered at the logarithm of the slope. -/
def F (B T : ℕ) (H x : ℝ) :=
  ∑ p ∈ band B T, w p *
    ∑ n ∈ band B T, w n * (H * K (H*(x + Real.log p - Real.log n)))

@[fun_prop] lemma continuous_F (B T : ℕ) (H : ℝ) : Continuous (F B T H) := by
  unfold F
  fun_prop

lemma F_nonneg (B T : ℕ) (hH : 0 ≤ H) (x : ℝ) : 0 ≤ F B T H x :=
  sum_nonneg fun _ _ => mul_nonneg (w_nonneg _) (sum_nonneg fun _ _ =>
    mul_nonneg (w_nonneg _) (mul_nonneg hH (K_nonneg _)))

lemma F_le (hT : 0 < T) (hH : 0 ≤ H) (x : ℝ) : F B T H x ≤ (4*B)^2 * H := by
  let s := ∑ p ∈ band B T, w p
  have hs : 0 ≤ s := sum_nonneg fun _ _ => w_nonneg _
  refine le_trans (b := s^2 * H) ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hs (total_weight hT) _) hH)
  rw [sq, mul_assoc]
  unfold s
  rw [sum_mul, sum_mul]
  exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hH (K_le _))
      (w_nonneg _)) (w_nonneg _)

private lemma phase (t x : ℝ) (p n : ℕ) :
    (((w p:ℂ) * osc (t * Real.log p)) * conj ((w n:ℂ) * osc (t * Real.log n)) *
      osc (t*x)).re = w p * (w n * Real.cos (t*(x+Real.log p-Real.log n))) := by
  have hc (v : ℝ) : conj (osc v) = osc (-v) := by
    simp [osc, ← Complex.exp_conj]
  rw [map_mul, hc, Complex.conj_ofReal]
  rw [show ∀ a b c d e : ℂ, a*b*(c*d)*e = (a*c)*(b*d*e) by intros; ring,
    ← osc_add, ← osc_add, show t*Real.log p + -(t*Real.log n) + t*x =
      t*(x+Real.log p-Real.log n) by ring, ← Complex.ofReal_mul, Complex.re_ofReal_mul,
    osc, Complex.exp_ofReal_mul_I_re, mul_assoc]

lemma phase_sum (B T : ℕ) (t x : ℝ) :
    energy B T t * Real.cos (t*x) = ∑ p ∈ band B T, w p *
      ∑ n ∈ band B T, w n * Real.cos (t*(x + Real.log p - Real.log n)) := by
  have h : (poly B T t * conj (poly B T t) * osc (t*x)).re =
      energy B T t * Real.cos (t*x) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul,
      osc, Complex.exp_ofReal_mul_I_re]; rfl
  rw [← h]
  simp only [poly, map_sum, sum_mul, mul_sum, Complex.re_sum, phase]
  rw [sum_comm]

private lemma scale_K (hH : 0 < H) (u : ℝ) :
    (∫ t in (0:ℝ)..H, (1-t/H) * Real.cos (t*u)) = H * K (H*u) := by
  have h := intervalIntegral.smul_integral_comp_mul_left
    (a := 0) (b := 1) (fun t => (1-t/H) * Real.cos (t*u)) H
  rw [mul_zero, mul_one, smul_eq_mul] at h
  rw [← h, K]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [mul_div_cancel_left₀ _ hH.ne', mul_right_comm H t u]

theorem F_integral (B T : ℕ) (hH : 0 < H) (x : ℝ) :
    F B T H x = ∫ t in (0:ℝ)..H, (1-t/H) * (energy B T t * Real.cos (t*x)) := by
  simp_rw [phase_sum, mul_sum, mul_left_comm (1 - _ / H) (w _)]
  rw [intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun p _ => ?_
    rw [mul_sum, intervalIntegral.integral_finsetSum]
    · refine sum_congr rfl fun n _ => ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, scale_K hH]
    · intros; apply Continuous.intervalIntegrable; fun_prop
  · intros; apply Continuous.intervalIntegrable; fun_prop

private def envelope (j : ℤ) : ℝ := (if j = 0 then 1 else 0) + 6 * (1 / (j:ℝ)^2)

private lemma env_nonneg (j : ℤ) : 0 ≤ envelope j := by
  unfold envelope
  split <;> positivity

private lemma summable_env : Summable envelope := by
  refine Summable.add ?_ ((Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).mul_left 6)
  exact hasSum_ite_eq (0:ℤ) (1:ℝ) |>.summable

private lemma major (u : ℝ) : K u ≤ envelope ⌊u⌋ := by
  unfold envelope
  split
  · exact (K_le _).trans (le_add_of_nonneg_right (by positivity))
  next hj =>
    rw [zero_add, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
    have ht : (⌊u⌋:ℝ)^2 ≤ 2*u^2+2 := by
      nlinarith [sq_nonneg (u-2*(⌊u⌋:ℝ)), Int.floor_le u, Int.lt_floor_add_one u,
        sq_nonneg ((⌊u⌋:ℝ) - 2*u)]
    linarith only [mul_le_mul_of_nonneg_left ht (K_nonneg u), K_identity u,
      Real.neg_one_le_cos u, K_le u]

private lemma K_band (hT : 2 ≤ T) (hB : 0 < B) (hl : 2*B ≤ H) (hu : H ≤ C*T) (y : ℝ) :
    (∑ n ∈ band B T, w n * (H * K (H*(y - Real.log n)))) ≤
      (B+C) * (1 + Real.log H) * ∑' j : ℤ, envelope j := by
  let f (n : ℕ) := ⌊H*(y - Real.log n)⌋
  let s := band B T
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hl
  have hB' : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hC := pos_of_mul_pos_left (hH.trans_le hu) (Nat.cast_nonneg _)
  have hlog := Real.log_nonneg (show 1 ≤ H by linarith)
  have hm : ∀ i ∈ s, f i ∈ s.image f := fun _ hi => mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to hm]
  have ht := summable_env.sum_le_tsum (s.image f) (fun _ _ => env_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hw := cell_weight (filter_subset (fun n => f n = j) s : _ ⊆ band B T) hT hB hl hu (by
    intro m hm n hn
    have hm' := (mem_filter.mp hm).2
    have hn' := (mem_filter.mp hn).2
    have h₁ := Int.floor_le (H*(y-Real.log m))
    have h₂ := Int.lt_floor_add_one (H*(y-Real.log n))
    change ⌊_⌋ = j at hm' hn'
    rw [hm'] at h₁
    rw [hn'] at h₂
    linarith only [h₁,h₂])
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (env_nonneg j))
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun n hn => ?_
  have h : K (H*(y-Real.log n)) ≤ envelope (f n) := major _
  rw [(mem_filter.mp hn).2] at h
  rw [mul_left_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left h (mul_nonneg hH.le (w_nonneg n))

private lemma near_zero (B T : ℕ) (hH : 0 < H) :
    (∫ t in (0:ℝ)..H, energy B T t) ≤ 2 * F B T (2*H) 0 := by
  have h₂ : 0 < 2*H := by positivity
  rw [F_integral B T h₂]
  simp only [mul_zero, Real.cos_zero, mul_one, ← intervalIntegral.integral_const_mul]
  refine le_trans ?_ (intervalIntegral.integral_mono_interval (le_refl 0) hH.le
    (show H ≤ 2*H by linarith) ?_ (by apply Continuous.intervalIntegrable; fun_prop))
  · refine intervalIntegral.integral_mono_on hH.le (continuous_energy B T |>.intervalIntegrable _ _)
      (by apply Continuous.intervalIntegrable; fun_prop) ?_
    intro t ht
    have h : t/(2*H) ≤ 1/2 := by rw [div_le_div_iff₀ h₂ (by norm_num)]; linarith [ht.2]
    linarith only [mul_le_mul_of_nonneg_right h (energy_nonneg B T t)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr
      ((div_le_one h₂).mpr ht.2)) (energy_nonneg B T t))

/-- The constant in the mean-square bound on `B ≤ H ≤ CT`. -/
def E (B : ℕ) (C : ℝ) := 8 * B * (B + 2*C) * ∑' j : ℤ, envelope j

lemma E_nonneg (B : ℕ) (hC : 0 ≤ C) : 0 ≤ E B C :=
  mul_nonneg (by positivity) (tsum_nonneg env_nonneg)

theorem mean_square (hT : 2 ≤ T) (hB : 0 < B) (hl : B ≤ H) (hu : H ≤ C*T) :
    (∫ t in (0:ℝ)..H, energy B T t) ≤ E B C * (1 + Real.log (2*H)) := by
  have hB' : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hH : 0 < H := by linarith
  have hC := pos_of_mul_pos_left (hH.trans_le hu) (Nat.cast_nonneg _)
  have hlog := Real.log_nonneg (show 1 ≤ 2*H by linarith)
  have he : 0 ≤ ∑' j, envelope j := tsum_nonneg env_nonneg
  refine (near_zero B T hH).trans ?_
  have h := K_band (C := 2*C) hT hB (H := 2*H) (by linarith) (by linarith)
  unfold E
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := band B T)
    (fun p _ => mul_le_mul_of_nonneg_left (h (0+Real.log p)) (w_nonneg p))) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← sum_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (total_weight (B := B) (T := T) (by omega)) (by positivity)) (by norm_num : (0:ℝ) ≤ 2)) ?_
  exact le_of_eq (by ring)

end Erdos972.Spectral
