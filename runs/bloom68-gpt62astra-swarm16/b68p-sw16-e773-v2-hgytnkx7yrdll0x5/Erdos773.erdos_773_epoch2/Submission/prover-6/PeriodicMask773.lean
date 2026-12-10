import Submission.Bias
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Finite Fourier cutoff on an odd cycle

On the entire signed box `[-K,K]`, reduction mod `2*K+1` introduces no aliases.
We normalize the *forward* DFT by the period and use positive radian frequencies
for synthesis. The two intervals forming the punctured window need not be short.
-/

namespace Erdos773.ChirpWindow
open Finset
noncomputable section

/-- The odd period for the box of radius `K` (including `K=0`). -/
abbrev period (K : ℕ) := 2*K + 1

/-- The symmetric representatives of the odd cycle are precisely `[-K,K]`. -/
theorem centered_cast {K : ℕ} {x : ℤ} (hx : x ∈ Bias.box K) :
    (x : ZMod (period K)).valMinAbs = x := by
  rw [ZMod.valMinAbs_spec]
  obtain ⟨hl, hu⟩ := Bias.mem_box.mp hx
  exact ⟨rfl, by dsimp [period]; omega, by dsimp [period]; omega⟩

theorem centered_mem (K : ℕ) (r : ZMod (period K)) : r.valMinAbs ∈ Bias.box K := by
  rcases r.valMinAbs_mem_Ioc with ⟨h₁,h₂⟩
  simp only [period, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h₁ h₂
  rw [Bias.mem_box]; omega

/-- Sum on the odd cycle by pairing positive roots with their negatives. -/
theorem sum_pairs {M : Type*} [AddCommMonoid M] (K : ℕ) (f : ZMod (period K) → M) :
    ∑ r, f r = f 0 + ∑ j ∈ range K, (f (↑(j+1)) + f (- ↑(j+1))) := by
  calc
    _ = ∑ x ∈ Bias.box K, f (x : ZMod (period K)) := by
      refine sum_nbij' ZMod.valMinAbs Int.cast (fun r _ ↦ centered_mem K r)
        (fun _ _ ↦ mem_univ _) (fun r _ ↦ ZMod.coe_valMinAbs r)
        (fun _ hx ↦ centered_cast hx) (fun r _ ↦ ?_)
      rw [ZMod.coe_valMinAbs]
    _ = _ := by
      rw [Bias.sum_box]; congr 1
      simpa [Bias.rootInt] using Fin.sum_univ_eq_sum_range
        (fun j : ℕ ↦ f (↑(j+1)) + f (- ↑(j+1))) K

/-- The actual (complex-valued, 0 or 1) punctured interval on the finite group. -/
def mask (N K : ℕ) (r : ZMod (period K)) : ℂ :=
  if 0 < r.valMinAbs.natAbs ∧ r.valMinAbs.natAbs ≤ N then 1 else 0

theorem mask_on_box {N K : ℕ} {x : ℤ} (hx : x ∈ Bias.box K) :
    mask N K x = if 0 < x.natAbs ∧ x.natAbs ≤ N then 1 else 0 := by
  rw [mask, centered_cast hx]

@[simp] theorem mask_neg (N K : ℕ) (r : ZMod (period K)) : mask N K (-r) = mask N K r := by
  simp [mask]

/-- Normalized coefficients; the synthesis character has the positive sign. -/
def maskCoeff (N K : ℕ) (k : ZMod (period K)) : ℂ :=
  ZMod.dft (mask N K) k / (period K : ℕ)

theorem mask_fourier (N K : ℕ) (r : ZMod (period K)) :
    ∑ k, maskCoeff N K k * ZMod.stdAddChar (k*r) = mask N K r := by
  have h := congrFun (ZMod.dft.symm_apply_apply (mask N K)) r
  rw [ZMod.invDFT_apply] at h
  simpa only [smul_eq_mul, mul_sum, maskCoeff, div_eq_mul_inv, mul_left_comm, mul_assoc,
    mul_comm] using h

/-- A radian frequency representative: the factor `2π` comes from the finite
character, *not* from `Bias.phase`. -/
def freq {K : ℕ} (k : ZMod (period K)) : ℝ := 2 * Real.pi * k.valMinAbs / (period K : ℕ)

theorem char_int {K : ℕ} (k : ZMod (period K)) (x : ℤ) :
    ZMod.stdAddChar (k * (x : ZMod (period K))) = Bias.phase (freq k * x) := by
  rw [← ZMod.coe_valMinAbs k, ← Int.cast_mul, ZMod.stdAddChar_coe, ZMod.coe_valMinAbs]
  unfold Bias.phase freq
  push_cast
  congr 1
  ring

/-- Integer evaluation, at every integer (with the window repeated periodically). -/
theorem mask_expansion (N K : ℕ) (x : ℤ) :
    ∑ k, maskCoeff N K k * Bias.phase (freq k * x) = mask N K x := by
  simpa only [char_int] using mask_fourier N K (x : ZMod (period K))

/-- A complete turn is `2π` radians. On centered frequencies the chord is bounded
below by four times the distance to the nearest integer (Jordan's inequality). -/
private theorem phase_chord {u : ℝ} (hu : |u| ≤ 1/2) :
    4 * |u| ≤ ‖Bias.phase (2*Real.pi*u) - 1‖ := by
  rw [Bias.phase, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2*Real.pi*u / 2 = Real.pi*u by ring, Real.norm_eq_abs, abs_mul, abs_of_pos (show (0:ℝ)<2 by norm_num)]
  have h := Real.mul_abs_le_abs_sin (x := Real.pi*u) (by
    rw [abs_mul, abs_of_pos Real.pi_pos]; linarith [mul_le_mul_of_nonneg_left hu Real.pi_pos.le])
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at h
  linarith

theorem char_chord {K : ℕ} (k : ZMod (period K)) :
    4 * (k.valMinAbs.natAbs : ℝ) ≤ (period K : ℕ) * ‖ZMod.stdAddChar k - 1‖ := by
  let p : ℝ := (period K : ℕ)
  let u : ℝ := k.valMinAbs / p
  have hp : 0 < p := by dsimp [p, period]; positivity
  have ha : |(k.valMinAbs : ℝ)| = (k.valMinAbs.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have habs : |u| = (k.valMinAbs.natAbs : ℝ) / p := by
    dsimp only [u]; rw [abs_div, abs_of_pos hp, ha]
  have hnat := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp k.natAbs_valMinAbs_le
  have hr : (k.valMinAbs.natAbs : ℝ) * 2 ≤ p := by dsimp only [p]; exact_mod_cast hnat
  have h := phase_chord (u := u) (by rw [habs, div_le_iff₀ hp]; linarith)
  have hz : ZMod.stdAddChar k = Bias.phase (2*Real.pi*u) := by
    simpa [freq, u, p, mul_div_assoc] using char_int k 1
  rw [habs, ← hz, ← mul_div_assoc, div_le_iff₀ hp, mul_comm _ p] at h
  exact h

/-- Sum of a character over `1,...,N` (the reflected interval uses `-k`). -/
private def run {K : ℕ} (N : ℕ) (k : ZMod (period K)) : ℂ :=
  ∑ j ∈ range N, ZMod.stdAddChar k ^ (j+1)

private theorem run_bound {K : ℕ} (N : ℕ) {k : ZMod (period K)} (hk : k ≠ 0) :
    ‖run N k‖ ≤ (period K : ℕ) / (2 * (k.valMinAbs.natAbs : ℝ)) := by
  have hd : 0 < (k.valMinAbs.natAbs : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (by simpa using hk : k.valMinAbs.natAbs ≠ 0)
  have h : ‖run N k‖ * ‖ZMod.stdAddChar k - 1‖ ≤ 2 := by
    rw [run]
    simp_rw [pow_succ, ← sum_mul, norm_mul, AddChar.norm_apply, mul_one]
    rw [← norm_mul, geom_sum_mul]
    have H := norm_sub_le ((ZMod.stdAddChar k)^N) (1 : ℂ)
    norm_num [norm_pow] at H
    exact H
  have h₁ := mul_le_mul_of_nonneg_right (char_chord k) (norm_nonneg (run N k))
  have h₂ := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (period K) : (0:ℝ) ≤ _)
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [h₁, h₂]

private theorem mask_pos_index {N K j : ℕ} (hj : j < K) :
    mask N K (↑(j+1)) = if j < N then 1 else 0 := by
  have hx : ((j+1:ℕ):ℤ) ∈ Bias.box K := by rw [Bias.mem_box]; omega
  simpa only [Int.cast_natCast, Int.natAbs_natCast, Nat.zero_lt_succ, true_and,
    Nat.succ_le_iff] using (mask_on_box (N := N) hx)

private theorem dft_mask {N K : ℕ} (hn : N ≤ K) (k : ZMod (period K)) :
    ZMod.dft (mask N K) k = run N (-k) + run N k := by
  let T (j : ℕ) := ZMod.stdAddChar (-k)^(j+1) + ZMod.stdAddChar k^(j+1)
  have hc (j : ℕ) (r : ZMod (period K)) :
      ZMod.stdAddChar ((j : ZMod (period K))*r) = ZMod.stdAddChar r ^ j := by rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  calc
    _ = ∑ j ∈ range K, if j < N then T j else 0 := by
      rw [ZMod.dft_apply, sum_pairs]
      have hz : mask N K 0 = 0 := by simp [mask]
      simp only [hz, smul_eq_mul, mul_zero, zero_add]
      refine sum_congr rfl fun j hj ↦ ?_
      rw [mask_neg, mask_pos_index (mem_range.mp hj)]
      by_cases h : j < N <;> simp only [h, if_true, if_false, mul_zero, mul_one, add_zero]
      rw [neg_mul, neg_neg, ← mul_neg, hc, hc]
    _ = ∑ j ∈ range N, T j := by
      rw [← sum_filter]; congr 1; ext j; simp; omega
    _ = _ := sum_add_distrib

/-- Uniform pointwise envelope on *both* Fourier semicircles. -/
theorem norm_maskCoeff_le_inv {N K : ℕ} (hn : N ≤ K) {k : ZMod (period K)} (hk : k ≠ 0) :
    ‖maskCoeff N K k‖ ≤ (k.valMinAbs.natAbs : ℝ)⁻¹ := by
  rw [maskCoeff, dft_mask hn, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  refine (norm_add_le _ _).trans ?_
  have h₁ := run_bound N (neg_ne_zero.mpr hk)
  rw [ZMod.natAbs_valMinAbs_neg] at h₁
  have h₂ := run_bound N hk
  calc
    _ ≤ _ := add_le_add h₁ h₂
    _ = _ := by ring

theorem norm_maskCoeff_zero_le {N K : ℕ} (hn : N ≤ K) : ‖maskCoeff N K 0‖ ≤ 1 := by
  rw [maskCoeff, dft_mask hn, neg_zero,
    show run N (0 : ZMod (period K)) = (N:ℂ) by simp [run], ← Nat.cast_add,
    norm_div, Complex.norm_natCast, Complex.norm_natCast, div_le_one (by positivity)]
  exact_mod_cast (show N+N ≤ period K by dsimp [period]; omega)


/-- Majorant for every punctured interval, independent of its radius. -/
def envelope {K : ℕ} (k : ZMod (period K)) : ℝ :=
  if k = 0 then 1 else (k.valMinAbs.natAbs : ℝ)⁻¹

theorem norm_maskCoeff_le {N K : ℕ} (hn : N ≤ K) (k : ZMod (period K)) :
    ‖maskCoeff N K k‖ ≤ envelope k := by
  by_cases hk : k = 0
  · simpa [envelope, hk] using norm_maskCoeff_zero_le hn
  · simpa [envelope, hk] using norm_maskCoeff_le_inv hn hk

theorem sum_envelope (K : ℕ) : ∑ k : ZMod (period K), envelope k = 1 + 2 * (harmonic K : ℝ) := by
  have he (j : ℕ) (hj : j < K) :
      envelope (↑(j+1) : ZMod (period K)) = ((j+1 : ℕ) : ℝ)⁻¹ := by
    have hv : (↑(j+1) : ZMod (period K)).valMinAbs.natAbs = j+1 := by
      rw [ZMod.valMinAbs_natCast_of_le_half (by dsimp [period]; omega), Int.natAbs_natCast]
    have hnz : (↑(j+1) : ZMod (period K)) ≠ 0 := by intro h; simp [h] at hv
    rw [envelope, if_neg hnz, hv]
  have hneg (k : ZMod (period K)) : envelope (-k) = envelope k := by simp [envelope]
  rw [sum_pairs]
  simp only [hneg, show envelope (0 : ZMod (period K)) = 1 by simp [envelope],
    sum_add_distrib, two_mul]
  congr 1
  have hs : (∑ j ∈ range K, envelope (↑(j+1) : ZMod (period K))) = (harmonic K : ℝ) := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    exact sum_congr rfl fun j hj ↦ he j (mem_range.mp hj)
  rw [hs]

/-- A bound large enough to include an added singleton (and meaningful at `P=1`). -/
private theorem log_budget (K : ℕ) :
    2 + 2*(harmonic K : ℝ) ≤ 10 * Real.log ((period K : ℝ)+1) := by
  have hH : (harmonic K : ℝ) ≤ 1 + Real.log ((period K : ℝ)+1) := calc
    _ ≤ (harmonic (K+1) : ℝ) := by rw [harmonic_succ, Rat.cast_add]; exact le_add_of_nonneg_right (by positivity)
    _ ≤ 1 + Real.log (K+1 : ℕ) := harmonic_le_one_add_log _
    _ ≤ _ := by
      apply add_le_add_right
      apply Real.log_le_log (by positivity)
      push_cast [period]; linarith [Nat.cast_nonneg (α := ℝ) K]
  have hlog : (1:ℝ)/2 ≤ Real.log ((period K : ℝ)+1) := calc
    _ ≤ Real.log 2 := by
      have H := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
      norm_num at H ⊢; linarith
    _ ≤ _ := Real.log_le_log (by norm_num) (by push_cast [period]; linarith [Nat.cast_nonneg (α := ℝ) K])
  linarith

theorem sum_norm_maskCoeff_le {N K : ℕ} (hn : N ≤ K) :
    ∑ k, ‖maskCoeff N K k‖ ≤ 10 * Real.log ((period K : ℝ)+1) := by
  refine (sum_le_sum fun k _ ↦ norm_maskCoeff_le hn k).trans ?_
  rw [sum_envelope]; linarith only [log_budget K]

/-- Unpunctured interval, for moving row windows. -/
def closedMask (N K : ℕ) (r : ZMod (period K)) : ℂ :=
  if r.valMinAbs.natAbs ≤ N then 1 else 0

def closedCoeff (N K : ℕ) (k : ZMod (period K)) : ℂ := maskCoeff N K k + (period K : ℂ)⁻¹

theorem closed_on_box {N K : ℕ} {x : ℤ} (hx : x ∈ Bias.box K) :
    closedMask N K x = if x.natAbs ≤ N then 1 else 0 := by rw [closedMask, centered_cast hx]

private theorem delta_fourier (K : ℕ) (r : ZMod (period K)) :
    ∑ k, (period K : ℂ)⁻¹ * ZMod.stdAddChar (k*r) = if r = 0 then 1 else 0 := by
  by_cases hr : r = 0
  · subst r
    simp only [mul_zero, AddChar.map_zero_eq_one, mul_one, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul, if_true]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  · have H := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar (period K) hr)
    rw [if_neg hr, ← mul_sum, show (∑ k, ZMod.stdAddChar (k*r)) = 0 by
      simpa only [AddChar.mulShift_apply, mul_comm r] using H, mul_zero]

theorem closed_fourier (N K : ℕ) (r : ZMod (period K)) :
    ∑ k, closedCoeff N K k * ZMod.stdAddChar (k*r) = closedMask N K r := by
  simp only [closedCoeff, add_mul, sum_add_distrib, mask_fourier, delta_fourier]
  by_cases h : r = 0 <;> simp [closedMask, mask, h]

theorem norm_closedCoeff_le {N K : ℕ} (hn : N ≤ K) (k : ZMod (period K)) :
    ‖closedCoeff N K k‖ ≤ envelope k + (period K : ℝ)⁻¹ := by
  rw [closedCoeff]; refine (norm_add_le _ _).trans (add_le_add (norm_maskCoeff_le hn k) ?_)
  rw [norm_inv, Complex.norm_natCast]

theorem sum_closedEnvelope_le (K : ℕ) :
    ∑ k : ZMod (period K), (envelope k + (period K : ℝ)⁻¹) ≤ 10 * Real.log ((period K : ℝ)+1) := by
  rw [sum_add_distrib, sum_envelope, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
    mul_inv_cancel₀ (by positivity)]
  linarith only [log_budget K]

theorem sum_norm_closedCoeff_le {N K : ℕ} (hn : N ≤ K) :
    ∑ k, ‖closedCoeff N K k‖ ≤ 10 * Real.log ((period K : ℝ)+1) :=
  (sum_le_sum fun k _ ↦ norm_closedCoeff_le hn k).trans (sum_closedEnvelope_le K)

/-- Optional turns API with the nonnegative frequency representative `k.val`. -/
theorem char_int_turns {K : ℕ} (k : ZMod (period K)) (x : ℤ) :
    ZMod.stdAddChar (k * (x : ZMod (period K))) =
      (Real.fourierChar ((k.val : ℝ) / (period K : ℕ) * x) : ℂ) := by
  have h : k * (x : ZMod (period K)) = (((k.val : ℤ)*x : ℤ) : ZMod (period K)) := by simp
  rw [h, ZMod.stdAddChar_coe, Real.fourierChar_apply]
  push_cast; congr 1; ring

end
end Erdos773.ChirpWindow
