import Submission.Peak
import Submission.QuotientBase

/-! # From the binary peaks to an eventual lower bound

After division by `n * Quotient.d0 k n`, the peak bound tends to one from below.
A power law makes the normalized count equivalent to a positive constant times
`n ^ (α - 3/2)`. Thus it either has a finite limit (which the peaks bound below)
or tends to infinity. -/

namespace E713.Power
open Filter Asymptotics SimpleGraph Gate
open scoped Topology
noncomputable section

private def density (k n : ℕ) : ℝ :=
  2 * (extremalNumber n (graph k) : ℝ) / ((n : ℝ) * Quotient.d0 k n)

private theorem r_pos {k : ℕ} (hk : 100 ≤ k) : 0 < r k := by
  have : 0 < k := by omega
  unfold r
  positivity

/-- At a peak of order `N = r * 4^j`, the target degree is exactly `r * 2^j`. -/
private theorem density_at_peak {k j : ℕ} (hk : 100 ≤ k) (hj : 4 ≤ j) :
    1 - ((2 : ℝ) ^ j)⁻¹ ≤ density k (r k * 4 ^ j) := by
  let N := r k * 4 ^ j
  have hr := r_pos hk
  have hN : 0 < N := Nat.mul_pos hr (pow_pos (by decide) _)
  have hd : Quotient.d0 k N = (r k : ℝ) * 2 ^ j := by
    dsimp only [N, Quotient.d0]
    push_cast
    rw [show (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 by rw [sq, ← mul_pow]; norm_num,
      show (r k : ℝ) * ((r k : ℝ) * ((2 : ℝ) ^ j) ^ 2) = ((r k : ℝ) * 2 ^ j) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have bound : N * (2 ^ j - 1) * r k ≤ 2 * extremalNumber N (graph k) := peak_bound hk hj
  have bound' : (N : ℝ) * ((2 : ℝ) ^ j - 1) * r k ≤ 2 * (extremalNumber N (graph k) : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_sub (Nat.one_le_two_pow : 1 ≤ 2 ^ j), Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr bound
  change 1 - ((2 : ℝ) ^ j)⁻¹ ≤ 2 * (extremalNumber N (graph k) : ℝ) / ((N : ℝ) * Quotient.d0 k N)
  rw [hd, le_div_iff₀ (by positivity)]
  calc
    _ = (N : ℝ) * ((2 : ℝ) ^ j - 1) * r k := by field_simp
    _ ≤ _ := bound'

private theorem one_le_density_limit {k : ℕ} (hk : 100 ≤ k) {L : ℝ}
    (hL : Tendsto (density k) atTop (𝓝 L)) : 1 ≤ L := by
  have indices : Tendsto (fun j : ℕ => r k * 4 ^ j) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (4 : ℕ))).const_mul_atTop' (r_pos hk)
  have loss : Tendsto (fun j : ℕ => ((2 : ℝ) ^ j)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).inv_tendsto_atTop
  have lower : Tendsto (fun j : ℕ => 1 - ((2 : ℝ) ^ j)⁻¹) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub loss
  apply le_of_tendsto_of_tendsto lower (hL.comp indices)
  filter_upwards [eventually_ge_atTop 4] with j hj
  exact density_at_peak hk hj

private theorem density_equiv {k : ℕ} {c α : ℝ}
    (hpower : IsEquivalent atTop (fun n : ℕ => (extremalNumber n (graph k) : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ α)) :
    IsEquivalent atTop (density k) (fun n : ℕ => (2 * c / Real.sqrt (r k)) * (n : ℝ) ^ (α - 3/2)) := by
  apply (((IsEquivalent.refl (u := fun _ : ℕ => (2 : ℝ))).mul hpower).div
    (IsEquivalent.refl (u := fun n : ℕ => (n : ℝ) * Quotient.d0 k n))).congr_right
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have den : (n : ℝ) * Quotient.d0 k n = Real.sqrt (r k) * (n : ℝ) ^ (3/2 : ℝ) := by
    rw [Quotient.d0, Real.sqrt_mul (Nat.cast_nonneg _) _,
      show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hn', Real.rpow_one, ← Real.sqrt_eq_rpow]
    ring
  change 2 * (c * (n : ℝ) ^ α) / ((n : ℝ) * Quotient.d0 k n) = _
  rw [den, Real.rpow_sub hn']
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- A power law for a fixed capacity gate propagates its binary peak lower bound
(asymptotically, with arbitrary relative loss) to all sufficiently large orders. -/
theorem eventually_lower (k : ℕ) (hk : 100 ≤ k) {c α : ℝ} (hc : 0 < c)
    (hpower : Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n (Gate.graph k) : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ α)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1 - ε) * (n : ℝ) * Quotient.d0 k n ≤ 2 * (extremalNumber n (Gate.graph k) : ℝ) := by
  let A := 2 * c / Real.sqrt (r k)
  have hr := r_pos hk
  have hA : 0 < A := by dsimp only [A]; positivity
  have hequiv : IsEquivalent atTop (density k) (fun n : ℕ => A * (n : ℝ) ^ (α - 3/2)) :=
    density_equiv hpower
  intro ε hε
  suffices h : ∀ᶠ n : ℕ in atTop, 1 - ε ≤ density k n by
    filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with n hle hn
    have pos : 0 < (n : ℝ) * Quotient.d0 k n := by unfold Quotient.d0; positivity
    simpa only [mul_assoc] using (le_div_iff₀ pos).mp hle
  rcases lt_trichotomy α (3/2 : ℝ) with hlt | heq | hgt
  · have hp : Tendsto (fun n : ℕ => (n : ℝ) ^ (α - 3/2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_sub] using
        (tendsto_rpow_neg_atTop (sub_pos.mpr hlt)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hzero : Tendsto (density k) atTop (𝓝 0) := hequiv.symm.tendsto_nhds (by
      simpa only [mul_zero] using hp.const_mul A)
    have := one_le_density_limit hk hzero
    norm_num at this
  · have hlim : Tendsto (density k) atTop (𝓝 A) := hequiv.symm.tendsto_nhds (by
      simpa only [heq, sub_self, Real.rpow_zero, mul_one] using (tendsto_const_nhds (x := A)))
    have hA₁ := one_le_density_limit hk hlim
    exact (hlim.eventually_const_lt (show 1 - ε < A by linarith)).mono fun _ h => h.le
  · have hp : Tendsto (fun n : ℕ => (n : ℝ) ^ (α - 3/2)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr hgt)).comp tendsto_natCast_atTop_atTop
    exact (hequiv.symm.tendsto_atTop (hp.const_mul_atTop hA)).eventually_ge_atTop _

end
end E713.Power
