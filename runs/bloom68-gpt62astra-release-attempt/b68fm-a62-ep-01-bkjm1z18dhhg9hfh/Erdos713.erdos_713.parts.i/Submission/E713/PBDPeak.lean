import Submission.E713.PBDPaths
import Submission.E713.PBDScale

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! At the peak the degree Cauchy–Schwarz lower bound spends the entire
three-per-pair budget, up to `o(n²)`. -/
noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Erdos713Partial.Prism.PBD

private lemma normalized_deficit {n e m b h : ℝ} (hn : 0 < n)
    (cs : (2*e)^2 ≤ n*(m+2*e)) (short : b+m ≤ 3*n^2+h) :
    b/n^2 ≤ 3+h/n^2+2*e/n^2-(2*(e/n^(3/2 : ℝ)))^2 := by
  have hr : (n^(3/2 : ℝ))^2 = n^3 := by rw [← Real.rpow_mul_natCast hn.le]; norm_num
  rw [← mul_div_assoc (2:ℝ) e, div_pow, hr]
  have hcs : (2*e)^2/n^3 ≤ (m+2*e)/n^2 := by
    apply (div_le_div_iff₀ (pow_pos hn _) (pow_pos hn _)).mpr
    exact (mul_le_mul_of_nonneg_right cs (sq_nonneg n)).trans_eq (by ring)
  have hsum := div_le_div_of_nonneg_right short (sq_nonneg n)
  rw [add_div, add_div (3*n^2), mul_div_cancel_right₀ _ (pow_ne_zero 2 hn.ne')] at hsum
  rw [add_div] at hcs
  linarith only [hsum,hcs]

/-- The bad-pair rate is controlled by the full two-path deficit. This
includes diagonal pairs; no nonemptiness of the first few hosts is needed. -/
theorem typical (hs : Hosts) (hp : AtPeak hs)
    (hH : Tendsto (fun i ↦ (highMass (hs.G i) : ℝ) / (hs.n i : ℝ)^2) atTop (𝓝 0)) :
    UA (fun i (p : Fin (hs.n i) × Fin (hs.n i)) ↦ p.1 ≠ p.2 ∧ code (hs.G i) p = 3) := by
  have he : Tendsto (fun i ↦ (hs.edges i : ℝ) / (hs.n i : ℝ)^(3/2 : ℝ)) atTop (𝓝 (Real.sqrt 3 / 2)) := hp
  have hsmall : Tendsto (fun i ↦ 2*(hs.edges i : ℝ) / (hs.n i : ℝ)^2) atTop (𝓝 0) := by
    have h := (he.mul (power_over_square hs (r := 3/2) (by norm_num))).const_mul 2
    rw [mul_zero,mul_zero] at h
    apply h.congr'
    filter_upwards [hs.grows.eventually_gt_atTop 0] with i hi
    rw [div_mul_div_cancel₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hi : 0 < (hs.n i : ℝ)) _).ne', mul_div_assoc]
  have hpeak := (he.const_mul 2).pow 2
  rw [show (2*(Real.sqrt 3/2))^2 = 3 by rw [show 2*(Real.sqrt 3/2) = Real.sqrt 3 by ring, Real.sq_sqrt (by norm_num)]] at hpeak
  apply UA.of_rate_le (by simpa only [add_zero, sub_self] using
    ((((tendsto_const_nhds (x := (3:ℝ))).add hH).add hsmall).sub hpeak))
  filter_upwards [hs.grows.eventually_gt_atTop 0] with i hi
  simp only [rate, Nat.card_prod, Nat.card_fin, ← sq, Nat.cast_pow]
  apply normalized_deficit (m := (mass (hs.G i) (pairs (Fin (hs.n i))) : ℝ)) (Nat.cast_pos.mpr hi)
  · have hc := degree_cs (hs.G i); rw [Nat.card_fin] at hc
    dsimp only [Hosts.edges]; exact_mod_cast hc
  · have hd := deficit (hs.G i); rw [Nat.card_fin] at hd
    exact_mod_cast hd

end Erdos713Partial.Prism.PBD
