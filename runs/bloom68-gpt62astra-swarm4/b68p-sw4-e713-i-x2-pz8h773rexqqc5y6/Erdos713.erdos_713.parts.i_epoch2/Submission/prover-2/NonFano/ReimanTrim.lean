import Submission.NonFano.ReimanInput
import Submission.NonFano.RTCap

/-! # Trimming a near-extremal graph sequence

The ordered codegree second moment gives `degreeVariance / n² → 0`. Instead of
isolating vertices above a moving threshold, we cap their degrees individually
at `⌈√n⌉`. The number of removed edges is bounded by the sum of the positive
degree deviations, which is `o(n √n)` by Cauchy–Schwarz.
-/

namespace NonFano.Reiman
open Filter
open scoped Topology
noncomputable section

private theorem normalize_variance_bound (m e x : ℝ) (hm : 0 < m) :
    (2*m^2 + x + e - 2*Real.sqrt m*e) / m^2 =
      2 + x/m^2 + (e/(m*Real.sqrt m))*(Real.sqrt m)⁻¹ - 2*(e/(m*Real.sqrt m)) := by
  set s := Real.sqrt m
  have heq : s^2 = m := Real.sq_sqrt hm.le
  have hs : 0 < s := Real.sqrt_pos_of_pos hm
  rw [← heq]
  field_simp

private theorem normalized_trim_lower {m g r z : ℝ} (hm : 0 < m) (hz : 0 ≤ z)
    (h : g - r ≤ Real.sqrt m * Real.sqrt z) :
    2*g/(m*Real.sqrt m) - 2*Real.sqrt (z/m^2) ≤ 2*r/(m*Real.sqrt m) := by
  rw [Real.sqrt_div hz, Real.sqrt_sq hm.le]
  have hs := Real.sqrt_pos_of_pos hm
  field_simp
  linarith only [h]

variable (n : ℕ → ℕ) (Q : ∀ t, SimpleGraph (Fin (n t))) (hn : Tendsto n atTop atTop)
include hn

private theorem tendsto_recip_sqrt :
    Tendsto (fun t => (Real.sqrt (n t))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp <| Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)

theorem tendsto_ceil_sqrt_ratio :
    Tendsto (fun t => (⌈Real.sqrt (n t)⌉₊ : ℝ) / Real.sqrt (n t)) atTop (𝓝 1) := by
  have hu : Tendsto (fun t => 1 + (Real.sqrt (n t))⁻¹) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_recip_sqrt n hn).const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hn.eventually_gt_atTop 0] with t ht
    have hs := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr ht : 0 < (n t : ℝ))
    exact (one_le_div hs).2 (Nat.le_ceil _)
  · filter_upwards [hn.eventually_gt_atTop 0] with t ht
    have hs := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr ht : 0 < (n t : ℝ))
    calc
      _ ≤ (Real.sqrt (n t) + 1) / Real.sqrt (n t) :=
        div_le_div_of_nonneg_right (Nat.ceil_lt_add_one hs.le).le hs.le
      _ = _ := by rw [add_div, div_self hs.ne', one_div]

variable (hdeg : Tendsto (fun t => 2 * (edgeCount (Q t) : ℝ) / scale (n t)) atTop (𝓝 1))
  (hex : Tendsto (fun t => (extra (Q t) : ℝ) / (n t : ℝ)^2) atTop (𝓝 0))
include hdeg hex

/-- The degree variance around `√n` is negligible on the `n²` scale. -/
theorem tendsto_degreeVariance :
    Tendsto (fun t => degreeVariance (Q t) / (n t : ℝ)^2) atTop (𝓝 0) := by
  let a (t : ℕ) := 2 * (edgeCount (Q t) : ℝ) / scale (n t)
  let x (t : ℕ) := (extra (Q t) : ℝ) / (n t : ℝ)^2
  have hu : Tendsto (fun t => 2 + x t + a t * (Real.sqrt (n t))⁻¹ - 2 * a t) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero, mul_one, sub_self] using
      ((hex.const_add 2).add (hdeg.mul (tendsto_recip_sqrt n hn))).sub (hdeg.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall fun t => div_nonneg (degreeVariance_nonneg (Q t)) (sq_nonneg _)) ?_
  filter_upwards [hn.eventually_gt_atTop 0] with t ht
  exact (div_le_div_of_nonneg_right (degreeVariance_le (Q t)) (sq_nonneg _)).trans_eq
    (normalize_variance_bound (n t) _ _ (Nat.cast_pos.mpr ht))

open scoped Classical in
/-- Stronger explicit-cap form: degrees are bounded by `⌈√(n t)⌉` for *every* `t`. -/
theorem exists_trim_ceil : ∃ R : ∀ t, SimpleGraph (Fin (n t)),
    (∀ t, R t ≤ Q t) ∧ (∀ t v, (R t).degree v ≤ ⌈Real.sqrt (n t)⌉₊) ∧
    Tendsto (fun t => 2 * (edgeCount (R t) : ℝ) / scale (n t)) atTop (𝓝 1) ∧
    Tendsto (fun t => (extra (R t) : ℝ) / (n t : ℝ)^2) atTop (𝓝 0) := by
  choose R hRG hcap hL using fun t => exists_sqrt_cap (Q t)
  refine ⟨R,hRG,hcap,?_,?_⟩
  · have hv := (tendsto_degreeVariance n Q hn hdeg hex).sqrt
    have hlo : Tendsto (fun t => 2 * (edgeCount (Q t) : ℝ) / scale (n t) -
        2 * Real.sqrt (degreeVariance (Q t) / (n t : ℝ)^2)) atTop (𝓝 1) := by
      simpa only [Real.sqrt_zero, mul_zero, sub_zero] using hdeg.sub (hv.const_mul 2)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hdeg
    · filter_upwards [hn.eventually_gt_atTop 0] with t ht
      exact normalized_trim_lower (Nat.cast_pos.mpr ht) (degreeVariance_nonneg (Q t)) (hL t)
    · refine .of_forall fun t => ?_
      exact div_le_div_of_nonneg_right (by gcongr; exact_mod_cast edgeCount_mono (hRG t))
        (by unfold scale; positivity)
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hex
    · intro t; positivity
    · intro t
      exact div_le_div_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 (extra_mono (hRG t))) (sq_nonneg _)

open scoped Classical in
/-- A spanning subgraph sequence with asymptotically optimal degree cap,
normalized edge count, and vanishing ordered off-diagonal codegree excess. -/
theorem exists_trim : ∃ (R : ∀ t, SimpleGraph (Fin (n t))) (d : ℕ → ℕ),
    (∀ t, R t ≤ Q t) ∧
    Tendsto (fun t => (d t : ℝ) / Real.sqrt (n t)) atTop (𝓝 1) ∧
    (∀ t v, (R t).degree v ≤ d t) ∧
    Tendsto (fun t => 2 * (edgeCount (R t) : ℝ) / scale (n t)) atTop (𝓝 1) ∧
    Tendsto (fun t => (extra (R t) : ℝ) / (n t : ℝ)^2) atTop (𝓝 0) := by
  obtain ⟨R,hRG,hcap,hR,hX⟩ := exists_trim_ceil n Q hn hdeg hex
  exact ⟨R,fun t => ⌈Real.sqrt (n t)⌉₊,hRG,tendsto_ceil_sqrt_ratio n hn,hcap,hR,hX⟩

end
end NonFano.Reiman
