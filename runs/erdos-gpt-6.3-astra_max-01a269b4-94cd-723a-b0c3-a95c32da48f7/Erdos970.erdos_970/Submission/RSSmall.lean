import Submission.Base
import Submission.RSmallDef
import Submission.PrEst
import Submission.RSSmallSum

/-!
# Rational columns: the small-height case

Compare the switched upper bound with the contribution of each exceptional
prime. On multiplying the weighted sum by `log z`, the upper bound is
`0.72 * R * y`, whereas each exceptional prime costs at least
`0.79 * y * log R` since `r ≤ 2*R` and `log z ≥ 0.82 * log y`.
-/

set_option autoImplicit false
noncomputable section
namespace E970.RatCol
open Real Finset Filter

namespace Small

variable {C z V r : ℕ} {R y : ℝ} {a U : ℤ}

/-- Even the largest prime in the block costs at least this much.
We round `1.95 * 0.82 / 2` down to `0.79`. -/
private lemma exceptional_contribution (hR : 1 < R) (p : Params C R y z U V)
    (hr : r ∈ block R) (he : exceptional R y z a U V r) :
    log R * (0.79*y) ≤ log r * col (R*y) a r z * log z := by
  obtain ⟨_, hr₁, hr₂⟩ := mem_pr.mp hr
  have hR0 := zero_lt_one.trans hR
  have hy := zero_lt_one.trans p.hy
  have hratio : y / 2 ≤ R*y/r := by
    rw [le_div_iff₀ (hR0.trans hr₁)]
    linarith only [mul_le_mul_of_nonneg_right hr₂ hy.le]
  have he' := (div_lt_iff₀ (log_pos p.hy)).mp he.2
  have hc0 : 0 ≤ col (R*y) a r z := by unfold col; positivity
  have hc : 0.79*y ≤ col (R*y) a r z * log z := by
    linarith only [hy, hratio, he', mul_le_mul_of_nonneg_left p.hzlo hc0]
  rw [mul_assoc]
  exact mul_le_mul (log_le_log hR0 hr₁.le) hc (by positivity) (log_nonneg (hR.le.trans hr₁.le))

/-- The lower block count gives enough slack: `0.95 * 0.99 * 0.79 > 0.72`. -/
private lemma proportion (hR : 1 < R) (hb : 0.99 * R ≤ ((block R).card:ℝ) * log R)
    (p : Params C R y z U V)
    (hu : (∑ r ∈ (block R).filter (exceptional R y z a U V), log r * col (R*y) a r z) * log z ≤
      0.72*(R*y)) :
    (((block R).filter (exceptional R y z a U V)).card:ℝ) ≤ 0.95 * (block R).card := by
  let S := (block R).filter (exceptional R y z a U V)
  have hy := zero_lt_one.trans p.hy
  have hL := log_pos hR
  apply le_of_mul_le_mul_right _ (show 0 < log R * (0.79*y) by positivity)
  calc
    _ = ∑ _r ∈ S, log R * (0.79*y) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (∑ r ∈ S, log r * col (R*y) a r z) * log z := by
      rw [sum_mul]
      refine sum_le_sum fun r hr ↦ ?_
      obtain ⟨hr, he⟩ := mem_filter.mp hr
      exact exceptional_contribution hR p hr he
    _ ≤ 0.72*(R*y) := hu
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right hb hy.le, mul_pos (zero_lt_one.trans hR) hy]

end Small

/-- The cofactor switch and the mixed width estimate rule out more than
95 percent exceptional primes in the small-height range. -/
theorem small_case (hw : WeightedWidth) (hi : SmallInner) (hs : Switching) : SmallCase := by
  intro C
  obtain ⟨Zw, hwz⟩ := eventually_atTop.mp hw
  obtain ⟨Zi, hiR⟩ := hi C (C*1000)
  filter_upwards [eventually_ge_atTop (2:ℝ), blocks, hiR,
    Small.eventually_sizes C (max Zw Zi)] with R hR hb hi' hsize
  intro y z a U V p hV hU
  obtain ⟨hz, hl⟩ := hsize y z U V p
  obtain ⟨hzy, hv⟩ := Small.scales p hV
  have hR1 : 1 < R := by linarith
  have hR0 := zero_lt_one.trans hR1
  have hL := log_pos hR1
  have hwidth := hwz z ((le_max_left _ _).trans hz)
  have hinner := hi' z V ((le_max_right _ _).trans hz) (hzy.trans p.hhi) p.hv hv
  have hsum := Small.switched hs a hR1 p hwidth hinner (by positivity) (by positivity)
  exact Small.proportion hR1 hb.1 p
    (hsum.trans (Small.numerical_bound hR hb.2 p hV hU hzy hl))

end E970.RatCol
