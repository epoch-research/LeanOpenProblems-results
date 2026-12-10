import Submission.R970.DirtyCount6
import Submission.R970.DivisorCount6

/-!
# Dirty-prefix count and scalar deletion margin

All thresholds are in the original real height `H`, before the choice of
prefixes, labels, dictionary or dyad. The only arithmetic count is f398's
`badPrefixes_card_le`, with its divisor hypothesis supplied by f416.
-/

namespace Erdos970.MeshDirty15

open Filter Real DirtyCount6

/-- A fixed polylog can use an arbitrarily small constant times a positive power. -/
private theorem eventually_polylog_le (r s k : ℝ) (hs : 0 < s) (hk : 0 < k) :
    ∀ᶠ H : ℝ in atTop, (log H)^r ≤ k * H^s := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop r hs).bound hk, eventually_ge_atTop (1 : ℝ)]
    with H h hH
  change ‖(log H)^r‖ ≤ k * ‖H^s‖ at h
  rwa [Real.norm_of_nonneg (rpow_nonneg (log_nonneg hH) r),
    Real.norm_of_nonneg (rpow_nonneg (zero_le_one.trans hH) s)] at h

/-- For any fixed real exponent `C`, a polylogarithmic dictionary of cubic
height has at most `H^0.01` dirty prefixes for cutoff `H^(1/1000)`. No bound
on the sizes of the positive prefixes or the integer labels is needed. -/
theorem eventually_badPrefixes_card_le (C : ℝ) :
    ∀ᶠ H : ℝ in atTop, ∀ (M : Finset ℕ) (dict : Finset ℚ) (r : ℕ → ℤ),
      (∀ m ∈ M, 0 < m) → (dict.card : ℝ) ≤ (log H)^C →
      (∀ B ∈ dict, (B.num.natAbs : ℝ) ≤ H^3 ∧ (B.den : ℝ) ≤ H^3) →
      ((badPrefixes M dict r (H^(1/1000 : ℝ))).card : ℝ) ≤ H^(0.01 : ℝ) := by
  obtain ⟨K, hK, hτ⟩ := Dirty6.divisor_count_le_rpow (ε := 1/1000) (by norm_num)
  filter_upwards [eventually_polylog_le (C*2) (1/1000) K⁻¹ (by norm_num) (inv_pos.mpr hK),
    eventually_ge_atTop (2 : ℝ)] with H hpoly hH₂
  intro M dict r hpos hcard hV
  have hH : 0 < H := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hH₂
  have hL : 0 ≤ log H := log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans hH₂)
  have hdict : (dict.card : ℝ)^2 * K ≤ H^(1/1000 : ℝ) := calc
    _ ≤ ((log H)^C)^2 * K := by gcongr
    _ = (log H)^(C*2) * K := by rw [← rpow_mul_natCast hL C 2]; norm_num
    _ ≤ (K⁻¹ * H^(1/1000 : ℝ)) * K := mul_le_mul_of_nonneg_right hpoly hK.le
    _ = _ := by field_simp
  have hdet : 2 * (H^3)^2 ≤ H^7 := calc
    _ ≤ H * (H^3)^2 := mul_le_mul_of_nonneg_right hH₂ (sq_nonneg _)
    _ = _ := by ring
  refine (badPrefixes_card_le (E := H^(1/1000 : ℝ)) M dict r hpos hV
    (by norm_num) hK.le hτ).trans ?_
  calc
    _ = ((dict.card : ℝ)^2 * K) * (H^(1/1000 : ℝ))^2 * (2*(H^3)^2)^(1/1000 : ℝ) := by ring
    _ ≤ H^(1/1000 : ℝ) * (H^(1/1000 : ℝ))^2 * (H^7)^(1/1000 : ℝ) := by gcongr
    _ = _ := by
      rw [← rpow_mul_natCast hH.le _ 2, ← rpow_natCast_mul hH.le 7,
        ← rpow_add hH, ← rpow_add hH]
      norm_num

/-- The scalar margin for deleting dirty parents. `count` may be the actual
cardinality (cast to `ℝ`) or just its upper bound `H^0.01`. There is no box
structure or arithmetic restriction on the support in this estimate. -/
theorem eventually_dirty_margin (A c δ : ℝ) (hA : 0 < A) (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ H : ℝ in atTop, ∀ {Q X T Mbase count : ℝ},
      (log H)^A ≤ Q → Q ≤ (log H)^(2*A) → X = H/(2*Q) → T ≤ H^(0.44 : ℝ) →
      c * log Q / (log H)^2 ≤ Mbase → 0 ≤ count → count ≤ H^(0.01 : ℝ) →
      count*T/X ≤ δ*Mbase := by
  have grow : Tendsto (fun H : ℝ => (log H)^A) atTop atTop :=
    (tendsto_rpow_atTop hA).comp tendsto_log_atTop
  filter_upwards [grow.eventually_ge_atTop (exp 1), eventually_gt_atTop (1 : ℝ),
    eventually_polylog_le (2*A+2) 0.55 (δ*c/2) (by norm_num) (by positivity)]
    with H hlow hH₁ hpoly
  intro Q X T Mbase count hQlo hQhi hX hT hbase hcount₀ hcount
  subst X
  have hH : 0 < H := zero_lt_one.trans hH₁
  have hL : 0 < log H := log_pos hH₁
  have hQ : 0 < Q := (exp_pos 1).trans_le (hlow.trans hQlo)
  have hlogQ : 1 ≤ log Q := (le_log_iff_exp_le hQ).2 (hlow.trans hQlo)
  have hct : count*T ≤ H^(0.45 : ℝ) := calc
    _ ≤ count * H^(0.44 : ℝ) := mul_le_mul_of_nonneg_left hT hcount₀
    _ ≤ H^(0.01 : ℝ) * H^(0.44 : ℝ) := mul_le_mul_of_nonneg_right hcount (rpow_nonneg hH.le _)
    _ = _ := by rw [← rpow_add hH]; norm_num
  calc
    _ = count*T*(2*Q)/H := div_div_eq_mul_div ..
    _ ≤ δ*c/(log H)^2 := by
      apply (div_le_div_iff₀ hH (sq_pos_of_pos hL)).2
      calc
        _ ≤ H^(0.45 : ℝ) * (2*(log H)^(2*A)) * (log H)^2 := by gcongr
        _ = H^(0.45 : ℝ) * (2*(log H)^(2*A+2)) := by rw [rpow_add hL, rpow_two]; ring
        _ ≤ H^(0.45 : ℝ) * (2*((δ*c/2) * H^(0.55 : ℝ))) := by gcongr
        _ = δ*c*(H^(0.45 : ℝ)*H^(0.55 : ℝ)) := by ring
        _ = δ*c*H := by rw [← rpow_add hH]; norm_num
    _ = δ * (c * 1 / (log H)^2) := by ring
    _ ≤ δ * (c * log Q / (log H)^2) := by gcongr
    _ ≤ δ*Mbase := mul_le_mul_of_nonneg_left hbase hδ.le

end Erdos970.MeshDirty15
