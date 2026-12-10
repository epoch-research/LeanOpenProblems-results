import FormalConjecturesUtil

/-!
# The finite signed Jacobian estimate for the small rational graph

For intervals `I` and `J`, `mulSlice I J t` is the candidate prime segment on the
`P`-axis: `P ∈ I` and `t * P ∈ J`. Its length is real Lebesgue measure (`volume.real`).
In `signed_slice_length_eq_integral` the integration variable is `z = t * P`: exactly
one sign of each eligible positive magnitude contributes, with weight `1 / m`.

`signed_slice_length_lower_Ioc` turns a lower bound for the eligible count on a
subinterval into a lower bound on the sum of lengths. `small_graph_length_lower`
specializes this to the ratios `11/10` and `9/5` by choosing a signed subinterval
after translation. The arithmetic count is a hypothesis, not part of the Jacobian estimate.
-/

namespace Erdos970.MarkedSmall

open MeasureTheory Set

noncomputable section

/-- The actual `P`-set to be measured for the signed slope `t`. -/
def mulSlice (I J : Set ℝ) (t : ℝ) : Set ℝ :=
  I ∩ (fun P : ℝ => t * P) ⁻¹' J

@[simp] theorem mem_mulSlice {I J : Set ℝ} {t P : ℝ} :
    P ∈ mulSlice I J t ↔ P ∈ I ∧ t * P ∈ J := Iff.rfl

theorem measurableSet_mulSlice {I J : Set ℝ} (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (t : ℝ) : MeasurableSet (mulSlice I J t) :=
  hI.inter (hJ.preimage (measurable_const_mul t))

theorem volume_mulSlice_ne_top {I J : Set ℝ} (hI : volume I ≠ ⊤) (t : ℝ) :
    volume (mulSlice I J t) ≠ ⊤ :=
  ne_top_of_le_ne_top hI (measure_mono (fun _ h => h.1))

/-- The magnitudes in `F` eligible for `z` when the positive `P`-window is `[L,H]`. -/
def eligibleAbs (F : Finset ℕ) (L H z : ℝ) : Finset ℕ :=
  F.filter fun m => (m : ℝ) ∈ Icc (|z| / H) (|z| / L)

@[simp] theorem mem_eligibleAbs {F : Finset ℕ} {L H z : ℝ} {m : ℕ} :
    m ∈ eligibleAbs F L H z ↔ m ∈ F ∧ (m : ℝ) ∈ Icc (|z| / H) (|z| / L) :=
  Finset.mem_filter

/-- Solving `z = t * P` in the closed positive `P`-window. The first condition on the
right says that `z` and `t` have the same (nonzero) sign. -/
theorem div_mem_Icc_iff_signed {L H t z : ℝ} (hL : 0 < L) (hH : 0 < H) (ht : t ≠ 0) :
    z / t ∈ Icc L H ↔ 0 < z * t ∧ |t| ∈ Icc (|z| / H) (|z| / L) := by
  have hsign : 0 < z / t ↔ 0 < z * t := div_pos_iff.trans mul_pos_iff.symm
  have ht' : 0 < |t| := abs_pos.mpr ht
  have bounds (hp : 0 < z / t) : z / t ∈ Icc L H ↔ |t| ∈ Icc (|z| / H) (|z| / L) := by
    rw [← abs_of_pos hp, abs_div, mem_Icc, mem_Icc, le_div_comm₀ hL ht', div_le_comm₀ ht' hH,
      and_comm]
  constructor
  · intro h
    have hp := hL.trans_le h.1
    exact ⟨hsign.mp hp, (bounds hp).mp h⟩
  · rintro ⟨hs, hb⟩
    exact (bounds (hsign.mpr hs)).mpr hb

/-- Single-slope change of variables, including negative `t`. No endpoint convention for
`J` is required. -/
theorem volume_real_mulSlice (I J : Set ℝ) {t : ℝ} (ht : t ≠ 0) :
    volume.real (mulSlice I J t) = |t|⁻¹ * volume.real (J ∩ (fun z : ℝ => z / t) ⁻¹' I) := by
  have hs : mulSlice I J t = (fun P : ℝ => t * P) ⁻¹' (J ∩ (fun z : ℝ => z / t) ⁻¹' I) := by
    ext P
    simp [mulSlice, ht, and_comm]
  simp only [hs, measureReal_def, Real.volume_preimage_mul_left ht, ENNReal.toReal_mul,
    abs_inv, ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg t))]

private def branchWeight (I : Set ℝ) (t : ℝ) : ℝ → ℝ :=
  ((fun z : ℝ => z / t) ⁻¹' I).indicator (fun _ => |t|⁻¹)

private theorem integral_branchWeight {I : Set ℝ} (hI : MeasurableSet I) (J : Set ℝ)
    {t : ℝ} (ht : t ≠ 0) :
    ∫ z in J, branchWeight I t z = volume.real (mulSlice I J t) := by
  rw [branchWeight, setIntegral_indicator (hI.preimage (measurable_div_const t)),
    setIntegral_const, volume_real_mulSlice I J ht, smul_eq_mul, mul_comm]

private theorem integrable_branchWeight (L H : ℝ) {t : ℝ} (ht : t ≠ 0) :
    Integrable (branchWeight (Icc L H) t) := by
  apply IntegrableOn.integrable_indicator _ (measurableSet_Icc.preimage (measurable_div_const t))
  refine integrableOn_const ?_
  simp only [div_eq_mul_inv, Real.volume_preimage_mul_right (inv_ne_zero ht), Real.volume_Icc]
  finiteness

private theorem pair_branchWeight {L H m : ℝ} (hL : 0 < L) (hH : 0 < H) (hm : 0 < m) (z : ℝ) :
    branchWeight (Icc L H) m z + branchWeight (Icc L H) (-m) z =
      if m ∈ Icc (|z| / H) (|z| / L) then m⁻¹ else 0 := by
  classical
  simp only [branchWeight, indicator_apply, mem_preimage, div_mem_Icc_iff_signed hL hH hm.ne',
    div_mem_Icc_iff_signed hL hH (neg_ne_zero.mpr hm.ne'), abs_neg, abs_of_pos hm]
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · simp only [(mul_neg_of_neg_of_pos hz hm).not_gt, mul_pos_of_neg_of_neg hz (neg_lt_zero.mpr hm),
      false_and, true_and, if_false, zero_add]
  · simp [hm.ne']
  · simp only [mul_pos hz hm, (mul_neg_of_pos_of_neg hz (neg_lt_zero.mpr hm)).not_gt, true_and,
      false_and, if_false, add_zero]

private theorem sum_pair_branchWeight (F : Finset ℕ) (hF : ∀ m ∈ F, 0 < m)
    {L H : ℝ} (hL : 0 < L) (hH : 0 < H) (z : ℝ) :
    (∑ m ∈ F, (branchWeight (Icc L H) m z + branchWeight (Icc L H) (-(m : ℝ)) z)) =
      ∑ m ∈ eligibleAbs F L H z, (m : ℝ)⁻¹ := by
  rw [eligibleAbs, Finset.sum_filter]
  exact Finset.sum_congr rfl fun m hm => pair_branchWeight hL hH (Nat.cast_pos.mpr (hF m hm)) z

private theorem integrable_eligible_sum (F : Finset ℕ) (hF : ∀ m ∈ F, 0 < m)
    {L H : ℝ} (hL : 0 < L) (hH : 0 < H) :
    Integrable (fun z => ∑ m ∈ eligibleAbs F L H z, (m : ℝ)⁻¹) := by
  simp_rw [← sum_pair_branchWeight F hF hL hH]
  refine integrable_finsetSum F fun m hm => ?_
  have ht : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hF m hm)).ne'
  exact (integrable_branchWeight L H ht).add (integrable_branchWeight L H (neg_ne_zero.mpr ht))

/-- Exact signed coarea identity. The two lengths on the left are on the `P`-axis;
the finite reciprocal sum on the right is integrated on the `z`-axis. -/
theorem signed_slice_length_eq_integral (F : Finset ℕ) (hF : ∀ m ∈ F, 0 < m)
    {L H : ℝ} (hL : 0 < L) (hH : 0 < H) (J : Set ℝ) :
    (∑ m ∈ F, (volume.real (mulSlice (Icc L H) J m) +
      volume.real (mulSlice (Icc L H) J (-(m : ℝ))))) =
      ∫ z in J, ∑ m ∈ eligibleAbs F L H z, (m : ℝ)⁻¹ := by
  simp_rw [← sum_pair_branchWeight F hF hL hH]
  have hint (t : ℝ) (ht : t ≠ 0) : IntegrableOn (branchWeight (Icc L H) t) J :=
    (integrable_branchWeight L H ht).integrableOn
  have hpos (m : ℕ) (hm : m ∈ F) : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hF m hm)).ne'
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hp := hpos m hm
    have hn := neg_ne_zero.mpr hp
    rw [integral_add (hint m hp) (hint _ hn), integral_branchWeight measurableSet_Icc J hp,
      integral_branchWeight measurableSet_Icc J hn]
  · intro m hm
    exact (hint m (hpos m hm)).add (hint _ (neg_ne_zero.mpr (hpos m hm)))

/-- Each eligible `m > 0` contributes at least `L / |z|` in reciprocal weight. -/
theorem jacobian_le_inv_of_mem {F : Finset ℕ} {L H z : ℝ} {m : ℕ} (hL : 0 < L)
    (hz : z ≠ 0) (hm : 0 < m) (h : m ∈ eligibleAbs F L H z) : L / |z| ≤ (m : ℝ)⁻¹ := by
  rw [← one_div, div_le_div_iff₀ (abs_pos.mpr hz) (Nat.cast_pos.mpr hm), one_mul]
  simpa only [mul_comm] using (le_div_iff₀ hL).mp (mem_eligibleAbs.mp h).2.2

/-- Cancel the density factor `|z| / R` against the Jacobian factor `(lo * R) / |z|`. -/
theorem reciprocal_sum_lower_of_count (F : Finset ℕ) (hF : ∀ m ∈ F, 0 < m)
    {lo hi R c z : ℝ} (hlo : 0 < lo) (hR : 0 < R) (hz : z ≠ 0)
    (hcount : c * |z| / R ≤ ((eligibleAbs F (lo * R) (hi * R) z).card : ℝ)) :
    lo * c ≤ ∑ m ∈ eligibleAbs F (lo * R) (hi * R) z, (m : ℝ)⁻¹ := by
  let A := eligibleAbs F (lo * R) (hi * R) z
  have hL := mul_pos hlo hR
  have hZ := abs_pos.mpr hz
  calc
    lo * c = c * |z| / R * (lo * R / |z|) := by field_simp
    _ ≤ (A.card : ℝ) * (lo * R / |z|) := mul_le_mul_of_nonneg_right hcount (div_nonneg hL.le hZ.le)
    _ = ∑ _m ∈ A, lo * R / |z| := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun m hm =>
      jacobian_le_inv_of_mem hL hz (hF m (mem_eligibleAbs.mp hm).1) hm

/-- A pointwise count on any measurable, finite-length `S ⊆ J` pays for `lo * c` times
its length in signed `P`-slices. `S` may meet or cross zero: no density can be inferred
there by division, but that singleton has Lebesgue measure zero. -/
theorem signed_slice_length_lower_of_count (F : Finset ℕ) (hF : ∀ m ∈ F, 0 < m)
    {lo hi R c : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) (hR : 0 < R)
    {S J : Set ℝ} (hS : MeasurableSet S) (hfin : volume S ≠ ⊤) (hsub : S ⊆ J)
    (hcount : ∀ z ∈ S, c * |z| / R ≤ ((eligibleAbs F (lo * R) (hi * R) z).card : ℝ)) :
    lo * c * volume.real S ≤
      ∑ m ∈ F, (volume.real (mulSlice (Icc (lo * R) (hi * R)) J m) +
        volume.real (mulSlice (Icc (lo * R) (hi * R)) J (-(m : ℝ)))) := by
  have hL := mul_pos hlo hR
  have hH := mul_pos hhi hR
  have hint := integrable_eligible_sum F hF hL hH
  rw [signed_slice_length_eq_integral F hF hL hH J]
  calc
    lo * c * volume.real S = ∫ _z in S, lo * c := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ z in S, ∑ m ∈ eligibleAbs F (lo * R) (hi * R) z, (m : ℝ)⁻¹ := by
      apply setIntegral_mono_on_ae (integrableOn_const hfin) hint.integrableOn hS
      filter_upwards [volume.ae_ne (0 : ℝ)] with z hz
      exact fun hzs => reciprocal_sum_lower_of_count F hF hlo hR hz (hcount z hzs)
    _ ≤ _ := setIntegral_mono_set hint.integrableOn
      (.of_forall fun z => Finset.sum_nonneg fun m _ => inv_nonneg.mpr (Nat.cast_nonneg m))
      (.of_forall fun _ hz => hsub hz)

/-- Half-open subinterval version; its real length is simply `v - u`. -/
theorem signed_slice_length_lower_Ioc (F : Finset ℕ) (hF : ∀ m ∈ F, 0 < m)
    {lo hi R c u v : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) (hR : 0 < R)
    {J : Set ℝ} (huv : u ≤ v) (hsub : Ioc u v ⊆ J)
    (hcount : ∀ z ∈ Ioc u v, c * |z| / R ≤ ((eligibleAbs F (lo * R) (hi * R) z).card : ℝ)) :
    lo * c * (v - u) ≤
      ∑ m ∈ F, (volume.real (mulSlice (Icc (lo * R) (hi * R)) J m) +
        volume.real (mulSlice (Icc (lo * R) (hi * R)) J (-(m : ℝ)))) := by
  simpa only [Real.volume_real_Ioc_of_le huv] using
    signed_slice_length_lower_of_count F hF hlo hhi hR measurableSet_Ioc (by simp) hsub hcount

/-- With `T = b * R * Q > 0`, every translate of `(T/4,T/2]` contains a half-open
segment of length `3*T/32` entirely on one side of the origin and at distance at least
`T/32` from it. The shift `a` is an arbitrary real, with no size or sign assumption. -/
theorem exists_large_signed_segment (T a : ℝ) (hT : 0 < T) :
    ∃ u v : ℝ, u < v ∧ Ioc u v ⊆ Ioc (T / 4 - a) (T / 2 - a) ∧ v - u = 3 * T / 32 ∧
      (T / 32 ≤ u ∨ v ≤ -(T / 32)) ∧ ∀ z ∈ Ioc u v, T / 32 ≤ |z| := by
  -- Use the outer part of the right half if the midpoint is nonnegative, of the left half otherwise.
  by_cases h : a ≤ 3 * T / 8
  · refine ⟨3 * T / 8 - a + T / 32, T / 2 - a, by linarith,
      Ioc_subset_Ioc (by linarith) le_rfl, by ring, Or.inl (by linarith), ?_⟩
    intro z hz
    exact le_trans (by linarith [hz.1]) (le_abs_self z)
  · refine ⟨T / 4 - a, 3 * T / 8 - a - T / 32, by linarith,
      Ioc_subset_Ioc le_rfl (by linarith), by ring, Or.inr (by linarith), ?_⟩
    intro z hz
    exact le_trans (by linarith [hz.2]) (neg_le_abs z)

/-- The small rational graph with the exact ratios `1.1` and `1.8`. A count only for
`z ∈ J` with `|z| ≥ b*R*Q/32` suffices, uniformly in the signed shift `a`. -/
theorem small_graph_length_lower (F : Finset ℕ) (hF : ∀ m ∈ F, 0 < m)
    {b R Q a c : ℝ} (hR : 0 < R) (hT : 0 < b * R * Q)
    (hcount : ∀ z ∈ Ioc (b * R * Q / 4 - a) (b * R * Q / 2 - a), b * R * Q / 32 ≤ |z| →
      c * |z| / R ≤ ((eligibleAbs F (11 / 10 * R) (9 / 5 * R) z).card : ℝ)) :
    11 / 10 * c * (3 * (b * R * Q) / 32) ≤
      ∑ m ∈ F, (volume.real (mulSlice (Icc (11 / 10 * R) (9 / 5 * R))
        (Ioc (b * R * Q / 4 - a) (b * R * Q / 2 - a)) m) +
        volume.real (mulSlice (Icc (11 / 10 * R) (9 / 5 * R))
          (Ioc (b * R * Q / 4 - a) (b * R * Q / 2 - a)) (-(m : ℝ)))) := by
  obtain ⟨u, v, huv, hsub, hlen, _, habs⟩ := exists_large_signed_segment (b * R * Q) a hT
  rw [← hlen]
  exact signed_slice_length_lower_Ioc F hF (by norm_num) (by norm_num) hR huv.le hsub
    (fun z hz => hcount z (hsub hz) (habs z hz))

end

end Erdos970.MarkedSmall
