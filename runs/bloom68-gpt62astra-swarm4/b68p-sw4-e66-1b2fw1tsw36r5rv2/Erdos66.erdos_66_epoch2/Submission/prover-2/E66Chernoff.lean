import FormalConjecturesUtil

/-!
# Chernoff bounds for sums of bounded, independent nonnegative variables

`meanSum μ I X` abbreviates the sum of the expectations on `I`. The hypotheses
are mutual independence, a.e. measurability, and `X i ∈ [0,B]` almost surely
for `i ∈ I`. The variables need not have the same distribution. The mgf and
unoptimized tail bounds also cover `B = 0` (all summands then vanish a.e.).

* `mgf_sum_le`: the all-real-tilt bound obtained from a chord of `Real.exp`.
* `measure_upper_le`, `measure_lower_le`: tails at a chosen tilt.
* `measure_upper_le_log`, `measure_lower_le_log`: use the logarithmic tilt;
  one-sided estimates of the mean are enough.
* `measure_abs_sub_mean_le`: two-sided relative deviation with exponent
  `-ε² M / (3B)` for `ε ∈ [0,1]`, where `M = meanSum μ I X`.
* `mgf_matching_le`: a specialization to weighted matching edges, with `M`
  computed from the independent vertex means.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real

namespace E66Chernoff

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Sum of the individual expectations, on the given finite index set. -/
def meanSum (μ : Measure Ω) (I : Finset ι) (X : ι → Ω → ℝ) : ℝ :=
  ∑ i ∈ I, ∫ ω, X i ω ∂μ

/-- The chord of the exponential over `[0,B]` majorizes `exp (t*x)` for either sign of `t`. -/
theorem exp_mul_le_chord {x B : ℝ} (t : ℝ) (hx : x ∈ Set.Icc 0 B) :
    exp (t * x) ≤ (exp (t * B) - 1) / B * x + 1 := by
  obtain ⟨hx, hxB⟩ := hx
  rcases (hx.trans hxB).eq_or_lt with h | hB
  · have hx0 : x = 0 := le_antisymm (hxB.trans h.ge) hx
    simp [hx0]
  have hu : x / B ≤ 1 := (div_le_one hB).2 hxB
  calc
    exp (t * x) = exp ((1 - x / B) * 0 + (x / B) * (t * B)) := by
      congr 1; field_simp [hB.ne']; ring
    _ ≤ (1 - x / B) * exp 0 + (x / B) * exp (t * B) :=
      convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (sub_nonneg.2 hu)
        (div_nonneg hx hB.le) (by ring)
    _ = _ := by rw [exp_zero]; ring

variable [IsProbabilityMeasure μ]

/-- Poisson-type bound on the mgf of a single bounded nonnegative random variable. -/
theorem mgf_le_exp_of_mem_Icc {Y : Ω → ℝ} {B : ℝ} (hm : AEMeasurable Y μ)
    (hb : ∀ᵐ ω ∂μ, Y ω ∈ Set.Icc 0 B) (t : ℝ) :
    mgf Y μ t ≤ exp ((exp (t * B) - 1) * (∫ ω, Y ω ∂μ) / B) := by
  let c := (exp (t * B) - 1) / B
  have hi : Integrable Y μ := .of_mem_Icc 0 B hm hb
  calc
    mgf Y μ t ≤ ∫ ω, c * Y ω + 1 ∂μ :=
      integral_mono_ae (integrable_exp_mul_of_mem_Icc hm hb)
        ((hi.const_mul c).add (integrable_const 1)) (hb.mono fun _ h ↦ exp_mul_le_chord t h)
    _ = c * (∫ ω, Y ω ∂μ) + 1 := by
      rw [integral_add (hi.const_mul c) (integrable_const 1), integral_const_mul]; simp
    _ ≤ exp (c * ∫ ω, Y ω ∂μ) := add_one_le_exp _
    _ = _ := by congr 1; dsimp [c]; ring

variable {I : Finset ι} {X : ι → Ω → ℝ} {B : ℝ}

omit [IsProbabilityMeasure μ] in
/-- The mean parameter is nonnegative, even for an empty sum. -/
theorem meanSum_nonneg (hb : ∀ i ∈ I, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 B) :
    0 ≤ meanSum μ I X :=
  Finset.sum_nonneg fun i hi ↦ integral_nonneg_of_ae ((hb i hi).mono fun _ h ↦ h.1)

/-- Finite-family Chernoff mgf bound. Only the variables actually summed need a bound. -/
theorem mgf_sum_le (hi : iIndepFun X μ) (hm : ∀ i, AEMeasurable (X i) μ)
    (hb : ∀ i ∈ I, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 B) (t : ℝ) :
    mgf (∑ i ∈ I, X i) μ t ≤ exp ((exp (t * B) - 1) * meanSum μ I X / B) := by
  rw [hi.mgf_sum₀ hm I, meanSum, Finset.mul_sum, Finset.sum_div, Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _ ↦ mgf_nonneg) fun i hi ↦
    mgf_le_exp_of_mem_Icc (hm i) (hb i hi) t

/-- Boundedness already implies exponential integrability of the sum, without independence. -/
theorem integrable_exp_mul_sum (hm : ∀ i ∈ I, AEMeasurable (X i) μ)
    (hb : ∀ i ∈ I, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 B) (t : ℝ) :
    Integrable (fun ω ↦ exp (t * (∑ i ∈ I, X i) ω)) μ := by
  apply integrable_exp_mul_of_mem_Icc (a := 0) (b := (I.card : ℝ) * B) (I.aemeasurable_sum hm)
  filter_upwards [(ae_ball_iff I.countable_toSet).2 hb] with ω hω
  simp only [Finset.sum_apply, Set.mem_Icc]
  refine ⟨Finset.sum_nonneg fun i hi ↦ (hω i hi).1, ?_⟩
  simpa using (Finset.sum_le_sum (g := fun _ ↦ B) fun i hi ↦ (hω i hi).2)

/-- Under the boundedness hypotheses `meanSum` is also the expectation of the sum. -/
theorem integral_sum_eq_meanSum (hm : ∀ i ∈ I, AEMeasurable (X i) μ)
    (hb : ∀ i ∈ I, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 B) :
    (∫ ω, ∑ i ∈ I, X i ω ∂μ) = meanSum μ I X :=
  integral_finsetSum I fun i hi ↦ .of_mem_Icc 0 B (hm i hi) (hb i hi)

private theorem exponent_at_log {B m s : ℝ} (hB : 0 < B) (hm : 0 < m) (hs : 0 < s) :
    (exp (log (s / m) / B * B) - 1) * m / B - log (s / m) / B * s =
      (s - m - s * log (s / m)) / B := by
  rw [div_mul_cancel₀ _ hB.ne', exp_log (div_pos hs hm)]
  field_simp

private theorem upper_rate {ε : ℝ} (hε : 0 ≤ ε) :
    ε - (1 + ε) * log (1 + ε) ≤ -(ε ^ 2 / (2 + ε)) := by
  calc
    _ ≤ ε - (1 + ε) * (2 * ε / (ε + 2)) := by
      gcongr
      exact le_log_one_add_of_nonneg hε
    _ = _ := by rw [add_comm ε 2]; field_simp; ring

private theorem exp_neg_le_quadratic {x : ℝ} (hx : 0 ≤ x) : exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos x)]
  calc
    1 ≤ (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2) := by nlinarith [sq_nonneg (x ^ 2)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (quadratic_le_exp_of_nonneg hx)
      (by nlinarith [sq_nonneg (x - 1)])

section Tails

variable (hi : iIndepFun X μ) (hm : ∀ i, AEMeasurable (X i) μ)
  (hb : ∀ i ∈ I, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 B)
include hi hm hb

private theorem markov_rhs_le (s t : ℝ) :
    exp (-t * s) * mgf (∑ i ∈ I, X i) μ t ≤
      exp ((exp (t * B) - 1) * meanSum μ I X / B - t * s) := by
  calc
    _ ≤ exp (-t * s) * exp ((exp (t * B) - 1) * meanSum μ I X / B) :=
      mul_le_mul_of_nonneg_left (mgf_sum_le hi hm hb t) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

/-- Upper Chernoff tail for every nonnegative tilt, including zero. -/
theorem measure_upper_le (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | s ≤ ∑ i ∈ I, X i ω} ≤ exp ((exp (t * B) - 1) * meanSum μ I X / B - t * s) := by
  simpa only [Finset.sum_apply] using (measure_ge_le_exp_mul_mgf s ht
    (integrable_exp_mul_sum (fun i _ ↦ hm i) hb t)).trans (markov_rhs_le hi hm hb s t)

/-- Lower Chernoff tail for every nonpositive tilt, including zero. -/
theorem measure_lower_le (s : ℝ) {t : ℝ} (ht : t ≤ 0) :
    μ.real {ω | ∑ i ∈ I, X i ω ≤ s} ≤ exp ((exp (t * B) - 1) * meanSum μ I X / B - t * s) := by
  simpa only [Finset.sum_apply] using (measure_le_le_exp_mul_mgf s ht
    (integrable_exp_mul_sum (fun i _ ↦ hm i) hb t)).trans (markov_rhs_le hi hm hb s t)

variable (hB : 0 < B)
include hB

/-- For an upper tail, an upper estimate for the total mean suffices. -/
theorem measure_upper_le_of_mean_le {m : ℝ} (hM : meanSum μ I X ≤ m) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | s ≤ ∑ i ∈ I, X i ω} ≤ exp ((exp (t * B) - 1) * m / B - t * s) := by
  refine (measure_upper_le hi hm hb s ht).trans (exp_le_exp.mpr (sub_le_sub_right ?_ _))
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hM (sub_nonneg.2 (one_le_exp (mul_nonneg ht hB.le)))) hB.le

/-- For a lower tail, a lower estimate for the total mean suffices. -/
theorem measure_lower_le_of_le_mean {m : ℝ} (hM : m ≤ meanSum μ I X) (s : ℝ) {t : ℝ} (ht : t ≤ 0) :
    μ.real {ω | ∑ i ∈ I, X i ω ≤ s} ≤ exp ((exp (t * B) - 1) * m / B - t * s) := by
  refine (measure_lower_le hi hm hb s ht).trans (exp_le_exp.mpr (sub_le_sub_right ?_ _))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left hM
    (sub_nonpos.2 (exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg ht hB.le)))) hB.le

/-- Upper tail at tilt `log (s/m) / B` for `0 < m ≤ s`. Take `m = meanSum μ I X`
for the optimized bound, or use any positive upper estimate of the mean. -/
theorem measure_upper_le_log {m s : ℝ} (hM : meanSum μ I X ≤ m) (hm₀ : 0 < m) (hs : m ≤ s) :
    μ.real {ω | s ≤ ∑ i ∈ I, X i ω} ≤ exp ((s - m - s * log (s / m)) / B) := by
  have ht := div_nonneg (log_nonneg ((one_le_div hm₀).2 hs)) hB.le
  simpa only [exponent_at_log hB hm₀ (hm₀.trans_le hs)] using
    measure_upper_le_of_mean_le hi hm hb hB hM s ht

/-- Lower tail at tilt `log (s/m) / B` for `0 < s ≤ m`. Here `m` may be the
actual total mean or a positive lower estimate. -/
theorem measure_lower_le_log {m s : ℝ} (hM : m ≤ meanSum μ I X) (hs₀ : 0 < s) (hs : s ≤ m) :
    μ.real {ω | ∑ i ∈ I, X i ω ≤ s} ≤ exp ((s - m - s * log (s / m)) / B) := by
  have hm₀ := hs₀.trans_le hs
  have ht := div_nonpos_of_nonpos_of_nonneg
    (log_nonpos (div_nonneg hs₀.le hm₀.le) ((div_le_one hm₀).2 hs)) hB.le
  simpa only [exponent_at_log hB hm₀ hs₀] using measure_lower_le_of_le_mean hi hm hb hB hM s ht

/-- Multiplicative upper tail for all `ε ≥ 0`; no positive-mean hypothesis. -/
theorem measure_upper_relative {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | (1 + ε) * meanSum μ I X ≤ ∑ i ∈ I, X i ω} ≤
      exp (-(ε ^ 2 * meanSum μ I X / ((2 + ε) * B))) := by
  let M := meanSum μ I X
  have hMB : 0 ≤ M / B := div_nonneg (meanSum_nonneg hb) hB.le
  have ht := div_nonneg (log_nonneg (show 1 ≤ 1 + ε by linarith)) hB.le
  refine (measure_upper_le hi hm hb ((1 + ε) * M) ht).trans (exp_le_exp.mpr ?_)
  rw [div_mul_cancel₀ _ hB.ne', exp_log (by linarith)]
  calc
    _ = (ε - (1 + ε) * log (1 + ε)) * (M / B) := by dsimp [M]; ring
    _ ≤ -(ε ^ 2 / (2 + ε)) * (M / B) := mul_le_mul_of_nonneg_right (upper_rate hε) hMB
    _ = _ := by dsimp [M]; rw [neg_mul, div_mul_div_comm]

/-- Multiplicative lower tail with constant `1/2`. The tilt is `-ε / B`,
so the bound also works at `ε = 1` (threshold zero). -/
theorem measure_lower_relative {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ∑ i ∈ I, X i ω ≤ (1 - ε) * meanSum μ I X} ≤
      exp (-(ε ^ 2 * meanSum μ I X / (2 * B))) := by
  let M := meanSum μ I X
  have hMB : 0 ≤ M / B := div_nonneg (meanSum_nonneg hb) hB.le
  have ht := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hε) hB.le
  refine (measure_lower_le hi hm hb ((1 - ε) * M) ht).trans (exp_le_exp.mpr ?_)
  rw [div_mul_cancel₀ _ hB.ne']
  calc
    _ = (exp (-ε) - 1 + ε * (1 - ε)) * (M / B) := by dsimp [M]; ring
    _ ≤ -(ε ^ 2 / 2) * (M / B) := by
      apply mul_le_mul_of_nonneg_right _ hMB
      linarith only [exp_neg_le_quadratic hε]
    _ = _ := by dsimp [M]; rw [neg_mul, div_mul_div_comm]

/-- Two-sided centered relative deviation, uniform for `0 ≤ ε ≤ 1`. -/
theorem measure_abs_sub_mean_le {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    μ.real {ω | ε * meanSum μ I X ≤ |(∑ i ∈ I, X i ω) - meanSum μ I X|} ≤
      2 * exp (-(ε ^ 2 * meanSum μ I X / (3 * B))) := by
  let M := meanSum μ I X
  let S := fun ω ↦ ∑ i ∈ I, X i ω
  let U := {ω | (1 + ε) * M ≤ S ω}
  let L := {ω | S ω ≤ (1 - ε) * M}
  have hsub : {ω | ε * M ≤ |S ω - M|} ⊆ U ∪ L := by
    intro ω hω
    change ε * M ≤ |S ω - M| at hω
    rw [abs_eq_max_neg, le_max_iff] at hω
    change (1 + ε) * M ≤ S ω ∨ S ω ≤ (1 - ε) * M
    rcases hω with h | h
    · left; linarith
    · right; linarith
  have hM : 0 ≤ ε ^ 2 * M := mul_nonneg (sq_nonneg _) (meanSum_nonneg hb)
  have hden (d : ℝ) (hd : 0 < d) (hd₃ : d ≤ 3) :
      exp (-(ε ^ 2 * M / (d * B))) ≤ exp (-(ε ^ 2 * M / (3 * B))) :=
    exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_left hM (mul_pos hd hB)
      (mul_le_mul_of_nonneg_right hd₃ hB.le)))
  calc
    _ ≤ μ.real (U ∪ L) := measureReal_mono hsub
    _ ≤ μ.real U + μ.real L := measureReal_union_le _ _
    _ ≤ _ + _ := add_le_add
      ((measure_upper_relative hi hm hb hB hε).trans (hden (2 + ε) (by linarith) (by linarith)))
      ((measure_lower_relative hi hm hb hB hε).trans (hden 2 (by norm_num) (by norm_num)))
    _ = _ := (two_mul _).symm

end Tails

section Blocks

open MeasureTheory.Measure

/-- Regroup independent coordinates into mutually independent blocks. An injective index
map says that no coordinate belongs to two different slots. For matching edges use `κ = Bool`.
Measurable functions of these blocks are independent by `iIndepFun.comp`. -/
theorem iIndepFun_blocks {κ V α : Type*} [MeasurableSpace α] {p : ι × κ → V}
    (hp : Function.Injective p) {Y : V → Ω → α} (hi : iIndepFun Y μ) (hm : ∀ v, Measurable (Y v)) :
    iIndepFun (fun e ω (j : κ) ↦ Y (p (e, j)) ω) μ := by
  let Z := fun (q : ι × κ) ↦ Y (p q)
  have hiZ : iIndepFun Z μ := hi.precomp hp
  have hmZ (q : ι × κ) : Measurable (Z q) := hm _
  let (e : ι) (j : κ) : IsProbabilityMeasure (μ.map (Z (e, j))) :=
    isProbabilityMeasure_map (hmZ _).aemeasurable
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun e ↦ measurable_pi_lambda _ fun j ↦ hm _)).2
  change μ.map ((MeasurableEquiv.curry ι κ α) ∘ (fun ω q ↦ Z q ω)) = _
  rw [← map_map (by fun_prop) (measurable_pi_lambda _ hmZ), hiZ.map_fun_eq_infinitePi_map hmZ,
    infinitePi_map_curry (fun e j ↦ μ.map (Z (e, j)))]
  congrm infinitePi fun e ↦ ?_
  have hind : iIndepFun (fun j ↦ Z (e, j)) μ := hiZ.precomp (Prod.mk_right_injective e)
  exact (hind.map_fun_eq_infinitePi_map (fun j ↦ hmZ (e, j))).symm

/-- Weighted product of the two endpoint variables on one matching edge. -/
def edgeScore {V : Type*} (p : ι × Bool → V) (Y : V → Ω → ℝ) (w : ι → ℝ) (e : ι) (ω : Ω) : ℝ :=
  w e * (Y (p (e, false)) ω * Y (p (e, true)) ω)

/-- Measurability of an individual edge score. -/
@[fun_prop] theorem measurable_edgeScore {V : Type*} (p : ι × Bool → V) {Y : V → Ω → ℝ}
    (hm : ∀ v, Measurable (Y v)) (w : ι → ℝ) (e : ι) : Measurable (edgeScore p Y w e) := by
  unfold edgeScore
  fun_prop

omit [IsProbabilityMeasure μ] in
/-- An edge with weight in `[0,B]` has score in the same interval a.e. -/
theorem ae_edgeScore_mem_Icc {V : Type*} (p : ι × Bool → V) {Y : V → Ω → ℝ}
    (hY : ∀ v, ∀ᵐ ω ∂μ, Y v ω ∈ Set.Icc 0 1) {w : ι → ℝ} {e : ι} (hw : w e ∈ Set.Icc 0 B) :
    ∀ᵐ ω ∂μ, edgeScore p Y w e ω ∈ Set.Icc 0 B := by
  filter_upwards [hY (p (e, false)), hY (p (e, true))] with ω h₀ h₁
  refine ⟨mul_nonneg hw.1 (mul_nonneg h₀.1 h₁.1), ?_⟩
  exact (mul_le_of_le_one_right hw.1 (mul_le_one₀ h₀.2 h₁.1 h₁.2)).trans hw.2

/-- Scores of matching edges are mutually independent (not just pairwise independent). -/
theorem iIndepFun_edgeScore {V : Type*} {p : ι × Bool → V} (hp : Function.Injective p)
    {Y : V → Ω → ℝ} (hi : iIndepFun Y μ) (hm : ∀ v, Measurable (Y v)) (w : ι → ℝ) :
    iIndepFun (edgeScore p Y w) μ :=
  (iIndepFun_blocks hp hi hm).comp (fun e (y : Bool → ℝ) ↦ w e * (y false * y true)) (by fun_prop)

omit [IsProbabilityMeasure μ] in
/-- Mean of a weighted matching sum, in terms of its vertex means. -/
theorem meanSum_edgeScore {V : Type*} {p : ι × Bool → V} (hp : Function.Injective p)
    {Y : V → Ω → ℝ} (hi : iIndepFun Y μ) (hm : ∀ v, Measurable (Y v)) (w : ι → ℝ) (I : Finset ι) :
    meanSum μ I (edgeScore p Y w) =
      ∑ e ∈ I, w e * ((∫ ω, Y (p (e, false)) ω ∂μ) * ∫ ω, Y (p (e, true)) ω ∂μ) := by
  unfold meanSum edgeScore
  apply Finset.sum_congr rfl
  intro e _
  have hne : p (e, false) ≠ p (e, true) := hp.ne (by simp)
  rw [integral_const_mul, (hi.indepFun hne).integral_fun_mul_eq_mul_integral
    (hm _).aestronglyMeasurable (hm _).aestronglyMeasurable]

/-- A matching sum of products of independent `[0,1]`-valued vertex variables, with
nonnegative edge weights at most `B`. Its mgf has the sum of products of vertex means in
the exponent. This includes weighted matching sums of independent Bernoulli selectors. -/
theorem mgf_matching_le {V : Type*} {p : ι × Bool → V} (hp : Function.Injective p)
    {Y : V → Ω → ℝ} (hi : iIndepFun Y μ) (hm : ∀ v, Measurable (Y v))
    (hY : ∀ v, ∀ᵐ ω ∂μ, Y v ω ∈ Set.Icc 0 1) {w : ι → ℝ}
    (hw : ∀ e ∈ I, w e ∈ Set.Icc 0 B) (t : ℝ) :
    mgf (∑ e ∈ I, edgeScore p Y w e) μ t ≤ exp ((exp (t * B) - 1) *
      (∑ e ∈ I, w e * ((∫ ω, Y (p (e, false)) ω ∂μ) * ∫ ω, Y (p (e, true)) ω ∂μ)) / B) := by
  rw [← meanSum_edgeScore hp hi hm w I]
  exact mgf_sum_le (iIndepFun_edgeScore hp hi hm w) (fun e ↦ (measurable_edgeScore p hm w e).aemeasurable)
    (fun e he ↦ ae_edgeScore_mem_Icc p hY (hw e he)) t

end Blocks

end E66Chernoff
