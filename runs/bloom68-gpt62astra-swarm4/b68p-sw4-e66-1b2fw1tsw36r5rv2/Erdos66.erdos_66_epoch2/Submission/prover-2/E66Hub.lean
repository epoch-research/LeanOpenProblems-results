import Submission.E66Chernoff
import Submission.E66Product

/-!
# Two-stage Chernoff bounds for shift tables

`Y i ω l` is the **whole** score of leaf group `i`; its internal terms may be dependent.
On freezing the hub table `l`, only the selected leaf groups must be mutually independent.
Their total conditional mean, not necessarily their individual conditional means, must agree
with a sum of independent bounded hub scores `Z j l`. See `Stages` for the precise hypotheses.
The sample law in the conclusions is `μ.prod ν` (leaf table first).

* `Stages.mgf_score_le` iterates the single-stage bound at `t` and `phi b₁ t`.
* `Stages.measure_abs_sub_mean`: with both bounds at most `cap ε C` and `M ≤ C * L`,
  the probability of `|S - M| ≥ ε * L` is at most `2 * exp (-3 * L)`.
* `Stages.measure_upper_tiny`: for `M ≤ η * L / 2`, bounds `≤ η / 2000` suffice.
* For a master table, `measurePreserving_uniformSplit` supplies the joint law of two
  disjoint restrictions. Construct `h` on these restrictions via `Stages.of_disjoint_blocks`;
  `h.measure_abs_sub_mean_map` and `h.measure_upper_tiny_map` then apply on the **original**
  law. `integral_restrict_uniformTable` reduces a finite-block expectation to a literal average.
  Nothing requires that different targets use the same partition, or be independent.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open Real (exp exp_pos exp_le_exp exp_add abs_exp_sub_one_sub_id_le)
open E66Chernoff (meanSum)

namespace E66Hub

/-- Slope of the exponential chord on `[0,b]`, with tilt `t`. -/
def phi (b t : ℝ) : ℝ := (exp (t * b) - 1) / b

variable {Ω Λ ι κ : Type*}

/-- Total leaf score on a pair of tables, with no assumption on the layout inside a group. -/
def score (I : Finset ι) (Y : ι → Ω → Λ → ℝ) (p : Ω × Λ) : ℝ := ∑ i ∈ I, Y i p.1 p.2

variable [MeasurableSpace Ω] [MeasurableSpace Λ]

/-- Hypotheses for two-stage concentration. All index-dependent assumptions are local to
`I` and `J`; in particular, unrelated scores outside these sets need not be independent.
No separate integrability hypotheses are needed. -/
structure Stages (μ : Measure Ω) (ν : Measure Λ) (I : Finset ι) (J : Finset κ)
    (Y : ι → Ω → Λ → ℝ) (Z : κ → Λ → ℝ) (b₁ b₂ : ℝ) : Prop where
  leaf_meas : ∀ i ∈ I, Measurable (Function.uncurry (Y i))
  leaf_bound : ∀ i ∈ I, ∀ᵐ p ∂μ.prod ν, Y i p.1 p.2 ∈ Set.Icc 0 b₁
  leaf_indep : ∀ᵐ l ∂ν, iIndepFun (fun (i : I) ω ↦ Y i ω l) μ
  hub_meas : ∀ j ∈ J, AEMeasurable (Z j) ν
  hub_bound : ∀ j ∈ J, ∀ᵐ l ∂ν, Z j l ∈ Set.Icc 0 b₂
  hub_indep : iIndepFun (fun j : J ↦ Z j) ν
  mean_eq : ∀ᵐ l ∂ν, meanSum μ I (fun i ω ↦ Y i ω l) = ∑ j ∈ J, Z j l

variable {μ : Measure Ω} {ν : Measure Λ} {I : Finset ι} {J : Finset κ}
  {Y : ι → Ω → Λ → ℝ} {Z : κ → Λ → ℝ} {b₁ b₂ : ℝ}

namespace Stages

/-- Increasing either cap preserves all the hypotheses (even if the original cap was zero). -/
theorem enlarge (h : Stages μ ν I J Y Z b₁ b₂) {a b : ℝ} (ha : b₁ ≤ a) (hb : b₂ ≤ b) :
    Stages μ ν I J Y Z a b where
  leaf_meas := h.leaf_meas
  leaf_bound i hi := (h.leaf_bound i hi).mono fun _ hp ↦ ⟨hp.1, hp.2.trans ha⟩
  leaf_indep := h.leaf_indep
  hub_meas := h.hub_meas
  hub_bound j hj := (h.hub_bound j hj).mono fun _ hl ↦ ⟨hl.1, hl.2.trans hb⟩
  hub_indep := h.hub_indep
  mean_eq := h.mean_eq

/-- Measurability of the sum, in particular for pulling tail events back to a master table. -/
theorem measurable_score (h : Stages μ ν I J Y Z b₁ b₂) : Measurable (score I Y) :=
  Finset.measurable_fun_sum I h.leaf_meas

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem fiber_bounds (h : Stages μ ν I J Y Z b₁ b₂) :
    ∀ᵐ l ∂ν, ∀ i ∈ I, ∀ᵐ ω ∂μ, Y i ω l ∈ Set.Icc 0 b₁ := by
  refine (ae_ball_iff I.countable_toSet).2 fun i hi ↦ ?_
  exact (Measure.ae_ae_comm (p := fun ω l ↦ Y i ω l ∈ Set.Icc 0 b₁)
    ((measurableSet_Icc : MeasurableSet (Set.Icc 0 b₁)).preimage (h.leaf_meas i hi))).mp
    (Measure.ae_ae_of_ae_prod (h.leaf_bound i hi))

/-- The declared center is exactly the expectation under the product law. -/
theorem integral_score (h : Stages μ ν I J Y Z b₁ b₂) :
    (∫ p, score I Y p ∂μ.prod ν) = meanSum ν J Z := by
  have hi : Integrable (score I Y) (μ.prod ν) :=
    integrable_finsetSum I fun i hi ↦ Integrable.of_mem_Icc 0 b₁
      (h.leaf_meas i hi).aemeasurable (h.leaf_bound i hi)
  rw [integral_prod_symm _ hi, ← E66Chernoff.integral_sum_eq_meanSum h.hub_meas h.hub_bound]
  apply integral_congr_ae
  filter_upwards [h.fiber_bounds, h.mean_eq] with l hb he
  exact (E66Chernoff.integral_sum_eq_meanSum
    (fun i hi ↦ (h.leaf_meas i hi).of_uncurry_right.aemeasurable) hb).trans he

/-- Exponential integrability for every tilt follows from boundedness alone. -/
theorem integrable_exp_score (h : Stages μ ν I J Y Z b₁ b₂) (t : ℝ) :
    Integrable (fun p ↦ exp (t * score I Y p)) (μ.prod ν) := by
  simpa only [score, Finset.sum_apply, Function.uncurry_def] using
    E66Chernoff.integrable_exp_mul_sum (X := fun i ↦ Function.uncurry (Y i))
      (fun i hi ↦ (h.leaf_meas i hi).aemeasurable) h.leaf_bound t

/-- Single-stage bound, with independence restricted to the indices actually summed. -/
private theorem mgf_finset {X : ι → Ω → ℝ} {b : ℝ}
    (hi : iIndepFun (fun i : I ↦ X i) μ) (hm : ∀ i ∈ I, AEMeasurable (X i) μ)
    (hb : ∀ i ∈ I, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 b) (t : ℝ) :
    mgf (fun ω ↦ ∑ i ∈ I, X i ω) μ t ≤ exp (phi b t * meanSum μ I X) := by
  have h := E66Chernoff.mgf_sum_le (I := I.attach) hi (fun i ↦ hm i i.2)
    (fun i _ ↦ hb i i.2) t
  rw [I.sum_attach X] at h
  simpa only [mgf, Finset.sum_apply, meanSum, I.sum_attach (fun i ↦ ∫ ω, X i ω ∂μ),
    phi, div_mul_eq_mul_div] using h

/-- Two-stage MGF bound, for **all real tilts**. Fubini puts the leaf integral on the
inside; after the first Chernoff bound its exponent is a tilt of the hub sum. -/
theorem mgf_score_le (h : Stages μ ν I J Y Z b₁ b₂) (t : ℝ) :
    mgf (score I Y) (μ.prod ν) t ≤ exp (phi b₂ (phi b₁ t) * meanSum ν J Z) := by
  have hi := h.integrable_exp_score t
  calc
    _ = ∫ l, ∫ ω, exp (t * score I Y (ω, l)) ∂μ ∂ν := integral_prod_symm _ hi
    _ ≤ mgf (fun l ↦ ∑ j ∈ J, Z j l) ν (phi b₁ t) := by
      apply integral_mono_ae hi.integral_prod_right
      · simpa only [Finset.sum_apply] using
          E66Chernoff.integrable_exp_mul_sum h.hub_meas h.hub_bound (phi b₁ t)
      · filter_upwards [h.leaf_indep, h.fiber_bounds, h.mean_eq] with l hind hb he
        exact (mgf_finset hind (fun i hi ↦ (h.leaf_meas i hi).of_uncurry_right.aemeasurable)
          hb t).trans_eq (by rw [he])
    _ ≤ _ := mgf_finset h.hub_indep h.hub_meas h.hub_bound _

private theorem markov_rhs (h : Stages μ ν I J Y Z b₁ b₂) (s t : ℝ) :
    exp (-t * s) * mgf (score I Y) (μ.prod ν) t ≤
      exp (phi b₂ (phi b₁ t) * meanSum ν J Z - t * s) := by
  calc
    _ ≤ exp (-t * s) * exp (phi b₂ (phi b₁ t) * meanSum ν J Z) :=
      mul_le_mul_of_nonneg_left (h.mgf_score_le t) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

/-- Upper tail at a chosen nonnegative tilt. -/
theorem measure_upper_le (h : Stages μ ν I J Y Z b₁ b₂) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (μ.prod ν).real {p | s ≤ score I Y p} ≤ exp (phi b₂ (phi b₁ t) * meanSum ν J Z - t * s) :=
  (measure_ge_le_exp_mul_mgf s ht (h.integrable_exp_score t)).trans (h.markov_rhs s t)

/-- Lower tail at a chosen nonpositive tilt. -/
theorem measure_lower_le (h : Stages μ ν I J Y Z b₁ b₂) (s : ℝ) {t : ℝ} (ht : t ≤ 0) :
    (μ.prod ν).real {p | score I Y p ≤ s} ≤ exp (phi b₂ (phi b₁ t) * meanSum ν J Z - t * s) :=
  (measure_le_le_exp_mul_mgf s ht (h.integrable_exp_score t)).trans (h.markov_rhs s t)

end Stages

section Rates

/-- A signed-tilt quadratic estimate, with constant one, valid for `|t * b| ≤ 1`. -/
theorem abs_phi_sub_le {b t : ℝ} (hb : 0 < b) (ht : |t * b| ≤ 1) :
    |phi b t - t| ≤ b * t ^ 2 := by
  rw [phi, div_sub' hb.ne', mul_comm b t, abs_div, abs_of_pos hb, div_le_iff₀ hb]
  calc
    _ ≤ (t * b) ^ 2 := abs_exp_sub_one_sub_id_le ht
    _ = _ := by ring

private theorem abs_phi_le_two {b t : ℝ} (hb : 0 < b) (ht : |t| * b ≤ 1) :
    |phi b t| ≤ 2 * |t| := by
  have he := abs_phi_sub_le hb (show |t * b| ≤ 1 by rwa [abs_mul, abs_of_pos hb])
  calc
    |phi b t| = |phi b t - t + t| := by rw [sub_add_cancel]
    _ ≤ |phi b t - t| + |t| := abs_add_le ..
    _ ≤ b * t ^ 2 + |t| := add_le_add_left he _
    _ ≤ _ := by
      rw [← sq_abs t]
      linarith only [mul_le_mul_of_nonneg_right ht (abs_nonneg t)]

/-- The second application of the chord costs at most another `4 * b₂ * t²`;
there is no sign restriction on `t`. -/
theorem abs_phi_comp_sub_le {b₁ b₂ t : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (h₁ : |t| * b₁ ≤ 1) (h₂ : 2 * |t| * b₂ ≤ 1) :
    |phi b₂ (phi b₁ t) - t| ≤ (b₁ + 4 * b₂) * t ^ 2 := by
  have hmag := abs_phi_le_two hb₁ h₁
  have hi := abs_phi_sub_le hb₁ (show |t * b₁| ≤ 1 by rwa [abs_mul, abs_of_pos hb₁])
  have ho := abs_phi_sub_le hb₂ (show |phi b₁ t * b₂| ≤ 1 by
    rw [abs_mul, abs_of_pos hb₂]; exact (mul_le_mul_of_nonneg_right hmag hb₂.le).trans h₂)
  have hs : (phi b₁ t) ^ 2 ≤ 4 * t ^ 2 := calc
    _ = |phi b₁ t| ^ 2 := (sq_abs _).symm
    _ ≤ (2 * |t|) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, sq_abs]; ring
  calc
    _ ≤ |phi b₂ (phi b₁ t) - phi b₁ t| + |phi b₁ t - t| := abs_sub_le ..
    _ ≤ b₂ * (phi b₁ t) ^ 2 + b₁ * t ^ 2 := add_le_add ho hi
    _ ≤ b₂ * (4 * t ^ 2) + b₁ * t ^ 2 := by gcongr
    _ = _ := by ring

/-- A common sufficient cap for both stages at accuracy `ε` and mean at most `C * L`. -/
def cap (ε C : ℝ) : ℝ := min ε (ε ^ 2 / C) / 1000

theorem cap_pos {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) : 0 < cap ε C := by
  unfold cap; positivity

/-- At the two tilts of magnitude `4/ε`, the loss in the centered exponent is at most `L`. -/
private theorem tilt_error {ε C L t M : ℝ} (hε : 0 < ε) (hC : 0 < C) (hL : 0 ≤ L)
    (hM₀ : 0 ≤ M) (hM : M ≤ C * L) (ht : |t| = 4 / ε) :
    (phi (cap ε C) (phi (cap ε C) t) - t) * M ≤ L := by
  let B := cap ε C
  have hB : 0 < B := cap_pos hε hC
  have h₁ : B ≤ ε / 1000 := div_le_div_of_nonneg_right (min_le_left ..) (by norm_num)
  have h₂ : B ≤ ε ^ 2 / C / 1000 := div_le_div_of_nonneg_right (min_le_right ..) (by norm_num)
  have htB : 2 * |t| * B ≤ 1 := calc
    _ ≤ 2 * (4 / ε) * (ε / 1000) := by rw [ht]; gcongr
    _ = 8 / 1000 := by field_simp; norm_num
    _ ≤ _ := by norm_num
  have htB' : |t| * B ≤ 1 := by linarith only [htB, mul_nonneg (abs_nonneg t) hB.le]
  have he := (le_abs_self _).trans (abs_phi_comp_sub_le hB hB htB' htB)
  calc
    _ ≤ ((B + 4 * B) * t ^ 2) * M := mul_le_mul_of_nonneg_right he hM₀
    _ ≤ ((ε ^ 2 / C / 1000 + 4 * (ε ^ 2 / C / 1000)) * (4 / ε) ^ 2) * (C * L) := by
      rw [← sq_abs t, ht]; gcongr
    _ = 80 / 1000 * L := by field_simp; ring
    _ ≤ _ := by linarith

/-- Absorb the two-sided prefactor for a dyadic-band estimate at rate `exp (-2 * L)`. -/
theorem two_exp_neg_three_le {L : ℝ} (hL : 1 ≤ L) : 2 * exp (-3 * L) ≤ exp (-2 * L) := calc
  _ ≤ exp L * exp (-3 * L) := mul_le_mul_of_nonneg_right
    ((show 2 ≤ L + 1 by linarith).trans (Real.add_one_le_exp L)) (exp_pos _).le
  _ = _ := by rw [← exp_add]; congr 1; ring

end Rates

namespace Stages

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Additive upper tail about the actual mean. Works for any positive `ε,C` and nonnegative `L`. -/
theorem measure_upper_additive (h : Stages μ ν I J Y Z b₁ b₂) {ε C L : ℝ}
    (hε : 0 < ε) (hC : 0 < C) (hL : 0 ≤ L) (h₁ : b₁ ≤ cap ε C) (h₂ : b₂ ≤ cap ε C)
    (hM : meanSum ν J Z ≤ C * L) :
    (μ.prod ν).real {p | meanSum ν J Z + ε * L ≤ score I Y p} ≤ exp (-3 * L) := by
  have he := tilt_error hε hC hL (E66Chernoff.meanSum_nonneg h.hub_bound) hM
    (abs_of_pos (show 0 < 4 / ε by positivity))
  refine ((h.enlarge h₁ h₂).measure_upper_le _ (t := 4 / ε) (by positivity)).trans
    (exp_le_exp.2 ?_)
  linarith only [he, show (4 / ε) * (ε * L) = 4 * L by field_simp]

/-- Additive lower tail, with the same cap and exponential rate as the upper tail. -/
theorem measure_lower_additive (h : Stages μ ν I J Y Z b₁ b₂) {ε C L : ℝ}
    (hε : 0 < ε) (hC : 0 < C) (hL : 0 ≤ L) (h₁ : b₁ ≤ cap ε C) (h₂ : b₂ ≤ cap ε C)
    (hM : meanSum ν J Z ≤ C * L) :
    (μ.prod ν).real {p | score I Y p ≤ meanSum ν J Z - ε * L} ≤ exp (-3 * L) := by
  have he := tilt_error hε hC hL (E66Chernoff.meanSum_nonneg h.hub_bound) hM
    (t := -(4 / ε)) (by rw [abs_neg, abs_of_pos (by positivity)])
  refine ((h.enlarge h₁ h₂).measure_lower_le _ (t := -(4 / ε)) (neg_nonpos.mpr (by positivity))).trans
    (exp_le_exp.2 ?_)
  linarith only [he, show (4 / ε) * (ε * L) = 4 * L by field_simp]

/-- Two-sided additive deviation. No lower bound on the mean and no positive lower bound on
`b₁,b₂` is needed: the proof applies the MGF at the positive common cap. -/
theorem measure_abs_sub_mean (h : Stages μ ν I J Y Z b₁ b₂) {ε C L : ℝ}
    (hε : 0 < ε) (hC : 0 < C) (hL : 0 ≤ L) (h₁ : b₁ ≤ cap ε C) (h₂ : b₂ ≤ cap ε C)
    (hM : meanSum ν J Z ≤ C * L) :
    (μ.prod ν).real {p | ε * L ≤ |score I Y p - meanSum ν J Z|} ≤ 2 * exp (-3 * L) := by
  let M := meanSum ν J Z
  let U := {p | M + ε * L ≤ score I Y p}
  let D := {p | score I Y p ≤ M - ε * L}
  have hsub : {p | ε * L ≤ |score I Y p - M|} ⊆ U ∪ D := by
    intro p hp
    change ε * L ≤ |score I Y p - M| at hp
    rw [abs_eq_max_neg, le_max_iff] at hp
    change M + ε * L ≤ score I Y p ∨ score I Y p ≤ M - ε * L
    rcases hp with hp | hp
    · left; linarith
    · right; linarith
  calc
    _ ≤ (μ.prod ν).real (U ∪ D) := measureReal_mono hsub
    _ ≤ (μ.prod ν).real U + (μ.prod ν).real D := measureReal_union_le _ _
    _ ≤ _ + _ := add_le_add (h.measure_upper_additive hε hC hL h₁ h₂ hM)
      (h.measure_lower_additive hε hC hL h₁ h₂ hM)
    _ = _ := (two_mul _).symm

/-- Tiny-mean upper tail. The explicit sufficient cap `η/2000` is independent of `C`:
use additive accuracy `η/2` and the improved mean coefficient `η/2`. -/
theorem measure_upper_tiny (h : Stages μ ν I J Y Z b₁ b₂) {η L : ℝ}
    (hη : 0 < η) (hL : 0 ≤ L) (h₁ : b₁ ≤ η / 2000) (h₂ : b₂ ≤ η / 2000)
    (hM : meanSum ν J Z ≤ η * L / 2) :
    (μ.prod ν).real {p | η * L ≤ score I Y p} ≤ exp (-3 * L) := by
  have hδ : 0 < η / 2 := by positivity
  have hc : cap (η / 2) (η / 2) = η / 2000 := by
    rw [cap, show (η / 2) ^ 2 / (η / 2) = η / 2 by field_simp, min_self]; ring
  refine (measureReal_mono ?_).trans (h.measure_upper_additive hδ hδ hL (h₁.trans_eq hc.symm)
    (h₂.trans_eq hc.symm) (by linarith))
  intro p hp
  change η * L ≤ score I Y p at hp
  change meanSum ν J Z + η / 2 * L ≤ score I Y p
  linarith

section Pullback

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} {f : Ξ → Ω × Λ}

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- Pull a measurable score event back to any master random source having the right joint law. -/
theorem measure_score_event (h : Stages μ ν I J Y Z b₁ b₂) (hf : MeasurePreserving f ρ (μ.prod ν))
    {s : Set ℝ} (hs : MeasurableSet s) :
    ρ.real {x | score I Y (f x) ∈ s} = (μ.prod ν).real {p | score I Y p ∈ s} :=
  hf.measureReal_preimage (s := score I Y ⁻¹' s) (hs.preimage h.measurable_score).nullMeasurableSet

/-- Two-sided estimate on the master source, e.g. with `measurePreserving_uniformSplit`. -/
theorem measure_abs_sub_mean_map (h : Stages μ ν I J Y Z b₁ b₂) (hf : MeasurePreserving f ρ (μ.prod ν))
    {ε C L : ℝ} (hε : 0 < ε) (hC : 0 < C) (hL : 0 ≤ L) (h₁ : b₁ ≤ cap ε C) (h₂ : b₂ ≤ cap ε C)
    (hM : meanSum ν J Z ≤ C * L) :
    ρ.real {x | ε * L ≤ |score I Y (f x) - meanSum ν J Z|} ≤ 2 * exp (-3 * L) :=
  (h.measure_score_event hf (s := {u | ε * L ≤ |u - meanSum ν J Z|})
    (measurableSet_le measurable_const (measurable_id.sub measurable_const).abs)).trans_le
    (h.measure_abs_sub_mean hε hC hL h₁ h₂ hM)

/-- Tiny-mean estimate on the master source; the split may be chosen afresh for each target. -/
theorem measure_upper_tiny_map (h : Stages μ ν I J Y Z b₁ b₂) (hf : MeasurePreserving f ρ (μ.prod ν))
    {η L : ℝ} (hη : 0 < η) (hL : 0 ≤ L) (h₁ : b₁ ≤ η / 2000) (h₂ : b₂ ≤ η / 2000)
    (hM : meanSum ν J Z ≤ η * L / 2) :
    ρ.real {x | η * L ≤ score I Y (f x)} ≤ exp (-3 * L) :=
  (h.measure_score_event hf (s := Set.Ici (η * L)) measurableSet_Ici).trans_le
    (h.measure_upper_tiny hη hL h₁ h₂ hM)

end Pullback
end Stages

section Tables

open MeasureTheory.Measure

variable {K : Type*} {α : K → Type*}

/-- Read leaf coordinates `A` and hub coordinates `B` from one master table. Ignored
coordinates are allowed. In particular one can use a different split for each target `n`. -/
def splitTable (A B : Set K) (x : ∀ k, α k) : ((k : A) → α k) × ((k : B) → α k) :=
  (A.domRestrict x, B.domRestrict x)

variable [∀ k, MeasurableSpace (α k)]

/-- The two subvectors have exactly the product of the two subtable laws. This is true for
arbitrary disjoint coordinate sets (even infinite), not only for finite cylinders. -/
theorem measurePreserving_splitTable (P : (k : K) → Measure (α k)) [∀ k, IsProbabilityMeasure (P k)]
    {A B : Set K} (hAB : Disjoint A B) : MeasurePreserving (splitTable (α := α) A B)
      (infinitePi P) ((infinitePi (fun k : A ↦ P k)).prod (infinitePi (fun k : B ↦ P k))) := by
  let side : Bool → Set K | false => A | true => B
  have hd : Pairwise (fun i j ↦ Disjoint (side i) (side j)) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hAB
    · exact hAB.symm
    · exact (hij rfl).elim
  have hi : IndepFun (A.domRestrict (π := α)) (B.domRestrict (π := α)) (infinitePi P) :=
    (E66Product.iIndepFun_infinitePi_domRestrict P side hd).indepFun (show false ≠ true by decide)
  have hm (s : Set K) : (infinitePi P).map (s.domRestrict (π := α)) = infinitePi (fun k : s ↦ P k) :=
    map_infinitePi_infinitePi_of_inj (P := P) (f := fun k : s ↦ k.1) Subtype.val_injective
  exact ⟨A.measurable_restrict.prodMk B.measurable_restrict,
    (hi.map_prod_eq_prod_map_map A.measurable_restrict.aemeasurable B.measurable_restrict.aemeasurable).trans
      (by rw [hm A, hm B])⟩

/-- Product of independent finite uniform coordinates, e.g. one `Fin (p k)` or entire
finite shift table per macro key `k`. No finiteness assumption on the key type. -/
abbrev uniformTable (α : K → Type*) [∀ k, MeasurableSpace (α k)] [∀ k, Finite (α k)]
    [∀ k, Nonempty (α k)] : Measure (∀ k, α k) :=
  infinitePi (fun k ↦ uniformOn (Set.univ : Set (α k)))

/-- Ready-to-use master-table split for `Stages.measure_abs_sub_mean_map` and
`Stages.measure_upper_tiny_map`. For a partition choose `B = Aᶜ`. -/
theorem measurePreserving_uniformSplit [∀ k, Finite (α k)] [∀ k, Nonempty (α k)]
    {A B : Set K} (hAB : Disjoint A B) : MeasurePreserving (splitTable (α := α) A B)
      (uniformTable α) ((uniformTable (fun k : A ↦ α k)).prod (uniformTable (fun k : B ↦ α k))) :=
  measurePreserving_splitTable (fun k ↦ uniformOn (Set.univ : Set (α k))) hAB

/-- Any finite-coordinate query on discrete finite entries is measurable, even though the
master table itself may have infinitely many entries. -/
theorem measurable_of_dependsOn_finset [∀ k, Finite (α k)] [∀ k, MeasurableSingletonClass (α k)]
    {γ : Type*} [MeasurableSpace γ] [Nonempty γ] {g : (∀ k, α k) → γ} (s : Finset K)
    (hg : DependsOn g (s : Set K)) : Measurable g := by
  obtain ⟨g', rfl⟩ := dependsOn_iff_exists_comp.mp hg
  exact (measurable_of_finite g').comp (s : Set K).measurable_restrict

open scoped Classical in
/-- Compute a whole finite-block mean on the infinite uniform table as the arithmetic
average over assignments to that block, including for the empty block. -/
theorem integral_restrict_uniformTable [∀ k, Fintype (α k)] [∀ k, Nonempty (α k)]
    [∀ k, MeasurableSingletonClass (α k)] (s : Finset K) (g : ((k : s) → α k) → ℝ) :
    (∫ x, g (s.restrict x) ∂uniformTable α) =
      (∑ x, g x) / Fintype.card ((k : s) → α k) := by
  classical
  rw [uniformTable, integral_restrict_infinitePi _ (measurable_of_finite g).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  simp [measureReal_def, pi_singleton, uniformOn_univ, smul_eq_mul,
    div_eq_mul_inv, mul_comm]
  rw [← Finset.sum_mul, mul_comm]

variable {D : Type*} {β : D → Type*} [∀ d, MeasurableSpace (β d)]

/-- Constructor on two coordinate products. Leaf support sets need only be disjoint **at
fixed hub table** `l`, and may even vary with `l`. Each leaf score may look at the *entire*
hub table. There is no restriction on interactions inside a leaf score or inside a hub score.
Use `P k = uniformOn Set.univ` and `Q d = uniformOn Set.univ` for finite uniform entries. -/
theorem Stages.of_disjoint_blocks
    (P : (k : K) → Measure (α k)) (Q : (d : D) → Measure (β d))
    [∀ k, IsProbabilityMeasure (P k)] [∀ d, IsProbabilityMeasure (Q d)]
    {Y : ι → (∀ k, α k) → (∀ d, β d) → ℝ} {Z : κ → (∀ d, β d) → ℝ}
    (U : (∀ d, β d) → I → Set K) (V : J → Set D)
    (hU : ∀ l, Pairwise (fun i i' ↦ Disjoint (U l i) (U l i')))
    (hV : Pairwise (fun j j' ↦ Disjoint (V j) (V j')))
    (hmY : ∀ i ∈ I, Measurable (Function.uncurry (Y i)))
    (hdY : ∀ l (i : I), DependsOn (fun ω ↦ Y i ω l) (U l i))
    (hmZ : ∀ j ∈ J, Measurable (Z j)) (hdZ : ∀ j : J, DependsOn (Z j) (V j))
    (hbY : ∀ i ∈ I, ∀ᵐ p ∂(infinitePi P).prod (infinitePi Q), Y i p.1 p.2 ∈ Set.Icc 0 b₁)
    (hbZ : ∀ j ∈ J, ∀ᵐ l ∂infinitePi Q, Z j l ∈ Set.Icc 0 b₂)
    (he : ∀ᵐ l ∂infinitePi Q, meanSum (infinitePi P) I (fun i ω ↦ Y i ω l) = ∑ j ∈ J, Z j l) :
    Stages (infinitePi P) (infinitePi Q) I J Y Z b₁ b₂ where
  leaf_meas := hmY
  leaf_bound := hbY
  leaf_indep := ae_of_all _ fun l ↦ E66Product.iIndepFun_infinitePi_of_dependsOn P (U l) (hU l)
    (fun i ↦ (hmY i i.2).of_uncurry_right) (hdY l)
  hub_meas j hj := (hmZ j hj).aemeasurable
  hub_bound := hbZ
  hub_indep := E66Product.iIndepFun_infinitePi_of_dependsOn Q V hV (fun j ↦ hmZ j j.2) hdZ
  mean_eq := he

end Tables
end E66Hub
