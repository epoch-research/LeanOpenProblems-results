import Submission.E22Palm.Counts
import Submission.Scratch7Birkhoff.Main

/-!
# Bilateral integer rates in a line-Palm strip

The observer statistic `cellRate` and the exact test `rateEligible` depend **only** on
physical cell counts, not on a probability law, a conditional-expectation representative,
or an enumeration of time iterates. `HasCellRate` includes finiteness of every integer cell:
`ENNReal.toReal ⊤ = 0` never certifies a spurious finite rate.

Birkhoff is applied to `Observers.rootedProb`. Its limit is identified on the original,
**unnormalized** strip with `palmCondRate`. Set integrals and deletion budgets below
are all for the unnormalized measure. No ergodicity or global finite-measure assumption.
-/

noncomputable section
open MeasureTheory MeasurableSpace Set Filter LeanPool.PointwiseBirkhoff
open scoped ENNReal Topology MeasureTheory

namespace Erdos101.LinePalm

variable {X : Type*}

/-- Sum of actual real cell masses divided by window length. `j=1` reads `[0,n)`;
`j=-1` reads the cells `0,-1,...,1-n`, i.e. `[1-n,1)`. -/
def cellMean (C : ℤ → X → ℝ≥0∞) (j : ℤ) (n : ℕ) (x : X) : ℝ :=
  (∑ k ∈ Finset.range n, (C ((k : ℤ) * j) x).toReal) / (n : ℝ)

/-- Measure-independent version of the rate. Off the set of convergence this is just a
limsup in `ℝ`; eligibility always tests actual convergence as well. -/
def cellRate (C : ℤ → X → ℝ≥0∞) (x : X) : ℝ :=
  limsup (fun n => cellMean C 1 n x) atTop

/-- Both windows have the same finite real limit, and all local counts are genuine. -/
structure HasCellRate (C : ℤ → X → ℝ≥0∞) (x : X) (r : ℝ) : Prop where
  finite (d : ℤ) : C d x ≠ ∞
  forward : Tendsto (fun n => cellMean C 1 n x) atTop (𝓝 r)
  backward : Tendsto (fun n => cellMean C (-1) n x) atTop (𝓝 r)

theorem HasCellRate.rate_eq {C : ℤ → X → ℝ≥0∞} {x : X} {r : ℝ} (hr : HasCellRate C x r) :
    cellRate C x = r := hr.forward.limsup_eq

theorem HasCellRate.nonneg {C : ℤ → X → ℝ≥0∞} {x : X} {r : ℝ} (hr : HasCellRate C x r) :
    0 ≤ r := ge_of_tendsto' hr.forward fun n => by unfold cellMean; positivity

/-- Exact observable eligibility; no quantification over exceptional observers or null sets. -/
def rateEligible (C : ℤ → X → ℝ≥0∞) (c : ℝ) : Set X :=
  {x | ∃ r : ℝ, c ≤ r ∧ HasCellRate C x r}

theorem mem_rateEligible {C : ℤ → X → ℝ≥0∞} {c : ℝ} {x : X} :
    x ∈ rateEligible C c ↔ c ≤ cellRate C x ∧ HasCellRate C x (cellRate C x) := by
  constructor
  · rintro ⟨r, hc, hr⟩
    rw [hr.rate_eq]; exact ⟨hc, hr⟩
  · exact fun h => ⟨_, h⟩

variable [mX : MeasurableSpace X] {μ : Measure X} {A : Observers X μ} {C : ℤ → X → ℝ≥0∞}

/-- Measurable physical unit cells, horizontally covariant, vertically unchanged. -/
structure CellLaw (A : Observers X μ) (C : ℤ → X → ℝ≥0∞) : Prop where
  meas (d : ℤ) : Measurable (C d)
  cov (d t k : ℤ) (x : X) : C d (A.shift t k x) = C (t+d) x

/-- Apply all the rate theorems to the actual weighted event roster. -/
theorem cellCount_law {I : Type*} [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    [SFinite μ] (A : Observers X μ) (P : Roster A I) {t : X × I → ℝ} {w : X × I → ℝ≥0∞}
    (ht : Measurable t) (hw : Measurable w)
    (htc : ∀ n k z, t ((labelled A P).shift n k z) = t z - n)
    (hwc : ∀ n k z, w ((labelled A P).shift n k z) = w z) : CellLaw A (cellCount t w) :=
  ⟨measurable_cellCount ht hw, cellCount_covariant A P htc hwc⟩

namespace CellLaw

variable (H : CellLaw A C)
include H

theorem measurable_cellMean (j : ℤ) (n : ℕ) : Measurable (cellMean C j n) :=
  ((Finset.range n).measurable_sum fun _ _ => (H.meas _).ennreal_toReal).div_const _

theorem measurable_cellRate : Measurable (cellRate C) :=
  Measurable.limsup (H.measurable_cellMean 1)

theorem measurableSet_rateEligible (c : ℝ) : MeasurableSet (rateEligible C c) := by
  have hfin : MeasurableSet {x | ∀ d, C d x ≠ ∞} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun d => ((H.meas d) (measurableSet_singleton ∞)).compl
  have hpm (j : ℤ) := measurableSet_tendsto_fun (l := atTop) (H.measurable_cellMean j)
    H.measurable_cellRate
  convert! (measurableSet_le (measurable_const (a := c)) H.measurable_cellRate).inter
    (hfin.inter ((hpm 1).inter (hpm (-1)))) using 1
  ext x
  exact mem_rateEligible.trans (and_congr_right fun _ => ⟨fun r => ⟨r.1, r.2, r.3⟩,
    fun ⟨hf, hp, hm⟩ => ⟨hf, hp, hm⟩⟩)

theorem cellMean_vert (j : ℤ) (n : ℕ) (k : ℤ) (x : X) :
    cellMean C j n (A.shift 0 k x) = cellMean C j n x := by simp only [cellMean, H.cov, zero_add]

theorem cellRate_vert (k : ℤ) (x : X) : cellRate C (A.shift 0 k x) = cellRate C x := by
  simp only [cellRate, H.cellMean_vert]

theorem hasCellRate_vert (k : ℤ) (x : X) (r : ℝ) :
    HasCellRate C (A.shift 0 k x) r ↔ HasCellRate C x r := by
  constructor <;> intro h <;> rcases h with ⟨hf, hp, hm⟩ <;>
    exact ⟨by simpa only [H.cov, zero_add] using hf,
      by simpa only [H.cellMean_vert] using hp, by simpa only [H.cellMean_vert] using hm⟩

theorem rateEligible_vert (c : ℝ) (k : ℤ) (x : X) :
    A.shift 0 k x ∈ rateEligible C c ↔ x ∈ rateEligible C c := by
  simp only [rateEligible, mem_ofPred_eq, H.hasCellRate_vert]

end CellLaw

/-- The *unnormalized* conditional intensity for the fixed invariant σ-algebra.
This is convenient for conditional expectation arguments across pruning stages. -/
def palmCondRate (A : Observers X μ) (m b : X → ℝ) (C : ℤ → X → ℝ≥0∞) : X → ℝ :=
  invCondexp (μ.restrict (strip b)) (A.step m b 1) (fun x => (C 0 x).toReal)

private theorem invariants_inverse (e : X ≃ᵐ X) : invariants (⇑e.symm) = invariants (⇑e) := by
  ext s
  rw [measurableSet_invariants, measurableSet_invariants]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · calc ⇑e ⁻¹' s = ⇑e ⁻¹' (⇑e.symm ⁻¹' s) := congrArg _ h.symm
         _ = s := by ext; simp
  · calc ⇑e.symm ⁻¹' s = ⇑e.symm ⁻¹' (⇑e ⁻¹' s) := congrArg _ h.symm
         _ = s := by ext; simp

private theorem rootedProb_condExp {b : X → ℝ} (h0 : μ (strip b) ≠ 0) (hfin : μ (strip b) ≠ ∞)
    {f : X → ℝ} (T : X → X)
    (hf : Integrable f (μ.restrict (strip b))) :
    (Observers.rootedProb h0 hfin : Measure X)[f | invariants T] =ᵐ[μ.restrict (strip b)]
      (μ.restrict (strip b))[f | invariants T] := by
  let ρ := μ.restrict (strip b)
  let ν : Measure X := Observers.rootedProb h0 hfin
  let a := (μ (strip b))⁻¹
  have ha0 : a ≠ 0 := ENNReal.inv_ne_zero.2 hfin
  have haf : a ≠ ∞ := ENNReal.inv_ne_top.2 h0
  let : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr hfin
  have hfν : Integrable f ν := hf.smul_measure haf
  have hi : Integrable (ν[f | invariants T]) ρ :=
    (integrable_smul_measure ha0 haf).mp (show Integrable (ν[f | invariants T]) ν from integrable_condExp)
  change ν[f | invariants T] =ᵐ[ρ] ρ[f | invariants T]
  apply ae_eq_condExp_of_forall_setIntegral_eq (invariants_le T) hf (fun _ _ _ => hi.integrableOn) _
    stronglyMeasurable_condExp.aestronglyMeasurable
  intro s hs _
  have h : ∫ x in s, ν[f | invariants T] x ∂ν = ∫ x in s, f x ∂ν := setIntegral_condExp (invariants_le T) hfν hs
  change ∫ x in s, ν[f | invariants T] x ∂(a • ρ) = ∫ x in s, f x ∂(a • ρ) at h
  simp only [Measure.restrict_smul, integral_smul_measure, smul_eq_mul] at h
  exact mul_left_cancel₀ (ENNReal.toReal_pos ha0 haf).ne' h

namespace CellLaw

variable (H : CellLaw A C) {m b : X → ℝ} (h : A.LineLaw m b) (hm : Measurable m) (hb : Measurable b)
  (h0 : μ (strip b) ≠ 0) (hfin : μ (strip b) ≠ ∞)
  (hcell : ∫⁻ x in strip b, C 0 x ∂μ ≠ ∞)

include H h

/-- For each integer `j`, averaging by the line-root automorphism reads the ordinary cells
in their original observer. This identity uses no a.e. replacements whatsoever. -/
theorem birkhoffAverage_eq_cellMean (j : ℤ) (n : ℕ) (x : X) :
    birkhoffAverage ℝ (A.step m b j) (fun z => (C 0 z).toReal) n x = cellMean C j n x := by
  simp only [cellMean, birkhoffAverage, birkhoffSum, smul_eq_mul, div_eq_inv_mul,
    A.cell_iterate h C H.cov]

include hm hb hcell

/-- All integer cells are finite on one conull strip set. In particular lack of local
finiteness cannot be hidden by `toReal`. -/
theorem ae_cells_ne_top_strip : ∀ᵐ x ∂μ.restrict (strip b), ∀ d, C d x ≠ ∞ := by
  apply ae_all_iff.mpr
  intro d
  have H0 := ae_lt_top (H.meas 0) hcell
  have hd := (A.lineTime_preserving h hm hb d).quasiMeasurePreserving.ae H0
  filter_upwards [hd] with x hx
  change C 0 (A.shift d _ x) < ∞ at hx
  simpa only [H.cov, add_zero] using hx.ne

include h0 hfin

/-- **Bilateral Palm theorem**: real forward/backward rates of the actual cells coincide
with the unnormalized conditional expectation on one conull set. -/
theorem ae_hasCellRate_cond_strip :
    ∀ᵐ x ∂μ.restrict (strip b), HasCellRate C x (palmCondRate A m b C x) := by
  let e := A.lineTime h hm hb 1
  let ρ := μ.restrict (strip b)
  let ν : Measure X := Observers.rootedProb h0 hfin
  let f := fun x => (C 0 x).toReal
  have hf : Integrable f ρ := integrable_toReal_of_lintegral_ne_top (H.meas 0).aemeasurable hcell
  have hfν : Integrable f ν := hf.smul_measure (ENNReal.inv_ne_top.2 h0)
  have he : MeasurePreserving (⇑e) ν ν := A.lineTime_preserving_prob h hm hb h0 hfin 1
  have hp := birkhoffErgodicTheorem' ν he hfν
  have hn := birkhoffErgodicTheorem' ν (MeasurePreserving.symm e he) hfν
  simp only [invCondexp, invariants_inverse e] at hn
  have hboth := (Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 hfin)).mp (hp.and hn)
  have heq := rootedProb_condExp h0 hfin (⇑e) hf
  filter_upwards [H.ae_cells_ne_top_strip h hm hb hcell, hboth, heq] with x hx hfwd hxeq
  refine ⟨hx, ?_, ?_⟩
  · change Tendsto (fun n => cellMean C 1 n x) atTop (𝓝 (ρ[f | invariants (⇑e)] x))
    rw [← hxeq]
    exact hfwd.1.congr fun n => H.birkhoffAverage_eq_cellMean h 1 n x
  · change Tendsto (fun n => cellMean C (-1) n x) atTop (𝓝 (ρ[f | invariants (⇑e)] x))
    rw [← hxeq]
    exact hfwd.2.congr fun n => H.birkhoffAverage_eq_cellMean h (-1) n x

/-- A law-independent Borel version of the conditional rate on the unnormalized strip. -/
theorem ae_cellRate_eq_cond : cellRate C =ᵐ[μ.restrict (strip b)] palmCondRate A m b C :=
  (H.ae_hasCellRate_cond_strip h hm hb h0 hfin hcell).mono fun _ hx => hx.rate_eq

theorem ae_hasCellRate_strip : ∀ᵐ x ∂μ.restrict (strip b), HasCellRate C x (cellRate C x) :=
  (H.ae_hasCellRate_cond_strip h hm hb h0 hfin hcell).mono fun _ hx => hx.rate_eq.symm ▸ hx

/-- Integrability on the original, unnormalized strip, not just the normalized law. -/
theorem integrable_cellRate : Integrable (cellRate C) (μ.restrict (strip b)) :=
  (show Integrable (palmCondRate A m b C) _ from integrable_condExp).congr
    (H.ae_cellRate_eq_cond h hm hb h0 hfin hcell).symm

/-- The exact unnormalized deleted-set identity. Null-measurability and invariance *modulo*
the strip's null sets suffice. -/
theorem setIntegral_cellRate {D : Set X} (hD : NullMeasurableSet D (μ.restrict (strip b)))
    (hDinv : A.step m b 1 ⁻¹' D =ᵐ[μ.restrict (strip b)] D) :
    ∫ x in D, cellRate C x ∂μ.restrict (strip b) =
      ∫ x in D, (C 0 x).toReal ∂μ.restrict (strip b) := by
  let : IsFiniteMeasure (μ.restrict (strip b)) := isFiniteMeasure_restrict.mpr hfin
  rcases (A.lineTime_preserving h hm hb 1).quasiMeasurePreserving.exists_preimage_eq_of_preimage_ae
    hD hDinv with ⟨s, hs, heq, hi⟩
  rw [← Measure.restrict_congr_set heq]
  calc
    _ = ∫ x in s, palmCondRate A m b C x ∂μ.restrict (strip b) :=
      integral_congr_ae (ae_restrict_of_ae (H.ae_cellRate_eq_cond h hm hb h0 hfin hcell))
    _ = _ := setIntegral_condExp (invariants_le (A.step m b 1))
      (integrable_toReal_of_lintegral_ne_top (H.meas 0).aemeasurable hcell)
      (measurableSet_invariants.mpr ⟨hs, hi⟩)

/-- Fixed invariant σ-algebra/comparison under the *probability* used by probability-only
Birkhoff/pruning APIs. Rescaling the measure changes neither the rate nor the exceptional sets. -/
theorem ae_cellRate_eq_rootedProb_cond :
    cellRate C =ᵐ[(Observers.rootedProb h0 hfin : Measure X)]
      invCondexp (Observers.rootedProb h0 hfin) (A.step m b 1) (fun x => (C 0 x).toReal) := by
  apply (Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 hfin)).mpr
  exact (H.ae_cellRate_eq_cond h hm hb h0 hfin hcell).trans
    (rootedProb_condExp h0 hfin (A.step m b 1)
      (integrable_toReal_of_lintegral_ne_top (H.meas 0).aemeasurable hcell)).symm

/-- Intensity identity with *no* `toReal` on the count side. Both integrals are over the
same unnormalized restricted strip. -/
theorem lintegral_cell_eq_rate {D : Set X} (hD : NullMeasurableSet D (μ.restrict (strip b)))
    (hDinv : A.step m b 1 ⁻¹' D =ᵐ[μ.restrict (strip b)] D) :
    ∫⁻ x in D, C 0 x ∂μ.restrict (strip b) =
      ∫⁻ x in D, ENNReal.ofReal (cellRate C x) ∂μ.restrict (strip b) := by
  have hC := integrable_toReal_of_lintegral_ne_top (H.meas 0).aemeasurable hcell
  have hi := H.integrable_cellRate h hm hb h0 hfin hcell
  have hR := H.ae_hasCellRate_strip h hm hb h0 hfin hcell
  rw [← ofReal_integral_eq_lintegral_ofReal hi.restrict (ae_restrict_of_ae (hR.mono fun _ z => z.nonneg)),
    H.setIntegral_cellRate h hm hb h0 hfin hcell hD hDinv,
    ofReal_integral_eq_lintegral_ofReal hC.restrict (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  exact lintegral_congr_ae (ae_restrict_of_ae (hR.mono fun _ z => (ENNReal.ofReal_toReal (z.finite 0)).symm))

/-- Deleted line-cell intensity is at most threshold times deleted *line intensity*.
`D` may be invariant only modulo strip-null sets. No probability mass factor is missing. -/
theorem deleted_intensity_le {c : ℝ} {D : Set X} (hD : NullMeasurableSet D (μ.restrict (strip b)))
    (hDinv : A.step m b 1 ⁻¹' D =ᵐ[μ.restrict (strip b)] D)
    (hlow : ∀ᵐ x ∂(μ.restrict (strip b)).restrict D, cellRate C x ≤ c) :
    ∫⁻ x in D, C 0 x ∂μ.restrict (strip b) ≤ ENNReal.ofReal c * (μ.restrict (strip b)) D := by
  rw [H.lintegral_cell_eq_rate h hm hb h0 hfin hcell hD hDinv, ← setLIntegral_const]
  exact lintegral_mono_ae (hlow.mono fun _ => ENNReal.ofReal_le_ofReal)

/-- A low-rate deletion can use the *exact*, observable two-limit test, not an a.e.-chosen
conditional expectation. This also applies when `D` is just the newly deleted part. -/
theorem deleted_intensity_le_of_ineligible {c : ℝ} {D : Set X}
    (hD : NullMeasurableSet D (μ.restrict (strip b)))
    (hDinv : A.step m b 1 ⁻¹' D =ᵐ[μ.restrict (strip b)] D)
    (hlow : ∀ᵐ x ∂(μ.restrict (strip b)).restrict D, x ∉ rateEligible C c) :
    ∫⁻ x in D, C 0 x ∂μ.restrict (strip b) ≤ ENNReal.ofReal c * (μ.restrict (strip b)) D := by
  apply H.deleted_intensity_le h hm hb h0 hfin hcell hD hDinv
  filter_upwards [hlow, ae_restrict_of_ae (H.ae_hasCellRate_strip h hm hb h0 hfin hcell)] with x hx hr
  exact le_of_not_ge fun hc => hx ⟨_, hc, hr⟩

/-- One conull set of ambient observers, not merely of the strip measure. -/
theorem ae_hasCellRate : ∀ᵐ x ∂μ, HasCellRate C x (cellRate C x) := by
  apply A.ae_from_strip hb (A.vert_intercept h) _ (H.ae_hasCellRate_strip h hm hb h0 hfin hcell)
  intro k x
  simp only [H.cellRate_vert, H.hasCellRate_vert]

end CellLaw

/-- For an enumerated line roster the conull observer assertion says that *every* named line
in a.e. sample has both finite physical time rates, with no independence or exchangeability. -/
theorem ae_every_line_hasCellRate {J : Type*} [MeasurableSpace J] [Countable J]
    [MeasurableSingletonClass J] [SFinite μ] (B : Observers X μ) (Q : Roster B J)
    {C : ℤ → (X × J) → ℝ≥0∞} (H : CellLaw (labelled B Q) C)
    {m b : X × J → ℝ} (h : (labelled B Q).LineLaw m b) (hm : Measurable m) (hb : Measurable b)
    (h0 : (μ.prod Measure.count) (strip b) ≠ 0) (hfin : (μ.prod Measure.count) (strip b) ≠ ∞)
    (hcell : ∫⁻ z in strip b, C 0 z ∂μ.prod Measure.count ≠ ∞) :
    ∀ᵐ x ∂μ, ∀ i : J, HasCellRate C (x,i) (cellRate C (x,i)) := by
  simpa only [Measure.ae_count_iff] using
    Measure.ae_ae_of_ae_prod (H.ae_hasCellRate h hm hb h0 hfin hcell)

end Erdos101.LinePalm
