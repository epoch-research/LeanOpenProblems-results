import Submission.E22Palm.Discrete

/-!
# Label permutations and incidence-flag intensities

A stationary countable roster over a probability space supplies a measure-preserving observer
action on `sample × label` for the Campbell counting measure. Attaching another such roster
(for instance the entire event roster), compare line-root and unit-cell flag intensities.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace Erdos101.LinePalm

variable {X I : Type*} [MeasurableSpace X] [MeasurableSpace I]
    [Countable I] [MeasurableSingletonClass I] {μ : Measure X}

/-- Countably named labels, with a permutation every time the ambient chart moves. -/
structure Roster (A : Observers X μ) (I : Type*) [MeasurableSpace I] where
  perm : ℤ → ℤ → X → I ≃ I
  meas (n j i) : Measurable fun x => perm n j x i
  zero (x i) : perm 0 0 x i = i
  add (t k u j x i) : perm t k (A.shift u j x) (perm u j x i) = perm (t+u) (k+j) x i

variable (A : Observers X μ) (P : Roster A I)

/-- Counting measure is unchanged by a countable measurable label permutation. -/
private theorem perm_count (e : I ≃ I) : Measure.map e Measure.count = Measure.count := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (measurable_of_countable _), lintegral_count, lintegral_count]
  exact e.tsum_eq f

/-- Campbell measure on observer and label; the cocycle can retag labels arbitrarily. -/
def labelled [SFinite μ] : Observers (X × I) (μ.prod Measure.count) where
  shift t j p := (A.shift t j p.1, P.perm t j p.1 p.2)
  zero p := Prod.ext (A.zero p.1) (P.zero p.1 p.2)
  add t k u j p := Prod.ext (A.add t k u j p.1) (P.add t k u j p.1 p.2)
  preserving t j := (A.preserving t j).skew_product
    (measurable_from_prod_countable_left (P.meas t j)) <|
    ae_of_all _ fun x => perm_count (P.perm t j x)

/-- The intensity integral of an arbitrary labelled statistic on the intercept strip. -/
theorem sum_in_strip {b : X × I → ℝ} (hb : Measurable b)
    {f : X × I → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z in strip b, f z ∂μ.prod Measure.count =
      ∫⁻ x, ∑' i, (strip b).indicator f (x,i) ∂μ := by
  classical
  rw [← lintegral_indicator (measurableSet_strip hb), lintegral_prod _
    (hf.indicator (measurableSet_strip hb)).aemeasurable]
  simp only [lintegral_count]

/-- Projecting a full-measure line property from the Palm law to *every* line of a.e. sample.
Both sides concern actual names, not exchangeable fictitious Palm particles. -/
theorem ae_every_label [SFinite μ] {p : X × I → Prop} {b : X × I → ℝ} (hb : Measurable b)
    (hv : ∀ k x, b ((labelled A P).shift 0 k x) = b x-k)
    (hp : ∀ k x, p ((labelled A P).shift 0 k x) ↔ p x)
    (hr : ∀ᵐ x ∂(μ.prod Measure.count).restrict (strip b), p x) :
    ∀ᵐ x ∂μ, ∀ i, p (x,i) := by
  simpa only [Measure.ae_count_iff] using
    Measure.ae_ae_of_ae_prod ((labelled A P).ae_from_strip hb hv hp hr)

/-- Integrating out the flag name, change observability at a line's intercept to observability at
an incident event's ordinate. The weight can select/deletions of flags as well as time cells,
provided it is invariant under vertical changes of observer. No second moment is needed. -/
theorem compensate [SFinite μ] {b : X → ℝ} {y : X × I → ℝ}
    (hb : Measurable b) (hy : Measurable y)
    (hvb : ∀ k x, b (A.shift 0 k x) = b x-k)
    (hvy : ∀ k x, y ((labelled A P).shift 0 k x) = y x-k)
    (w : X × I → ℝ≥0∞) (hw : Measurable w)
    (hv : ∀ k x, w ((labelled A P).shift 0 k x) = w x) :
    ∫⁻ x in strip b, ∑' i, w (x,i) ∂μ =
      ∫⁻ x, ∑' i, (strip y).indicator w (x,i) ∂μ := by
  classical
  let b' : X × I → ℝ := b ∘ Prod.fst
  have hb' : Measurable b' := hb.comp measurable_fst
  have hbv : ∀ k x, b' ((labelled A P).shift 0 k x) = b' x-k := fun k x => hvb k x.1
  calc
    ∫⁻ x in strip b, ∑' i, w (x,i) ∂μ =
      ∫⁻ x, ∑' i, (strip b').indicator w (x,i) ∂μ := by
        rw [← lintegral_indicator (measurableSet_strip hb)]
        apply lintegral_congr
        intro x
        by_cases hx : x ∈ strip b
        · simp only [Set.indicator_of_mem hx]
          exact tsum_congr fun i => (Set.indicator_of_mem (show (x,i) ∈ strip b' from hx) w).symm
        · simp only [Set.indicator_of_notMem hx]
          symm
          simpa only [tsum_zero] using tsum_congr (fun i =>
            Set.indicator_of_notMem (show (x,i) ∉ strip b' from hx) w)
    _ = ∫⁻ x in strip y, w x ∂μ.prod Measure.count := by
      rw [← sum_in_strip hb' hw]
      exact (labelled A P).change_strip hb' hy hbv hvy w hv
    _ = _ := sum_in_strip hy hw

/-- In a time-rooted strip, retagging cannot change the number of incident marks in a given
physical time cell. Useful with `cell_iterate` and time-window Birkhoff. -/
def cellCount (t : X × I → ℝ) (w : X × I → ℝ≥0∞) (d : ℤ) (x : X) : ℝ≥0∞ :=
  ∑' i, (Ico (d:ℝ) (d+1)).indicator (fun _ => w (x,i)) (t (x,i))

omit [MeasurableSingletonClass I] in
theorem measurable_cellCount {t : X × I → ℝ} {w : X × I → ℝ≥0∞}
    (ht : Measurable t) (hw : Measurable w) (d : ℤ) : Measurable (cellCount t w d) := by
  unfold cellCount
  classical
  apply Measurable.tsum
  intro i
  have hi : Measurable fun x : X => (x,i) := measurable_id.prodMk measurable_const
  simp only [Set.indicator_apply]
  exact Measurable.ite ((ht.comp hi) measurableSet_Ico) (hw.comp hi) measurable_const

theorem cellCount_covariant [SFinite μ] {t : X × I → ℝ} {w : X × I → ℝ≥0∞}
    (ht : ∀ n k z, t ((labelled A P).shift n k z) = t z - n)
    (hw : ∀ n k z, w ((labelled A P).shift n k z) = w z)
    (d n k x) : cellCount t w d (A.shift n k x) = cellCount t w (n+d) x := by
  classical
  unfold cellCount
  rw [← (P.perm n k x).tsum_eq]
  apply tsum_congr
  intro i
  have h1 := ht n k (x,i)
  have h2 := hw n k (x,i)
  change t (A.shift n k x, P.perm n k x i) = _ at h1
  change w (A.shift n k x, P.perm n k x i) = _ at h2
  simp only [Set.indicator_apply, h1, h2, Set.mem_Ico, Int.cast_add]
  congr 1
  apply propext
  constructor <;> rintro ⟨h3,h4⟩ <;> constructor <;> linarith

/-- Fubini and compensation directly on incidence flags with their *real* time and ordinate.
Here `x` comprises the sample plus its chosen physical line; `i` names an event.
For non-incidences set the weight `w` to zero. -/
theorem cell_compensate [SFinite μ] {b : X → ℝ} {y t w : X × I → ℝ}
    (hb : Measurable b) (hy : Measurable y) (ht : Measurable t) (hw : Measurable w)
    (hvb : ∀ k x, b (A.shift 0 k x) = b x-k)
    (hvy : ∀ k z, y ((labelled A P).shift 0 k z) = y z-k)
    (hvt : ∀ k z, t ((labelled A P).shift 0 k z) = t z)
    (hvw : ∀ k z, w ((labelled A P).shift 0 k z) = w z) (d : ℤ) :
    ∫⁻ x in strip b, cellCount t (fun z => ENNReal.ofReal (w z)) d x ∂μ =
      ∫⁻ x, ∑' i, if t (x,i) ∈ Ico (d:ℝ) (d+1) ∧ y (x,i) ∈ Ico 0 1
                     then ENNReal.ofReal (w (x,i)) else 0 ∂μ := by
  classical
  let W : X × I → ℝ≥0∞ := (t ⁻¹' Ico (d:ℝ) (d+1)).indicator (fun z => ENNReal.ofReal (w z))
  have hW : Measurable W := hw.ennreal_ofReal.indicator (ht measurableSet_Ico)
  have hWv : ∀ k z, W ((labelled A P).shift 0 k z) = W z := by
    intro k z; simp only [W, Set.indicator_apply, Set.mem_preimage, hvt, hvw]
  convert compensate A P hb hy hvb hvy W hW hWv using 1
  · refine lintegral_congr fun x => tsum_congr fun i => ?_
    simp only [W, Set.indicator_apply, Set.mem_preimage]
  · refine lintegral_congr fun x => tsum_congr fun i => ?_
    simp only [W, strip, Set.indicator_apply, Set.mem_preimage]; split_ifs <;> tauto

end Erdos101.LinePalm
