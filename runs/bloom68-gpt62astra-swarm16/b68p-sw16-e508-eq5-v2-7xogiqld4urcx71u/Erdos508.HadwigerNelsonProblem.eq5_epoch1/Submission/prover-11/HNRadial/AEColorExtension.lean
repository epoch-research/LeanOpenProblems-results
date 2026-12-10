import Mathlib

/-! Pointwise regularization of a.e.-proper finite colorings on the Euclidean plane, via the density filter at zero. -/
namespace PlaneAEColor
open MeasureTheory Set Filter Metric Topology
open scoped ENNReal symmDiff
abbrev E := EuclideanSpace ℝ (Fin 2)

noncomputable def densityAtZero : Filter E where
  sets := {s | Tendsto (fun r : ℝ => volume (sᶜ ∩ closedBall (0:E) r) /
      volume (closedBall (0:E) r)) (𝓝[>] 0) (𝓝 0)}
  univ_sets := by simp
  sets_of_superset := by
    intro s t hs hst
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun _ => bot_le) (fun r => ENNReal.div_le_div_right (measure_mono
        (inter_subset_inter_left _ (compl_subset_compl.mpr hst))) _)
  inter_sets := by
    intro s t hs ht
    change Tendsto _ _ _ at hs ht ⊢
    have hu := hs.add ht
    rw [zero_add] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => bot_le) ?_
    intro r
    change volume (_ ∩ closedBall 0 r) / _ ≤ _ / _ + _ / _
    rw [compl_inter, union_inter_distrib_right, ← ENNReal.add_div]
    exact ENNReal.div_le_div_right (measure_union_le ..) _

instance : NeBot densityAtZero := by
  constructor
  intro h
  have he := empty_mem_iff_bot.mpr h
  change Tendsto (fun r : ℝ => volume ((∅ : Set E)ᶜ ∩ closedBall (0:E) r) / volume (closedBall (0:E) r)) _ _ at he
  simp only [compl_empty, univ_inter] at he
  have h1 : Tendsto (fun r : ℝ => volume (closedBall (0:E) r) / volume (closedBall (0:E) r))
      (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (ENNReal.div_self (measure_closedBall_pos volume _ (show 0 < r from hr)).ne'
      measure_closedBall_lt_top.ne).symm
  exact zero_ne_one (tendsto_nhds_unique he h1)

lemma densityAtZero_le_ae : densityAtZero ≤ ae (volume : Measure E) := by
  intro s hs
  change Tendsto (fun r : ℝ => volume (sᶜ ∩ closedBall (0:E) r) / _) _ _
  have h : volume sᶜ = 0 := hs
  simp [measure_mono_null inter_subset_left h]

lemma ae_density_color {k : ℕ} (c : E → Fin k) (hc : Measurable c) :
    ∀ᵐ x ∂volume, ∀ᶠ t in densityAtZero, c (x+t) = c x := by
  let s (i : Fin k) : Set E := {y | c y ≠ i}
  have hs (i : Fin k) : MeasurableSet (s i) := (hc (measurableSet_singleton i)).compl
  have hd := fun i => Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume (hs i)
  filter_upwards [ae_all_iff.mpr hd] with x hx
  have hx' := hx (c x)
  rw [indicator_of_notMem (by simp [s] : x ∉ s (c x))] at hx'
  change Tendsto (fun r : ℝ => volume ({t : E | c (x+t) = c x}ᶜ ∩ closedBall (0:E) r) / _) _ _
  convert hx' using 1
  ext r : 1
  have h : {t : E | c (x+t) = c x}ᶜ ∩ closedBall 0 r =
      (fun t => x+t) ⁻¹' (s (c x) ∩ closedBall x r) := by
    ext t
    simp [s, Metric.mem_closedBall]
  rw [h, measure_preimage_add, Measure.addHaar_closedBall_center volume x]

theorem measurable_coloring_exactify {k : ℕ} (D : Set E) (c : E → Fin k)
    (hc : Measurable c) (hproper : ∀ d ∈ D, ∀ᵐ x ∂volume, c x ≠ c (x+d)) :
    ∃ c' : E → Fin k, (c' =ᵐ[volume] c) ∧ AEMeasurable c' volume ∧
      ∀ d ∈ D, ∀ x, c' x ≠ c' (x+d) := by
  classical
  let U := Ultrafilter.of densityAtZero
  let u : Filter E := U
  have hu : u ≤ densityAtZero := Ultrafilter.of_le densityAtZero
  have hcol (x : E) : ∃ i : Fin k, ∀ᶠ t in u, c (x+t) = i := by
    obtain ⟨i, hi⟩ := Ultrafilter.eq_pure_of_finite (U.map (fun t => c (x+t)))
    refine ⟨i, ?_⟩
    change ∀ᶠ t in (U : Filter E), c (x+t) = i
    apply (eventually_map (P := fun a => a = i)).mp
    rw [← Ultrafilter.coe_map, hi]
    simp
  choose c' hchoice using hcol
  have hcae : c' =ᵐ[volume] c := by
    filter_upwards [ae_density_color c hc] with x hx
    exact ((hchoice x).and (hx.filter_mono hu)).exists.elim fun t ht => ht.1.symm.trans ht.2
  refine ⟨c', hcae, hc.aemeasurable.congr hcae.symm, ?_⟩
  intro d hd x
  have h1 := (measurePreserving_add_left volume x).quasiMeasurePreserving.ae (hproper d hd)
  have h2 : ∀ᶠ t in u, c (x+t) ≠ c ((x+d)+t) := by
    simpa [u, add_right_comm x] using h1.filter_mono (hu.trans densityAtZero_le_ae)
  obtain ⟨t, ht⟩ := (((hchoice x).and (hchoice (x+d))).and h2).exists
  exact ht.1.1 ▸ ht.1.2 ▸ ht.2

lemma isClosed_null_shift_overlap (s : Set E) (hm : NullMeasurableSet s volume)
    (hfin : volume s ≠ ⊤) : IsClosed {d : E | volume (s ∩ (d + ·) ⁻¹' s) = 0} := by
  let T (d : E) : C(E,E) := ⟨(d+·), continuous_const.add continuous_id⟩
  have hc : Continuous T := ContinuousMap.continuous_of_continuous_uncurry _ (continuous_fst.add continuous_snd)
  have hmT (d : E) : MeasurePreserving (T d) volume volume := measurePreserving_add_left volume d
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro d hd
  change volume (s ∩ T d ⁻¹' s) ≠ 0 at hd
  have ht := tendsto_measure_symmDiff_preimage_nhds_zero (hc.tendsto d) (.of_forall hmT) (hmT d) hm hfin
  filter_upwards [ht.eventually (gt_mem_nhds (pos_iff_ne_zero.mpr hd))] with y hy
  intro hy0
  change volume (s ∩ T y ⁻¹' s) = 0 at hy0
  refine (not_lt_of_ge ?_) hy
  calc
    volume (s ∩ T d ⁻¹' s) ≤ volume ((s ∩ T y ⁻¹' s) ∪ ((T y ⁻¹' s) ∆ (T d ⁻¹' s))) := by
      apply measure_mono
      intro x hx
      by_cases hxy : x ∈ T y ⁻¹' s
      · exact Or.inl ⟨hx.1, hxy⟩
      · exact Or.inr (Or.inr ⟨hx.2, hxy⟩)
    _ ≤ _ := (measure_union_le _ _).trans (by rw [hy0, zero_add])

theorem ae_proper_on_closure {k : ℕ} (D : Set E) (c : E → Fin k) (hc : Measurable c)
    (h : ∀ d ∈ D, ∀ᵐ x ∂volume, c x ≠ c (x+d)) :
    ∀ d ∈ closure D, ∀ᵐ x ∂volume, c x ≠ c (x+d) := by
  let S (i : Fin k) (n : ℕ) : Set E := (c ⁻¹' {i}) ∩ closedBall 0 n
  have hs (i : Fin k) (n : ℕ) : MeasurableSet (S i n) := (hc (measurableSet_singleton i)).inter isClosed_closedBall.measurableSet
  have hfin (i : Fin k) (n : ℕ) : volume (S i n) ≠ ⊤ := ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono inter_subset_right)
  intro d hd
  have ha (i : Fin k) (n : ℕ) : ∀ᵐ x ∂volume, ¬ (x ∈ S i n ∧ d+x ∈ S i n) := by
    have hD : D ⊆ {e : E | volume (S i n ∩ (e + ·) ⁻¹' S i n) = 0} := by
      intro e he
      rw [mem_ofPred_eq]
      have hh := h e he
      apply measure_mono_null _ (ae_iff.mp hh)
      intro x hx hn
      change (c x = i ∧ _) ∧ (c (e+x)=i ∧ _) at hx
      exact hn (hx.1.1.trans ((add_comm x e) ▸ hx.2.1).symm)
    have hzero := (closure_minimal hD (isClosed_null_shift_overlap _ (hs i n).nullMeasurableSet (hfin i n))) hd
    simpa [ae_iff, Set.preimage, Set.inter_def] using hzero
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (ha i))] with x hx
  intro heq
  obtain ⟨n,hn⟩ := exists_nat_ge (max (dist x 0) (dist (d+x) 0))
  apply hx (c x) n
  exact ⟨⟨rfl, le_trans (le_max_left ..) hn⟩, ⟨by simpa [add_comm] using heq.symm, le_trans (le_max_right ..) hn⟩⟩

end PlaneAEColor
