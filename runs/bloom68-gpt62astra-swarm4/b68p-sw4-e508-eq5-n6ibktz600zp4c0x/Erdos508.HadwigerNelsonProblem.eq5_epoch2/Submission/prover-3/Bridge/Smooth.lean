import Submission.Bridge.Defs

/-!
# Continuity of the averaged alternate degree

A one-step degree need not be continuous. Its oscillation, however, is bounded
by the probability of a color disagreement between two translates. The same
bound works for the minimum of the degrees. After one more average the law of
the displacement is absolutely continuous, so the disagreement tends to zero.
-/

namespace HNBridge

open MeasureTheory Set Filter
open scoped Topology ENNReal symmDiff

/-- The probability of landing in color `j` in one step from `x`. -/
noncomputable def degree (μ : Measure ℂ) (c : ℂ → Fin 5) (j : Fin 5) : ℂ → ℝ :=
  avg μ (fun z ↦ if c z = j then 1 else 0)

/-- Least one-step degree among colors other than `i`. -/
noncomputable def alternDegree (μ : Measure ℂ) (c : ℂ → Fin 5) (i : Fin 5) (x : ℂ) : ℝ :=
  ⨅ j : {j : Fin 5 // j ≠ i}, degree μ c j.1 x

variable {μ : Measure ℂ} {c : ℂ → Fin 5} {i j : Fin 5}

theorem alternDegree_le_degree (hji : j ≠ i) (x : ℂ) :
    alternDegree μ c i x ≤ degree μ c j x :=
  ciInf_le (Set.finite_range (fun k : {k : Fin 5 // k ≠ i} ↦ degree μ c k.1 x)).bddBelow ⟨j, hji⟩

theorem exists_degree_eq (i : Fin 5) (x : ℂ) :
    ∃ j, j ≠ i ∧ degree μ c j x = alternDegree μ c i x := by
  obtain ⟨k, hk⟩ := exists_ne i
  have : Nonempty {j : Fin 5 // j ≠ i} := ⟨⟨k, hk⟩⟩
  obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun j : {j : Fin 5 // j ≠ i} ↦ degree μ c j.1 x)
  exact ⟨j.1, j.2, hj⟩

private theorem measurable_term (hc : Measurable c) (j : Fin 5) :
    Measurable (fun z ↦ if c z = j then (1 : ℝ) else 0) :=
  Measurable.ite (measurableSet_eq_fun hc measurable_const) measurable_const measurable_const

private theorem measurable_avg' [SFinite μ] {f : ℂ → ℝ} (hf : Measurable f) :
    Measurable (avg μ f) :=
  (hf.comp (measurable_fst.add measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_degree (hμ : StepLaw μ) (hc : Measurable c) (j : Fin 5) :
    Measurable (degree μ c j) := by
  have := hμ.prob
  exact measurable_avg' (measurable_term hc j)

theorem measurable_alternDegree (hμ : StepLaw μ) (hc : Measurable c) (i : Fin 5) :
    Measurable (alternDegree μ c i) :=
  Measurable.iInf fun j : {j : Fin 5 // j ≠ i} ↦ measurable_degree hμ hc j.1

theorem degree_nonneg (j : Fin 5) (x : ℂ) : 0 ≤ degree μ c j x :=
  integral_nonneg fun v ↦ by by_cases h : c (x+v) = j <;> simp [h]

theorem alternDegree_nonneg (i : Fin 5) (x : ℂ) : 0 ≤ alternDegree μ c i x := by
  obtain ⟨j, -, hj⟩ := exists_degree_eq (μ := μ) (c := c) i x
  exact hj ▸ degree_nonneg j x

private theorem integrable_unit {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {f : α → ℝ} (hf : Measurable f) (h₀ : ∀ z, 0 ≤ f z)
    (h₁ : ∀ z, f z ≤ 1) : Integrable f ν :=
  (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (.of_forall fun z ↦ by
    simpa [Real.norm_eq_abs, abs_of_nonneg (h₀ z)] using h₁ z)

private theorem int_term [IsFiniteMeasure μ] (hc : Measurable c) (j : Fin 5) (x : ℂ) :
    Integrable (fun v ↦ if c (x+v) = j then (1 : ℝ) else 0) μ :=
  integrable_unit ((measurable_term hc j).comp (measurable_const.add measurable_id))
    (fun v ↦ by by_cases h : c (x+v) = j <;> simp [h])
    (fun v ↦ by by_cases h : c (x+v) = j <;> simp [h])

theorem degree_le_one (hμ : StepLaw μ) (hc : Measurable c) (j : Fin 5) (x : ℂ) :
    degree μ c j x ≤ 1 := by
  have := hμ.prob
  calc degree μ c j x ≤ ∫ _ : ℂ, (1 : ℝ) ∂μ := integral_mono (int_term hc j x)
          (integrable_const _) (fun v ↦ by by_cases h : c (x+v) = j <;> simp [h])
    _ = 1 := by simp

theorem alternDegree_le_one (hμ : StepLaw μ) (hc : Measurable c) (i : Fin 5) (x : ℂ) :
    alternDegree μ c i x ≤ 1 := by
  obtain ⟨j, -, hj⟩ := exists_degree_eq (μ := μ) (c := c) i x
  exact hj ▸ degree_le_one hμ hc j x

/-- Absolute continuity of a finite measure transfers convergence of set sizes
at zero. The sets need not be nested. -/
private theorem tendsto_size_of_ac {ι : Type*} {l : Filter ι} {s : ι → Set ℂ}
    {ν : Measure ℂ} [IsFiniteMeasure ν] (hac : ν ≪ volume)
    (hs : Tendsto (fun k ↦ volume (s k)) l (𝓝 0)) :
    Tendsto (fun k ↦ ν (s k)) l (𝓝 0) := by
  have hi : (∫⁻ v, ν.rnDeriv volume v ∂volume) ≠ ∞ := by
    rw [Measure.lintegral_rnDeriv hac]
    exact measure_ne_top _ _
  simpa only [Measure.setLIntegral_rnDeriv hac] using tendsto_setLIntegral_zero hi hs

private theorem ae_doubleLaw_norm_le_two (hμ : StepLaw μ) :
    ∀ᵐ v ∂doubleLaw μ, ‖v‖ ≤ 2 := by
  have := hμ.prob
  unfold doubleLaw
  apply (ae_map_iff (measurable_fst.add measurable_snd).aemeasurable
    (measurableSet_le measurable_norm measurable_const)).2
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := μ)).ae hμ.on_unit,
    (Measure.quasiMeasurePreserving_snd (μ := μ)).ae hμ.on_unit] with p hp hq
  calc ‖p.1 + p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_add_le _ _
    _ = 2 := by rw [hp, hq]; norm_num

/-- The probability that two translates of a finite coloring differ at the
endpoint of a double step tends to zero as the base points coalesce. -/
theorem tendsto_doubleLaw_disagreement (hμ : StepLaw μ) (hc : Measurable c) (x : ℂ) :
    Tendsto (fun y ↦ doubleLaw μ {v | c (y + v) ≠ c (x + v)}) (𝓝 x) (𝓝 0) := by
  classical
  have := hμ.prob
  have : IsFiniteMeasure (doubleLaw μ) := by unfold doubleLaw; infer_instance
  let F : C(ℂ, C(ℂ, ℂ)) :=
    (⟨fun p : ℂ × ℂ ↦ p.1 + p.2, continuous_fst.add continuous_snd⟩ : C(ℂ × ℂ, ℂ)).curry
  let S (j : Fin 5) : Set ℂ := Metric.closedBall x 3 ∩ {z | c z = j}
  let D (j : Fin 5) (y : ℂ) : Set ℂ := (F y ⁻¹' S j) ∆ (F x ⁻¹' S j)
  have hD (j : Fin 5) : Tendsto (fun y ↦ volume (D j y)) (𝓝 x) (𝓝 0) := by
    apply tendsto_measure_symmDiff_preimage_nhds_zero (F.continuous.tendsto x)
      (.of_forall fun y ↦ measurePreserving_add_left volume y) (measurePreserving_add_left volume x)
    · exact (Metric.isClosed_closedBall.measurableSet.inter
        (measurableSet_eq_fun hc measurable_const)).nullMeasurableSet
    · exact measure_ne_top_of_subset inter_subset_left measure_closedBall_lt_top.ne
  have hν (j : Fin 5) : Tendsto (fun y ↦ doubleLaw μ (D j y)) (𝓝 x) (𝓝 0) :=
    tendsto_size_of_ac hμ.ac (hD j)
  have hsum : Tendsto (fun y ↦ ∑ j, doubleLaw μ (D j y)) (𝓝 x) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun j _ ↦ hν j)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ ↦ 0) tendsto_const_nhds
    hsum (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
  calc
    doubleLaw μ {v | c (y + v) ≠ c (x + v)} ≤ doubleLaw μ (⋃ j, D j y) := by
      apply measure_mono_ae
      filter_upwards [ae_doubleLaw_norm_le_two hμ] with v hv
      intro hne
      apply Set.mem_iUnion.2
      refine ⟨c (y+v), Set.mem_symmDiff.2 (Or.inl ⟨?_, ?_⟩)⟩
      · change y+v ∈ Metric.closedBall x 3 ∩ {z | c z = c (y+v)}
        refine ⟨Metric.mem_closedBall.mpr ?_, rfl⟩
        have ht := dist_triangle (y+v) y x
        rw [dist_self_add_left] at ht
        have := Metric.mem_ball.mp hy
        linarith
      · intro he
        exact hne he.2.symm
    _ ≤ ∑ j, doubleLaw μ (D j y) := measure_iUnion_fintype_le _ _

private theorem abs_integral_sub_integral_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g b : α → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) (hb : Integrable b ν)
    (h : ∀ z, |f z - g z| ≤ b z) :
    |(∫ z, f z ∂ν) - (∫ z, g z ∂ν)| ≤ ∫ z, b z ∂ν := by
  rw [← integral_sub hf hg]
  exact abs_integral_le_integral_abs.trans (integral_mono (hf.sub hg).abs hb h)

private theorem abs_alternDegree_sub_le (i : Fin 5) {x y : ℂ} {b : ℝ}
    (h : ∀ j, |degree μ c j x - degree μ c j y| ≤ b) :
    |alternDegree μ c i x - alternDegree μ c i y| ≤ b := by
  obtain ⟨j, hji, hj⟩ := exists_degree_eq (μ := μ) (c := c) i y
  obtain ⟨k, hki, hk⟩ := exists_degree_eq (μ := μ) (c := c) i x
  exact abs_sub_le_iff.2 ⟨(sub_le_sub (alternDegree_le_degree hji x) hj.le).trans
    (abs_sub_le_iff.1 (h j)).1, (sub_le_sub (alternDegree_le_degree hki y) hk.le).trans
    (abs_sub_le_iff.1 (h k)).2⟩

/-- A quantitative oscillation bound: all degrees change by at most the
probability of the same disagreement event, independently of which color
attains the alternate minimum. -/
theorem abs_avg_alternDegree_sub_le (hμ : StepLaw μ) (hc : Measurable c) (i : Fin 5) (x y : ℂ) :
    |avg μ (alternDegree μ c i) x - avg μ (alternDegree μ c i) y| ≤
      (doubleLaw μ).real {v | c (x + v) ≠ c (y + v)} := by
  classical
  have := hμ.prob
  let S : Set ℂ := {v | c (x + v) ≠ c (y + v)}
  let b : ℂ → ℝ := S.indicator 1
  have hc' (z : ℂ) : Measurable (fun v ↦ c (z+v)) :=
    hc.comp (measurable_const.add measurable_id)
  have hS : MeasurableSet S := (measurableSet_eq_fun (hc' x) (hc' y)).compl
  have hbm : Measurable b := measurable_const.indicator hS
  have hb₀ (v : ℂ) : 0 ≤ b v := by by_cases hv : v ∈ S <;> simp [b, hv]
  have hb₁ (v : ℂ) : b v ≤ 1 := by by_cases hv : v ∈ S <;> simp [b, hv]
  have hprod : Integrable (fun p : ℂ × ℂ ↦ b (p.1 + p.2)) (μ.prod μ) :=
    integrable_unit (hbm.comp (measurable_fst.add measurable_snd))
      (fun p ↦ hb₀ _) (fun p ↦ hb₁ _)
  have hint (z : ℂ) : Integrable (fun v ↦ alternDegree μ c i (z+v)) μ :=
    integrable_unit ((measurable_alternDegree hμ hc i).comp (measurable_const.add measurable_id))
      (fun v ↦ alternDegree_nonneg i _) (fun v ↦ alternDegree_le_one hμ hc i _)
  calc
    |avg μ (alternDegree μ c i) x - avg μ (alternDegree μ c i) y| ≤
        ∫ u, ∫ v, b (u + v) ∂μ ∂μ := by
      apply abs_integral_sub_integral_le (hint x) (hint y) hprod.integral_prod_left
      intro u
      apply abs_alternDegree_sub_le
      intro j
      have hbu : Integrable (fun v ↦ b (u+v)) μ :=
        integrable_unit (hbm.comp (measurable_const.add measurable_id))
          (fun v ↦ hb₀ _) (fun v ↦ hb₁ _)
      apply abs_integral_sub_integral_le (int_term hc j (x+u)) (int_term hc j (y+u)) hbu
      intro v
      by_cases he : c (x + (u+v)) = c (y + (u+v))
      · have hv : u+v ∉ S := fun h ↦ h he
        simp [b, hv, add_assoc, he]
      · have hv : u+v ∈ S := he
        by_cases hx : c (x + (u+v)) = j <;> by_cases hy : c (y + (u+v)) = j <;>
          simp [b, hv, add_assoc, hx, hy]
    _ = ∫ p : ℂ × ℂ, b (p.1 + p.2) ∂μ.prod μ := (integral_prod _ hprod).symm
    _ = ∫ v, b v ∂doubleLaw μ :=
      (integral_map (measurable_fst.add measurable_snd).aemeasurable hbm.aestronglyMeasurable).symm
    _ = (doubleLaw μ).real S := integral_indicator_one hS

/-- A second step smooths the minimum of the competing one-step degrees. -/
theorem continuous_avg_alternDegree (hμ : StepLaw μ) (hc : Measurable c) (i : Fin 5) :
    Continuous (avg μ (alternDegree μ c i)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (g := fun y ↦ (doubleLaw μ).real {v | c (y + v) ≠ c (x + v)})
    (fun _ ↦ dist_nonneg) ?_ ?_
  · intro y
    rw [Real.dist_eq]
    exact abs_avg_alternDegree_sub_le hμ hc i y x
  · simpa only [Function.comp_def, Measure.real_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_doubleLaw_disagreement hμ hc x)

end HNBridge
