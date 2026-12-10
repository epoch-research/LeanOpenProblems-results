import Submission.E101.Model.RefitGraph

/-! # The one slow lab gauge tracks the moving constant chart

The base-only cutoffs give tight operator bounds on the *same* cells as the
coefficient sampler. Multiplying a vanishing symbol-space error by this
field therefore costs `o(1)` in area measure, without a moment or even a
uniform bound on the chart.
-/
namespace E101.Model.Refit
open Process Stationary Scenery MeasureTheory ProbabilityTheory Filter Set Radial E101.Bundle
open scoped Topology ProbabilityTheory
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {b r : ℕ} {C : Set (ℝ × Coeff b)}
  (J : LinearChart Ω (Poly C) (Coeff r))

/-- Tightness in the pathwise experiments, at any required error probability. -/
def TightLayers (x : ℕ → Plane → Ω) : Prop := ∀ δ : ℝ, 0 < δ → ∃ k : ℕ,
  ∀ᶠ n in atTop, area.real {q | x n q ∉ layer J k} < δ

variable [AddAction Cell Ω] {F : ProfileFrame Ω r} {X : Ω → Code} {z : Ω}
  {κ : Kernel Plane (Ω × Probed r)} [IsMarkovKernel κ]
  {N s : ℕ → ℕ} {c : ℕ → Coeff r} {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem tight_of_passes (pos : ∀ n, 0 < N n)
    (pass : Passes (fun n => (N n : ℝ)) (fun n => frozenAt F X z (c n)) s κ tag (tailTest J))
    (base : ∀ᵐ q ∂volume, (κ q).fst = μ) : TightLayers J (fun n => localBase z (N (s n))) := by
  intro δ hδ
  obtain ⟨k,hk⟩ := ((tight_layers J μ).eventually_lt_const hδ).exists
  refine ⟨k,?_⟩
  let T := (layer J k)ᶜ; let f := T.indicator (1 : Ω → ℝ)
  have mT := (measurableSet_layer J k).compl
  have mf : Measurable f := measurable_one.indicator mT
  have hb n : Measurable (localBase z (N (s n))) := (measurable_of_countable (· +ᵥ z : Cell → Ω)).comp (measurable_cell _)
  let test := reading tag (tailTest J k)
  have mt : Measurable test := mf.comp measurable_snd.fst
  have init n : ∫ v, test v ∂jointLaw unitWindow (N (s n)) 0 (frozenAt F X z (c (s n))) =
      area.real {q | localBase z (N (s n)) q ∉ layer J k} := by
    rw [← map_observe (pos _),integral_map (measurable_observe ..).aemeasurable mt.aestronglyMeasurable]
    exact integral_indicator_one (mT.preimage (hb n))
  have fin : ∫ v, test v ∂localLaw κ unitWindow = μ.real T := by
    change ∫ v, test v ∂area ⊗ₘ κ = _
    have hi : Integrable test (area ⊗ₘ κ) := (integrable_const (1:ℝ)).mono' mt.aestronglyMeasurable (ae_of_all _ fun v => by
      change ‖T.indicator (1 : Ω → ℝ) v.2.1‖ ≤ 1; by_cases h : v.2.1 ∈ T <;> simp [h])
    rw [Measure.integral_compProd hi]
    calc ∫ q, ∫ u, test (q,u) ∂κ q ∂area = ∫ _ : Plane, μ.real T ∂area := by
           apply integral_congr_ae; filter_upwards [(ae_restrict_of_ae base : ∀ᵐ q ∂area, (κ q).fst = μ)] with q hq
           rw [← integral_indicator_one mT,← hq,Measure.fst,integral_map measurable_fst.aemeasurable mf.aestronglyMeasurable]; rfl
         _ = _ := by simp
  have h := pass unitWindow k
  change Tendsto _ _ (𝓝 (∫ v, test v ∂localLaw κ unitWindow)) at h
  rw [fin] at h; exact (h.congr init).eventually_lt_const hk

omit [AddAction Cell Ω] in
theorem map_inMeasure_of_tight {x : ℕ → Plane → Ω} (tight : TightLayers J x) {V : ℕ → Plane → Poly C}
    (approx : TendstoInMeasure area V atTop (fun _ => 0)) :
    TendstoInMeasure area (fun n q => J.map (x n q) (V n q)) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at approx ⊢; simp only [sub_zero] at approx ⊢
  intro ε hε; apply Metric.tendsto_nhds.mpr; intro δ hδ
  obtain ⟨k,hk⟩ := tight (δ/2) (by positivity)
  let d := ε/((k:ℝ)+1)
  have hd : 0 < d := div_pos hε (by positivity)
  have kd : (k:ℝ)*d < ε := by have e : d*((k:ℝ)+1) = ε := div_mul_cancel₀ _ (by positivity); nlinarith
  filter_upwards [hk,(approx d hd).eventually_lt_const (show 0 < δ/2 by positivity)] with n hn he
  have sub : {q | ε ≤ ‖J.map (x n q) (V n q)‖} ⊆ {q | x n q ∉ layer J k} ∪ {q | d ≤ ‖V n q‖} := by
    intro q hq; by_cases hx : x n q ∈ layer J k
    · right; by_contra! hv
      exact (not_lt_of_ge hq) ((layer_le J hx _).trans_lt ((mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hv)) (by positivity)).trans_lt kd))
    · exact Or.inl hx
  rw [Real.dist_0_eq_abs,abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono sub).trans_lt ((measureReal_union_le _ _).trans_lt ((add_lt_add hn he).trans_eq (add_halves δ)))

abbrev localLab (P : Poly C) (R : ℕ) (q : Plane) :=
  GaugePoly.shift C (((root R q).1:ℝ),((root R q).2:ℝ)) (labPoly P (1/R))

/-- Local expression of the translated lab fit, compared with `const P(q)` at the actual area point. -/
theorem lab_tracks_constant {R : ℕ → ℕ} (pos : ∀ n, 0 < R n) (grow : Tendsto (fun n => (R n : ℝ)) atTop atTop)
    (tight : TightLayers J (fun n => localBase z (R n))) (P : Poly C) :
    TendstoInMeasure area (fun n q => J.map (localBase z (R n) q) (localLab P (R n) q) -
      J.map (localBase z (R n) q) (target P q)) atTop (fun _ => 0) := by
  simp_rw [← map_sub]; apply map_inMeasure_of_tight J tight; apply tendstoInMeasure_of_tendsto_ae
  have ct : Continuous (target P) := continuous_target.comp (continuous_const.prodMk continuous_id)
  · intro n
    have m : Measurable (localLab P (R n)) := (measurable_of_countable (fun g : Cell =>
      GaugePoly.shift C ((g.1:ℝ),(g.2:ℝ)) (labPoly P (1/R n)))).comp (measurable_cell _)
    exact (m.sub ct.measurable).aestronglyMeasurable
  · obtain ⟨D,hD⟩ := slow_lab_bound P
    filter_upwards [ae_unit] with q hq
    have slow : Tendsto (fun n => localLab P (R n) q - target P (corner (R n) q)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero (fun _ => norm_nonneg _) (fun n => hD (pos n) q hq)
      simpa only [zero_mul] using ((tendsto_const_nhds (x := (1:ℝ))).div_atTop grow).mul_const D
    have corners : Tendsto (fun n => target P (corner (R n) q)) atTop (𝓝 (target P q)) := ((continuous_target.comp (continuous_const.prodMk continuous_id) : Continuous (target P)).tendsto q).comp ((tendsto_corner q).comp grow)
    simpa only [sub_self,add_zero,sub_add_sub_cancel] using slow.add (corners.sub (tendsto_const_nhds (x := target P q)))

/-- Subtract two moving states with the same moving center; the center itself need not converge. -/
theorem subtract_center {V : Type*} [NormedAddCommGroup V] {a b d : ℕ → Plane → V}
    (ha : TendstoInMeasure area (fun n q => a n q - d n q) atTop (fun _ => 0))
    (hb : TendstoInMeasure area (fun n q => b n q - d n q) atTop (fun _ => 0)) :
    TendstoInMeasure area (fun n q => a n q - b n q) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at ha hb ⊢; simp only [sub_zero] at ha hb ⊢
  intro ε hε
  apply squeeze_zero (fun _ => measureReal_nonneg) _ (by simpa only [zero_add] using (ha (ε/2) (by positivity)).add (hb (ε/2) (by positivity)))
  intro n; apply (measureReal_mono _).trans (measureReal_union_le _ _)
  intro q hq; by_cases h : ε/2 ≤ ‖a n q-d n q‖
  · exact Or.inl h
  · right; have he := norm_sub_le_norm_sub_add_norm_sub (a n q) (d n q) (b n q)
    rw [norm_sub_rev (d n q)] at he; change ε ≤ _ at hq; change ε/2 ≤ _; linarith

/-- Error to the true *single* frozen lab polynomial in full frame coordinates. -/
theorem lab_inMeasure (pos : ∀ n, 0 < N n) (grow : Tendsto (fun n => (N (s n) : ℝ)) atTop atTop)
    (pass : Passes (fun n => (N n : ℝ)) (fun n => frozenAt F X z (c n)) s κ tag (tests J))
    (base : ∀ᵐ q ∂volume, (κ q).fst = μ) {P : Poly C} (graph : OnGraph J κ P)
    (cov : ∀ g : Cell, ∀ A, J.map (g +ᵥ z) (GaugePoly.shift C (g.1,g.2) A) = F.T g z (J.map z A)) :
    TendstoInMeasure area (fun n q => localCoeff F z (N (s n)) (c (s n)) q -
      F.T (root (N (s n)) q) z (J.map z (labPoly P (1/N (s n))))) atTop (fun _ => 0) := by
  have tight := tight_of_passes J pos (fun W k => pass W (.inr (.inl k))) base
  have slow := lab_tracks_constant J (fun n => pos (s n)) grow tight P
  have h := subtract_center (graph_inMeasure J pos grow (fun W i => pass W (.inr (.inr i))) base graph) slow
  simpa only [localBase,localLab,cov] using h

end
end E101.Model.Refit
