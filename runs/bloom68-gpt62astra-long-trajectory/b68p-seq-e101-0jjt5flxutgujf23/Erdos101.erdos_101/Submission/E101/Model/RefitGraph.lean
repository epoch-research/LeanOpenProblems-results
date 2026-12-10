import Submission.E101.Model.RefitProbe

/-! # The polynomial graph implies convergence in the full coefficient norm

Comparison is made against *one member of the preselected list* on a
bounded operator layer. Its cutoff is exactly zero on the limiting graph
on that layer, and exactly one on sufficiently bad empirical cells (and
on the whole complement of the layer). This works even when the identified
polynomial depends on the sample and the extraction.
-/
namespace E101.Model.Refit
open Process Stationary Scenery MeasureTheory ProbabilityTheory Filter Set Radial E101.Bundle
open scoped Topology ProbabilityTheory
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {b r : ℕ} {C : Set (ℝ × Coeff b)}
  (J : LinearChart Ω (Poly C) (Coeff r)) {κ : Kernel Plane (Ω × Probed r)}

/-- A support statement for the projected vector, not a Dirac assertion for the pair tags. -/
def OnGraph (κ : Kernel Plane (Ω × Probed r)) (P : Poly C) : Prop :=
  ∀ᵐ q ∂volume, ∀ᵐ u ∂κ q, u.2.1 = finite (J.map u.1 (target P q))

private theorem integral_graphTest [IsMarkovKernel κ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (base : ∀ᵐ q ∂volume, (κ q).fst = μ) {P : Poly C} (graph : OnGraph J κ P) (i k m : ℕ)
    (close : ∀ z ∈ layer J k, ∀ a : Tag,
      ‖J.map z (target P (point a)) - J.map z (target (polyList C i) (point a))‖ ≤ tolerance m) :
    ∫ v, reading tag (graphTest J (i,k,m)) v ∂localLaw κ unitWindow = μ.real (layer J k)ᶜ := by
  classical
  let f := reading tag (graphTest J (i,k,m))
  have mf := measurable_graph_reading J (i,k,m)
  have hi : Integrable f (localLaw κ unitWindow) := (integrable_const (1:ℝ)).mono' mf.aestronglyMeasurable (ae_of_all _ fun v => by
    have h := graphTest_mem J (i,k,m) v.2.1 (tag v.1,v.2.2); exact (Real.norm_of_nonneg h.1).trans_le h.2)
  change ∫ v, f v ∂area ⊗ₘ κ = _
  rw [Measure.integral_compProd (μ := area) hi]
  have mT := (measurableSet_layer J k).compl
  calc ∫ q, ∫ u, f (q,u) ∂κ q ∂area = ∫ _ : Plane, μ.real (layer J k)ᶜ ∂area := by
         apply integral_congr_ae
         filter_upwards [ae_unit,(ae_restrict_of_ae base : ∀ᵐ q ∂area, (κ q).fst = μ),
           (ae_restrict_of_ae graph : ∀ᵐ q ∂area, _)] with q hq hb hg
         rw [← integral_indicator_one mT,← hb,Measure.fst,integral_map measurable_fst.aemeasurable (measurable_one.indicator mT).aestronglyMeasurable]
         apply integral_congr_ae; filter_upwards [hg] with u hu
         by_cases hz : u.1 ∈ layer J k
         · have h := close u.1 hz (tag q)
           simp only [f,reading,graphTest,ContinuousMap.coe_mk,if_pos hz,hu,point_tag hq] at h ⊢
           rw [gate_zero h,indicator_of_notMem (notMem_compl_iff.mpr hz)]
         · simp [f,reading,graphTest,hz]
       _ = _ := by simp

variable [AddAction Cell Ω] {F : ProfileFrame Ω r} {X : Ω → Code} {z : Ω}
  {N s : ℕ → ℕ} {c : ℕ → Coeff r} {μ : Measure Ω} [IsProbabilityMeasure μ] [IsMarkovKernel κ]

abbrev localBase (z : Ω) (N : ℕ) (q : Plane) := root N q +ᵥ z
abbrev localCoeff (F : ProfileFrame Ω r) (z : Ω) (N : ℕ) (c : Coeff r) (q : Plane) := F.T (root N q) z c
abbrev reference (P : Poly C) (N : ℕ) (q : Plane) := target P (point (tag (corner N q)))

/-- A version allowing a moving comparison polynomial in the symbol coordinates of the translated root.
The sole approximation premise is in the deterministic symbol space, before the Borel map `J`.
In particular it asks for no empirical bound on a base-dependent test selected later. -/
theorem inMeasure_of_approx (pos : ∀ n, 0 < N n)
    (pass : Passes (fun n => (N n : ℝ)) (fun n => frozenAt F X z (c n)) s κ tag (graphTest J))
    (base : ∀ᵐ q ∂volume, (κ q).fst = μ) {P : Poly C} (graph : OnGraph J κ P)
    (V : ℕ → Plane → Poly C)
    (approx : TendstoInMeasure area (fun n q => V n q - reference P (N (s n)) q) atTop (fun _ => 0)) :
    TendstoInMeasure area (fun n q => localCoeff F z (N (s n)) (c (s n)) q -
      J.map (localBase z (N (s n)) q) (V n q)) atTop (fun _ => 0) := by
  classical
  rw [tendstoInMeasure_iff_measureReal_norm] at approx ⊢; simp only [sub_zero] at approx ⊢
  intro ε hε; apply Metric.tendsto_nhds.mpr; intro δ hδ
  obtain ⟨k,hk⟩ := ((tight_layers J μ).eventually_lt_const (show 0 < δ/4 by positivity)).exists
  obtain ⟨m,hm⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.eventually_lt_const (show 0 < ε/5 by positivity)).exists
  change tolerance m < ε/5 at hm
  let d := tolerance m / ((k:ℝ)+1)
  have hd : 0 < d := div_pos (tolerance_pos _) (by positivity)
  have kd : (k:ℝ) * d ≤ tolerance m := by
    have e : d * ((k:ℝ)+1) = tolerance m := div_mul_cancel₀ _ (by positivity); nlinarith
  obtain ⟨i,hp⟩ := exists_uniform_poly P hd
  have lift {x : Ω} (hx : x ∈ layer J k) {A B : Poly C} (hab : ‖A-B‖ ≤ d) :
      ‖J.map x A - J.map x B‖ ≤ tolerance m := by
    rw [← map_sub]; exact (layer_le J hx _).trans ((mul_le_mul_of_nonneg_left hab (by positivity)).trans kd)
  have close x (hx : x ∈ layer J k) (a : Tag) := lift hx (hp a).le
  -- The index may now be chosen using P: passage was supplied simultaneously for the whole list.
  let idx : Index := (i,k,m)
  let f := reading tag (graphTest J idx)
  let w n (q : Plane) := f (record F X z (N (s n)) (c (s n)) q)
  have mw n : Measurable (w n) := (measurable_graph_reading J idx).comp (measurable_observe ..)
  have hw n q : w n q ∈ Icc 0 1 := graphTest_mem J idx _ _
  have hi n : Integrable (w n) area := (integrable_const (1:ℝ)).mono' (mw n).aestronglyMeasurable
    (ae_of_all _ fun q => (Real.norm_of_nonneg (hw n q).1).trans_le (hw n q).2)
  have limit : Tendsto (fun n => ∫ q, w n q ∂area) atTop (𝓝 (μ.real (layer J k)ᶜ)) := by
    rw [← integral_graphTest J base graph i k m close]; apply (pass unitWindow idx).congr; intro n
    rw [← map_observe (pos (s n))]; exact integral_map (measurable_observe ..).aemeasurable (measurable_graph_reading J idx).aestronglyMeasurable
  filter_upwards [limit.eventually_lt_const (hk.trans (by linarith : δ/4 < δ/2)),
    (approx d hd).eventually_lt_const (show 0 < δ/2 by positivity)] with n htest herr
  let R := N (s n); let v := localCoeff F z R (c (s n)); let x := localBase z R
  let bad := {q | ε ≤ ‖v q - J.map (x q) (V n q)‖}
  let missed := {q | d ≤ ‖V n q - reference P R q‖}
  -- An off-layer cell already pays one. On-layer there are just two small symbol-space errors:
  -- candidate-to-reference and reference-to-the-fixed-list member.
  have cover : bad ⊆ {q | 1 ≤ w n q} ∪ missed := by
    intro q hq; by_cases miss : q ∈ missed
    · exact Or.inr miss
    left
    change ε ≤ ‖v q - J.map (x q) (V n q)‖ at hq
    let a := tag (corner R q); let D := target (polyList C i) (point a)
    change 1 ≤ (if x q ∈ layer J k then gate (tolerance m) (J.map (x q) D) (record F X z R (c (s n)) q).2.2.1 else 1)
    split_ifs with hx
    · have hv := lift hx (le_of_lt (lt_of_not_ge miss : ‖V n q-reference P R q‖ < d))
      have hD := close (x q) hx a
      have le : ‖J.map (x q) (V n q) - J.map (x q) D‖ ≤ tolerance m + tolerance m :=
        (norm_sub_le_norm_sub_add_norm_sub _ (J.map (x q) (reference P R q)) _).trans (add_le_add hv hD)
      have ge : 2*tolerance m ≤ ‖v q-J.map (x q) D‖ := by
        have tri := norm_sub_le_norm_sub_add_norm_sub (v q) (J.map (x q) D) (J.map (x q) (V n q))
        rw [norm_sub_rev (J.map (x q) D)] at tri; linarith [tolerance_pos m]
      rw [record_fst,gate_one (tolerance_pos _) ge]
    · exact le_rfl
  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun q => (hw n q).1) (hi n) 1
  simp only [one_mul] at hmark
  have bound := (measureReal_mono (μ := area) cover).trans (measureReal_union_le _ _)
  change dist (area.real bad) 0 < δ
  rw [Real.dist_0_eq_abs,abs_of_nonneg measureReal_nonneg]
  exact bound.trans_lt ((add_lt_add (hmark.trans_lt htest) herr).trans_eq (add_halves δ))

/-- The error to the identified constant at **q itself**, not merely its lattice corner,
tends to zero in area measure. The base of that graph still moves with the cell. -/
theorem graph_inMeasure (pos : ∀ n, 0 < N n) (hR : Tendsto (fun n => (N (s n) : ℝ)) atTop atTop)
    (pass : Passes (fun n => (N n : ℝ)) (fun n => frozenAt F X z (c n)) s κ tag (graphTest J))
    (base : ∀ᵐ q ∂volume, (κ q).fst = μ) {P : Poly C} (graph : OnGraph J κ P) :
    TendstoInMeasure area (fun n q => localCoeff F z (N (s n)) (c (s n)) q -
      J.map (localBase z (N (s n)) q) (target P q)) atTop (fun _ => 0) := by
  apply inMeasure_of_approx J pos pass base graph (fun _ q => target P q)
  have ct : Continuous (target P) := continuous_target.comp (continuous_const.prodMk continuous_id)
  apply tendstoInMeasure_of_tendsto_ae
  · intro n; have mc := (measurable_of_countable (location (N (s n)))).comp (measurable_cell (N (s n)))
    exact (ct.measurable.sub (ct.measurable.comp ((continuous_point.comp tag.continuous).measurable.comp mc))).aestronglyMeasurable
  · filter_upwards [ae_unit] with q hq
    have H := ((ct.comp (continuous_point.comp tag.continuous)).tendsto q).comp ((tendsto_corner q).comp hR)
    simpa only [reference,Function.comp_def,point_tag hq,sub_self] using (tendsto_const_nhds (x := target P q)).sub H

end
end E101.Model.Refit
