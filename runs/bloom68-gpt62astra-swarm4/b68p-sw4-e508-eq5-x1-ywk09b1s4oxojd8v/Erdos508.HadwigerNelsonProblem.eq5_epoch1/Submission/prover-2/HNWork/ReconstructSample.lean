import Submission.HNWork.ReconstructField

/-! # A jointly Borel representative and a single good sample

We only intersect countably many full-measure sample events (one per algebraic
unit). No plane measurability of the original proper coloring is used.
-/
noncomputable section
open Set Filter Function MeasureTheory Topology TopologicalSpace
open scoped ComplexOrder InnerProductSpace
namespace HNWork.Reconstruct
open HNWork.Stationary HNWork.Dual

/-- Each fiber of this jointly Borel version represents the prescribed `L²`
vector, not just almost every fiber. The dense-site choices have summably small
`L²` errors pointwise in the plane parameter. -/
theorem exists_joint_version {S : Type*} [MeasurableSpace S] {μ : Measure S}
    (p : C(ℂ, Lp ℂ 2 μ)) : ∃ F : ℂ × S → ℂ, Measurable F ∧
    ∀ x, (fun s ↦ F (x,s)) =ᵐ[μ] ⇑(p x) := by
  classical
  let v (m : ℕ) := p (denseSeq ℂ m)
  let r (n : ℕ) := (1/2 : ℝ)^n
  have H (n : ℕ) (x : ℂ) : ∃ m, dist (v m) (p x) < r n := by
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (p.continuous.continuousAt (x := x)) (r n)
      (by dsimp [r]; positivity)
    obtain ⟨m,hm⟩ := (denseRange_denseSeq ℂ).exists_dist_lt x hδ
    exact ⟨m,hd (by rwa [dist_comm])⟩
  let idx (n : ℕ) (x : ℂ) := Nat.find (H n x)
  have hi (n : ℕ) : Measurable (idx n) := measurable_find (H n) fun m ↦
    isOpen_lt (continuous_const.dist p.continuous) continuous_const |>.measurableSet
  let F (n : ℕ) (z : ℂ × S) : ℂ := v (idx n z.1) z.2
  have hF (n : ℕ) : Measurable (F n) :=
    (measurable_from_prod_countable_right (f := fun t : ℕ × S ↦ v t.1 t.2)
      fun m ↦ (Lp.stronglyMeasurable (v m)).measurable).comp (((hi n).comp measurable_fst).prodMk measurable_snd)
  refine ⟨fun z ↦ limUnder atTop (F · z),
    (StronglyMeasurable.limUnder (fun n ↦ (hF n).stronglyMeasurable)).measurable, fun x ↦ ?_⟩
  let d (n : ℕ) := v (idx n x) - p x
  have hd : Summable (fun n ↦ ‖d n‖) :=
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun n ↦ by simpa only [d,idx,r,dist_eq_norm] using (Nat.find_spec (H n x)).le)
  have h := summable_norm_of_tsum_eLpNorm_ne_top (p := 2) (by norm_num) (fun n ↦ Lp.aestronglyMeasurable (d n))
    (by simpa only [← Lp.enorm_def] using tsum_enorm_ne_top_iff_summable_norm.mpr hd)
  filter_upwards [h, ae_all_iff.mpr (fun n ↦ Lp.coeFn_sub (v (idx n x)) (p x))] with s hs he
  apply Tendsto.limUnder_eq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [d,he,Pi.sub_apply,F] using hs.tendsto_atTop_zero

private theorem disjoint_of_orthogonal {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {v w : Lp ℂ 2 μ} (hv : 0 ≤ v) (hw : 0 ≤ w) (h : ⟪v,w⟫_ℂ = 0) :
    ∀ᵐ s ∂μ, v s = 0 ∨ w s = 0 := by
  let f (s : S) := ⟪v s,w s⟫_ℂ
  have hi : Integrable f μ := L2.integrable_inner ..
  have H : ∀ᵐ s ∂μ, (f s).re = ‖v s‖ * ‖w s‖ := by
    filter_upwards [(Lp.coeFn_nonneg v).mpr hv,(Lp.coeFn_nonneg w).mpr hw] with s ha hb
    change 0 ≤ v s at ha; change 0 ≤ w s at hb
    dsimp only [f]; rw [RCLike.inner_apply, Complex.eq_coe_norm_of_nonneg ha, Complex.eq_coe_norm_of_nonneg hb]
    simp [mul_comm]
  have hz : ∫ s, (f s).re ∂μ = 0 := (integral_re hi).trans (congrArg Complex.re h)
  have hz' := (integral_eq_zero_iff_of_nonneg_ae (f := fun s ↦ (f s).re)
    (H.mono fun s hs ↦ by change 0 ≤ (f s).re; rw [hs]; positivity) hi.re).mp hz
  filter_upwards [H,hz'] with s hs hs'; change (f s).re = 0 at hs'; rw [hs] at hs'
  simpa using hs'

/-- Select one Borel family with zero overlaps for the countable dense group of
algebraic unit directions. The sets are positive supports; they need not be disjoint. -/
theorem exists_sample {k : ℕ} {μ : ProbabilityMeasure (Coloring k)}
    (hμ : IsStationary μ) (hs : SplitIndicators hμ) :
    ∃ B : Fin k → Set ℂ, (∀ i, MeasurableSet (B i)) ∧ (∀ᵐ x ∂volume, ∃ i, x ∈ B i) ∧
      ∀ i (u : U), ∀ᵐ x ∂volume, x ∉ B i ∨ x+((u:Ω):ℂ) ∉ B i := by
  obtain ⟨p,hp,h1,hunit⟩ := exists_field hμ hs
  choose F hF he using fun i ↦ exists_joint_version (p i)
  have hc : ∀ᵐ c ∂(μ : Measure _), ∀ᵐ x ∂(volume : Measure ℂ), ∃ i, F i (x,c) ≠ 0 := by
    apply (Measure.ae_ae_comm (p := fun x c ↦ ∃ i, F i (x,c) ≠ 0) ?_).mp
    · apply Eventually.of_forall; intro x
      have hsum := Lp.coeFn_fun_finsetSum Finset.univ (fun i ↦ p i x)
      rw [h1] at hsum
      filter_upwards [hsum, (1 : C(Coloring k,ℂ)).coeFn_toLp (p := 2) (𝕜 := ℂ) (μ : Measure _),
        ae_all_iff.mpr fun i ↦ he i x] with c hsum' hone hx
      by_contra! hall
      have hh : ∑ i, F i (x,c) = 1 := by simp only [hx,← hsum',unitVector,hone,ContinuousMap.one_apply]
      simp [hall] at hh
    · simp only [Prod.mk.eta, ofPred_exists]; exact MeasurableSet.iUnion fun i ↦
        (measurableSet_eq_fun (hF i) measurable_const).compl
  have hd (i : Fin k) (u : U) : ∀ᵐ c ∂(μ : Measure _), ∀ᵐ x ∂(volume : Measure ℂ),
      F i (x,c) = 0 ∨ F i (x+((u:Ω):ℂ),c) = 0 := by
    apply (Measure.ae_ae_comm (p := fun x c ↦ F i (x,c) = 0 ∨ F i (x+((u:Ω):ℂ),c) = 0) ?_).mp
    · apply Eventually.of_forall; intro x
      filter_upwards [he i x, he i (x+((u:Ω):ℂ)), disjoint_of_orthogonal (hp i x) (hp i _) (hunit i x u)]
        with c hx hy h; simpa only [hx,hy] using h
    · exact (measurableSet_eq_fun (hF i) measurable_const).union (measurableSet_eq_fun
        ((hF i).comp ((measurable_fst.add_const _).prodMk measurable_snd)) measurable_const)
  obtain ⟨c,hc',hd'⟩ := (hc.and (ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hd i))).exists
  refine ⟨fun i ↦ {x | F i (x,c) ≠ 0},fun i ↦ (measurableSet_eq_fun
    ((hF i).comp (measurable_id.prodMk measurable_const)) measurable_const).compl,hc',?_⟩
  intro i u; simpa only [mem_ofPred_eq,not_not] using hd' i u

end HNWork.Reconstruct
