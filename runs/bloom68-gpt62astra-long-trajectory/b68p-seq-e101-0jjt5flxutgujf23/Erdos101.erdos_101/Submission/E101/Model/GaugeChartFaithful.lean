import Submission.E101.Model.GaugeChartGeometry

/-! # Almost-sure simultaneous faithfulness of physical substitution

Choose finitely many spanning typical feature points *before* sampling. For
balls of radius `1/(n+1)` around them the positive `[R,2R)` strip law finds
features approaching the chosen point at heights tending to `+∞`. A vanishing
offset first kills the `yy`, then the `y`, then the constant coefficient. The
slope kills `ty,t`; the deterministic symbol kills `tt`. No local rigidity,
moment of the feature, or choice of a typical polynomial is involved.
-/
namespace E101.Model.GaugeSetup
open Process Stationary MeasureTheory E101.Bundle E101.Gauge Motion Set Matrix Filter
open scoped Topology ENNReal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code}
  {A : Role → Type*} [∀ k, MeasurableSpace (A k)] {b : ℕ}
  {D : IsDrawing μ gap X} {M : StaticMarks μ X A} {φ : ∀ k, A k → Coeff b}
  (S : GaugeSetup D M φ)

include S in
/-- Each positive feature patch supplies actual live flags at arbitrarily high offsets.
The countable intersection is over balls about a fixed, deterministic support point. -/
theorem ae_escape (k : Role) (w : Coeff b) (hw : w ∈ ((M.rho D k).map (φ k)).support) :
    ∀ᵐ z ∂μ, ∃ i : ℕ → Flag, Tendsto (fun n => (X z).off (i n)) atTop atTop ∧
      Tendsto (fun n => paddedFeature M φ z (i n)) atTop (𝓝 w) := by
  classical
  let B (j : ℕ) := φ k ⁻¹' Metric.ball w (1 / ((j:ℝ)+1))
  have mb j : MeasurableSet (B j) := Metric.isOpen_ball.measurableSet.preimage (S.meas k)
  have pos j : 0 < (M.rho D k).real (B j) := by
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    have h := (Measure.mem_support_iff_forall _).mp hw _ (Metric.ball_mem_nhds w (by positivity : 0 < 1 / ((j:ℝ)+1)))
    rw [Measure.map_apply (S.meas k) Metric.isOpen_ball.measurableSet] at h
    exact h.ne'
  obtain ⟨s,hs,H⟩ := (M.isStripKernel D k).exists_stripIntegral_subseq D.erg
    (fun j => StripWeight.indicator (B j) (mb j)) (fun _ => (by norm_num : (1:ℝ) ≤ 2))
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [H] with z hz
  have ex (j : ℕ) : ∃ p : RoleRep (X z) k, (j:ℝ) ≤ (X z).off (p,k) ∧ M.mark z p k ∈ B j := by
    have ht := hz j
    have mean : (∫ a, StripWeight.indicator (B j) (mb j) a ∂stripMarkMarginal μ (M.kernel D k)) = (M.rho D k).real (B j) :=
      integral_indicator_one (mb j)
    rw [mean] at ht; norm_num at ht
    obtain ⟨n,hn,hn'⟩ := ((ht.eventually (lt_mem_nhds (pos j))).and (hs.tendsto_atTop.eventually_ge_atTop j)).exists
    rw [stripIntegral_indicator _ _ _ (mb j)] at hn
    by_contra! bad
    have empty : (M.kernel D k z) (Ico (s n:ℝ) (2*(s n:ℝ)) ×ˢ B j) = 0 := by
      rw [M.kernel_apply,Measure.sum_apply _ (measurableSet_Ico.prod (mb j))]
      apply ENNReal.tsum_eq_zero.mpr; intro p
      rw [Measure.dirac_apply' _ (measurableSet_Ico.prod (mb j))]; apply indicator_of_notMem
      exact fun h => bad p ((by exact_mod_cast hn' : (j:ℝ) ≤ s n).trans h.1.1) h.2
    simp [measureReal_def,empty] at hn
  choose p hhigh hnear using ex
  refine ⟨fun n => (p n,k),tendsto_atTop_mono hhigh tendsto_natCast_atTop_atTop,?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ tendsto_one_div_add_atTop_nhds_zero_nat
  intro n
  simpa [paddedFeature,(p n).property.1] using (Metric.mem_ball.mp (hnear n)).le

private theorem lead₁ {a d h : ℕ → ℝ} {A D : ℝ} (ha : Tendsto a atTop (𝓝 A)) (hd : Tendsto d atTop (𝓝 D))
    (hh : Tendsto h atTop atTop) (hz : ∀ n, a n + h n * d n = 0) : D = 0 := by
  have hi := tendsto_inv_atTop_zero.comp hh
  have H := (ha.mul hi).add hd
  simp only [mul_zero,zero_add] at H
  apply tendsto_nhds_unique H
  apply tendsto_const_nhds.congr'; filter_upwards [hh.eventually_gt_atTop 0] with n hn
  dsimp; field_simp [hn.ne']; linarith [hz n]

private theorem lead₂ {a d e h : ℕ → ℝ} {A D E : ℝ} (ha : Tendsto a atTop (𝓝 A))
    (hd : Tendsto d atTop (𝓝 D)) (he : Tendsto e atTop (𝓝 E)) (hh : Tendsto h atTop atTop)
    (hz : ∀ n, a n + h n * d n + (h n)^2 * e n = 0) : E = 0 := by
  have hi := tendsto_inv_atTop_zero.comp hh
  have H := (((ha.mul hi).mul hi).add (hd.mul hi)).add he
  simp only [mul_zero,zero_add] at H
  apply tendsto_nhds_unique H
  apply tendsto_const_nhds.congr'; filter_upwards [hh.eventually_gt_atTop 0] with n hn
  dsimp; field_simp [hn.ne']; linarith [hz n]

/-- A single full-measure set works even for polynomials chosen *after* seeing the drawing. -/
theorem ae_injective : ∀ᵐ z ∂μ, Function.Injective (S.subst z) := by
  classical
  let T := ⋃ k, ((M.rho D k).map (φ k)).support
  have full : Submodule.span ℝ T = ⊤ := S.spans _ (M.ae_mem_featureSpan D φ S.meas)
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset T).mp (by rw [full]; exact Module.Finite.fg_top)
  have escape (u : (s : Set (Coeff b))) : ∀ᵐ z ∂μ, ∃ i : ℕ → Flag,
      Tendsto (fun n => (X z).off (i n)) atTop atTop ∧ Tendsto (fun n => paddedFeature M φ z (i n)) atTop (𝓝 u.val) := by
    obtain ⟨k,hk⟩ := mem_iUnion.mp (hs u.property)
    exact S.ae_escape k u hk
  filter_upwards [ae_all_iff.mpr escape,S.ae_symbols] with z high symbols
  apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro P hP
  have detect (v : Coeff b) (hv : ∀ u : (s : Set (Coeff b)), u.val ⬝ᵥ v = 0) : v = 0 := by
    have h : Submodule.span ℝ (s : Set (Coeff b)) ≤ LinearMap.ker (linearRead v) := by
      apply Submodule.span_le.mpr; intro w hw; exact (dotProduct_comm v w).trans (hv ⟨w,hw⟩)
    rw [← he,full] at h
    exact dotProduct_self_eq_zero.mp (h (show v ∈ ⊤ from trivial))
  choose i hh hw using high
  let f (u : (s : Set (Coeff b))) (n : ℕ) := paddedFeature M φ z (i u n)
  let h (u : (s : Set (Coeff b))) (n : ℕ) := (X z).off (i u n)
  let v (u : (s : Set (Coeff b))) (n : ℕ) := (X z).vel (i u n)
  have lim u (c : Fin 6) : Tendsto (fun n => f u n ⬝ᵥ P.val c) atTop (𝓝 (u.val ⬝ᵥ P.val c)) :=
    (show Continuous (fun x : Coeff b => x ⬝ᵥ P.val c) by unfold dotProduct; fun_prop).continuousAt.tendsto.comp (hw u)
  have off u n : f u n ⬝ᵥ P.val 0 + h u n * (f u n ⬝ᵥ P.val 2) + (h u n)^2 * (f u n ⬝ᵥ P.val 5) = 0 :=
    congrFun hP (i u n,0)
  have slope u n : f u n ⬝ᵥ P.val 1 + v u n*(f u n ⬝ᵥ P.val 2) +
      h u n*((f u n ⬝ᵥ P.val 4 + v u n*(f u n ⬝ᵥ P.val 5)) + v u n*(f u n ⬝ᵥ P.val 5)) = 0 :=
    congrFun hP (i u n,1)
  have yy := detect _ fun u => lead₂ (lim u 0) (lim u 2) (lim u 5) (hh u) (off u)
  have y := detect _ fun u => lead₁ (lim u 0) (lim u 2) (hh u) (fun n => by simpa [yy] using off u n)
  have ty := detect _ fun u => lead₁ (lim u 1) (lim u 4) (hh u) (fun n => by simpa [yy,y] using slope u n)
  have eqZero (k : Fin 6) (hz : ∀ u n, f u n ⬝ᵥ P.val k = 0) : P.val k = 0 :=
    detect _ fun u => tendsto_nhds_unique (lim u k) (tendsto_const_nhds.congr fun n => (hz u n).symm)
  have c := eqZero 0 fun u n => by simpa [yy,y] using off u n
  have t := eqZero 1 fun u n => by simpa [yy,y,ty] using slope u n
  have tt := eqZero 3 fun u n => by simpa [QPoly.symbol,yy,ty,f] using symbols P (i u n)
  apply Subtype.ext; funext k; fin_cases k <;> assumption

end
end E101.Model.GaugeSetup
