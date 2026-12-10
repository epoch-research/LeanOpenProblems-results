import Submission.HNWork.Stationary

/-! # Upgrading a.e. exclusion on algebraic directions to actual exclusion

Two density-one balls at an alleged unit pair would both be asymptotically
full, even if the second center is perturbed by less than the ball radius.
Approximate the displacement by algebraic units at that accuracy. The two
translated balls can have total occupied fraction at most one, a contradiction.
-/
noncomputable section
open Set Filter Function MeasureTheory Topology Metric
open scoped ENNReal
namespace HNWork.Reconstruct
open HNWork.Stationary

/-- The rational-angle roots of unity already suffice for the density argument. -/
theorem exists_unit_near (z : ℂ) (hz : ‖z‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : U, dist z ((u:Ω):ℂ) < ε := by
  let f (t : ℝ) : ℂ := Circle.exp (t*Real.pi)
  let D := range fun u : U ↦ ((u:Ω):ℂ)
  have h (t : ℝ) : f t ∈ closure D := by
    apply (Rat.denseRange_cast (𝕜 := ℝ)).induction_on (p := fun t ↦ f t ∈ closure D) t
      (isClosed_closure.preimage (continuous_subtype_val.comp (Circle.exp.continuous.comp (continuous_id.mul_const _))))
    intro q; apply subset_closure
    have ha : f (q:ℝ) ∈ algebraicClosure ℚ ℂ := by
      apply mem_algebraicClosure_iff'.mpr
      simpa only [f,Circle.coe_exp,Complex.ofReal_mul, Complex.ofReal_ratCast] using
        ((Complex.isIntegral_exp_rat_mul_pi_mul_I q).tower_top (A := ℚ))
    have hn : ‖f (q:ℝ)‖ = 1 := Circle.norm_coe _
    exact ⟨⟨⟨_,ha⟩, mem_sphere_zero_iff_norm.mpr hn⟩,rfl⟩
  let ζ : Circle := ⟨z,mem_sphere_zero_iff_norm.mpr hz⟩
  obtain ⟨t,ht⟩ := Circle.exp_surjective ζ
  have hc : z ∈ closure D := by simpa only [f,div_mul_cancel₀ _ Real.pi_ne_zero,ht,ζ] using h (t/Real.pi)
  obtain ⟨_,⟨u,rfl⟩,hu⟩ := Metric.mem_closure_iff.mp hc ε hε
  exact ⟨u,hu⟩

private def rad (n : ℕ) : ℝ := 1/((n:ℝ)+1)
private theorem rad_pos (n : ℕ) : 0 < rad n := by unfold rad; positivity
private theorem rad_tendsto : Tendsto rad atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall rad_pos⟩

private def fraction (S : Set ℂ) (x : ℂ) (r : ℝ) : ℝ≥0∞ :=
  volume (S ∩ closedBall x r) / volume (closedBall x r)

private def Good (S : Set ℂ) (x : ℂ) : Prop := ∀ w : ℕ → ℂ, (∀ n, dist x (w n) ≤ rad n) →
  Tendsto (fun n ↦ fraction S (w n) (rad n)) atTop (𝓝 1)

private theorem ae_good (S : Set ℂ) (hS : MeasurableSet S) : ∀ᵐ x ∂volume, x ∈ S → Good S x := by
  rw [← ae_restrict_iff' hS]
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div volume S 1] with x hx w hw
  exact hx w rad rad_tendsto (.of_forall fun n ↦ by simpa only [one_mul,mem_closedBall] using hw n)

private theorem fraction_add_le {S : Set ℂ} (hS : MeasurableSet S) {u : ℂ}
    (hu : ∀ᵐ z ∂volume, z ∉ S ∨ z+u ∉ S) (x : ℂ) (r : ℝ) :
    fraction S x r + fraction S (x+u) r ≤ 1 := by
  let P := (fun z : ℂ ↦ z+u) ⁻¹' S
  let K := closedBall x r
  have hP : MeasurableSet P := (measurable_id.add_const u) hS
  have hK : MeasurableSet K := measurableSet_closedBall
  have hd : AEDisjoint volume S P := by
    change volume (S ∩ P) = 0
    simpa using ae_iff.mp (hu.mono fun z hz ↦ show z ∉ S ∩ P from fun h ↦ hz.elim (· h.1) (· h.2))
  have hpre : (fun z : ℂ ↦ z+u) ⁻¹' (S ∩ closedBall (x+u) r) = P ∩ K := by
    ext z; simp only [P,K,mem_preimage,mem_inter_iff,mem_closedBall,dist_add_right]
  have hm := (measurePreserving_add_right volume u).measure_preimage ((hS.inter measurableSet_closedBall).nullMeasurableSet
    (μ := volume) (s := S ∩ closedBall (x+u) r))
  rw [hpre] at hm
  have hv : volume (closedBall (x+u) r) = volume K := by simp only [K,Complex.volume_closedBall]
  rw [fraction,fraction, hv, ← hm, ← ENNReal.add_div]
  apply (ENNReal.div_le_div_right _ _).trans ENNReal.div_self_le_one
  rw [← measure_union₀ (hP.inter hK).nullMeasurableSet (hd.mono inter_subset_left inter_subset_left)]
  exact measure_mono (union_subset inter_subset_right inter_subset_right)

private theorem good_no_pair {S : Set ℂ} (hS : MeasurableSet S)
    (h : ∀ u : U, ∀ᵐ x ∂volume, x ∉ S ∨ x+((u:Ω):ℂ) ∉ S)
    {x y : ℂ} (hx : Good S x) (hy : Good S y) : dist x y ≠ 1 := by
  intro he
  have hnorm : ‖y-x‖ = 1 := by rwa [← dist_eq_norm,dist_comm]
  choose u hu using fun n ↦ exists_unit_near (y-x) hnorm (rad_pos n)
  have h1 := hx (fun _ ↦ x) fun n ↦ by simpa only [dist_self] using (rad_pos n).le
  have h2 := hy (fun n ↦ x+((u n:Ω):ℂ)) fun n ↦ by
    simpa only [← dist_add_right (y-x) ((u n:Ω):ℂ) x, sub_add_cancel, add_comm ((u n:Ω):ℂ) x] using (hu n).le
  have H : (1:ℝ≥0∞)+1 ≤ 1 := le_of_tendsto_of_tendsto' (h1.add h2) tendsto_const_nhds
    fun n ↦ fraction_add_le hS (h (u n)) _ _
  norm_num at H

/-- Borel null-set deletion is enough: no measurability assertion about an
uncountable universal quantifier in the density-point predicate is required. -/
theorem density_refinement {S : Set ℂ} (hS : MeasurableSet S)
    (h : ∀ u : U, ∀ᵐ x ∂volume, x ∉ S ∨ x+((u:Ω):ℂ) ∉ S) :
    ∃ A : Set ℂ, MeasurableSet A ∧ A ⊆ S ∧ (∀ᵐ x ∂volume, x ∈ S → x ∈ A) ∧
      ∀ x ∈ A, ∀ y ∈ A, dist x y ≠ 1 := by
  classical
  obtain ⟨N,hN,hm,hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp (ae_good S hS))
  have hg {x : ℂ} (hx : x ∈ S \ N) : Good S x := by
    by_contra hn; exact hx.2 (hN fun h ↦ hn (h hx.1))
  refine ⟨S \ N, hS.diff hm, sdiff_subset, ?_, fun _ hx _ hy ↦ good_no_pair hS h (hg hx) (hg hy)⟩
  have hne : ∀ᵐ x ∂volume, x ∉ N := ae_iff.mpr (by simpa using hzero)
  exact hne.mono fun x hx hs ↦ ⟨hs,hx⟩

end HNWork.Reconstruct
