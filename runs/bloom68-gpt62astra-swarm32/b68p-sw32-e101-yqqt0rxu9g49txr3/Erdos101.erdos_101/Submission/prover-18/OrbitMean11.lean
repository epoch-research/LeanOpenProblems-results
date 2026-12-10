import FormalConjecturesUtil

/-!
# Invariant orbit means of indicators

The least-norm point of the closed convex hull of an `L²` orbit is fixed by every
pullback isometry. Approximating it by finite convex combinations and taking an
a.e.-convergent subsequence gives pointwise orbit averages.
-/

namespace EC11

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-- A nonempty, isometry-stable family in a real Hilbert space has a common fixed
point in its closed convex hull. The isometries need not be surjective. -/
private theorem fixed_in_closed_hull {E I : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (v : I → E) (hv : (range v).Nonempty) (U : I → E →ₗᵢ[ℝ] E)
    (hU : ∀ i, MapsTo (U i) (range v) (range v)) :
    ∃ z ∈ closure (convexHull ℝ (range v)), ∀ i, U i z = z := by
  let C := convexHull ℝ (range v)
  have hC : Convex ℝ C := convex_convexHull _ _
  have hne : (closure C).Nonempty := (hv.mono (subset_convexHull ℝ _)).closure
  have hmap (i : I) : MapsTo (U i) C C :=
    convexHull_min (fun x hx ↦ subset_convexHull ℝ _ (hU i hx))
      (hC.linear_preimage (U i).toLinearMap)
  obtain ⟨z, hz, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne
    isClosed_closure.isComplete hC.closure (0 : E)
  refine ⟨z, hz, fun i ↦ ?_⟩
  have hy : U i z ∈ closure C := ((hmap i).closure (U i).continuous) hz
  have he : ‖(0 : E) - U i z‖ = ‖(0 : E) - z‖ := by simp
  have hz' := (norm_eq_iInf_iff_real_inner_le_zero hC.closure hz).mp hmin _ hy
  have hy' := (norm_eq_iInf_iff_real_inner_le_zero hC.closure hy).mp (he.trans hmin) _ hz
  apply sub_eq_zero.mp
  apply real_inner_self_nonpos.mp
  simp only [zero_sub, inner_neg_left, inner_sub_right] at hz' hy'
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  linarith

/-- Realize a point of a closed convex hull in `L²` by a sequence of pointwise
convex combinations. Only finitely many indices enter a given row, even when the
index type is uncountable. -/
private theorem ae_averages_of_mem_closed_hull {Ω G : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (v : G → Lp ℝ 2 μ)
    (f : G → Ω → ℝ) (hf : ∀ g, ⇑(v g) =ᵐ[μ] f g) {z : Lp ℝ 2 μ}
    (hz : z ∈ closure (convexHull ℝ (range v))) :
    ∃ (q : ℕ → Finset G) (w : ℕ → G → ℝ),
      (∀ n, ∀ g ∈ q n, 0 ≤ w n g) ∧ (∀ n, ∑ g ∈ q n, w n g = 1) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ ∑ g ∈ q n, w n g * f g x) atTop (𝓝 (z x)) := by
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp hz
  obtain ⟨k, -, hk⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hrow (n : ℕ) : ∃ (q : Finset G) (w : G → ℝ), (∀ g ∈ q, 0 ≤ w g) ∧
      q.sum w = 1 ∧ u (k n) = ∑ g ∈ q, w g • v g := by
    have h := hu (k n)
    rw [convexHull_range_eq_exists_affineCombination] at h
    obtain ⟨q, w, hw, hsum, he⟩ := h
    exact ⟨q, w, hw, hsum, he.symm.trans (q.affineCombination_eq_linear_combination v w hsum)⟩
  choose q w hnon hsum he using hrow
  refine ⟨q, w, hnon, hsum, ?_⟩
  have hpt (n : ℕ) : ⇑(u (k n)) =ᵐ[μ] fun x ↦ ∑ g ∈ q n, w n g * f g x := by
    rw [he n]
    refine (Lp.coeFn_fun_finsetSum (q n) _).trans ?_
    have hterm (g : G) : ⇑(w n g • v g) =ᵐ[μ] fun x ↦ w n g * f g x := by
      filter_upwards [Lp.coeFn_smul (w n g) (v g), hf g] with x hx hx'
      exact hx.trans (congrArg (w n g * ·) hx')
    filter_upwards [(ae_ball_iff (q n).countable_toSet).2 (fun g _ ↦ hterm g)] with x hx
    exact Finset.sum_congr rfl fun g hg ↦ hx g hg
  filter_upwards [hk, ae_all_iff.2 hpt] with x hx heq
  exact hx.congr heq

/-- On a probability space, every indicator has an invariant measurable orbit mean:
finite convex combinations of its translates converge a.e. to this mean.
The weights and supports depend on the set but not on the evaluation point. -/
theorem exists_invariant_orbit_mean {Ω G : Type*} [Group G] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : G → Ω → Ω) (h1 : ∀ x, T 1 x = x)
    (hmul : ∀ g j x, T g (T j x) = T (g * j) x)
    (hp : ∀ g, MeasurePreserving (T g) μ μ) {s : Set Ω} (hs : MeasurableSet s) :
    ∃ h : Ω → ℝ, Measurable h ∧ (∀ g, h ∘ T g =ᵐ[μ] h) ∧
      ∃ (q : ℕ → Finset G) (w : ℕ → G → ℝ),
        (∀ n, ∀ g ∈ q n, 0 ≤ w n g) ∧ (∀ n, ∑ g ∈ q n, w n g = 1) ∧
        ∀ᵐ x ∂μ, Tendsto (fun n ↦ ∑ g ∈ q n, w n g *
          s.indicator (fun _ : Ω ↦ (1 : ℝ)) (T g x)) atTop (𝓝 (h x)) := by
  let a : Lp ℝ 2 μ := indicatorConstLp 2 hs (measure_ne_top μ s) 1
  let U (g : G) : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ := Lp.compMeasurePreservingₗᵢ ℝ (T g) (hp g)
  let v (g : G) := U g a
  have hv1 : v 1 = a := by
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving a (hp 1)).trans
      (Eventually.of_forall fun x ↦ congrArg (a : Ω → ℝ) (h1 x))
  have hU (g : G) : MapsTo (U g) (range v) (range v) := by
    rintro _ ⟨j, rfl⟩
    refine ⟨j * g, ?_⟩
    change Lp.compMeasurePreserving (T (j * g)) _ a =
      Lp.compMeasurePreserving (T g) _ (Lp.compMeasurePreserving (T j) _ a)
    rw [← Lp.compMeasurePreserving_comp_apply]
    congr 2
    exact (funext (hmul j g)).symm
  obtain ⟨z, hz, hfix⟩ := fixed_in_closed_hull v ⟨a, 1, hv1⟩ U hU
  refine ⟨z, (Lp.stronglyMeasurable z).measurable, ?_, ?_⟩
  · intro g
    have h : ⇑(U g z) =ᵐ[μ] z ∘ T g := Lp.coeFn_compMeasurePreserving z (hp g)
    simpa only [hfix g] using h.symm
  · refine ae_averages_of_mem_closed_hull v (fun g ↦ s.indicator (fun _ ↦ 1) ∘ T g) ?_ hz
    intro g
    exact (Lp.coeFn_compMeasurePreserving a (hp g)).trans
      ((hp g).quasiMeasurePreserving.ae_eq_comp indicatorConstLp_coeFn)

end EC11
