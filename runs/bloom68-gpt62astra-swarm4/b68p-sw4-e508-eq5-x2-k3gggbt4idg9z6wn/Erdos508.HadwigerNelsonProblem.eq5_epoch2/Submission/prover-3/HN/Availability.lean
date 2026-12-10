import Submission.HN.ForestLift
import Submission.HN.SmoothingBessel
import Submission.HN.RepairApprox

/-! A closed-triangle finite covering extracts one common cutoff for all the local masks. -/
namespace HN
open Topology Set Metric MeasureTheory Filter HNCluster
open scoped ENNReal Topology

/-- At every neighborhood of `p` the two circle averages are simultaneously arbitrarily small on a set of positive area. -/
noncomputable def availGraph (q : Ink → Plane → ℝ) (p : Plane) : SimpleGraph Ink where
  Adj i j := i ≠ j ∧ ∀ R : ℝ, 0 < R → ∀ δ : ℝ, 0 < δ →
    0 < volume (ball p R ∩ {z | q i z + q j z < δ})
  symm := ⟨fun i j h ↦ ⟨h.1.symm, by simpa only [add_comm (q j _) (q i _)] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private theorem chartRadius (q : Ink → Plane → ℝ) (p : Plane) :
    ∃ t > (0:ℝ), ∀ i j, i ≠ j → ¬(availGraph q p).Adj i j →
      volume (ball p (3*t) ∩ {z | q i z + q j z < 2*t}) = 0 := by
  classical
  have hz (i j : Ink) : ∀ᶠ t in 𝓝[>] (0:ℝ), i ≠ j → ¬(availGraph q p).Adj i j →
      volume (ball p (3*t) ∩ {z | q i z + q j z < 2*t}) = 0 := by
    by_cases hij : i = j
    · exact .of_forall fun _ h ↦ (h hij).elim
    by_cases ha : (availGraph q p).Adj i j
    · exact .of_forall fun _ _ h ↦ (h ha).elim
    have hbad : ¬∀ R : ℝ, 0 < R → ∀ δ : ℝ, 0 < δ →
       0 < volume (ball p R ∩ {z | q i z + q j z < δ}) := fun hh ↦ ha ⟨hij, hh⟩
    push Not at hbad
    obtain ⟨R,hR,δ,hδ,hv⟩ := hbad
    have h1 : ∀ᶠ t in 𝓝[>] (0:ℝ), t ≤ R/3 :=
      (eventually_le_nhds (show (0:ℝ) < R/3 by positivity)).filter_mono nhdsWithin_le_nhds
    have h2 : ∀ᶠ t in 𝓝[>] (0:ℝ), t ≤ δ/2 :=
      (eventually_le_nhds (show (0:ℝ) < δ/2 by positivity)).filter_mono nhdsWithin_le_nhds
    filter_upwards [h1,h2] with t ht hδt _ _
    refine nonpos_iff_eq_zero.mp <| (measure_mono (inter_subset_inter (ball_subset_ball (by linarith : 3*t≤R)) ?_)).trans hv
    intro z hz
    exact lt_of_lt_of_le hz (by linarith : 2*t≤δ)
  have h := Filter.eventually_all.mpr (fun i ↦ Filter.eventually_all.mpr (hz i))
  exact ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and h).exists

private theorem diskGraph_le_avail {c : Plane → Ink} {q : Ink → Plane → ℝ} {p x : Plane} {t δ r : ℝ}
    (hδ : 0 < δ) (ht : 0 < t) (hδt : δ ≤ t) (hrt : r ≤ t) (hx : x ∈ ball p t)
    (hlocal : ∀ i j, i ≠ j → ¬(availGraph q p).Adj i j →
      volume (ball p (3*t) ∩ {z | q i z + q j z < 2*t}) = 0) :
    Transition.diskGraph c (cutWeight q δ) x r ≤ availGraph q p := by
  rintro i j ⟨hij,_,_,hov⟩
  by_contra hno
  rw [Transition.diskMeasure, Measure.restrict_apply' measurableSet_closedBall] at hov
  apply hov.not_ge
  refine (measure_mono ?_).trans (hlocal i j hij hno).le
  rintro z ⟨⟨hi,hj⟩,hc⟩
  have hpos (k : Ink) (hh : 0 < cutWeight q δ k z) : q k z < δ := by
    simp only [cutWeight, lt_max_iff, lt_self_iff_false, false_or] at hh
    exact (div_lt_one hδ).mp (by linarith)
  exact ⟨mem_ball.mpr ((dist_triangle z x p).trans_lt (by linarith [mem_closedBall.mp hc, mem_ball.mp hx])),
    show q i z + q j z < 2*t by linarith [hpos i hi,hpos j hj]⟩

/-- Assuming the nearby graph is acyclic at every center of the compact window,
one common cutoff works on all sufficiently small disks. -/
theorem uniform_avail_charts (c : Plane → Ink) (q : Ink → Plane → ℝ)
    (ha : ∀ x ∈ chartWindow, (availGraph q x).IsAcyclic) :
    ∃ δ > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x : Triangle, ∃ F : SimpleGraph Ink,
      F.IsAcyclic ∧ ∀ᶠ y in 𝓝 x, Transition.diskGraph c (cutWeight q δ) (plot y) r ≤ F := by
  classical
  choose t ht hlocal using chartRadius q
  let U (p : chartWindow) := ball p.val (t p.val)
  obtain ⟨T,hT⟩ := compact_chartWindow.elim_finite_subcover U (fun _ ↦ isOpen_ball) (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (ht x)⟩)
  have he : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ p ∈ T, δ ≤ t p.val := T.eventually_all.mpr
    fun p _ ↦ (eventually_le_nhds (ht p.val)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ,hδ,hle⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ),0 < t from self_mem_nhdsWithin).and he).exists
  refine ⟨δ,hδ, ((eventually_le_nhds hδ).filter_mono nhdsWithin_le_nhds).mono ?_⟩
  intro r hr x
  obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp (hT (mem_range_self x))
  refine ⟨availGraph q p.val,ha p.val p.property, ?_⟩
  filter_upwards [continuous_plot.continuousAt.eventually (isOpen_ball.mem_nhds hx)] with y hy
  exact diskGraph_le_avail hδ (ht _) (hle p hp) (hr.trans (hle p hp)) hy (hlocal p.val)

noncomputable abbrev circleWeight (C : Ink → Set Plane) (i : Ink) := circ ((C i).indicator (fun _ ↦ (1:ℝ))) 1

/-- Global five-specific application. These are genuine Borel subsets of the colors. -/
theorem exists_cycle_of_independent {c : Plane → Ink} {C : Ink → Set Plane}
    (hc : ∀ i, NullMeasurableSet (c ⁻¹' {i}) volume) (hp : ∀ i, Independent (c ⁻¹' {i}))
    (hm : ∀ i, MeasurableSet (C i)) (hsub : ∀ i, C i ⊆ c ⁻¹' {i}) :
    ∃ p ∈ chartWindow, ¬(availGraph (circleWeight C) p).IsAcyclic := by
  classical
  by_contra! hacyc
  let q := circleWeight C
  obtain ⟨δ,hδ,hloc⟩ := uniform_avail_charts c q hacyc
  let f (i : Ink) := (C i).indicator (fun _ ↦ (1:ℝ))
  have hm' i : Measurable (f i) := measurable_const.indicator (hm i)
  have hb i z : f i z ∈ Icc (0:ℝ) 1 := by by_cases h : z ∈ C i <;> simp [f,h]
  obtain ⟨M,hM,hE⟩ := cutWeight_uniform_energy f hm' hb hδ
  have hw i : Measurable (cutWeight q δ i) := by
    have hm'' : Measurable (q i) := Smoothing.measurable_circ (hm' i) 1
    unfold cutWeight; fun_prop
  have hb' i z : cutWeight q δ i z ∈ Icc 0 1 := by
    have hl := (Approx.circ_unit_interval (hb i) 1 z).1
    exact ⟨le_max_left .., max_le zero_le_one (sub_le_self _ (div_nonneg hl hδ.le))⟩
  have hown z : cutWeight q δ (c z) z = 1 := by
    have hzero : Real.circleAverage (f (c z)) z 1 = 0 := by
      apply (Real.circleAverage_congr_sphere (f₂ := fun _ ↦ (0:ℝ)) ?_).trans (Real.circleAverage_const ..)
      intro y hy
      have hdist : dist y z = 1 := by simpa only [mem_sphere, abs_one] using hy
      have hny : y ∉ C (c z) := fun h ↦ hp (c z) (hsub _ h) rfl hdist
      simp [f,hny]
    change max 0 (1 - Real.circleAverage (f (c z)) z 1 / δ) = 1
    rw [hzero]; norm_num
  exact no_forest_masks hc hp (Transition.sumMask_family hw fun i ↦ .of_forall (hb' i))
    (.of_forall hown) hM (fun x _ r hr hr' ↦ hE x r hr hr') hloc

end HN
