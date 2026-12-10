import Submission.HNSix.LeafArcDetection

/-!
# From Lebesgue-measurable five colors to a regular closed five-cover

Independent normalized angle intervals and Fubini allow all active targets to
be replaced by their closed essential supports. For localization we use one
extra independent unit leaf (`none`) in a narrow arc, with a small open ball
as its target. Whenever this leaf hits its target the root belongs to the
required root neighborhood. Its target is *never* enlarged. This is a
null-event version of the continuous-bump argument of TRACE.md.
-/
noncomputable section
namespace HNSix
open Set Filter MeasureTheory Metric LeafArc
open scoped Topology

private theorem exists_leaf_arc {p : ℂ} {V : Set ℂ} (hV : IsOpen V)
    {x : ℝ} (hx : p + dir x ∈ V) : ∃ a : Arc, ∀ θ ∈ a.interval, p + dir θ ∈ V := by
  have h : (fun θ => p + dir θ) ⁻¹' V ∈ 𝓝 x :=
    (continuous_const.add continuous_dir).continuousAt (hV.mem_nhds hx)
  obtain ⟨l,r,hlr,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  exact ⟨⟨l,r,hlr.1.trans hlr.2⟩,fun _ ht => hsub ht⟩

/-- At every root, one of the closed essential supports contains the root and
has no interior unit neighbor there. This is precisely the input required by
`cover_of_leaf_feasible`. No disjointness of the Borel classes is required. -/
theorem leaf_feasible_of_ae_classes (A : Hue → Set ℂ) (hA : ∀ i, MeasurableSet (A i))
    (hc : ∀ᵐ t : ℂ, ∃ i, t ∈ A i)
    (hp : ∀ (i : Hue) (u : ℂ), ‖u‖ = 1 → ∀ᵐ t : ℂ, t ∈ A i → t+u ∉ A i) :
    ∀ p : ℂ, ∃ i, p ∈ (volume.restrict (A i)).support ∧
      ∀ y ∈ interior (volume.restrict (A i)).support, dist p y ≠ 1 := by
  classical
  let H (i : Hue) := (volume.restrict (A i)).support
  have hH (i : Hue) : IsClosed (H i) := Measure.isClosed_support
  change ∀ p : ℂ, ∃ i, p ∈ H i ∧ ∀ y ∈ interior (H i), dist p y ≠ 1
  intro p
  by_contra hfeas
  have blocked (i : Hue) (hi : p ∈ H i) : ∃ y ∈ interior (H i), dist p y = 1 := by
    by_contra! h
    exact hfeas ⟨i,hi,h⟩
  have rootNear : ∀ᶠ t in 𝓝 p, ∀ i, t ∈ H i → p ∈ H i := by
    apply eventually_all.mpr
    intro i
    by_cases hi : p ∈ H i
    · exact .of_forall fun _ _ => hi
    · have hn : ∀ᶠ t in 𝓝 p, t ∉ H i := (hH i).isOpen_compl.mem_nhds hi
      exact hn.mono fun _ hn' h => (hn' h).elim
  obtain ⟨r,hr,hrv⟩ := Metric.mem_nhds_iff.mp rootNear
  let V := ball (p+dir 0) (r/2)
  let D : Option Hue → Set ℂ
    | none => V
    | some i => if p ∈ H i then A i else univ
  have hD (k : Option Hue) : MeasurableSet (D k) := by
    cases k with
    | none => exact measurableSet_ball
    | some i => dsimp [D]; split <;> first | exact hA _ | exact MeasurableSet.univ
  let K : Finset (Option Hue) := Finset.univ.erase none
  let B := enlarge D K
  have bn : B none = V := by simp [B,K,enlarge,D]
  have bs (i : Hue) : B (some i) = if p ∈ H i then H i else univ := by
    by_cases hi : p ∈ H i <;> simp [B,K,enlarge,D,hi,H,Measure.support_eq_univ]
  have hArc (k : Option Hue) : ∃ a : Arc, ∀ θ ∈ a.interval, p+dir θ ∈ interior (B k) := by
    apply Exists.elim (p := fun θ : ℝ => p+dir θ ∈ interior (B k)) _ (fun θ hθ => exists_leaf_arc isOpen_interior hθ)
    cases k with
    | none => exact ⟨0,by rw [bn,isOpen_ball.interior_eq]; exact mem_ball_self (half_pos hr)⟩
    | some i =>
      by_cases hi : p ∈ H i
      · obtain ⟨y,hy,hd⟩ := blocked i hi
        have hu : ‖y-p‖ = 1 := by simpa [dist_eq_norm,norm_sub_rev] using hd
        exact ⟨(y-p).arg,by simpa [bs,hi,dir_arg hu] using hy⟩
      · exact ⟨0,by simp [bs,hi]⟩
  choose arcs harcs using hArc
  have tr : ∀ᵐ t : ℂ, ∀ i, t ∈ A i → t ∈ H i := eventually_all.mpr fun i =>
    (ae_restrict_iff' (hA i)).mp (show ∀ᵐ t ∂volume.restrict (A i), t ∈ H i from Measure.support_mem_ae)
  have hzero : Misses (angleLaw arcs) leaf D := by
    filter_upwards [ae_angles_mem arcs] with ω hω
    have hloc : p + leaf none ω ∈ V := bn ▸ interior_subset (harcs none _ (hω none))
    have hav : ∀ᵐ t : ℂ, ∀ i : Hue, t ∈ A i → t + leaf (some i) ω ∉ A i :=
      eventually_all.mpr fun i => hp i _ (norm_leaf _ _)
    filter_upwards [hc,tr,hav] with t ht htr havoid
    intro hmeet
    have hloc' : t + leaf none ω ∈ V := hmeet none
    have hdist : dist t p < r := by
      have ht := dist_triangle (t+leaf none ω) (p+dir 0) (p+leaf none ω)
      rw [dist_comm (p+dir 0) (p+leaf none ω),dist_add_right] at ht
      linarith [show dist (t+leaf none ω) (p+dir 0) < r/2 from hloc',
        show dist (p+leaf none ω) (p+dir 0) < r/2 from hloc]
    obtain ⟨i,hi⟩ := ht
    have hpi := hrv (show t ∈ ball p r from hdist) i (htr i hi)
    exact havoid i hi (by simpa [D,hpi] using hmeet (some i))
  have hfull : Misses (angleLaw arcs) leaf B := misses_enlarge arcs D hD hzero K
  obtain ⟨ω,hω,hn⟩ := ((ae_angles_mem arcs).and hfull).exists
  have hnear : ∀ᶠ t in 𝓝 p, ∀ k, t+leaf k ω ∈ B k := by
    apply eventually_all.mpr
    intro k
    exact (continuous_id.add continuous_const).continuousAt (mem_interior_iff_mem_nhds.mp (harcs k _ (hω k)))
  have hpos : 0 < volume {t : ℂ | ∀ k, t+leaf k ω ∈ B k} := volume.measure_pos_of_mem_nhds hnear
  exact hpos.ne' (measure_eq_zero_iff_ae_notMem.mpr hn)

/-- Independent-arc cover theorem for Borel classes. A.e. covering suffices;
the exceptional set in the collision hypothesis may depend on the displacement
and the class. -/
theorem cover_of_ae_classes (A : Hue → Set ℂ) (hA : ∀ i, MeasurableSet (A i))
    (hc : ∀ᵐ t : ℂ, ∃ i, t ∈ A i)
    (hp : ∀ (i : Hue) (u : ℂ), ‖u‖ = 1 → ∀ᵐ t : ℂ, t ∈ A i → t+u ∉ A i) :
    ∃ F, IsFiveCover F :=
  cover_of_leaf_feasible _ (fun _ => Measure.isClosed_support) (leaf_feasible_of_ae_classes A hA hc hp)

/-- The coloring need only be measurable for the Lebesgue completion, and each
fixed unit displacement need only be collision-free a.e. (not on a common
conull set of centers). Borel representatives are chosen *inside* the classes. -/
theorem cover_of_nullMeasurable_color_ae (c : ℂ → Hue)
    (hm : ∀ i, NullMeasurableSet {z | c z = i} volume)
    (hp : ∀ u : ℂ, ‖u‖ = 1 → ∀ᵐ t : ℂ, c t ≠ c (t+u)) : ∃ F, IsFiveCover F := by
  choose A hsub hA heq using fun i => (hm i).exists_measurable_subset_ae_eq
  apply cover_of_ae_classes A hA
  · have H : ∀ᵐ t : ℂ, ∀ i, t ∈ A i ↔ c t = i :=
      eventually_all.mpr fun i => Filter.eventuallyEq_set.mp (heq i)
    filter_upwards [H] with t ht
    exact ⟨c t,(ht _).mpr rfl⟩
  · intro i u hu
    filter_upwards [hp u hu] with t ht
    intro h₁ h₂
    exact ht ((hsub i h₁).trans (hsub i h₂).symm)

/-- Function-level version, with Lebesgue `AEMeasurable` color map. -/
theorem cover_of_aemeasurable_color_ae (c : ℂ → Hue) (hm : AEMeasurable c volume)
    (hp : ∀ u : ℂ, ‖u‖ = 1 → ∀ᵐ t : ℂ, c t ≠ c (t+u)) : ∃ F, IsFiveCover F :=
  cover_of_nullMeasurable_color_ae c (fun i => hm.nullMeasurableSet_preimage (measurableSet_singleton i)) hp

/-- Borel class indicators, in the collision-set-of-measure-zero formulation. -/
theorem cover_of_borel_color_null_collisions (c : ℂ → Hue) (hm : ∀ i, MeasurableSet {z | c z = i})
    (hp : ∀ u : ℂ, ‖u‖ = 1 → volume {t | c t = c (t+u)} = 0) : ∃ F, IsFiveCover F :=
  cover_of_nullMeasurable_color_ae c (fun i => (hm i).nullMeasurableSet) (fun u hu =>
    measure_eq_zero_iff_ae_notMem.mp (hp u hu))

/-- An everywhere proper, Lebesgue-completion measurable five-coloring supplies
an `IsFiveCover`. No hypothesis on the Baire property of its classes is used. -/
theorem cover_of_measurable_proper_color (c : ℂ → Hue) (hm : ∀ i, NullMeasurableSet {z | c z = i} volume)
    (hp : ∀ x y, dist x y = 1 → c x ≠ c y) : ∃ F, IsFiveCover F :=
  cover_of_nullMeasurable_color_ae c hm (fun u hu => ae_of_all _ fun t => hp t (t+u) (by simpa [dist_eq_norm] using hu))

end HNSix
