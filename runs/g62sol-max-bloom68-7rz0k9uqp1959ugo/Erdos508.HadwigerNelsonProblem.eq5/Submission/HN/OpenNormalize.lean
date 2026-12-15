import Submission.HN.OpenNormalizePivot
import Mathlib.Topology.Baire.BaireMeasurable

/-!
# Ordinary-to-open normalization, downstream of closed-list transfer

The only existence input beyond ordinary feasibility is `ClosedTransfer`. The argument
chooses minimal supports, saturates a designated label relative to its own list, and opens a
minimum rigid menu with transverse guards. A different saturated palette may be used for each
label: all of their essential supports are the same minimal tuple.
-/

namespace HN.OpenNormalize

open Set Filter Metric Topology MeasureTheory

noncomputable section

/-- An exact completion of a Borel angular palette with common essential supports. -/
structure DensityCompletion (F : Label → Set ℂ) (c : ℂ → Label) where
  phase : Label → Set ℂ
  borel : ∀ i, MeasurableSet (phase i)
  density : ∀ i x, x ∈ phase i → DensityAt (phase i) x
  agrees : ∀ i, phase i =ᵐ[volume] colorClass c i
  support : ∀ i, closure (phase i) = F i
  palette : ℂ → Label
  proper : palette ∈ Palettes F
  measurable : AEMeasurable palette volume
  forced : ∀ i x, x ∈ phase i → palette x = i
  domain : ∀ᵐ x ∂volume, x ∈ phase (c x)

theorem DensityCompletion.independent {F : Label → Set ℂ} {c : ℂ → Label}
    (C : DensityCompletion F c) (i : Label) : UnitIndependent (C.phase i) := by
  intro x y hx hy hu
  exact C.proper.2 x y hu ((C.forced i x hx).trans (C.forced i y hy).symm)

theorem DensityCompletion.disjoint {F : Label → Set ℂ} {c : ℂ → Label}
    (C : DensityCompletion F c) {i j : Label} (hij : i ≠ j) : Disjoint (C.phase i) (C.phase j) :=
  disjoint_left.mpr fun _ hx hy => hij ((C.forced i _ hx).symm.trans (C.forced j _ hy))

theorem DensityCompletion.ae_domain_exact {F : Label → Set ℂ} {c : ℂ → Label}
    (C : DensityCompletion F c) : ∀ᵐ x ∂volume, x ∈ C.phase (C.palette x) := by
  filter_upwards [C.domain] with x hx
  simpa only [C.forced _ _ hx] using hx

/-- Minimality identifies the essential supports of **any** subordinate angular palette,
including one obtained by relative saturation. -/
theorem density_completion_of_minimal {F : Label → Set ℂ} (hF : ∀ i, IsClosed (F i))
    (hmin : Minimal F) {c : ℂ → Label} (hc : AngularPalette F c) : Nonempty (DensityCompletion F c) := by
  classical
  choose D hm hs he hden using fun i => exists_density_rep (measurableSet_colorClass hc.measurable i)
  have hcon : ∀ᵐ x ∂volume, x ∈ D (c x) := by
    have h := eventually_all.mpr he
    filter_upwards [h] with x hx
    exact (Iff.of_eq (hx (c x))).mpr rfl
  have hsub (i : Label) : D i ⊆ F i := by
    intro x hx
    refine (hden i x hx).mem_closed (hF i) ?_
    filter_upwards [hc.subordinate] with y hy hyD
    have heq : c y = i := hs i hyD
    change y ∈ F i
    simpa [heq] using hy
  have hind (i : Label) : UnitIndependent (D i) :=
    density_independent (hc.independent i) (fun x hx => (hden i x hx).congr (he i))
  obtain ⟨d, hd, hdm, hkeep⟩ := extend_density_palette (F := fun i => closure (D i))
    (fun _ => isClosed_closure) hc.measurable hs (fun _ => subset_closure) hcon hden hind
  have hle : (fun i => closure (D i)) ≤ F := fun i => closure_minimal (hsub i) (hF i)
  have hrev := hmin _ hle (fun _ => isClosed_closure) ⟨d, hd⟩
  exact ⟨⟨D, hm, hden, he, fun i => Subset.antisymm (hle i) (hrev i), d,
    HNOpenAudit.palettes_mono unitEdge hle hd, hdm, hkeep, hcon⟩⟩

theorem ae_relative_guards {F : Label → Set ℂ} {c : ℂ → Label} (C : DensityCompletion F c)
    (hc : Measurable c) {b : Label} (h : ∀ x, x ∈ F b → c x ≠ b → Guarded (colorClass c b) x) :
    ∀ᵐ x ∂volume, x ∈ F b → x ∉ C.phase b → Guarded (C.phase b) x := by
  filter_upwards [C.domain, ae_guarded_congr (C.borel b) (measurableSet_colorClass hc b) (C.agrees b)]
    with x hx hg hxF hn
  apply hg.mpr (h x hxF ?_)
  intro he
  exact hn (he ▸ hx)

/-- The support recorded by the completion is the least closed a.e. list for the input class. -/
theorem DensityCompletion.support_iff {F : Label → Set ℂ} {c : ℂ → Label}
    (C : DensityCompletion F c) (i : Label) {T : Set ℂ} (hT : IsClosed T) :
    F i ⊆ T ↔ colorClass c i ≤ᵐ[volume] T := by
  constructor
  · intro h
    filter_upwards [C.agrees i] with x hx hxc
    apply h
    rw [← C.support i]
    exact subset_closure ((Iff.of_eq hx).mpr hxc)
  · intro h
    rw [← C.support i]
    apply closure_minimal _ hT
    intro x hx
    exact (C.density i x hx).mem_closed hT ((C.agrees i).le.trans h)

/-- The motion-coordinate change used for a moving pivot preserves area-angle measure. -/
theorem measurePreserving_motionShear (v : ℝ → ℂ) (hv : Measurable v) (α : ℝ) :
    MeasurePreserving (fun g : ℂ × ℝ => (g.1 + v g.2, g.2 + α)) volume volume := by
  let f := fun g : ℂ × ℝ => (g.1 + v g.2, g.2 + α)
  have hf : Measurable f := (measurable_fst.add (hv.comp measurable_snd)).prodMk (measurable_snd.add_const _)
  refine ⟨hf, Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply hf hS]
  change ((volume : Measure ℂ).prod (volume : Measure ℝ)) (f ⁻¹' S) = volume S
  rw [Measure.prod_apply_symm (hS.preimage hf)]
  change (∫⁻ θ : ℝ, (volume : Measure ℂ) ((fun t => (t, θ)) ⁻¹' (f ⁻¹' S))) =
    ((volume : Measure ℂ).prod (volume : Measure ℝ)) S
  rw [Measure.prod_apply_symm hS]
  have h (θ : ℝ) : (volume : Measure ℂ) ((fun t => (t, θ)) ⁻¹' (f ⁻¹' S)) =
      volume ((fun t => (t, θ + α)) ⁻¹' S) :=
    measure_preimage_add_right volume (v θ) ((fun t => (t, θ + α)) ⁻¹' S)
  simp_rw [h]
  exact (measurePreserving_add_right (volume : Measure ℝ) α).lintegral_comp (measurable_measure_prodMk_right hS)

theorem ae_move {p : ℂ → Prop} (h : ∀ᵐ x ∂volume, p x) (a : ℂ) :
    ∀ᵐ g ∂(volume : Measure (ℂ × ℝ)), p (move g a) := by
  have hf : Measurable (fun θ : ℝ => turn θ a) := by fun_prop [turn]
  have hs := (measurePreserving_motionShear (fun θ => turn θ a) hf 0).quasiMeasurePreserving
  exact hs.ae (Measure.quasiMeasurePreserving_fst.ae h)

/-- The frame of a small exact pivot motion applied to a nominal placement `g`. -/
def pivotFrame (g : ℂ × ℝ) (q : ℂ) (p : ℂ × ℝ) : ℂ × ℝ :=
  (p.1 + (q + turn p.2 (g.1 - q)), p.2 + g.2)

private theorem pivotFrame_zero (g : ℂ × ℝ) (q : ℂ) : pivotFrame g q 0 = g := by
  simp [pivotFrame]

private theorem continuous_pivotFrame (g : ℂ × ℝ) (q : ℂ) : Continuous (pivotFrame g q) := by
  fun_prop [pivotFrame, turn]

private theorem move_pivotFrame (g : ℂ × ℝ) (q h : ℂ) (θ : ℝ) (a : ℂ) :
    move (pivotFrame g q (h, θ)) a = pivotPoint q (move g a - q) h θ := by
  simp only [move, pivotFrame, pivotPoint, turn_add_angle, turn_sub, turn_add]
  abel

private theorem move_injective (g : ℂ × ℝ) : Function.Injective (move g) := by
  intro x y h
  exact (mul_right_inj' (Complex.exp_ne_zero _)).mp (add_left_cancel h)

/-- Recenter an a.e. test on exact oriented motions in a small local rectangle. -/
theorem ae_recenter {G : Set (ℂ × ℝ)} (hG : IsOpen G) {g : ℂ × ℝ} (hg : g ∈ G) (q : ℂ)
    {p : ℂ × ℝ → Prop} (hp : ∀ᵐ g' ∂volume, g' ∈ G → p g') :
    ∃ r > 0, ∀ᵐ h ∂volume, ∀ᵐ θ ∂(volume : Measure ℝ),
      h ∈ ball (0 : ℂ) r → θ ∈ ball (0 : ℝ) r → p (pivotFrame g q (h, θ)) := by
  have hv : Measurable (fun θ : ℝ => q + turn θ (g.1 - q)) := by fun_prop [turn]
  have hs := (measurePreserving_motionShear _ hv g.2).quasiMeasurePreserving.ae hp
  have h0 : pivotFrame g q 0 ∈ G := by simpa only [pivotFrame_zero] using hg
  have hn := (continuous_pivotFrame g q).continuousAt.eventually_mem (hG.mem_nhds h0)
  obtain ⟨r, hr, hrG⟩ := Metric.eventually_nhds_iff_ball.mp hn
  refine ⟨r, hr, ?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hs] with h htest
  filter_upwards [htest] with θ htest hh hθ
  apply htest
  change pivotFrame g q (h, θ) ∈ G
  apply hrG
  change (h, θ) ∈ ball ((0 : ℂ), (0 : ℝ)) r
  rw [← ball_prod_same]
  exact ⟨hh, hθ⟩

/-- Opening a minimal list around any of its points: every such neighborhood contains a
point forced to have the designated label. The minimum is taken after saturation, over
the conull good placements in the exact occurrence window. -/
theorem exclusive_meets_open {F : Label → Set ℂ} (hF : ∀ i, IsClosed (F i)) (hmin : Minimal F)
    (hfeas : (Palettes F).Nonempty) {c : ℂ → Label} (hc : AngularPalette F c)
    (b : Label) {W : Set ℂ} (hW : IsOpen W) (hne : (F b ∩ W).Nonempty) :
    (W ∩ exclusive F b).Nonempty := by
  classical
  obtain ⟨d, hd, hsat⟩ := exists_relatively_saturated hF hc b
  obtain ⟨C⟩ := density_completion_of_minimal hF hmin hd
  obtain ⟨x, hxF, hxW⟩ := hne
  have hx : x ∈ closure (interior (F b)) := by rwa [closure_interior_of_minimal hF hmin hfeas]
  obtain ⟨y, hyW, hyF⟩ := _root_.mem_closure_iff.mp hx W hW hxW
  let V := W ∩ interior (F b)
  have hV : IsOpen V := hW.inter isOpen_interior
  have hy : y ∈ F b ∩ V := ⟨interior_subset hyF, hyW, hyF⟩
  obtain ⟨A, _, hrob⟩ := robust_chart hF hmin b hV ⟨y, hy⟩ move (0 : ℂ × ℝ)
    continuous_move move_zero move_unit
  obtain ⟨G, hG, hGo, hG0⟩ := _root_.mem_nhds_iff.mp hrob
  let menu (g : ℂ × ℝ) := A.filter (fun a => move g a ∈ C.phase b)
  let good (z : ℂ) := z ∈ C.phase (C.palette z) ∧ (z ∈ F b → z ∉ C.phase b → Guarded (C.phase b) z)
  let goodMove (g : ℂ × ℝ) := ∀ a ∈ A, good (move g a)
  have hgood : ∀ᵐ z ∂volume, good z := C.ae_domain_exact.and (ae_relative_guards C hd.measurable hsat)
  have hgoodMove : ∀ᵐ g ∂volume, goodMove g :=
    (eventually_all_finset A).2 fun a _ => ae_move hgood a
  obtain ⟨g₁, hg₁G, hg₁⟩ := exists_in_open_of_ae volume hGo ⟨0, hG0⟩ hgoodMove
  have hsome : ∃ m : ℕ, ∃ g ∈ G, goodMove g ∧ (menu g).card = m :=
    ⟨(menu g₁).card, g₁, hg₁G, hg₁, rfl⟩
  obtain ⟨g, hgG, hg, hcard⟩ := Nat.find_spec hsome
  let J := menu g
  have hminMenu : ∀ᵐ g' ∂volume, g' ∈ G → J.card ≤ (menu g').card := by
    filter_upwards [hgoodMove] with g' hg' hg'G
    rw [show J.card = Nat.find hsome from hcard]
    exact Nat.find_min' hsome ⟨g', hg'G, hg', rfl⟩
  obtain ⟨a₀, ha₀A, ha₀b⟩ := (hG hgG).2 C.palette C.proper
  have ha₀ : a₀ ∈ J := Finset.mem_filter.mpr ⟨ha₀A, ha₀b ▸ (hg a₀ ha₀A).1⟩
  let q := move g a₀
  let z (a : ℂ) := move g a - q
  have hz₀ : z a₀ = 0 := sub_self _
  have hguards : ∀ a ∈ A \ J, ∃ u : ℂ,
      ‖u‖ = 1 ∧ Transverse (z a) u ∧ DensityAt (C.phase b) (q + z a + u) := by
    intro a ha
    obtain ⟨haA, haJ⟩ := Finset.mem_sdiff.mp ha
    have haD : move g a ∉ C.phase b := fun h => haJ (Finset.mem_filter.mpr ⟨haA, h⟩)
    have hz : z a ≠ 0 := by
      intro h
      have heq : a = a₀ := move_injective g (sub_eq_zero.mp h)
      exact haJ (heq.symm ▸ ha₀)
    have hmem : move g a ∈ F b := interior_subset ((hG hgG).1 a haA).2
    obtain ⟨u, hu, ht, huD⟩ := ((hg a haA).2 hmem haD).exists_transverse hz
    have he : q + z a = move g a := by dsimp [z]; abel
    exact ⟨u, hu, ht, by simpa only [he] using C.density b _ huD⟩
  have hguards' (a : ℂ) : ∃ u : ℂ, a ∈ A \ J →
      ‖u‖ = 1 ∧ Transverse (z a) u ∧ DensityAt (C.phase b) (q + z a + u) := by
    by_cases ha : a ∈ A \ J
    · obtain ⟨u, hu⟩ := hguards a ha
      exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun h => (ha h).elim⟩
  choose u hu using hguards'
  obtain ⟨r, hr, hcount⟩ := ae_recenter hGo hgG q hminMenu
  have hcount' : ∀ᵐ h ∂volume, ∀ᵐ θ ∂(volume : Measure ℝ),
      h ∈ ball (0 : ℂ) r → θ ∈ ball (0 : ℝ) r → J.card ≤ (hitMenu A (C.phase b) q z h θ).card := by
    filter_upwards [hcount] with h hh
    filter_upwards [hh] with θ hh hh' hθ
    have he : hitMenu A (C.phase b) q z h θ = menu (pivotFrame g q (h, θ)) := by
      ext a
      simp [menu, move_pivotFrame, z]
    rw [he]
    exact hh hh' hθ
  obtain ⟨s, hs, hball⟩ := pivot_open (C.independent b) A J q z u ha₀ hz₀ hu hr hcount'
  have hav (i : Label) (hi : i ≠ b) : F i ⊆ (ball q s)ᶜ := by
    apply (C.support_iff i isOpen_ball.isClosed_compl).2
    filter_upwards [(ae_restrict_iff' measurableSet_ball).mp hball, C.agrees i] with p hp he hpi
    intro hpB
    exact disjoint_left.mp (C.disjoint hi) ((Iff.of_eq he).mpr hpi) (hp hpB)
  refine ⟨q, ((hG hgG).1 a₀ ha₀A).1, mem_exclusive.mpr fun i hi hqi => ?_⟩
  exact hav i hi hqi (mem_ball_self hs)

/-- Every minimal support is the closure of its forced open phase. -/
theorem closure_exclusive_of_minimal {F : Label → Set ℂ} (hF : ∀ i, IsClosed (F i))
    (hmin : Minimal F) {c : ℂ → Label} (hc : c ∈ Palettes F) (hm : AEMeasurable c volume) (b : Label) :
    closure (exclusive F b) = F b := by
  obtain ⟨d, hd, _⟩ := angular_of_exact hc hm
  apply Subset.antisymm (closure_minimal (exclusive_subset hc b) (hF b))
  intro x hx
  apply _root_.mem_closure_iff.mpr
  intro W hW hxW
  exact exclusive_meets_open hF hmin ⟨c, hc⟩ hd b hW ⟨x, hx, hxW⟩

/-- A subordinate coloring agrees with its open phase on the residual dense open union. -/
theorem baire_of_paint (P : Paint) {c : ℂ → Label} (hc : c ∈ Palettes P.F) (i : Label) :
    BaireMeasurableSet (colorClass c i) := by
  apply (P.isOpen_color i).baireMeasurableSet.congr
  rw [Filter.eventuallyEq_set]
  filter_upwards [residual_of_dense_open (isOpen_iUnion P.isOpen_color) P.dense] with x hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  have he : c x = j := HNOpenAudit.open_label_forced unitEdge P.openColor P.isOpen_color
    (fun _ _ h => P.disjoint h) hc j x hj
  constructor
  · intro hi
    exact HNOpenAudit.open_label_forced unitEdge P.openColor P.isOpen_color
      (fun _ _ h => P.disjoint h) hc i x hi
  · intro h
    have hji : j = i := he.symm.trans h
    exact hji ▸ hj

/-- Ordinary closed-list feasibility yields a dense, disjoint regular-open `HN.Paint`.
The resulting **same** exact extension is both Lebesgue and Baire measurable, and its
closed lists are the minimal supports of the painting. -/
theorem paint_of_feasible (transfer : ClosedTransfer) {F : Label → Set ℂ}
    (hF : ∀ i, IsClosed (F i)) (h : (Palettes F).Nonempty) :
    ∃ P : Paint, (∀ i, P.F i ⊆ F i) ∧ Minimal P.F ∧
      (∀ i, P.openColor i = interior (P.F i)) ∧
      ∃ c ∈ Palettes P.F, AEMeasurable c volume ∧
        (∀ i, BaireMeasurableSet (colorClass c i)) ∧ ∀ i x, x ∈ P.openColor i → c x = i := by
  obtain ⟨S, hSF, hS, hs, hmin⟩ := exists_minimal hF h
  obtain ⟨c, hc, hm⟩ := transfer S hS hs
  have hcl := closure_exclusive_of_minimal hS hmin hc hm
  let P := paintOfExclusive hS hc hcl
  have hPS : P.F = S := funext hcl
  have hcP : c ∈ Palettes P.F := hPS.symm ▸ hc
  refine ⟨P, hPS.symm ▸ hSF, hPS.symm ▸ hmin, ?_, c, hcP, hm, baire_of_paint P hcP, ?_⟩
  · rw [hPS]
    exact fun i => exclusive_eq_interior hS hc hcl i
  · exact fun _ _ hx => exclusive_forces hc hx

/-- Closed-list feasibility is equivalent, under `ClosedTransfer`, to a subordinate
`HN.Paint`. In the reverse direction no measurability transfer is required. -/
theorem feasible_iff_paint (transfer : ClosedTransfer) {F : Label → Set ℂ}
    (hF : ∀ i, IsClosed (F i)) : (Palettes F).Nonempty ↔ ∃ P : Paint, ∀ i, P.F i ⊆ F i := by
  constructor
  · intro h
    obtain ⟨P, hsub, _⟩ := paint_of_feasible transfer hF h
    exact ⟨P, hsub⟩
  · rintro ⟨P, hp⟩
    obtain ⟨c, hc, _⟩ := ordinary_of_paint P hF (fun i => (P.openColor_subset_F i).trans (hp i))
    exact ⟨c, hc⟩

/-- Unrestricted ordinary-to-open bridge for the five labels of `HN.Paint`. -/
theorem ordinary_iff_paint (transfer : ClosedTransfer) :
    (∃ c : ℂ → Label, ∀ x y, dist x y = 1 → c x ≠ c y) ↔ Nonempty Paint := by
  have h := feasible_iff_paint transfer (F := fun _ => univ) (fun _ => isClosed_univ)
  exact (show (∃ c : ℂ → Label, ∀ x y, dist x y = 1 → c x ≠ c y) ↔
      (Palettes (fun _ => univ)).Nonempty from
    ⟨fun ⟨c, hc⟩ => ⟨c, fun _ => mem_univ _, hc⟩, fun ⟨c, hc⟩ => ⟨c, hc.2⟩⟩).trans
    (h.trans ⟨fun ⟨P, _⟩ => ⟨P⟩, fun ⟨P⟩ => ⟨P, fun _ => subset_univ _⟩⟩)

end

end HN.OpenNormalize
