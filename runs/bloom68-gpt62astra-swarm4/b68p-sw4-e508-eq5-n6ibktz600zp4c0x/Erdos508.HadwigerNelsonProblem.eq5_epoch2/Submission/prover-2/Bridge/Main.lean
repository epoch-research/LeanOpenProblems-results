import Submission.Bridge.Circle
import Submission.Bridge.Smooth
import Submission.Bridge.PaintStep
import Submission.Bridge.Iteration

namespace HNBridge
open MeasureTheory Set Filter
open scoped Topology

variable {μ : Measure ℂ} {c : ℂ → Fin 5}

private theorem int_bdd (L : StepLaw μ) {g : ℂ → ℝ} (hg : Measurable g)
    (hg₀ : ∀ z, 0 ≤ g z) (hg₁ : ∀ z, g z ≤ 1) (x : ℂ) : Integrable (fun d ↦ g (x+d)) μ := by
  have := L.prob
  exact (integrable_const (1 : ℝ)).mono' (hg.comp (measurable_const.add measurable_id)).aestronglyMeasurable
    (.of_forall fun d ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (hg₀ _)] using hg₁ (x+d))

/-- On the closed support of the i-class there are no frozen i-neighbors even
in the averaged sense. We average one more time before asserting continuity. -/
theorem avg_min_zero_on_support (L : StepLaw μ) (hc : Measurable c) (he : AELegal μ c)
    (i : Fin 5) : ∀ x ∈ (volume.restrict {y | c y = i}).support, avg μ (alternDegree μ c i) x = 0 := by
  let g := alternDegree μ c i
  let a : ℂ → ℝ := fun z ↦ if c z = i then 1 else 0
  have ma : Measurable a := Measurable.ite (measurableSet_eq_fun hc measurable_const)
    measurable_const measurable_const
  have mg : Measurable g := measurable_alternDegree L hc i
  have nz : ∀ᵐ x ∂volume, degree μ c (c x) x = 0 := by
    filter_upwards [he] with x hx
    exact (avg_color_eq_zero_iff L hc (c x) x).2 hx
  have le₀ : g ≤ᵐ[volume] a := by
    filter_upwards [nz] with x hx
    by_cases hi : c x = i
    · simpa [a, g, hi] using alternDegree_le_one L hc i x
    · exact (show g x ≤ degree μ c (c x) x from alternDegree_le_degree hi x).trans <| by simp [a, hi, hx]
  have le₁ : ∀ᵐ x ∂volume, ∀ᵐ d ∂μ, g (x+d) ≤ a (x+d) :=
    ae_step_reverse (R := fun x _ ↦ g x ≤ a x) L
      (measurable_fst (measurableSet_le mg ma)) (le₀.mono fun _ h ↦ .of_forall fun _ ↦ h)
  apply BPmin.zero_on_essential_support volume {x | c x = i} (avg μ g) (degree μ c i)
    (continuous_avg_alternDegree L hc i) (fun x ↦ integral_nonneg fun d ↦ alternDegree_nonneg i (x+d))
  · filter_upwards [le₁] with x hx
    have ha : Integrable (fun d ↦ a (x+d)) μ := int_bdd L ma (fun _ ↦ by simp [a]; split_ifs <;> norm_num)
      (fun _ ↦ by simp [a]; split_ifs <;> norm_num) x
    exact integral_mono_ae (int_bdd L mg (alternDegree_nonneg i) (alternDegree_le_one L hc i) x) ha hx
  · apply (ae_restrict_iff' (measurableSet_eq_fun hc measurable_const)).2
    filter_upwards [nz] with x hx h
    exact (show c x = i from h) ▸ hx

/-- Supports of the color restrictions cover the plane, including points
where no color has a limiting density. -/
private theorem iUnion_support (hc : Measurable c) :
    (⋃ i : Fin 5, (volume.restrict {z | c z = i}).support) = univ := by
  have hc' : ∀ i, ∀ᵐ x ∂volume, c x = i → x ∈ (volume.restrict {z | c z = i}).support := by
    intro i
    exact (ae_restrict_iff' (measurableSet_eq_fun hc measurable_const)).1 Measure.support_mem_ae
  have hs : ∀ᵐ x ∂volume, x ∈ ⋃ i : Fin 5, (volume.restrict {z | c z = i}).support := by
    filter_upwards [ae_all_iff.mpr hc'] with x h
    exact mem_iUnion.mpr ⟨c x, h (c x) rfl⟩
  apply univ_subset_iff.mp
  rw [← (Measure.support_eq_univ (μ := (volume : Measure ℂ)))]
  exact Measure.support_subset_of_isClosed (isClosed_iUnion_of_finite fun _ ↦ Measure.isClosed_support) hs

/-- A finite stage consists of a zero-energy Borel partition and open sets on
which its colors have been pinned conullly. -/
private structure Stage (μ : Measure ℂ) where
  c : ℂ → Fin 5
  mc : Measurable c
  he : AELegal μ c
  P : Fin 5 → Set ℂ
  ho : ∀ i, IsOpen (P i)
  pin : ∀ i, ∀ᵐ x ∂volume, x ∈ P i → c x = i

private theorem extendStage (L : StepLaw μ) (a : Stage μ) (D : Set ℂ)
    (hD : IsOpen D) (dN : D.Nonempty) : ∃ b : Stage μ, (∀ j, a.P j ⊆ b.P j) ∧
      ∃ j, (D ∩ b.P j).Nonempty := by
  classical
  by_cases hit : ∃ j, (D ∩ a.P j).Nonempty
  · exact ⟨a, fun _ ↦ Subset.rfl, hit⟩
  let H : Fin 5 → Set ℂ := fun j ↦ (volume.restrict {z | a.c z = j}).support
  have hd' := dense_iUnion_interior_of_closed (f := H) (fun _ ↦ Measure.isClosed_support) (iUnion_support a.mc)
  obtain ⟨v, hvD, hv'⟩ := dense_iff_inter_open.mp hd' D hD dN
  obtain ⟨i, hvi⟩ := mem_iUnion.mp hv'
  obtain ⟨r, rpos, hr⟩ := Metric.isOpen_iff.mp (hD.inter isOpen_interior) v ⟨hvD, hvi⟩
  let s : ℝ := min r (1/4)
  let W := Metric.ball v s
  have s₀ : 0 < s := lt_min rpos (by norm_num)
  have Wsub : W ⊆ D ∩ interior (H i) := (Metric.ball_subset_ball (min_le_left ..)).trans hr
  have wH : W ⊆ H i := Wsub.trans (inter_subset_right.trans interior_subset)
  have wD : W ⊆ D := Wsub.trans inter_subset_left
  have wv : v ∈ W := Metric.mem_ball_self s₀
  have wo : IsOpen W := Metric.isOpen_ball
  have sep : Disjoint W (halo W) := by
    apply Set.disjoint_left.mpr
    rintro x hx ⟨y, hy, hxy⟩
    have hx' := Metric.mem_ball.mp hx
    have hy' := Metric.mem_ball.mp hy
    have hs : s ≤ 1/4 := min_le_right ..
    have ht := dist_triangle_right y x v
    rw [← dist_eq_norm] at hxy
    linarith
  obtain ⟨alt, malt, hn, hm⟩ := exists_alt_on_halo_of_avg_zero L wo a.mc i
    (measurable_alternDegree L a.mc i) (alternDegree_nonneg i) (alternDegree_le_one L a.mc i)
    (exists_degree_eq i) (fun x hx ↦ avg_min_zero_on_support L a.mc a.he i x (wH hx))
  let Q (j : Fin 5) := a.P j ∪ (if j = i then W else ∅)
  have pin' (j : Fin 5) : ∀ᵐ x ∂volume, x ∈ Q j → BPmin.paint W (halo W) i a.c alt x = j := by
    filter_upwards [a.pin j] with x hx hj
    rcases hj with hj|hj
    · have hnW : x ∉ W := fun hw ↦ hit ⟨j, x, wD hw, hj⟩
      have hnot : ¬ (x ∈ halo W ∧ a.c x = i) := by
        rintro ⟨hN, hci⟩
        obtain rfl : j = i := (hx hj).symm.trans hci
        exact Set.disjoint_left.1 (disjoint_pin_halo_of_subset_support L (a.ho j) a.mc a.he (a.pin j) wH) hj hN
      simpa [BPmin.paint, hnW, hnot] using hx hj
    · by_cases hij : j = i
      · simp [hij] at hj
        simp [BPmin.paint, hj, hij]
      · simp [hij] at hj
  let b : Stage μ := {
    c := BPmin.paint W (halo W) i a.c alt
    mc := measurable_paint i wo a.mc malt
    he := aeLegal_paint L wo sep a.mc a.he malt hn (hm.mono fun _ h hn' _ ↦ h hn')
    P := Q
    ho := fun j ↦ (a.ho j).union (by by_cases h : j=i <;> simp [h, wo])
    pin := pin' }
  exact ⟨b, fun _ ↦ subset_union_left, i, v, hvD, show v ∈ Q i by simp [Q, wv]⟩

/-- The output of the local surgery on the complex plane. -/
theorem denseOpen_of_aeLegal (L : StepLaw μ) (hc : Measurable c) (he : AELegal μ c) :
    ∃ O : Fin 5 → Set ℂ, (∀ i, IsOpen (O i)) ∧ Dense (⋃ i, O i) ∧
      ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1 := by
  let a : Stage μ := ⟨c,hc,he,fun _ ↦ ∅, fun _ ↦ isOpen_empty, fun _ ↦ by simp⟩
  exact BPmin.denseOpensOfStep (fun x y ↦ dist x y = 1) Stage.P a Stage.ho
    (fun a j _ hx _ hy ↦ pin_independent L (a.ho j) a.mc a.he (a.pin j) hx hy) (extendStage L)

end HNBridge

namespace HNBridge
open MeasureTheory Set Filter

/-- Euclidean-space version, using the usual linear isometry given by 1 and i. -/
theorem plane_denseOpen_of_aeLegal {μ : Measure ℂ} {c : ℂ → Fin 5} (L : StepLaw μ)
    (hc : Measurable c) (he : AELegal μ c) : BPmin.HasOpenDenseFive := by
  obtain ⟨O, ho, hd, hi⟩ := denseOpen_of_aeLegal L hc he
  let e := Complex.orthonormalBasisOneI.repr.symm
  refine ⟨fun j ↦ e ⁻¹' O j, fun j ↦ (ho j).preimage e.continuous, ?_, ?_⟩
  · rw [← preimage_iUnion]
    exact hd.preimage e.toHomeomorph.isOpenMap
  · intro j x hx y hy hxy
    exact hi j (e x) hx (e y) hy ((e.isometry.dist_eq _ _).trans hxy)

/-- A Borel coloring legal a.e. for each *fixed* step supplies the nested-a.e.
input to the surgery theorem. No uniform null exceptional set is required. -/
theorem plane_denseOpen_of_zeroFive (h : HasZeroFive) : BPmin.HasOpenDenseFive := by
  obtain ⟨c, hc, he⟩ := h
  obtain ⟨μ,L⟩ := exists_stepLaw
  have := L.prob
  have m : MeasurableSet {p : ℂ × ℂ | c p.2 ≠ c (p.2+p.1)} :=
    (measurableSet_eq_fun (hc.comp measurable_snd) (hc.comp (measurable_snd.add measurable_fst))).compl
  have e : ∀ᵐ p ∂μ.prod volume, c p.2 ≠ c (p.2+p.1) :=
    (Measure.ae_prod_iff_ae_ae m).2 (L.on_unit.mono fun d h ↦ he d h)
  have rev : MeasurePreserving (@Prod.swap ℂ ℂ) ((volume : Measure ℂ).prod μ) (μ.prod volume) :=
    ⟨measurable_swap, Measure.prod_swap⟩
  exact plane_denseOpen_of_aeLegal L hc (Measure.ae_ae_of_ae_prod <| rev.quasiMeasurePreserving.ae e)

end HNBridge
