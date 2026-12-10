import Submission.HNSix.Defs

/-! Kernel-checked closed-carrier and Baire-color interface. This file is NOT
an arbitrary→Lebesgue bridge or a full no-five theorem. -/
namespace HNSix
open Set Filter Metric MeasureTheory
open scoped Topology

/-- Last, deterministic step of independent-leaf support regularization. -/
theorem cover_of_leaf_feasible (H : Hue → Set ℂ) (hH : ∀ i, IsClosed (H i))
    (hleaf : ∀ x : ℂ, ∃ i, x ∈ H i ∧ ∀ y ∈ interior (H i), dist x y ≠ 1) :
    ∃ F, IsFiveCover F := by
  classical
  let Bad (i : Hue) := ⋃ u : {u : ℂ // ‖u‖ = 1}, (fun x : ℂ => x + (u : ℂ)) ⁻¹' interior (H i)
  let B (i : Hue) := H i \ Bad i
  have ho : ∀ i, IsOpen (Bad i) := fun i => isOpen_iUnion fun u =>
    isOpen_interior.preimage (continuous_id.add continuous_const)
  have hc : ∀ i, IsClosed (B i) := fun i => (hH i).sdiff (ho i)
  have hC : ∀ x, ∃ i, x ∈ B i := by
    intro x
    obtain ⟨i, hi, hblocked⟩ := hleaf x
    refine ⟨i, hi, ?_⟩
    intro hx
    obtain ⟨u, hu⟩ := mem_iUnion.mp hx
    apply hblocked (x+u) hu
    simpa [dist_eq_norm] using u.property
  refine ⟨fun i => closure (interior (B i)), fun _ => closure_interior_idem, ?_, ?_⟩
  · have hd : Dense (⋃ i, interior (B i)) :=
      isOpen_univ.isGδ.dense_iUnion_interior_of_closed dense_univ hc
        (fun x _ => mem_iUnion.mpr (hC x))
    intro x
    have hx := hd x
    rwa [closure_iUnion_of_finite, mem_iUnion] at hx
  · intro i x hx y hy hxy
    have hi : closure (interior (B i)) ⊆ B i := (hc i).closure_interior_subset
    have hiH : B i ⊆ H i := sdiff_subset
    have hxH : x ∈ interior (H i) := interior_mono (hi.trans hiH) hx
    apply (hi hy).2
    refine mem_iUnion.mpr ⟨⟨x-y, ?_⟩, ?_⟩
    · simpa [dist_eq_norm] using hxy
    · change y+(x-y) ∈ interior (H i)
      simpa only [add_sub_cancel] using hxH

/-- In an open phase all interior-to-closure contacts at unit distance are impossible,
provided the phase has no internal unit distance. -/
private theorem noUnit_regClose {U : Set ℂ} (ho : IsOpen U)
    (h : ∀ x ∈ U, ∀ y ∈ U, dist x y ≠ 1) :
    ∀ x ∈ interior (closure U), ∀ y ∈ closure U, dist x y ≠ 1 := by
  have h' : ∀ x ∈ U, ∀ y ∈ closure U, dist x y ≠ 1 := by
    intro x hx y hy hd
    let f (q : ℂ) := q + (x-y)
    have hfy : y ∈ f ⁻¹' U := by change y + (x-y) ∈ U; simpa using hx
    obtain ⟨q,hqf,hq⟩ := (_root_.mem_closure_iff.mp hy) (f ⁻¹' U)
      (ho.preimage (continuous_id.add continuous_const)) hfy
    apply h (f q) hqf q hq
    simpa [f, dist_eq_norm] using hd
  intro x hx y hy hd
  let f (q : ℂ) := q + (x-y)
  have hfy : y ∈ f ⁻¹' interior (closure U) := by change y+(x-y) ∈ interior (closure U); simpa using hx
  obtain ⟨q,hqf,hq⟩ := (_root_.mem_closure_iff.mp hy) (f ⁻¹' interior (closure U))
    (isOpen_interior.preimage (continuous_id.add continuous_const)) hfy
  apply h' q hq (f q) (interior_subset hqf)
  simpa [f, dist_eq_norm, norm_sub_rev] using hd

/-- A proper coloring with the Baire property supplies the regular closed cover. -/
theorem cover_of_baire_color (c : ℂ → Hue)
    (hb : ∀ i, BaireMeasurableSet {z | c z = i})
    (hp : ∀ x y, dist x y = 1 → c x ≠ c y) : ∃ F, IsFiveCover F := by
  classical
  choose U ho he using fun i => (hb i).residualEq_isOpen
  have track : ∀ᶠ z in residual ℂ, ∀ i, (c z = i ↔ z ∈ U i) :=
    eventually_all.mpr fun i => Filter.eventuallyEq_set.mp (he i)
  have hd : Dense (⋃ i, U i) := dense_of_mem_residual (track.mono fun z hz =>
    mem_iUnion.mpr ⟨c z,(hz _).mp rfl⟩)
  refine ⟨fun i => closure (U i), ?_, ?_, ?_⟩
  · intro i
    simpa only [(ho i).interior_eq] using (closure_interior_idem (s := U i))
  · intro z
    have hz := hd z
    rwa [closure_iUnion_of_finite, mem_iUnion] at hz
  · intro i
    apply noUnit_regClose (ho i)
    intro p hpU q hqU hdist
    let f (z : ℂ) := z+(q-p)
    have cf : Continuous f := continuous_id.add continuous_const
    have of' : IsOpenMap f := isOpenMap_add_right _
    have trf : Tendsto f (residual ℂ) (residual ℂ) := tendsto_residual_of_isOpenMap cf of'
    have ht := track.and (trf.eventually track)
    let V := U i ∩ f ⁻¹' U i
    have hVo : IsOpen V := (ho i).inter ((ho i).preimage cf)
    have hpV : p ∈ V := ⟨hpU, by change p+(q-p) ∈ U i; simpa using hqU⟩
    have hden := dense_of_mem_residual ht
    obtain ⟨z,hzV,hz⟩ := hden.inter_open_nonempty V hVo ⟨p,hpV⟩
    have eqp : c z = i := (hz.1 i).mpr hzV.1
    have eqq : c (f z) = i := (hz.2 i).mpr hzV.2
    apply hp z (f z) _ (eqp.trans eqq.symm)
    simpa [f, dist_eq_norm, norm_sub_rev] using hdist

end HNSix
