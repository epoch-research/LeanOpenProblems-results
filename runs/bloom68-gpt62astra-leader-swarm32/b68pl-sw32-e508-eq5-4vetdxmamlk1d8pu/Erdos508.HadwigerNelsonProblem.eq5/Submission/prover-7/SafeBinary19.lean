import Submission.SafeNeighbors19

open Set Filter Complex Topology

namespace HN
namespace Safe19

/-- Dense open monochrome patches admit a proper extension that everywhere stays in the closed
support of the color selected. -/
theorem extendOpen (U : Fin 5 → Set ℂ)
    (hO : ∀ i, IsOpen (U i)) (hD : Dense (⋃ i, U i))
    (hU : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hsep : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, ‖x-y‖ ≠ 1) :
    ∃ c : ℂ → Fin 5, (∀ x y : ℂ, ‖x-y‖=1 → c x ≠ c y) ∧
      (∀ i x, x ∈ U i → c x=i) ∧ (∀ x, x ∈ closure (U (c x))) := by
  classical
  let F := 𝓝 (0:ℂ) ⊓ residual ℂ
  have hF : F.NeBot := by
    refine Filter.inf_neBot_iff.mpr ?_
    intro s hs t ht
    obtain ⟨s', hs',ho', hz⟩ := mem_nhds_iff.mp hs
    obtain ⟨v,hv,ht'⟩ := dense_iff_inter_open.mp (dense_of_mem_residual ht) s' ho' ⟨_,hz⟩
    exact ⟨v,hs' hv,ht'⟩
  let V := Ultrafilter.of F
  have h0 : (V:Filter ℂ) ≤ 𝓝 0 := (Ultrafilter.of_le F).trans inf_le_left
  have hr : (V:Filter ℂ) ≤ residual ℂ := (Ultrafilter.of_le F).trans inf_le_right
  have htrans (x:ℂ) : Tendsto (fun h : ℂ => x+h) V (𝓝 x) := by
    have h : ContinuousAt (fun h : ℂ => x+h) 0 := continuousAt_const.add continuousAt_id
    simpa using h.tendsto.mono_left h0
  have huv (x:ℂ) : ∀ᶠ h in V, ∃ i, x+h∈U i := by
    let e := Homeomorph.addLeft x
    let S := e ⁻¹' ⋃ i, U i
    have hS : IsOpen S := e.isOpen_preimage.mpr (isOpen_iUnion hO)
    have hdS : Dense S := (e.isOpenQuotientMap.dense_preimage_iff).mpr hD
    have h' : S ∈ (V:Filter ℂ) := hr (mem_residual.mpr ⟨S,subset_rfl,hS.isGδ,hdS⟩)
    filter_upwards [h'] with h hh
    exact mem_iUnion.mp hh
  have hex (x:ℂ) : ∃ i, ∀ᶠ h in V, x+h∈U i := Ultrafilter.eventually_exists_iff.mp (huv x)
  let c := fun x => (hex x).choose
  have hm (x:ℂ) : ∀ᶠ h in V,x+h∈U (c x) := (hex x).choose_spec
  refine ⟨c,?_,?_,?_⟩
  · intro x y hxy he
    have h := (hm x).and (hm y)
    obtain ⟨h,hx,hy⟩ := h.exists
    have hne := hsep (c x) (x+h) hx (y+h) (he ▸ hy)
    exact hne (by simpa only [add_sub_add_right_eq_sub] using hxy)
  · intro i x hx
    by_contra hne
    obtain ⟨h,h₁,h₂⟩ := ((hm x).and (htrans x (hO i |>.mem_nhds hx))).exists
    exact (Set.disjoint_left.mp (hU (c x) i hne)) h₁ h₂
  · intro x
    apply mem_closure_iff_nhds.mpr
    intro t ht
    obtain ⟨h,hu',ht'⟩ := ((hm x).and (htrans x ht)).exists
    exact ⟨x+h, ht',hu'⟩

private lemma frontGood {D : Set ℂ} (hD : IsOpen D) : Dense (frontier D)ᶜ := by
  apply interior_eq_empty_iff_dense_compl.mp
  rw [←frontier_compl]
  exact interior_frontier hD.isClosed_compl

end Safe19

/-- On an open dense part of the plane, suppose the actual coloring takes values in locally
constant palettes of size at most two, and all labels in the palette are attained arbitrarily
nearby. There is then a new proper coloring with open monochrome patches of dense union. -/
theorem safeBinary (c : ℂ → Fin 5) (hc : ∀ x y : ℂ, ‖x-y‖=1 → c x ≠ c y)
    (G : Set ℂ) (L : ℂ → Finset (Fin 5))
    (ho : IsOpen G) (hd : Dense G) (loc : ∀ x ∈ G, ∀ᶠ z in 𝓝 x, L z = L x)
    (mem : ∀ x ∈ G, c x ∈ L x) (bd : ∀ x ∈ G, (L x).card ≤ 2)
    (hcl : ∀ x ∈ G, ∀ i ∈ L x, x ∈ closure {z | c z=i}) :
    ∃ (U : Fin 5 → Set ℂ) (c' : ℂ → Fin 5),
      (∀ i, IsOpen (U i)) ∧ Dense (⋃ i, U i) ∧
      (∀ x y : ℂ, ‖x-y‖=1 → c' x ≠ c' y) ∧
      (∀ i x, x ∈ U i → c' x=i) ∧ (∀ x, x ∈ closure (U (c' x))) := by
  classical
  let A := fun i : Fin 5 => {x | x∈G ∧ i∈L x}
  have hA : ∀ i, IsOpen (A i) := by
    intro i
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hg, hi⟩
    filter_upwards [ho.mem_nhds hg, loc x hg] with z hz hl
    exact ⟨hz,hl ▸ hi⟩
  let D := fun i => Safe19.danger (A i)
  have hD i : IsOpen (D i) := Safe19.open_danger (hA i)
  let T := fun i => A i \ closure (D i)
  have hT i : IsOpen (T i) := (hA _).sdiff isClosed_closure
  have hdt : Dense (⋃ i, T i) := by
    have hgen := dense_iInter_of_isOpen (f := fun i => (frontier (D i))ᶜ) (fun _ => isClosed_frontier.isOpen_compl)
      (fun i => Safe19.frontGood (hD i))
    refine (hd.inter_of_isOpen_left hgen ho).mono ?_
    rintro x ⟨hx,hg⟩
    obtain ⟨i,hai,hdi⟩ := Safe19.safe_at c hc G L ho loc mem bd hcl x hx
    refine mem_iUnion.mpr ⟨i, hai, fun hcx => (mem_iInter.mp hg i) ⟨hcx,fun hi => hdi (interior_subset hi)⟩⟩
  let U := fun i => T i \ (⋃ j : {j // j < i}, closure (T j.1))
  have hoU i : IsOpen (U i) := (hT _).sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  have hdU : Dense (⋃ i, U i) := by
    have hgen := dense_iInter_of_isOpen (f := fun i => (frontier (T i))ᶜ) (fun _ => isClosed_frontier.isOpen_compl)
      (fun i => Safe19.frontGood (hT i))
    refine (hdt.inter_of_isOpen_left hgen (isOpen_iUnion hT)).mono ?_
    rintro x ⟨hx,hg⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    let C := Finset.univ.filter (fun i => x ∈ T i)
    have hC : C.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
    let m := C.min' hC
    have hm : x ∈ T m := (Finset.mem_filter.mp (C.min'_mem hC)).2
    refine mem_iUnion.mpr ⟨m,hm,?_⟩
    intro h
    obtain ⟨⟨j,hj⟩,hcj⟩ := mem_iUnion.mp h
    have htj : x ∈ T j := by
      by_contra hnx
      exact mem_iInter.mp hg j ⟨hcj,fun hn => hnx (interior_subset hn)⟩
    exact (not_le.mpr hj) (C.min'_le j <| Finset.mem_filter.mpr ⟨Finset.mem_univ j,htj⟩)
  have disj : ∀ i j, i ≠ j → Disjoint (U i) (U j) := by
    intro i j hne
    rw [Set.disjoint_left]
    intro x hi hj
    rcases lt_or_gt_of_ne hne with h|h
    · exact hj.2 (mem_iUnion.mpr ⟨⟨i,h⟩, subset_closure hi.1⟩)
    · exact hi.2 (mem_iUnion.mpr ⟨⟨j,h⟩, subset_closure hj.1⟩)
  have sep : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, ‖x-y‖ ≠ 1 := by
    intro i x hx y hy h
    exact hx.1.2 (subset_closure (show x ∈ D i from ⟨y,hy.1.1,h⟩))
  obtain ⟨c', hc', hcU, hcl'⟩ := Safe19.extendOpen U hoU hdU disj sep
  exact ⟨U,c',hoU,hdU,hc',hcU,hcl'⟩

end HN
