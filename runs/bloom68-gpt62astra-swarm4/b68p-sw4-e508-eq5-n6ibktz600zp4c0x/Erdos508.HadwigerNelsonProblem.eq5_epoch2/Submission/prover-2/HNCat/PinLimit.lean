import Submission.HNCat.Base

/-! Extend a system of open independent colors with dense union, using one
ultrafilter of residual infinitesimal translations for all sites at once. -/
namespace HNCat.PinLimit
open Set Filter Topology

/-- Independent open sets can first be made disjoint on a dense open subset. -/
private lemma disjointify (O : Digit → Set ℂ) (hop : ∀ i, IsOpen (O i)) (hd : Dense (⋃ i, O i)) :
    ∃ P : Digit → Set ℂ, (∀ i, IsOpen (P i)) ∧ Dense (⋃ i, P i) ∧
      (∀ i, P i ⊆ O i) ∧ ∀ {i j x}, x ∈ P i → x ∈ P j → i = j := by
  classical
  let P (i : Digit) := O i \ ⋃ j : {k : Digit // k < i}, closure (O j)
  have hP (i) : IsOpen (P i) := (hop i).sdiff (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure)
  have prior {x i j} (h : x ∈ P i) (hlt : j < i) : x ∉ closure (O j) :=
    fun hx ↦ h.2 (mem_iUnion.mpr ⟨⟨j,hlt⟩,hx⟩)
  refine ⟨P, hP, ?_, fun _ ↦ sdiff_subset, fun {i j x} hi hj ↦ ?_⟩
  · let U (i : Digit) := coborder (O i)
    have hU : Dense (⋂ i, U i) := by
      rw [← sInter_range]
      exact (finite_range _).dense_sInter (forall_mem_range.mpr fun i ↦ (hop i).isLocallyClosed.isOpen_coborder)
        (forall_mem_range.mpr fun _ ↦ dense_coborder)
    apply (hd.inter_of_isOpen_left hU (isOpen_iUnion hop)).mono
    rintro x ⟨hx, hg⟩
    obtain ⟨i,hi,hm⟩ := Set.exists_min_image {i : Digit | x ∈ O i} id (toFinite _) (mem_iUnion.mp hx)
    refine mem_iUnion.mpr ⟨i,hi,?_⟩
    rintro hc
    obtain ⟨⟨j,hj⟩, hxc⟩ := mem_iUnion.mp hc
    have h := mem_iInter.mp hg j
    have hxo : x ∈ O j := ((show x ∈ O j ∪ (closure (O j))ᶜ from (by simpa [U, coborder_eq_union_closure_compl] using h)).resolve_right (not_not.mpr hxc))
    exact hj.not_ge (hm j hxo)
  · exact le_antisymm (le_of_not_gt fun h ↦ prior hi h (subset_closure hj.1))
      (le_of_not_gt fun h ↦ prior hj h (subset_closure hi.1))

/-- Coloring with prescribed open pins and closed supports, preserving all unit edges. -/
theorem model_of_opens (O : Digit → Set ℂ) (hop : ∀ i, IsOpen (O i)) (hd : Dense (⋃ i, O i))
    (hind : ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1) : Nonempty OpenModel := by
  classical
  obtain ⟨P, hP, hPD, hsub, hdisj⟩ := disjointify O hop hd
  let V := ⋃ i, P i
  let g (x : ℂ) : Digit := if h : ∃ i, x ∈ P i then h.choose else 0
  have hg {x i} (hxi : x ∈ P i) : g x = i := by
    have h : ∃ i, x ∈ P i := ⟨i,hxi⟩
    exact (dif_pos h).trans (hdisj h.choose_spec hxi)
  have hvg {x} (hx : x ∈ V) : x ∈ P (g x) := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    simpa only [hg hi] using hi
  let F := residual ℂ ⊓ 𝓝 (0 : ℂ)
  have : NeBot F := Filter.inf_neBot_iff.mpr fun _ hs _ ht ↦ (dense_of_mem_residual hs).inter_nhds_nonempty ht
  let U := Ultrafilter.of F
  have hR : (U : Filter ℂ) ≤ residual ℂ := (Ultrafilter.of_le F).trans inf_le_left
  have h0 : (U : Filter ℂ) ≤ 𝓝 (0:ℂ) := (Ultrafilter.of_le F).trans inf_le_right
  have ht (x : ℂ) : Tendsto (fun t : ℂ ↦ x+t) U (𝓝 x) := by
    simpa using ((continuous_const_add x).tendsto (0:ℂ)).mono_left h0
  have hv (x : ℂ) : ∀ᶠ t in U, x+t ∈ V := by
    exact hR (residual_of_dense_open ((isOpen_iUnion hP).preimage (continuous_const_add x))
      (hPD.preimage (isOpenMap_add_left x)))
  have hval (x : ℂ) : ∃ i, ∀ᶠ t in U, g (x+t) = i := by
    obtain ⟨i, hi⟩ := Ultrafilter.eq_pure_of_finite (U.map fun t ↦ g (x+t))
    exact ⟨i, Ultrafilter.mem_map.mp (hi ▸ (Ultrafilter.mem_pure.mpr (Set.mem_singleton i)))⟩
  choose c hc using hval
  have hmem (x : ℂ) : ∀ᶠ t in U, x+t ∈ P (c x) := by
    filter_upwards [hc x,hv x] with t hte htv
    exact hte ▸ hvg htv
  refine ⟨⟨P,hP,hPD,c,?_,?_,fun x ↦ mem_closure_of_tendsto (ht x) (hmem x)⟩⟩
  · intro x i hi
    obtain ⟨t, h1, h2⟩ := ((hmem x).and ((ht x).eventually ((hP i).mem_nhds hi))).exists
    exact hdisj h1 h2
  · intro x y hxy he
    obtain ⟨t,hx,hy⟩ := ((hmem x).and (hmem y)).exists
    exact hind _ _ (hsub _ hx) _ (hsub _ (he ▸ hy)) ((dist_add_right ..).trans hxy)

end HNCat.PinLimit
