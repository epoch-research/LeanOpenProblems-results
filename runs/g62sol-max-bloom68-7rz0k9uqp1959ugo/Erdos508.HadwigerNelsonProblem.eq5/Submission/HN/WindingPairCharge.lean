import Submission.HN.WindingEssential

/-!
# Pair cuts for the clopen charge

The representative is an oriented dyadic cell chain in real coordinates. The
support and pair hypotheses are in complex coordinates. A cut may enclose other
triple points, as long as it retains exactly the designated part of the charge
support. Compact component separation on the pair locus produces such a cut.
-/

open Set Topology HN.Rim

namespace HN.Winding

noncomputable section

/-- The chosen rectangular coordinates on an ambient set. -/
def asPlane (U : Set ℂ) : Set Plane := planeChart.symm ⁻¹' U

def backToComplex (U : Set ℂ) : C(asPlane U,U) :=
  ⟨fun z ↦ ⟨planeChart.symm z.val,z.2⟩, (planeChart.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- Clopen part of a closed obstacle relative to the exterior map domain. -/
def ComplexChargeable (U C₀ : Set ℂ) : Prop := IsCompact C₀ ∧ C₀ ⊆ Uᶜ ∧ IsOpen (U ∪ C₀)

theorem ComplexChargeable.toPlane {U C₀ : Set ℂ} (h : ComplexChargeable U C₀) :
    Chargeable (asPlane U) (asPlane C₀) :=
  ⟨planeChart.symm.isCompact_preimage.2 h.1, fun _ hx ↦ h.2.1 hx,
    h.2.2.preimage planeChart.symm.continuous⟩

/-- The charge of one oriented label edge in a window. -/
def edgeCharge (P : Paint) {O C₀ : Set ℂ} (hC : ComplexChargeable (O \ tripleSet P) C₀)
    {i j : Label} (hij : i ≠ j) (η : ℝ) (hη : 0 < η) : ℤ :=
  charge (((edgeCharacter i j hij).comp (windowMap P η hη O)).comp (backToComplex _)) hC.toPlane

theorem edgeCharge_eq_of_threshold (P : Paint) {O C₀ : Set ℂ}
    (hC : ComplexChargeable (O \ tripleSet P) C₀) {i j : Label} (hij : i ≠ j)
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) : edgeCharge P hC hij η hη = edgeCharge P hC hij δ hδ := by
  apply charge_eq_of_homotopic
  exact ((ContinuousMap.Homotopic.refl (edgeCharacter i j hij)).comp
    (windowMap_homotopic P hη hδ O)).comp (ContinuousMap.Homotopic.refl _)

/-- For any fixed threshold, an isolating frontier missing the pair has zero
charge: shrink the threshold on the compact frontier, then use invariance. -/
theorem edgeCharge_zero_of_pair_frontier (P : Paint) {O C₀ : Set ℂ}
    (hC : ComplexChargeable (O \ tripleSet P) C₀) {i j : Label} (hij : i ≠ j)
    {n : ℕ} {A : Finset Cell} (hA : Isolates (asPlane (O \ tripleSet P)) n A (asPlane C₀))
    (hpair : ∀ z ∈ frontier (patch n A), planeChart.symm z ∉ P.F i ∩ P.F j) (η : ℝ) (hη : 0 < η) :
    edgeCharge P hC hij η hη = 0 := by
  let K := planeChart.symm '' frontier (patch n A)
  have hD := isCompact_patch n A
  have hK : IsCompact K := (hD.of_isClosed_subset isClosed_frontier hD.isClosed.frontier_subset).image
    planeChart.symm.continuous
  let B : Set (Label × Label) := {(i,j)}
  have hB : ∀ ij ∈ B, ∀ x ∈ K, x ∉ P.F ij.1 ∩ P.F ij.2 := by
    intro ij hij' x hx
    have h : ij = (i,j) := hij'
    subst ij
    obtain ⟨z,hz,rfl⟩ := hx
    exact hpair z hz
  obtain ⟨δ,hδ,_,hT⟩ := exists_supportMap_tests P hK Set.univ B (by simp) hB
  rw [edgeCharge_eq_of_threshold P hC hij hη hδ]
  unfold edgeCharge
  apply charge_zero_of_frontier_const _ hC.toPlane hA 0
  intro z hz
  let x : ↥(tripleSet P)ᶜ := incl (fun _ h ↦ h.2) (backToComplex _ z)
  have hx : x.val ∈ K := mem_image_of_mem planeChart.symm hz
  have h : ¬ (0 < (supportMap P δ hδ x).val i ∧ 0 < (supportMap P δ hδ x).val j) :=
    (hT δ hδ le_rfl x hx).2 i j rfl
  exact edgeCharacter_of_omits hij h

/-- Component-separation cut for a triple-only charge. `K` may be only its charge
support, so the cut is not required to exclude all other triple points. `C₀` is
retained, and other points of `K` are not. The selected clopen part `C₁` has zero
charge. This explains exactly which conditions a seam frame must verify. -/
theorem exists_zero_edgeCharge_of_component_cut (P : Paint) {O R K C₀ : Set ℂ}
    (hO : IsOpen O) (hR : IsCompact R) (hRO : R ⊆ O)
    {i j : Label} (hij : i ≠ j) (hPair : O ∩ tripleSet P ⊆ P.F i ∩ P.F j)
    (hC : IsCompact C₀) (hK : IsCompact (K \ C₀)) (hCK : C₀ ⊆ K)
    (hCR : C₀ ⊆ interior R ∩ tripleSet P)
    (hComp : ∀ x ∈ C₀, Disjoint (connectedComponentIn (R ∩ (P.F i ∩ P.F j)) x)
      ((K \ C₀) ∪ (interior R)ᶜ)) :
    ∃ (C₁ : Set ℂ) (h₁ : ComplexChargeable (O \ tripleSet P) C₁), C₁ ∩ K = C₀ ∧ C₁ ⊆ O ∩ tripleSet P ∧
      ∀ (η : ℝ) (hη : 0 < η), edgeCharge P h₁ hij η hη = 0 := by
  let E := R ∩ (P.F i ∩ P.F j)
  have hE : IsCompact E := hR.inter_right ((P.isClosed_F i).inter (P.isClosed_F j))
  have hCE : C₀ ⊆ E := fun x hx ↦ ⟨interior_subset (hCR hx).1,
    hPair ⟨hRO (interior_subset (hCR hx).1),(hCR hx).2⟩⟩
  obtain ⟨L,M,hL,hM,hLM,hd,hLB,hMC⟩ := HN.Planar.exists_compact_partition hE hC.isClosed
    (hK.isClosed.union isOpen_interior.isClosed_compl) (fun x hx ↦ hComp x hx.2)
  have hCL : C₀ ⊆ L := fun x hx ↦ (show x ∈ L ∪ M from hLM.symm ▸ hCE hx).resolve_right
    (fun he ↦ Set.disjoint_left.mp hMC he hx)
  let V := interior R \ (M ∪ (K \ C₀))
  have hV : IsOpen V := isOpen_interior.sdiff (hM.isClosed.union hK.isClosed)
  have hLV : L ⊆ V := by
    intro x hx
    have he := Set.disjoint_left.mp hLB hx
    exact ⟨of_not_not (fun hn ↦ he (Or.inr hn)), fun hz ↦ hz.elim (Set.disjoint_left.mp hd hx)
      (fun hn ↦ he (Or.inl hn))⟩
  obtain ⟨n,A,hA,hAV⟩ := exists_patch_between (planeChart.symm.isCompact_preimage.2 hL)
    (hV.preimage planeChart.symm.continuous) (preimage_mono hLV)
  let D := planeChart ⁻¹' patch n A
  have hD : IsCompact D := planeChart.isCompact_preimage.2 (isCompact_patch n A)
  have hLD : L ⊆ interior D := by
    intro x hx
    change x ∈ interior (planeChart ⁻¹' patch n A)
    rw [← planeChart.preimage_interior]
    exact hA (show planeChart.symm (planeChart x) ∈ L by simpa only [planeChart.symm_apply_apply] using hx)
  have hDV : D ⊆ V := by
    intro x hx
    have h := hAV hx
    change planeChart.symm (planeChart x) ∈ V at h
    simpa only [planeChart.symm_apply_apply] using h
  have hDO : D ⊆ O := hDV.trans (sdiff_subset.trans (interior_subset.trans hRO))
  have hfr : Disjoint (frontier D) (P.F i ∩ P.F j) := by
    apply Set.disjoint_left.2
    intro x hx hpF
    have hxV := hDV (hD.isClosed.frontier_subset hx)
    have hxE : x ∈ E := ⟨interior_subset hxV.1,hpF⟩
    have hxL := (show x ∈ L ∪ M from hLM.symm ▸ hxE).resolve_right (fun h ↦ hxV.2 (Or.inl h))
    exact hx.2 (hLD hxL)
  let C₁ := D ∩ tripleSet P
  have hCI : C₁ ⊆ interior D := by
    intro x hx
    by_contra hx'
    exact Set.disjoint_left.mp hfr ⟨subset_closure hx.1,hx'⟩ (hPair ⟨hDO hx.1,hx.2⟩)
  have h₁ : ComplexChargeable (O \ tripleSet P) C₁ := by
    refine ⟨hD.inter_right (isClosed_tripleSet P), fun _ hx hy ↦ hy.2 hx.2,?_⟩
    have he : (O \ tripleSet P) ∪ C₁ = (O \ tripleSet P) ∪ interior D := by
      apply le_antisymm
      · exact union_subset_union_right _ hCI
      · rintro x (hx | hx)
        · exact Or.inl hx
        · by_cases ht : x ∈ tripleSet P
          · exact Or.inr ⟨interior_subset hx,ht⟩
          · exact Or.inl ⟨hDO (interior_subset hx),ht⟩
    rw [he]
    exact (hO.sdiff (isClosed_tripleSet P)).union isOpen_interior
  refine ⟨C₁,h₁,?_,inter_subset_inter_left _ hDO,?_⟩
  · apply le_antisymm
    · intro x hx
      by_contra hc
      exact (hDV hx.1.1).2 (Or.inr ⟨hx.2,hc⟩)
    · exact fun x hx ↦ ⟨⟨interior_subset (hLD (hCL hx)),(hCR hx).2⟩,hCK hx⟩
  · intro η hη
    have hI : Isolates (asPlane (O \ tripleSet P)) n A (asPlane C₁) := by
      apply Isolates.of_between
      · intro z hz
        have hi := hCI hz
        rw [← planeChart.preimage_interior] at hi
        simpa only [Set.mem_preimage,planeChart.apply_symm_apply] using hi
      · intro z hz
        have hd' : planeChart.symm z ∈ D := by
          change planeChart (planeChart.symm z) ∈ patch n A
          rwa [planeChart.apply_symm_apply]
        by_cases ht : planeChart.symm z ∈ tripleSet P
        · exact Or.inr ⟨hd',ht⟩
        · exact Or.inl ⟨hDO hd',ht⟩
    apply edgeCharge_zero_of_pair_frontier P h₁ hij hI _ η hη
    intro z hz
    refine Set.disjoint_left.mp hfr ?_
    change planeChart.symm z ∈ frontier (planeChart ⁻¹' patch n A)
    rw [← planeChart.preimage_frontier]
    change planeChart (planeChart.symm z) ∈ frontier (patch n A)
    rwa [planeChart.apply_symm_apply]

end
end HN.Winding
