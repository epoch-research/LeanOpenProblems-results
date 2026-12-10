import Submission.TripleDust
/-! # A totally disconnected closed subset excludes generic circle points. -/
open Set Topology Filter
namespace HN

/-- A closed totally disconnected subset of a connected nontrivial locally compact
Hausdorff space has dense open complement. No local connectedness theorem is required. -/
theorem dense_compl_of_closed_totallyDisconnected {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [PreconnectedSpace X] [Nontrivial X]
    (K : Set X) (hK : IsClosed K) (ht : IsTotallyDisconnected K) : Dense Kᶜ := by
  rw [dense_iff_closure_eq, closure_compl]
  suffices hem : interior K = ∅ by simp [hem]
  by_contra hne
  obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨y,hy⟩ := exists_ne x
  have : LocallyCompactSpace K := hK.locallyCompactSpace
  have : TotallyDisconnectedSpace K := totallyDisconnectedSpace_subtype_iff.2 ht
  let x' : K := ⟨x,interior_subset hx⟩
  let A := interior K \ {y}
  have hA : IsOpen A := isOpen_interior.sdiff isClosed_singleton
  obtain ⟨V,hV,hxV,hVA⟩ := loc_compact_Haus_tot_disc_of_zero_dim.mem_nhds_iff.1
    ((hA.preimage (continuous_subtype_val (p:=fun z=>z∈K))).mem_nhds (x:=x') ⟨hx,hy.symm⟩)
  let B := ((↑) : K → X) '' V
  have hBc : IsClosed B := hK.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.1 hV.1
  obtain ⟨D,hD,hDV⟩ := isOpen_induced_iff.1 hV.2
  have hBo : IsOpen B := by
    have : B = D ∩ A := by
      ext z;constructor
      · rintro ⟨v,hv,rfl⟩;exact ⟨show v∈((↑):K→X) ⁻¹' D from hDV.symm ▸ hv,hVA hv⟩
      · rintro ⟨hz,hzA⟩;let w : K := ⟨z,interior_subset hzA.1⟩
        exact ⟨w,hDV ▸ show w∈((↑):K→X) ⁻¹' D from hz,rfl⟩
    rw[this];exact hD.inter hA
  have hBu := (show IsClopen B from ⟨hBc,hBo⟩).eq_univ ⟨x,x',hxV,rfl⟩
  have hyB : y ∈ B := hBu.symm ▸ mem_univ y
  rcases hyB with ⟨v,hv,hvy⟩
  exact (hVA hv).2 (mem_singleton_iff.2 hvy)

/-- The set avoiding a closed totally disconnected locus along a nonconstant
injective continuous parametrized curve is open and dense. -/
theorem dense_avoid_dust_curve {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [PreconnectedSpace X] [Nontrivial X] [TopologicalSpace Y]
    {F : Set Y} (hF : IsClosed F) (ht : IsTotallyDisconnected F)
    {g : X → Y} (hg : Continuous g) (hi : Function.Injective g) :
    IsOpen {x | g x ∉ F} ∧ Dense {x | g x ∉ F} := by
  have hpre := hF.preimage hg
  have hT : IsTotallyDisconnected (g ⁻¹' F) := by
    intro K hK hC p hp q hq
    apply hi
    have hCK := hC.image _ hg.continuousOn
    exact ht _ (image_subset_iff.2 hK) hCK ⟨_,hp,rfl⟩ ⟨_,hq,rfl⟩
  exact ⟨hpre.isOpen_compl, dense_compl_of_closed_totallyDisconnected _ hpre hT⟩

theorem generic_sphere_avoids_tripleLocus {U : Fin 5 → Set ℂ}
    (hT : IsTotallyDisconnected (tripleLocus U)) (p : ℂ) :
    IsOpen {u : Circle | p + (u:ℂ) ∉ tripleLocus U} ∧
    Dense {u : Circle | p + (u:ℂ) ∉ tripleLocus U} := by
  have hne : (1 : Circle) ≠ -1 := by
    intro he; have hh := congrArg (fun u : Circle => (u:ℂ)) he; norm_num at hh
  have : Nontrivial Circle := ⟨1,-1,hne⟩
  apply dense_avoid_dust_curve (g:=fun u:Circle => p + (u:ℂ)) (isClosed_tripleLocus U) hT (by fun_prop)
  intro a b hab;apply Subtype.ext;exact add_left_cancel hab

end HN
