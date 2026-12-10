import Mathlib

/-! # Separation lemmas for compact zero-dimensional junction patches. -/

namespace HN.Dust
open Set Topology TopologicalSpace

theorem enclose_compact_dust {E : Type*} [TopologicalSpace E] [T2Space E]
    {T A B : Set E} (hT : IsCompact T) (ht : IsTotallyDisconnected T)
    (hA : IsCompact A) (hB : IsCompact B) (hd : Disjoint A B) :
    ∃ C D : Set E, IsCompact C ∧ IsCompact D ∧ Disjoint C D ∧ A ⊆ C ∧ B ⊆ D ∧ T ⊆ C ∪ D := by
  let _ : TotallyDisconnectedSpace T := totallyDisconnectedSpace_subtype_iff.mpr ht
  let _ : CompactSpace T := isCompact_iff_compactSpace.mp hT
  obtain ⟨V, hV, ha, hb⟩ :=
    exists_clopen_of_closed_subset_open (hA.isClosed.preimage (continuous_subtype_val (p := (·∈T))))
      (hB.isClosed.isOpen_compl.preimage continuous_subtype_val)
      (preimage_mono hd.subset_compl_right)
  refine ⟨A ∪ Subtype.val '' V, B ∪ Subtype.val '' Vᶜ,
    hA.union (hV.isClosed.isCompact.image continuous_subtype_val),
    hB.union (hV.compl.isClosed.isCompact.image continuous_subtype_val), ?_,
    subset_union_left, subset_union_left, ?_⟩
  · rw [Set.disjoint_left]; rintro z (hz|⟨t,ht,rfl⟩) (hz'|⟨q,hq,hqz⟩)
    · exact Set.disjoint_left.mp hd hz hz'
    · exact hq (ha (show q.val ∈ A from hqz.symm ▸ hz))
    · exact hb ht hz'
    · exact hq ((Subtype.ext hqz : q = t) ▸ ht)
  · intro z hz; by_cases hh : (⟨z,hz⟩:T) ∈ V
    · exact Or.inl <| Or.inr ⟨⟨z,hz⟩, hh,rfl⟩
    · exact Or.inr <| Or.inr ⟨⟨z,hz⟩, hh,rfl⟩

/-- Compact totally disconnected sets in a metrizable space are closed under finite unions.
(Restated with a `Finset` index below for easier use on triple masks.) -/
theorem compact_union_isTotallyDisconnected {E : Type*} [MetricSpace E]
    {T U : Set E} (hT : IsCompact T) (hU : IsCompact U) (ht : IsTotallyDisconnected T)
    (hu : IsTotallyDisconnected U) : IsTotallyDisconnected (T ∪ U) := by
  apply IsTotallySeparated.isTotallyDisconnected
  intro x _ y _ hxy
  have ds : Disjoint ({x}:Set E) {y} := by simpa
  obtain ⟨A,B,hA,hB,hd,ha,hb,htAB⟩ :=
    enclose_compact_dust hT ht isCompact_singleton isCompact_singleton ds
  obtain ⟨C,D,hC,hD,hCD,hAC,hBD,hUCD⟩ := enclose_compact_dust hU hu hA hB hd
  obtain ⟨C',D',hc',hd',hCC',hDD',hdCD⟩ := normal_separation hC.isClosed hD.isClosed hCD
  exact ⟨C',D',hc',hd',hCC' (hAC (ha rfl)),hDD' (hBD (hb rfl)),
    (union_subset (htAB.trans (union_subset_union hAC hBD)) hUCD).trans (union_subset_union hCC' hDD'),hdCD⟩

theorem compact_finset_union_isTotallyDisconnected {E ι : Type*} [MetricSpace E]
    (F : ι → Set E) (s : Finset ι) (hF : ∀ i ∈ s, IsCompact (F i))
    (ht : ∀ i ∈ s, IsTotallyDisconnected (F i)) : IsTotallyDisconnected (⋃ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isTotallyDisconnected_empty (α := E))
  | @insert i s hi ih =>
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
    refine compact_union_isTotallyDisconnected (hF i (Finset.mem_insert_self i s))
      (s.finite_toSet.isCompact_biUnion (fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)))
      (ht i (Finset.mem_insert_self i s)) (ih ?_ ?_)
    · exact fun _ hj ↦ hF _ (Finset.mem_insert_of_mem hj)
    · exact fun _ hj ↦ ht _ (Finset.mem_insert_of_mem hj)

open Filter Metric

/-- Uniformly thicken finitely many compact fragments within prescribed neighborhoods,
retaining pairwise disjointness of the *closed* thickenings. -/
theorem disjoint_uniform_thickening {E : Type*} [MetricSpace E] {I : Type*} [Finite I]
    {C W : I → Set E} (hc : ∀ i, IsCompact (C i)) (hd : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (ho : ∀ i, IsOpen (W i)) (hs : ∀ i, C i ⊆ W i) :
    ∃ r > 0, (∀ i, cthickening r (C i) ⊆ W i) ∧
      Pairwise fun i j ↦ Disjoint (cthickening r (C i)) (cthickening r (C j)) := by
  classical
  have hh : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, cthickening r (C i) ⊆ W i := by
    apply eventually_all.mpr; intro i
    obtain ⟨s,hs0,hsub⟩ := (hc i).exists_cthickening_subset_open (ho i) (hs i)
    exact (nhdsGT_basis (0:ℝ)).eventually_iff.mpr ⟨s,hs0, fun t ht ↦ (cthickening_mono ht.2.le _).trans hsub⟩
  have hh' : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j →
      Disjoint (cthickening r (C i)) (cthickening r (C j)) := by
    apply eventually_all.mpr; intro i; apply eventually_all.mpr; intro j
    by_cases hij : i = j
    · exact Eventually.of_forall (fun _ hne ↦ (hne hij).elim)
    obtain ⟨s, hs0, hsub⟩ := (hd hij).exists_cthickenings (hc i) (hc j).isClosed
    exact (nhdsGT_basis (0:ℝ)).eventually_iff.mpr ⟨s,hs0, fun t ht _ ↦
      hsub.mono (cthickening_mono ht.2.le _) (cthickening_mono ht.2.le _)⟩
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨d,hd,h1,h2⟩ := (hpos.and (hh.and hh')).exists
  exact ⟨d,hd,h1,fun _ _ h ↦ h2 _ _ h⟩

/-- Partition a compact totally disconnected set into finitely many compact fragments
subordinate to any open cover, with *uniform* disjoint closed neighborhoods still subordinate. -/
theorem compact_dust_neighborhoods {E I : Type*} [MetricSpace E] {T : Set E}
    (hT : IsCompact T) (ht : IsTotallyDisconnected T) (W : I → Set E) (ho : ∀ i, IsOpen (W i))
    (hw : T ⊆ ⋃ i, W i) :
    ∃ (n : ℕ) (C : Fin n → Set E) (i : Fin n → I) (r : ℝ), 0 < r ∧
      (⋃ j, C j) = T ∧ (∀ j, IsCompact (C j)) ∧ (∀ j, cthickening r (C j) ⊆ W (i j)) ∧
      Pairwise fun j k ↦ Disjoint (cthickening r (C j)) (cthickening r (C k)) := by
  classical
  let _ : TotallyDisconnectedSpace T := totallyDisconnectedSpace_subtype_iff.mpr ht
  let _ : CompactSpace T := isCompact_iff_compactSpace.mp hT
  let f := (Subtype.val : T → E)
  have hcov : (⋃ i, f ⁻¹' W i) = univ := eq_univ_iff_forall.mpr fun x ↦
    (by obtain ⟨i, hi⟩ := mem_iUnion.mp (hw x.prop); exact mem_iUnion.mpr ⟨i,hi⟩)
  have hh := IsOpenCover.of_sets (fun i ↦ (ho i).preimage (show Continuous f from continuous_subtype_val)) hcov
  obtain ⟨n, D, hd, htD, hDdis⟩ := hh.exists_finite_nonempty_disjoint_clopen_cover
  choose i hi using fun j ↦ (hd j).2
  let C (j : Fin n) := f '' D j
  have hsub : ∀ j, C j ⊆ W (i j) := fun j ↦ image_subset_iff.mpr (hi j)
  have hC : ∀ j, IsCompact (C j) := fun j ↦ (D j).isClopen.isClosed.isCompact.image continuous_subtype_val
  have hcd : Pairwise fun j k ↦ Disjoint (C j) (C k) := by
    intro j k hne; rw [Set.disjoint_left]; rintro z ⟨u,hu,rfl⟩ ⟨v,hv,hvu⟩
    have hev := Subtype.val_injective hvu
    subst v
    exact (show Disjoint (D j : Set T) (D k : Set T) from Clopens.coe_disjoint.mpr (hDdis hne)).le_bot ⟨hu,hv⟩
  obtain ⟨r, hr, hsubr, hdr⟩ := disjoint_uniform_thickening hC hcd (fun j ↦ ho (i j)) hsub
  refine ⟨n,C,i,r,hr,?_,hC,hsubr,hdr⟩
  ext x; constructor
  · intro hx; obtain ⟨j,t,_,rfl⟩ := mem_iUnion.mp hx; exact t.prop
  · intro hx; let t : T := ⟨x,hx⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp (htD (show t ∈ univ from trivial))
    exact mem_iUnion.mpr ⟨j,t,hj,rfl⟩

end HN.Dust