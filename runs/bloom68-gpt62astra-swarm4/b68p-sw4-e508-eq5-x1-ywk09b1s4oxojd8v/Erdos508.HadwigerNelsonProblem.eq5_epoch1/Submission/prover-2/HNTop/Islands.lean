import Submission.HNTop.Interface

/-! # Compact topological helpers for the square -/

namespace HNTop

open Set Filter TopologicalSpace
open scoped Topology

/-- If the two level sets lie in different components, their images in the compact
Hausdorff component space are disjoint closed sets. Separate them there by a clopen. -/
private theorem clopen_faces {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (f : X → ℝ) (hf : Continuous f)
    (hsmall : ∀ x y, x ∈ connectedComponent y → dist (f x) (f y) < 1) :
    ∃ S : Set X, IsClopen S ∧ (∀ x, f x = 0 → x ∈ S) ∧ (∀ x, f x = 1 → x ∉ S) := by
  let q : X → ConnectedComponents X := ConnectedComponents.mk
  let A := f ⁻¹' {0}
  let B := f ⁻¹' {1}
  have hq : Continuous q := ConnectedComponents.continuous_coe
  have hA : IsClosed (q '' A) := ((isClosed_singleton.preimage hf).isCompact.image hq).isClosed
  have hB : IsClosed (q '' B) := ((isClosed_singleton.preimage hf).isCompact.image hq).isClosed
  have hsep : q '' A ⊆ (q '' B)ᶜ := by
    rintro _ ⟨a, ha : f a = 0, rfl⟩ ⟨b, hb : f b = 1, he⟩
    have hab := hsmall a b (ConnectedComponents.coe_eq_coe'.mp he.symm)
    simp [Real.dist_eq, ha, hb] at hab
  obtain ⟨S, hS, hAS, hSB⟩ := exists_clopen_of_closed_subset_open hA hB.isOpen_compl hsep
  exact ⟨q ⁻¹' S, hS.preimage hq, fun x hx ↦ hAS ⟨x, hx, rfl⟩,
    fun x hx h ↦ hSB h ⟨x, hx, rfl⟩⟩

private theorem eventually_mem_clopen_iff {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsClopen s) (x : X) : ∀ᶠ y in 𝓝 x, (y ∈ s ↔ x ∈ s) := by
  by_cases hx : x ∈ s
  · filter_upwards [hs.isOpen.mem_nhds hx] with y hy using iff_of_true hy hx
  · filter_upwards [hs.isClosed.isOpen_compl.mem_nhds hx] with y hy using iff_of_false hy hx

/-- Construct the labels for a single closed set. Off the set the label is immaterial. -/
private theorem exists_sideLabel_one (F : Set Square) (hcl : IsClosed F)
    (hcomp : ∀ {K : Set Square}, K ⊆ F → IsPreconnected K → ∀ x ∈ K, ∀ y ∈ K, dist x y < 1) :
    ∃ r : Square → Fin 3, (∀ x ∈ F, SideOK x (r x)) ∧
      ∀ x, ∀ᶠ y in 𝓝 x, y ∈ F → r y = r x := by
  classical
  let _ : CompactSpace F := isCompact_iff_compactSpace.mp hcl.isCompact
  have small (x y : F) (hxy : x ∈ connectedComponent y) : dist x.val y.val < 1 :=
    hcomp (K := Subtype.val '' connectedComponent y) (by rintro _ ⟨z, _, rfl⟩; exact z.2)
      (isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn)
      _ ⟨x, hxy, rfl⟩ _ ⟨y, mem_connectedComponent, rfl⟩
  obtain ⟨L, hL, hleft, hright⟩ := clopen_faces (fun z : F ↦ z.val.1.val) (by fun_prop)
    fun x y hxy ↦ (max_lt_iff.mp (small x y hxy)).1
  obtain ⟨B, hB, hbot, htop⟩ := clopen_faces (fun z : F ↦ z.val.2.val) (by fun_prop)
    fun x y hxy ↦ (max_lt_iff.mp (small x y hxy)).2
  let label (z : F) : Fin 3 := if z ∈ B then (if z ∈ L then 0 else 1) else 2
  let r (x : Square) : Fin 3 := if hx : x ∈ F then label ⟨x, hx⟩ else 2
  have hr (z : F) : r z.val = label z := dif_pos z.2
  refine ⟨r, ?_, ?_⟩
  · intro x hx
    let z : F := ⟨x, hx⟩
    rw [show r x = label z from hr z]
    constructor
    · intro h
      by_cases hl : z ∈ L <;> simp [label, hbot z h, hl]
    · intro h
      by_cases hb : z ∈ B <;> simp [label, hleft z h, hb]
    · intro h
      by_cases hb : z ∈ B <;> simp [label, hright z h, hb]
    · intro h
      simp [label, htop z h]
  · intro x
    by_cases hx : x ∈ F
    · let z : F := ⟨x, hx⟩
      apply eventually_nhdsWithin_iff.mp
      apply (eventually_nhds_subtype_iff F z (fun y ↦ r y = r x)).mp
      filter_upwards [eventually_mem_clopen_iff hB z, eventually_mem_clopen_iff hL z]
        with y hyB hyL
      change r y.val = r z.val
      simp only [hr, label, hyB, hyL]
    · filter_upwards [hcl.isOpen_compl.mem_nhds hx] with y hy h using (hy h).elim

/-- Each closed colour class admits locally stable labels compatible with the sides of
the square. Finiteness gives a single neighbourhood working for every colour. -/
theorem exists_sideLabel {I : Type*} [Finite I] (F : I → Set Square) (hcl : ∀ i, IsClosed (F i))
    (hcomp : ∀ i, ∀ {K : Set Square}, K ⊆ F i → IsPreconnected K → ∀ x ∈ K, ∀ y ∈ K,
      dist x y < 1) :
    ∃ r : Square → I → Fin 3, (∀ x i, x ∈ F i → SideOK x (r x i)) ∧
      (∀ x, ∀ᶠ y in 𝓝 x, ∀ i, y ∈ F i → r y i = r x i) := by
  choose r hside hloc using fun i ↦ exists_sideLabel_one (F i) (hcl i) (hcomp i)
  exact ⟨fun x i ↦ r i x, fun x i ↦ hside i x, fun x ↦ eventually_all.mpr fun i ↦ hloc i x⟩

section CompactHausdorff

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- Refine a pointed open cover of a closed totally disconnected set by finitely many
ambient open islands. Even their ambient closures are disjoint and subordinate to the cover. -/
theorem compact_islands (T : Set X) (hT : IsClosed T) (hTd : IsTotallyDisconnected T)
    (V : X → Set X) (hV : ∀ x, IsOpen (V x)) (hmem : ∀ x ∈ T, x ∈ V x) :
    ∃ (n : ℕ) (z : Fin n → X) (U : Fin n → Set X),
      (∀ j, z j ∈ T) ∧ (∀ j, IsOpen (U j)) ∧ (T ⊆ ⋃ j, U j) ∧
      (Pairwise fun i j ↦ Disjoint (closure (U i)) (closure (U j))) ∧
      ∀ j, closure (U j) ⊆ V (z j) := by
  let _ : CompactSpace T := isCompact_iff_compactSpace.mp hT.isCompact
  let _ : TotallyDisconnectedSpace T := totallyDisconnectedSpace_subtype_iff.mpr hTd
  -- Refine the cover on the subtype before making any ambient neighbourhoods.
  let cover (x : T) : Opens T := ⟨Subtype.val ⁻¹' V x, (hV x).preimage continuous_subtype_val⟩
  have hcover : IsOpenCover cover := IsOpenCover.of_sets
    (fun x : T ↦ (hV x).preimage continuous_subtype_val)
    (eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨x, hmem x x.2⟩)
  obtain ⟨n, W, hW, hWcover, hWd⟩ := hcover.exists_finite_nonempty_disjoint_clopen_cover
  choose z hz using fun j ↦ (hW j).2
  let C (j : Fin n) : Set X := Subtype.val '' (W j : Set T)
  have hC (j) : IsClosed (C j) := hT.isClosedMap_subtype_val _ (W j).isClosed
  have hCV (j) : C j ⊆ V (z j) := by
    rintro _ ⟨x, hx, rfl⟩
    exact hz j hx
  -- These finitely many ambient closed sets have pairwise disjoint neighbourhoods.
  have hsep : Pairwise fun i j ↦ Disjoint (𝓝ˢ (C i)) (𝓝ˢ (C j)) := by
    intro i j hij
    apply disjoint_nhdsSet_nhdsSet (hC i) (hC j)
    exact disjoint_image_of_injective Subtype.val_injective (Clopens.coe_disjoint.mpr (hWd hij))
  obtain ⟨G, hG, hGd⟩ := hsep.exists_mem_filter_basis_of_disjoint (fun j ↦ hasBasis_nhdsSet (C j))
  choose U hU hCU hsub using fun j ↦ normal_exists_closure_subset (hC j)
    ((hG j).1.inter (hV (z j))) (subset_inter (hG j).2 (hCV j))
  refine ⟨n, fun j ↦ (z j).val, U, fun j ↦ (z j).2, hU, ?_, ?_,
    fun j ↦ (hsub j).trans inter_subset_right⟩
  · intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hWcover (mem_univ (⟨x, hx⟩ : T)))
    exact mem_iUnion.mpr ⟨j, hCU j ⟨⟨x, hx⟩, hj, rfl⟩⟩
  · intro i j hij
    exact (hGd hij).mono ((hsub i).trans inter_subset_left) ((hsub j).trans inter_subset_left)

/-- A union of two closed totally disconnected sets is totally disconnected. If a
preconnected subset meets `A` outside `B`, a clopen patch of `A` there, disjoint from `B`,
is also relatively clopen in the union and so traps the whole preconnected subset. -/
theorem isTotallyDisconnected_union_of_isClosed {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAd : IsTotallyDisconnected A) (hBd : IsTotallyDisconnected B) :
    IsTotallyDisconnected (A ∪ B) := by
  classical
  intro K hK hcon
  by_cases hKB : K ⊆ B
  · exact hBd K hKB hcon
  obtain ⟨x, hx, hxB⟩ := not_subset.mp hKB
  have hxA : x ∈ A := (hK hx).resolve_right hxB
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp hA.isCompact
  let _ : TotallyDisconnectedSpace A := totallyDisconnectedSpace_subtype_iff.mpr hAd
  obtain ⟨S, hS, hxS, hSB⟩ := compact_exists_isClopen_in_isOpen (x := (⟨x, hxA⟩ : A))
    (hB.isOpen_compl.preimage continuous_subtype_val) hxB
  let P := (Subtype.val : A → X) '' S
  let R := (Subtype.val : A → X) '' Sᶜ
  have hP : IsClosed P := hA.isClosedMap_subtype_val _ hS.isClosed
  have hR : IsClosed R := hA.isClosedMap_subtype_val _ hS.compl.isClosed
  have hd : Disjoint P (R ∪ B) := by
    apply disjoint_union_right.mpr
    refine ⟨disjoint_image_of_injective Subtype.val_injective disjoint_compl_right, ?_⟩
    apply Set.disjoint_left.mpr
    rintro _ ⟨a, ha, rfl⟩
    exact hSB ha
  have hcover : A ∪ B ⊆ P ∪ (R ∪ B) := by
    rintro y (hy | hy)
    · by_cases hs : (⟨y, hy⟩ : A) ∈ S
      · exact .inl ⟨⟨y, hy⟩, hs, rfl⟩
      · exact .inr (.inl ⟨⟨y, hy⟩, hs, rfl⟩)
    · exact .inr (.inr hy)
  have hor := isPreconnected_iff_subset_of_disjoint_closed.mp hcon P (R ∪ B) hP (hR.union hB)
    (hK.trans hcover) (by rw [hd.inter_eq, inter_empty])
  have hxP : x ∈ P := ⟨⟨x, hxA⟩, hxS, rfl⟩
  have hKP := hor.resolve_right (fun h ↦ Set.disjoint_left.mp hd hxP (h hx))
  exact hAd K (hKP.trans (by rintro _ ⟨a, _, rfl⟩; exact a.2)) hcon

/-- Finite closed unions of totally disconnected sets in a compact Hausdorff space. -/
theorem isTotallyDisconnected_iUnion_of_finite {ι : Type*} [Finite ι] (A : ι → Set X)
    (hcl : ∀ i, IsClosed (A i)) (hd : ∀ i, IsTotallyDisconnected (A i)) :
    IsTotallyDisconnected (⋃ i, A i) := by
  classical
  let _ := Fintype.ofFinite ι
  have h (s : Finset ι) : IsTotallyDisconnected (⋃ i ∈ s, A i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (isTotallyDisconnected_empty (α := X))
    | @insert i s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact isTotallyDisconnected_union_of_isClosed (hcl i) (isClosed_biUnion_finset fun j _ ↦ hcl j)
        (hd i) ih
  simpa using h Finset.univ

end CompactHausdorff
end HNTop
