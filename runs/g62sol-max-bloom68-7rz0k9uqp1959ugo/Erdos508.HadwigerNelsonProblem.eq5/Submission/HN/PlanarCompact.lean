import Submission.HN.Core
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Compact components and boundary bumping

The facts in this file are independent of the geometry of a painting. The equality of
components and quasicomponents is `connectedComponent_eq_iInter_isClopen` in Mathlib.
-/

open Set Topology

namespace HN.Planar

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- The component in a compact set is the intersection of the relative clopen neighborhoods
of the point, written in the subtype of that set. -/
theorem connectedComponent_compact_eq_iInter {K : Set X} (hK : IsCompact K) (x : K) :
    connectedComponent x = ⋂ s : {s : Set K // IsClopen s ∧ x ∈ s}, (s : Set K) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact connectedComponent_eq_iInter_isClopen x

/-- A component of a compact Hausdorff space has a clopen neighborhood inside any of its
open neighborhoods. -/
theorem exists_clopen_nhds_connectedComponent [CompactSpace X] {x : X} {U : Set X}
    (hU : IsOpen U) (h : connectedComponent x ⊆ U) :
    ∃ V : Set X, IsClopen V ∧ connectedComponent x ⊆ V ∧ V ⊆ U := by
  let N := {s : Set X // IsClopen s ∧ x ∈ s}
  have hi : Uᶜ ∩ (⋂ s : N, (s : Set X)) = ∅ := by
    rw [← connectedComponent_eq_iInter_isClopen]
    exact disjoint_iff_inter_eq_empty.mp (disjoint_compl_left_iff_subset.mpr h)
  obtain ⟨I, hI⟩ := hU.isClosed_compl.isCompact.elim_finite_subfamily_closed
    (fun s : N => (s : Set X)) (fun s => s.2.1.isClosed) hi
  refine ⟨⋂ s ∈ I, (s : Set X), isClopen_biInter_finset (fun s _ => s.2.1),
    subset_iInter₂ (fun s _ => s.2.1.connectedComponent_subset s.2.2),
    disjoint_compl_left_iff_subset.mp (disjoint_iff_inter_eq_empty.mpr hI)⟩

/-- Two closed sets can be separated by a clopen set if no component meets both. -/
theorem exists_clopen_separator [CompactSpace X] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B)
    (h : ∀ x ∈ A, Disjoint (connectedComponent x) B) :
    ∃ V : Set X, IsClopen V ∧ A ⊆ V ∧ Disjoint V B := by
  choose V hV hsub hdis using fun a : A =>
    exists_clopen_nhds_connectedComponent hB.isOpen_compl (disjoint_left.mp (h a a.2))
  have hcov : A ⊆ ⋃ a, V a := fun a ha =>
    mem_iUnion.mpr ⟨⟨a, ha⟩, hsub ⟨a, ha⟩ mem_connectedComponent⟩
  obtain ⟨I, hI⟩ := hA.isCompact.elim_finite_subcover V (fun a => (hV a).isOpen) hcov
  exact ⟨_, I.finite_toSet.isClopen_biUnion (fun a _ => hV a), hI,
    disjoint_left.mpr (fun _ hv => by
      obtain ⟨a, _, ha⟩ := mem_iUnion₂.mp hv
      exact hdis a ha)⟩

omit [T2Space X] in
/-- Components of compact subsets are compact in the ambient space. -/
theorem isCompact_connectedComponentIn {K : Set X} (hK : IsCompact K) (x : X) :
    IsCompact (connectedComponentIn K x) := by
  by_cases hx : x ∈ K
  · have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    rw [connectedComponentIn_eq_image hx]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  · rw [connectedComponentIn_eq_empty hx]
    exact isCompact_empty

/-- Split a compact set into two disjoint compact pieces, one avoiding each closed set,
provided no component meets both closed sets. -/
theorem exists_compact_partition {K A B : Set X} (hK : IsCompact K)
    (hA : IsClosed A) (hB : IsClosed B)
    (h : ∀ x ∈ K ∩ A, Disjoint (connectedComponentIn K x) B) :
    ∃ L R : Set X, IsCompact L ∧ IsCompact R ∧ L ∪ R = K ∧
      Disjoint L R ∧ Disjoint L B ∧ Disjoint R A := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨V, hV, hAV, hVB⟩ := exists_clopen_separator
    (hA.preimage (f := ((↑) : K → X)) continuous_subtype_val)
    (hB.preimage continuous_subtype_val) (fun x hx => by
      apply disjoint_left.mpr
      intro y hy hyB
      exact disjoint_left.mp (h x ⟨x.2, hx⟩)
        (by rw [connectedComponentIn_eq_image x.2]; exact ⟨y, hy, rfl⟩) hyB)
  refine ⟨Subtype.val '' V, Subtype.val '' Vᶜ,
    hV.isClosed.isCompact.image continuous_subtype_val,
    hV.compl.isClosed.isCompact.image continuous_subtype_val, ?_, ?_, ?_, ?_⟩
  · rw [← image_union, union_compl_self, image_univ, Subtype.range_coe]
  · exact disjoint_image_of_injective Subtype.val_injective disjoint_compl_right
  · exact disjoint_left.mpr (by rintro _ ⟨x, hx, rfl⟩ hy; exact disjoint_left.mp hVB hx hy)
  · exact disjoint_left.mpr (by rintro _ ⟨x, hx, rfl⟩ hy; exact hx (hAV hy))

/-- Boundary bumping in a locally compact Hausdorff connected space: a component of a proper
open set whose closure is compact must have a limit point on the frontier of the open set. -/
theorem boundary_bumping_of_isCompact_closure [LocallyCompactSpace X] [PreconnectedSpace X]
    {U : Set X} (hU : IsOpen U) (hproper : U ≠ univ) {x : X} (hx : x ∈ U)
    (hc : IsCompact (closure (connectedComponentIn U x))) :
    (closure (connectedComponentIn U x) ∩ frontier U).Nonempty := by
  by_contra hn
  have hsub : closure (connectedComponentIn U x) ⊆ U := by
    intro y hy
    by_contra hyU
    exact hn ⟨y, hy, closure_mono (connectedComponentIn_subset U x) hy,
      by simpa [hU.interior_eq] using hyU⟩
  obtain ⟨K, hK, hint, hKU⟩ := exists_compact_between hc hU hsub
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let xK : K := ⟨x, interior_subset (hint (subset_closure (mem_connectedComponentIn hx)))⟩
  have hcK : connectedComponent xK ⊆ (Subtype.val : K → X) ⁻¹' interior K := by
    intro y hy
    apply hint
    apply subset_closure
    have hy' : (y : X) ∈ connectedComponentIn K x := by
      rw [connectedComponentIn_eq_image xK.2]
      exact ⟨y, hy, rfl⟩
    exact connectedComponentIn_mono x hKU hy'
  obtain ⟨V, hV, hxV, hVK⟩ := exists_clopen_nhds_connectedComponent
    (isOpen_interior.preimage continuous_subtype_val) hcK
  have hW : IsClopen (Subtype.val '' V : Set X) := by
    refine ⟨(hV.isClosed.isCompact.image continuous_subtype_val).isClosed, ?_⟩
    obtain ⟨W, hW, rfl⟩ := IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp hV.isOpen
    have heq : (Subtype.val '' ((Subtype.val : K → X) ⁻¹' W) : Set X) = W ∩ interior K := by
      rw [Subtype.image_preimage_coe]
      exact subset_antisymm (fun y hy => ⟨hy.2, hVK (a := ⟨y, hy.1⟩) hy.2⟩)
        (fun _ hy => ⟨interior_subset hy.2, hy.1⟩)
    rw [heq]
    exact hW.inter isOpen_interior
  have hnonempty : (Subtype.val '' V : Set X).Nonempty := ⟨x, xK, hxV mem_connectedComponent, rfl⟩
  have heq := hW.eq_univ hnonempty
  apply hproper
  apply univ_subset_iff.mp
  rw [← heq]
  exact (image_subset_iff.mpr fun y _ => y.2 : (Subtype.val '' V : Set X) ⊆ K).trans hKU

/-- Boundary bumping in a compact Hausdorff continuum. -/
theorem boundary_bumping [CompactSpace X] [PreconnectedSpace X] {U : Set X}
    (hU : IsOpen U) (hproper : U ≠ univ) {x : X} (hx : x ∈ U) :
    (closure (connectedComponentIn U x) ∩ frontier U).Nonempty :=
  boundary_bumping_of_isCompact_closure hU hproper hx isClosed_closure.isCompact

/-- Boundary bumping for a relatively open part of an ambient compact continuum. -/
theorem boundary_bumping_compact_set {K U : Set X} (hK : IsCompact K) (hc : IsConnected K)
    (hU : IsOpen ((Subtype.val : K → X) ⁻¹' U)) (hp : (K \ U).Nonempty)
    {x : X} (hx : x ∈ K ∩ U) :
    (closure (connectedComponentIn (K ∩ U) x) ∩ (K \ U)).Nonempty := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : ConnectedSpace K := isConnected_iff_connectedSpace.mp hc
  let V := (Subtype.val : K → X) ⁻¹' U
  let x' : K := ⟨x, hx.1⟩
  have hp' : V ≠ univ := by
    intro he
    obtain ⟨y, hy, hyU⟩ := hp
    exact hyU (show (⟨y, hy⟩ : K) ∈ V by rw [he]; trivial)
  obtain ⟨y, hy, hyfr⟩ := boundary_bumping hU hp' (x := x') hx.2
  have him : (Subtype.val : K → X) '' connectedComponentIn V x' ⊆
      connectedComponentIn (K ∩ U) x :=
    (continuous_subtype_val.continuousOn.image_connectedComponentIn_subset
      (show x' ∈ V from hx.2)).trans
      (connectedComponentIn_mono _ (by rw [Subtype.image_preimage_coe]))
  have hyU : y ∉ V := by
    intro h
    apply hyfr.2
    rwa [hU.interior_eq]
  exact ⟨y, closure_mono him (closure_subtype.mp hy), y.2, hyU⟩

/-- Every neighborhood in a nondegenerate locally compact Hausdorff continuum contains a
nondegenerate compact continuum through the chosen point. -/
theorem exists_compact_connected_subset_of_isOpen [LocallyCompactSpace X] [PreconnectedSpace X]
    [Nontrivial X] {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ K : Set X, IsCompact K ∧ IsConnected K ∧ x ∈ K ∧ K ⊆ U ∧ ¬ K.Subsingleton := by
  obtain ⟨y, hy⟩ := exists_ne x
  obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_subset (hU.sdiff isClosed_singleton)
    (show x ∈ U \ {y} from ⟨hx, by simpa using hy.symm⟩)
  have hproper : interior K ≠ univ := fun he =>
    (hKU (interior_subset (he ▸ mem_univ y))).2 rfl
  have hsub : closure (connectedComponentIn (interior K) x) ⊆ K :=
    closure_minimal ((connectedComponentIn_subset _ _).trans interior_subset) hK.isClosed
  have hc := hK.of_isClosed_subset isClosed_closure hsub
  obtain ⟨z, hz, hzfr⟩ := boundary_bumping_of_isCompact_closure isOpen_interior hproper hxK hc
  have hx' := subset_closure (mem_connectedComponentIn hxK)
  exact ⟨_, hc, (isConnected_connectedComponentIn_iff.mpr hxK).closure, hx',
    hsub.trans (hKU.trans sdiff_subset), fun h => hzfr.2 (by simpa [← h hz hx'] using hxK)⟩

/-- In a locally compact Hausdorff ambient space a closed set is totally disconnected
if it contains no nondegenerate compact continuum. -/
theorem isTotallyDisconnected_of_no_compact_connected [LocallyCompactSpace X]
    {S : Set X} (hS : IsClosed S)
    (h : ∀ K ⊆ S, IsCompact K → IsConnected K → K.Subsingleton) : IsTotallyDisconnected S := by
  intro T hTS hT x hx y hy
  by_contra hxy
  let L := closure T
  have : PreconnectedSpace L := isPreconnected_iff_preconnectedSpace.mp hT.closure
  have : LocallyCompactSpace L := isClosed_closure.locallyCompactSpace
  let xL : L := ⟨x, subset_closure hx⟩
  let yL : L := ⟨y, subset_closure hy⟩
  have : Nontrivial L := ⟨xL, yL, fun he => hxy (congrArg Subtype.val he)⟩
  obtain ⟨K, hK, hc, _, _, hnt⟩ :=
    exists_compact_connected_subset_of_isOpen isOpen_univ (mem_univ xL)
  have hLK : (Subtype.val : L → X) '' K ⊆ S := by
    rintro _ ⟨z, _, rfl⟩
    exact closure_minimal hTS hS z.2
  have him := h _ hLK
    (hK.image continuous_subtype_val) (hc.image _ continuous_subtype_val.continuousOn)
  exact hnt (fun a ha b hb => Subtype.ext (him (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)))

/-- Even a countable closed union of totally disconnected sets in a locally compact Hausdorff
space is totally disconnected, provided the union is itself closed. -/
theorem isTotallyDisconnected_iUnion_of_isClosed [LocallyCompactSpace X] {ι : Type*} [Countable ι]
    {F : ι → Set X} (hF : ∀ i, IsClosed (F i)) (ht : ∀ i, IsTotallyDisconnected (F i))
    (hu : IsClosed (⋃ i, F i)) : IsTotallyDisconnected (⋃ i, F i) := by
  apply isTotallyDisconnected_of_no_compact_connected hu
  intro K hK hcomp hconn x hx y hy
  by_contra hxy
  have : CompactSpace K := isCompact_iff_compactSpace.mp hcomp
  have : ConnectedSpace K := isConnected_iff_connectedSpace.mp hconn
  have : Nontrivial K := ⟨⟨x, hx⟩, ⟨y, hy⟩, fun he => hxy (congrArg Subtype.val he)⟩
  let S (i : ι) := (Subtype.val : K → X) ⁻¹' F i
  have hcover : (⋃ i, S i) = univ := eq_univ_of_forall fun z => by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hK z.2)
    exact mem_iUnion.mpr ⟨i, hi⟩
  have hd := dense_iUnion_interior_of_closed
    (f := S) (fun i => (hF i).preimage continuous_subtype_val) hcover
  obtain ⟨z, hz⟩ := hd.nonempty
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  obtain ⟨L, _, hc, _, hLS, hn⟩ := exists_compact_connected_subset_of_isOpen isOpen_interior hi
  have him := ht i (Subtype.val '' L) (image_subset_iff.mpr (hLS.trans interior_subset))
    (hc.isPreconnected.image _ continuous_subtype_val.continuousOn)
  exact hn (fun a ha b hb => Subtype.ext (him (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)))

/-- Finite unions of closed totally disconnected sets are totally disconnected. -/
theorem isTotallyDisconnected_iUnion_finite [LocallyCompactSpace X] {ι : Type*} [Finite ι]
    {F : ι → Set X} (hF : ∀ i, IsClosed (F i)) (ht : ∀ i, IsTotallyDisconnected (F i)) :
    IsTotallyDisconnected (⋃ i, F i) :=
  isTotallyDisconnected_iUnion_of_isClosed hF ht (isClosed_iUnion_of_finite hF)

/-- The finite closed union rule can be used directly with the absence of nondegenerate
compact continua in each member. -/
theorem isTotallyDisconnected_iUnion_finite_of_no_compact_connected [LocallyCompactSpace X]
    {ι : Type*} [Finite ι] {F : ι → Set X} (hF : ∀ i, IsClosed (F i))
    (ht : ∀ i, ∀ K ⊆ F i, IsCompact K → IsConnected K → K.Subsingleton) :
    IsTotallyDisconnected (⋃ i, F i) :=
  isTotallyDisconnected_iUnion_finite hF
    (fun i => isTotallyDisconnected_of_no_compact_connected (hF i) (ht i))

/-- A nondegenerate compact continuum in the union of a closed set and a totally disconnected
set must lie entirely in the closed set. -/
theorem subset_closed_of_compact_connected_subset_union {A T K : Set X}
    (hA : IsClosed A) (hT : IsTotallyDisconnected T) (hK : IsCompact K) (hc : IsConnected K)
    (hnt : ¬ K.Subsingleton) (hsub : K ⊆ A ∪ T) : K ⊆ A := by
  intro z hz
  by_contra hzA
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : ConnectedSpace K := isConnected_iff_connectedSpace.mp hc
  obtain ⟨x, hx, y, hy, hxy⟩ := not_subsingleton_iff.mp hnt
  have : Nontrivial K := ⟨⟨x, hx⟩, ⟨y, hy⟩, fun he => hxy (congrArg Subtype.val he)⟩
  let U := (Subtype.val : K → X) ⁻¹' Aᶜ
  have hU : IsOpen U := hA.isOpen_compl.preimage continuous_subtype_val
  obtain ⟨L, _, hconn, _, hLU, hntL⟩ := exists_compact_connected_subset_of_isOpen hU
    (show (⟨z, hz⟩ : K) ∈ U from hzA)
  have hLT : Subtype.val '' L ⊆ T := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hsub w.2).resolve_left (hLU hw)
  have hd := hT _ hLT (hconn.isPreconnected.image _ continuous_subtype_val.continuousOn)
  exact hntL (fun a ha b hb => Subtype.ext (hd (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)))

/-- Adding a totally disconnected set to a closed set does not enlarge its components
in a compact union. -/
theorem connectedComponentIn_union_totallyDisconnected {A T : Set X} {x : X}
    (hx : x ∈ A) (hA : IsClosed A) (hT : IsTotallyDisconnected T) (hK : IsCompact (A ∪ T)) :
    connectedComponentIn (A ∪ T) x = connectedComponentIn A x := by
  apply subset_antisymm _ (connectedComponentIn_mono _ subset_union_left)
  let C := connectedComponentIn (A ∪ T) x
  have hxC : x ∈ C := mem_connectedComponentIn (Or.inl hx)
  apply isPreconnected_connectedComponentIn.subset_connectedComponentIn hxC
  by_cases hC : C.Subsingleton
  · intro y hy
    exact hC hxC hy ▸ hx
  · exact subset_closed_of_compact_connected_subset_union hA hT (isCompact_connectedComponentIn hK x)
      (isConnected_connectedComponentIn_iff.mpr (Or.inl hx)) hC (connectedComponentIn_subset _ _)

end HN.Planar
