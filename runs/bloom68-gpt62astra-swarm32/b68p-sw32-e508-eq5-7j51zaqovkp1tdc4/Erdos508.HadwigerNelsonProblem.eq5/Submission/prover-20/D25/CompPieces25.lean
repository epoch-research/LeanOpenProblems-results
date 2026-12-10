import FormalConjecturesUtil

/-!
# Compact pieces around connected components

The ambient metric space need not be compact: all clopen neighborhoods and
compactness arguments are taken in the subtype of the given compact set.
-/

namespace CompPieces25

open Set TopologicalSpace
open scoped Topology

/-- In a compact Hausdorff space, an open set containing the whole component
of `x` contains a clopen neighborhood of `x`. -/
private theorem exists_clopen_within {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] (x : Y) {O : Set Y} (hO : IsOpen O) (hx : connectedComponent x ⊆ O) :
    ∃ V : Clopens Y, x ∈ V ∧ (V : Set Y) ⊆ O := by
  rw [connectedComponent_eq_iInter_isClopen] at hx
  obtain ⟨s, hs⟩ := hO.isClosed_compl.isCompact.elim_finite_subfamily_closed
    (fun V : {t : Set Y // IsClopen t ∧ x ∈ t} ↦ V.val) (fun V ↦ V.property.1.isClosed)
    hx.disjoint_compl_left.inter_eq
  refine ⟨⟨⋂ V ∈ s, V.val, isClopen_biInter_finset (fun V _ ↦ V.property.1)⟩,
    mem_iInter₂.mpr (fun V _ ↦ V.property.2), ?_⟩
  exact disjoint_compl_left_iff_subset.mp (disjoint_iff_inter_eq_empty.mpr hs)

variable {X : Type*} [MetricSpace X] {K : Set X}

/-- A singleton component of a compact set admits compact, relatively clopen
neighborhoods separated by a positive distance from the rest of the set.
For `U = Metric.ball p r`, use `Metric.ball_mem_nhds p hr` with `hr : 0 < r`. -/
theorem exists_compact_clopen_piece_of_singleton_component (hK : IsCompact K) {p : X}
    (hp : p ∈ K) (hc : connectedComponentIn K p = {p}) {U : Set X} (hU : U ∈ 𝓝 p) :
    ∃ P : Set X, p ∈ P ∧ P ⊆ K ∩ U ∧ IsCompact P ∧
      IsClopen ((Subtype.val : K → X) ⁻¹' P) ∧
      ∃ d : ℝ, 0 < d ∧ ∀ x ∈ P, ∀ y ∈ K \ P, d ≤ dist x y := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨O, hOU, hO, hpO⟩ := mem_nhds_iff.mp hU
  let a : K := ⟨p, hp⟩
  have hcomp : connectedComponent a ⊆ (Subtype.val : K → X) ⁻¹' O := by
    rw [← image_subset_iff, ← connectedComponentIn_eq_image hp, hc, singleton_subset_iff]
    exact hpO
  obtain ⟨V, haV, hVO⟩ := exists_clopen_within a (hO.preimage continuous_subtype_val) hcomp
  -- A compact open set in `K` contains a uniform thickening of itself in `K`.
  obtain ⟨d, hd, hsep⟩ := V.isClosed.isCompact.exists_thickening_subset_open V.isOpen Subset.rfl
  refine ⟨Subtype.val '' (V : Set K), ⟨a, haV, rfl⟩, ?_,
    V.isClosed.isCompact.image continuous_subtype_val, ?_, d, hd, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨z.property, hOU (hVO hz)⟩
  · rw [preimage_image_eq _ Subtype.val_injective]
    exact V.isClopen
  · rintro _ ⟨x, hx, rfl⟩ y ⟨hy, hyV⟩
    apply le_of_not_gt
    intro h
    have hnear : (⟨y, hy⟩ : K) ∈ Metric.thickening d (V : Set K) := by
      refine Metric.mem_thickening_iff.mpr ⟨x, hx, ?_⟩
      change dist y (x : X) < d
      rwa [dist_comm]
    exact hyV ⟨⟨y, hy⟩, hsep hnear, rfl⟩

/-- A cover of a compact space by clopens `V x` containing `x` admits a
finite, pairwise disjoint clopen refinement with no empty members. -/
private theorem finite_clopen_partition {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (V : Y → Clopens Y) (hV : ∀ x, x ∈ V x) :
    ∃ (n : ℕ) (W : Fin n → Clopens Y), (∀ x, ∃ i, x ∈ W i) ∧
      (Pairwise fun i j ↦ Disjoint (W i) (W j)) ∧
      ∀ i, (W i : Set Y).Nonempty ∧ ∃ p, (W i : Set Y) ⊆ V p := by
  classical
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun p ↦ (V p : Set Y))
    (fun p ↦ (V p).isOpen) (fun x _ ↦ mem_iUnion.mpr ⟨x, hV x⟩)
  -- Disjointize the subcover *in the Boolean algebra of clopens*.
  obtain ⟨W, hWV, hsup, hdisj⟩ := Fintype.exists_disjointed_le (fun i : s ↦ V i.val)
  simp only [← SetLike.coe_set_eq, Clopens.coe_finset_sup, Finset.mem_univ, iUnion_true] at hsup
  have cover (x : Y) : ∃ i : s, x ∈ W i := by
    suffices hx : x ∈ ⋃ i, (W i : Set Y) from mem_iUnion.mp hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    rw [hsup]
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, hxp⟩
  -- Index only the nonempty members by `Fin n`; this also handles `Y` empty.
  let J := {i : s // (W i : Set Y).Nonempty}
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  refine ⟨_, fun k ↦ W (e k).val, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := cover x
    let j : J := ⟨i, x, hi⟩
    exact ⟨e.symm j, by simpa only [Equiv.apply_symm_apply] using hi⟩
  · exact hdisj.comp_of_injective (Subtype.val_injective.comp e.injective)
  · intro k
    exact ⟨(e k).property, (e k).val.val, hWV _⟩

/-- If all components of a compact metric set have pairwise distances at most
`D`, it has a finite partition into nonempty compact sets of pairwise distances
at most `D + ε`. In particular one can take `D = 1`. -/
theorem exists_finite_disjoint_compact_cover (hK : IsCompact K) {D ε : ℝ}
    (hcomp : ∀ p ∈ K, ∀ x ∈ connectedComponentIn K p, ∀ y ∈ connectedComponentIn K p,
      dist x y ≤ D) (hε : 0 < ε) :
    ∃ (n : ℕ) (P : Fin n → Set X), (⋃ i, P i) = K ∧
      (Pairwise fun i j ↦ Disjoint (P i) (P j)) ∧
      ∀ i, (P i).Nonempty ∧ IsCompact (P i) ∧ ∀ x ∈ P i, ∀ y ∈ P i, dist x y ≤ D + ε := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  -- Each component fits in an open ε/2-thickening; shrink it to a clopen.
  choose V hV hsmall using fun p : K ↦ exists_clopen_within p Metric.isOpen_thickening
    (Metric.self_subset_thickening (half_pos hε) (connectedComponent p))
  obtain ⟨n, W, hcover, hdisj, hW⟩ := finite_clopen_partition V hV
  refine ⟨n, fun i ↦ Subtype.val '' (W i : Set K), ?_, ?_, ?_⟩
  · refine Subset.antisymm (iUnion_subset fun i ↦ Subtype.coe_image_subset K _) ?_
    intro x hx
    obtain ⟨i, hi⟩ := hcover ⟨x, hx⟩
    exact mem_iUnion.mpr ⟨i, ⟨x, hx⟩, hi, rfl⟩
  · intro i j hij
    exact disjoint_image_of_injective Subtype.val_injective (Clopens.coe_disjoint.mpr (hdisj hij))
  · intro i
    refine ⟨(hW i).1.image _, (W i).isClosed.isCompact.image continuous_subtype_val, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨p, hp⟩ := (hW i).2
    obtain ⟨a, ha, hxa⟩ := Metric.mem_thickening_iff.mp (hsmall p (hp hx))
    obtain ⟨b, hb, hyb⟩ := Metric.mem_thickening_iff.mp (hsmall p (hp hy))
    have hab : dist a b ≤ D := by
      have h := hcomp p p.property
      rw [connectedComponentIn_eq_image p.property] at h
      exact h a ⟨a, ha, rfl⟩ b ⟨b, hb, rfl⟩
    change dist x y ≤ D + ε
    linarith only [dist_triangle4_right x y a b, hab, hxa, hyb]

end CompPieces25

#print axioms CompPieces25.exists_compact_clopen_piece_of_singleton_component
#print axioms CompPieces25.exists_finite_disjoint_compact_cover
