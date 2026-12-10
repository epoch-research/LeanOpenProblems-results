import Mathlib
import Submission.HNSix.BlockExcision

/-! Mesh interface for block excision. First use a common coarse grid to make disjoint closed
cell unions. THEN refine it to use the label radius on the exterior and all relative frontiers.
The two scales need not coincide. The combinatorics of the grid need not be known here. -/
namespace HNSix.Blocks
open Set Metric Topology

/-- A closed finite cell union when the individual cells are closed. -/
def cellUnion {X J : Type*} (cell : J → Set X) (t : Finset J) : Set X := ⋃ j ∈ t, cell j

/-- Indices of all cells hitting `U`, not just the cells with a vertex in `U`. -/
noncomputable def touchingCells {X J : Type*} [Fintype J] (cell : J → Set X) (U : Set X) : Finset J :=
  letI := Classical.propDecidable
  Finset.univ.filter fun j => (cell j ∩ U).Nonempty

@[simp] theorem mem_touchingCells {X J : Type*} [Fintype J] {cell : J → Set X} {U : Set X} {j : J} :
    j ∈ touchingCells cell U ↔ (cell j ∩ U).Nonempty := by classical simp [touchingCells]

/-- The exterior includes all block boundaries, and is compact in a compact domain. -/
def exterior {X J : Type*} [TopologicalSpace X] (A : J → Set X) := (⋃ b, interior (A b))ᶜ

theorem isClosed_exterior {X J : Type*} [TopologicalSpace X] (A : J → Set X) : IsClosed (exterior A) :=
  (isOpen_iUnion fun b => (isOpen_interior : IsOpen (interior (A b)))).isClosed_compl

section Scales
variable {X I J : Type*} [MetricSpace X]

/-- One radius for every member of a finite family of compact strata. All labels in the ball
are simultaneously incident at a single *actual point of the same stratum*. -/
theorem common_label_scale [Finite I] [Finite J] {K : I → Set X} (hK : ∀ i, IsClosed (K i))
    (Z : J → Set X) (hZ : ∀ j, IsCompact (Z j)) :
    ∃ δ > 0, ∀ j, ∀ z ∈ Z j, ∃ x ∈ Z j, ball z δ ⊆ labelOpen K x := by
  have aux (j : J) := lebesgue_number_lemma_of_metric (hZ j)
    (c := fun p : Z j => labelOpen K p.val) (fun _ => isOpen_labelOpen hK _)
    (fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, mem_labelOpen K p⟩)
  choose r hr h using aux
  obtain ⟨δ, hδ, hd⟩ := finite_pos_lower_bound hr
  refine ⟨δ, hδ, fun j z hz => ?_⟩
  obtain ⟨p, hp⟩ := h j z hz
  exact ⟨p, p.2, (ball_subset_ball (hd j)).trans hp⟩

end Scales

namespace Excision
variable {X I E : Type*} [MetricSpace X] {T : Set X} {K : I → Set X} {P : E → Set X}
  {W : T → Set E} {η : ℝ} (s : Excision T K P W η)

/-- Conditions on closed excision regions. No assertion about regularity of their boundaries,
connectivity, disk-likeness, or existence of a simplicial extension across a block. -/
structure Fits (A : s.q → Set X) : Prop where
  closed : ∀ b, IsClosed (A b)
  inside : ∀ b, s.core b ⊆ interior (A b)
  safe : ∀ b, A b ⊆ s.safe b

/-- One coarse scale for *every* block; the same radius works for **any** finite closed grid
cover with cell diameter at most `δ`, including partial cells on the domain boundary. -/
theorem grid_scale [CompactSpace X] : ∃ δ > 0,
    ∀ {J : Type*} [Fintype J] (cell : J → Set X), (∀ j, IsClosed (cell j)) →
      (∀ x, ∃ j, x ∈ cell j) → (∀ j, diam (cell j) ≤ δ) →
      s.Fits (fun b => cellUnion cell (touchingCells cell (thickening δ (s.core b)))) := by
  classical
  have := s.finite
  choose r hr hs using fun b => (s.core_compact b).exists_cthickening_subset_open (s.safe_open b)
    (s.core_safe b)
  obtain ⟨ε, hε, he⟩ := finite_pos_lower_bound hr
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  refine ⟨δ, hδ, ?_⟩
  intro J inst cell hclosed hcover hmesh
  constructor
  · intro b; exact isClosed_biUnion_finset fun j _ => hclosed j
  · intro b
    apply (self_subset_thickening hδ (s.core b)).trans
    apply interior_maximal _ isOpen_thickening
    intro x hx
    obtain ⟨j, hj⟩ := hcover x
    exact mem_iUnion₂.mpr ⟨j, mem_touchingCells.mpr ⟨x, hj, hx⟩, hj⟩
  · intro b x hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
    obtain ⟨y, hyj, hy⟩ := mem_touchingCells.mp hj
    obtain ⟨p, hp, hyp⟩ := mem_thickening_iff.mp hy
    have hxy := (dist_le_diam_of_mem isBounded_of_compactSpace hxj hyj).trans (hmesh j)
    apply hs b (mem_cthickening_of_dist_le x p (r b) _ hp ?_)
    calc dist x p ≤ dist x y + dist y p := dist_triangle _ _ _
      _ ≤ δ + δ := add_le_add hxy hyp.le
      _ = ε := add_halves _
      _ ≤ r b := he b

variable {s} {A : s.q → Set X}

/-- No triple point is left in the compact exterior. -/
theorem Fits.exterior_disjoint (h : s.Fits A) : Disjoint (exterior A) T := by
  apply disjoint_left.mpr
  intro x hx hxT
  let a : T := ⟨x, hxT⟩
  exact hx (mem_iUnion.mpr ⟨s.q.proj a, h.inside _ (s.block_core _ ((mem_cluster_iff a).mpr rfl))⟩)

theorem Fits.pairwise (h : s.Fits A) : Pairwise fun b c => Disjoint (A b) (A c) :=
  fun b c hbc => (s.separated hbc).mono ((h.safe b).trans subset_closure) ((h.safe c).trans subset_closure)

theorem Fits.diam_lt (h : s.Fits A) (hη : 0 < η) (b : s.q) : diam (A b) < η :=
  (diam_le_of_subset_closedBall (by positivity) (((h.safe b).trans (s.near b)).trans ball_subset_closedBall)).trans_lt
    (by linarith)

theorem Fits.incident (h : s.Fits A) (b : s.q) (i : I) (hi : (A b ∩ K i).Nonempty) :
    (s.center b).val ∈ K i := s.incident b i (hi.mono (inter_subset_inter_left _ (h.safe b)))

/-- The *relative frontier* misses every designated full pair contact. -/
theorem Fits.frontier_disjoint (h : s.Fits A) (b : s.q) (e : E) (he : e ∈ W (s.center b)) :
    Disjoint (frontier (A b)) (P e) := by
  apply disjoint_left.mpr
  intro x hx hxe
  exact hx.2 (h.inside b (s.absorbs b e he ⟨hxe, h.safe b ((h.closed b).frontier_subset hx)⟩))

/-- Positive quantitative frontier clearance, common to all blocks and weak pairs. -/
theorem Fits.frontier_clearance [CompactSpace X] [Finite E] (h : s.Fits A)
    (hP : ∀ e, IsClosed (P e)) : ∃ ε > 0, ∀ b e, e ∈ W (s.center b) →
      Disjoint (cthickening ε (frontier (A b))) (cthickening ε (P e)) := by
  have := s.finite
  let J := (b : s.q) × (W (s.center b))
  have aux (j : J) := (h.frontier_disjoint j.1 j.2 j.2.2).exists_cthickenings
    isClosed_frontier.isCompact (hP _)
  choose r hr hdis using aux
  obtain ⟨ε, hε, he⟩ := finite_pos_lower_bound hr
  exact ⟨ε, hε, fun b e he' => let j : J := ⟨b, e, he'⟩
    (hdis j).mono (cthickening_mono (he j) _) (cthickening_mono (he j) _)⟩

/-- After the coarse cut, choose a second mesh common to the exterior and all frontiers. This
controls arbitrary labels of nearby endpoints (not just simultaneous contacts at a vertex). -/
theorem Fits.label_scale [CompactSpace X] [Finite I] (_h : s.Fits A) (hK : ∀ i, IsClosed (K i)) :
    ∃ δ > 0, (∀ z ∈ exterior A, ∃ x ∈ exterior A, ball z δ ⊆ labelOpen K x) ∧
      ∀ b, ∀ z ∈ frontier (A b), ∃ x ∈ frontier (A b), ball z δ ⊆ labelOpen K x := by
  have := s.finite
  let Z : Option s.q → Set X := Option.elim' (exterior A) (fun b => frontier (A b))
  have hc (j : Option s.q) : IsCompact (Z j) := by
    cases j with
    | none => exact (isClosed_exterior _).isCompact
    | some b => exact isClosed_frontier.isCompact
  obtain ⟨δ, hδ, H⟩ := common_label_scale hK Z hc
  exact ⟨δ, hδ, H none, fun b => H (some b)⟩

end Excision
end HNSix.Blocks
