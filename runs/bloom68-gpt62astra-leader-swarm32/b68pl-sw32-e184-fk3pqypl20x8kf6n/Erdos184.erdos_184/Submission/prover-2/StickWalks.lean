import Submission.PortalPair

/-! # The actual two-edge walks obtained by pairing core incidences -/

open Finset SimpleGraph
namespace Erdos184.PortalPair.Pairing

variable {X C P V : Type*} {home : C → P} {cross : Finset (X × C)}
    (B : Pairing home cross) (G : SimpleGraph V) (vert : X ⊕ C ≃ V)
    (hadj : ∀ p ∈ cross, G.Adj (vert (.inl p.1)) (vert (.inr p.2)))

/-- Real unordered graph edges corresponding to oriented exterior-to-core incidences. -/
def crossEdge (p : X × C) : Sym2 V := s(vert (.inl p.1), vert (.inr p.2))

theorem crossEdge_injective : Function.Injective (crossEdge vert) := by
  rintro ⟨x,c⟩ ⟨y,d⟩ h
  rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h',h''⟩
  · simpa [Prod.ext_iff] using And.intro (vert.injective h₁) (vert.injective h₂)
  · cases vert.injective h'

/-- Step from one core endpoint to the other through the exterior vertex. -/
def stickWalk (i : B.sticks) : G.Walk (vert (.inr i.1.fst)) (vert (.inr i.1.snd)) :=
  .cons (hadj (i.1.mid,i.1.fst) (B.stick_edges_subset i.2 (by simp))).symm
    (.cons (hadj (i.1.mid,i.1.snd) (B.stick_edges_subset i.2 (by simp))) .nil)

@[simp] theorem stickWalk_length (i : B.sticks) : (B.stickWalk G vert hadj i).length = 2 := rfl

@[simp] theorem stickWalk_support (i : B.sticks) : (B.stickWalk G vert hadj i).support =
    [vert (.inr i.1.fst), vert (.inl i.1.mid), vert (.inr i.1.snd)] := rfl

theorem stickWalk_isPath (i : B.sticks) : (B.stickWalk G vert hadj i).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, stickWalk_support]
  simp [(B.good i.1 i.2).1]

theorem mem_stickWalk_support (i : B.sticks) (x : V) :
    x ∈ (B.stickWalk G vert hadj i).support ↔ vert.symm x ∈ i.1.verts := by
  rw [← vert.apply_symm_apply x]
  cases (vert.symm x) with
  | inl _ => simp
  | inr _ => simp

theorem stickWalk_support_disjoint {i j : B.sticks} (h : Disjoint i.1.verts j.1.verts) :
    (B.stickWalk G vert hadj i).support.Disjoint (B.stickWalk G vert hadj j).support := by
  intro x hx hy
  exact Finset.disjoint_left.mp h ((B.mem_stickWalk_support _ _ _ i x).mp hx) ((B.mem_stickWalk_support _ _ _ j x).mp hy)

theorem stickWalk_edgeSet (i : B.sticks) : (B.stickWalk G vert hadj i).edgeSet =
    crossEdge vert '' (↑i.1.edges : Set (X × C)) := by
  ext e
  simp only [stickWalk, SimpleGraph.Walk.edgeSet_cons, SimpleGraph.Walk.edgeSet_nil,
    Set.mem_insert_iff, Set.mem_empty_iff_false, or_false,
    Set.mem_image, Finset.mem_coe, Stick.mem_edges, crossEdge]
  constructor
  · rintro (rfl|rfl)
    · exact ⟨_, Or.inl rfl, Sym2.eq_swap⟩
    · exact ⟨_, Or.inr rfl, rfl⟩
  · rintro ⟨p, (rfl|rfl), rfl⟩
    · exact Or.inl Sym2.eq_swap
    · exact Or.inr rfl

theorem pairwise_stickWalk_edges : Pairwise fun i j : B.sticks ↦
    Disjoint (B.stickWalk G vert hadj i).edgeSet (B.stickWalk G vert hadj j).edgeSet := by
  intro i j hij
  rw [stickWalk_edgeSet, stickWalk_edgeSet]
  apply Set.disjoint_image_of_injective (crossEdge_injective vert)
  exact Finset.disjoint_coe.mpr (B.pairwise i.2 j.2 (by exact fun hh ↦ hij (Subtype.ext hh)))

open scoped Classical in
theorem union_stickWalk_edges :
    (⋃ i : B.sticks, (B.stickWalk G vert hadj i).edgeSet) =
      crossEdge vert '' (↑(B.sticks.biUnion Stick.edges) : Set (X × C)) := by
  classical
  ext e
  simp only [Set.mem_iUnion, stickWalk_edgeSet, Set.mem_image, Finset.mem_coe, Finset.mem_biUnion,
    Subtype.exists]
  aesop

end Erdos184.PortalPair.Pairing
