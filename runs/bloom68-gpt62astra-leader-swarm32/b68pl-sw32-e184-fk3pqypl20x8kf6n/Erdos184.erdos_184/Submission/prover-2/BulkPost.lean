import Submission.BulkPack
import Submission.StickWalks
import Submission.CyclicBins

/-! Post-routing wrapper: the edges of all paired sticks together with their disjoint core
connectors cost at most one cycle per bin. -/

namespace Erdos184.BulkPost
open SimpleGraph Erdos184.MatchingBins Erdos184.PortalPair
open scoped Classical

variable {X C P V J : Type*} {cross : Finset (X × C)} {home : C → P}
  (B : Pairing home cross) (G : SimpleGraph V) (vert : X ⊕ C ≃ V)
  (hadj : ∀ p ∈ cross, G.Adj (vert (.inl p.1)) (vert (.inr p.2)))

/-- Core and exterior-to-core edges are disjoint. -/
private lemma cross_disjoint {x y : V} (q : G.Walk x y) (i : B.sticks)
    (hc : ∀ z ∈ q.support, ∃ c : C, z = vert (.inr c)) :
    Disjoint (B.stickWalk G vert hadj i).edgeSet q.edgeSet := by
  apply Set.disjoint_left.2
  intro e he hq
  rw [B.stickWalk_edgeSet G vert hadj i] at he
  obtain ⟨p, _, rfl⟩ := he
  have hv := q.fst_mem_support_of_mem_edges (show s(vert (.inl p.1),vert (.inr p.2)) ∈ q.edges from hq)
  obtain ⟨c,h⟩ := hc _ hv
  cases vert.injective h

/-- Finset version of strict interior used by the path router. -/
noncomputable abbrev middle {G : SimpleGraph V} {x y : V} (p : G.Walk x y) : Finset V := p.support.toFinset \ {x,y}

lemma mem_middle_iff {G : SimpleGraph V} {x y v : V} {p : G.Walk x y} :
    v ∈ middle p ↔ v ∈ Stitch.inside p := by
  simp [middle, Stitch.inside]

include hadj in
/-- Exact cost graph after the simultaneous stick-connector routing. `avoid i` may extend the
occupied set for item `i`'s bin; it must ban item vertices for interior use. -/
theorem bulk_of_routes [Fintype V] [Fintype J]
    (f : B.sticks → J) (hmatch : ∀ i j, i ≠ j → f i = f j → Disjoint i.1.verts j.1.verts)
    (avoid : B.sticks → Finset V)
    (hban : ∀ i j, f i = f j → ∀ s ∈ j.1.verts, vert s ∈ avoid i)
    (Q : ∀ i : B.sticks, G.Walk (vert (.inr i.1.snd)) (vert (.inr ((next f i).1.fst))))
    (hpath : ∀ i, (Q i).IsPath)
    (hcore : ∀ i, ∀ z ∈ (Q i).support, ∃ c : C, z = vert (.inr c))
    (hused : Pairwise fun i j ↦ Disjoint (Q i).edges.toFinset (Q j).edges.toFinset)
    (havoids : ∀ i, Disjoint (middle (Q i)) (avoid i))
    (hsep : ∀ i j, i ≠ j → f i = f j → Disjoint (middle (Q i)) (Q j).support.toFinset) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.edgeSet =
       Pairing.crossEdge vert '' (↑(B.sticks.biUnion Stick.edges) : Set (X × C)) ∪ (⋃ i, (Q i).edgeSet) ∧
       Partition.CostLE H (Fintype.card J) := by
  classical
  let a (i : B.sticks) := vert (.inr i.1.fst)
  let b (i : B.sticks) := vert (.inr i.1.snd)
  let p := B.stickWalk G vert hadj
  have hlen (i : B.sticks) : 3 ≤ (p i).length + (Q i).length := by
    have hneq : b i ≠ a (next f i) := by
      by_cases hh : i = next f i
      · rw [← hh]
        intro he
        exact (B.good i.1 i.2).1 (Sum.inr.inj (vert.injective he)).symm
      · intro he
        have hh' := Sum.inr.inj (vert.injective he)
        apply Finset.disjoint_left.mp (hmatch i _ hh (next_label f i).symm)
           ((Stick.inr_mem_verts _).2 (Or.inr rfl))
        exact (Stick.inr_mem_verts _).2 (Or.inl hh')
    have hpos : 0 < (Q i).length := Walk.not_nil_iff_lt_length.1 (fun h ↦ hneq h.eq)
    simpa [p, Nat.add_comm] using (show 3 ≤ (Q i).length+2 by omega)
  have hpdis (i j : B.sticks) (hij : i ≠ j) (hf : f i = f j) :
      (p i).support.Disjoint (p j).support := B.stickWalk_support_disjoint G vert hadj (hmatch i j hij hf)
  have har (i j : B.sticks) (hf : f i = f j) (v : V) (hv : v ∈ Stitch.inside (Q i)) : v ∉ (p j).support := by
    intro hp
    have hvi := hban i j hf (vert.symm v) ((B.mem_stickWalk_support G vert hadj j v).1 hp)
    rw [vert.apply_symm_apply] at hvi
    exact Finset.disjoint_left.1 (havoids i) ((mem_middle_iff).2 hv) hvi
  have hrr (i j : B.sticks) (hij : i ≠ j) (hf : f i = f j) :
      Disjoint (Stitch.inside (Q i)) (Stitch.inside (Q j)) := by
    intro Z hZi hZj v hv
    exact Finset.disjoint_left.1 (hsep i j hij hf) ((mem_middle_iff).2 (hZi hv))
      (List.mem_toFinset.2 (hZj hv).1)
  have hqq : Pairwise fun i j ↦ Disjoint (Q i).edgeSet (Q j).edgeSet := by
    intro i j hij
    exact Set.disjoint_left.2 fun _ he hf ↦ Finset.disjoint_left.1 (hused hij) (List.mem_toFinset.2 he) (List.mem_toFinset.2 hf)
  have hboth := BulkPack.edge_union_pairwise (B.pairwise_stickWalk_edges G vert hadj) hqq
    (fun i j ↦ cross_disjoint B G vert hadj (Q j) i (hcore j))
  obtain ⟨H,hH,he,hcnt⟩ := BulkPack.pack f (next f) (slotEnum f) a b p Q
    (B.stickWalk_isPath G vert hadj) hpath hpdis har hrr hlen hboth
  refine ⟨H,hH,?_,hcnt⟩
  rw [he, ← B.union_stickWalk_edges G vert hadj]
  apply Set.ext
  intro e
  simp only [Set.mem_iUnion, Set.mem_union, p]
  exact exists_or

/-- Occupied-set ban in the ambient vertex type from the matching scheduler. -/
lemma ban_occupied (f : B.sticks → J) (i j : B.sticks) (hf : f i = f j) (s : X ⊕ C)
    (hs : s ∈ j.1.verts) : vert s ∈ (occupied f (fun t : B.sticks ↦ t.1.verts) (f i)).map vert.toEmbedding := by
  classical
  rw [hf]
  exact Finset.mem_map.2 ⟨s, mem_occupied f _ hs, rfl⟩

end Erdos184.BulkPost
