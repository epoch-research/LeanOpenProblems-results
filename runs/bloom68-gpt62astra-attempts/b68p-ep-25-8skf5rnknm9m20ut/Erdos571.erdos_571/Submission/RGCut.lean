import Submission.Contracts

/-! Rectangular edge counts and the greedy half-edge bipartite cut. -/
namespace E571.RG
open Finset SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- Number of neighbors of `v` in `B`. -/
noncomputable def degTo (B : Finset V) (v : V) : ℕ :=
  open Classical in (B.filter (G.Adj v)).card

/-- Ordered edges with first endpoint in `A` and second endpoint in `B`. -/
noncomputable def edges (A B : Finset V) : ℕ := ∑ v ∈ A, degTo G B v

theorem edges_comm (A B : Finset V) : edges G A B = edges G B A := by
  classical
  unfold edges degTo
  trans ∑ v ∈ B, (bipartiteBelow G.Adj A v).card
  · exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
  apply sum_congr rfl
  intro v _
  congr 1
  ext w
  simp [bipartiteBelow, G.adj_comm]

theorem degTo_mono {A B : Finset V} (h : A ⊆ B) (v : V) : degTo G A v ≤ degTo G B v := by
  classical
  exact card_le_card (filter_subset_filter _ h)

theorem edges_mono_left {A A' : Finset V} (h : A ⊆ A') (B : Finset V) :
    edges G A B ≤ edges G A' B := sum_le_sum_of_subset_of_nonneg h (by simp)

theorem edges_union [DecidableEq V] {A B : Finset V} (h : Disjoint A B) (T : Finset V) :
    edges G (A ∪ B) T = edges G A T + edges G B T := sum_union h

theorem edges_sdiff [DecidableEq V] {A S : Finset V} (h : A ⊆ S) (T : Finset V) :
    edges G (S \ A) T + edges G A T = edges G S T := by
  rw [← edges_union G disjoint_sdiff_self_left, sdiff_union_of_subset h]

private theorem edges_insert [DecidableEq V] {a : V} {A : Finset V} (ha : a ∉ A) (B : Finset V) :
    edges G (insert a A) B = degTo G B a + edges G A B := sum_insert ha

/-- Insert each vertex on the side that cuts the larger number of its edges to earlier
vertices. Internal edges of `S` are counted twice in `edges G S S`. -/
theorem cut_aux [DecidableEq V] (S : Finset V) : ∃ X Y : Finset V,
    Disjoint X Y ∧ X ∪ Y = S ∧ edges G S S ≤ 4 * edges G X Y := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, ∅, by simp, by simp, by simp [edges]⟩
  | @insert a S ha ih =>
    obtain ⟨X,Y,hdis,rfl,hcut⟩ := ih
    have haX : a ∉ X := fun h ↦ ha (mem_union_left _ h)
    have haY : a ∉ Y := fun h ↦ ha (mem_union_right _ h)
    have hs : degTo G (X ∪ Y) a = degTo G X a + degTo G Y a := by
      unfold degTo
      rw [filter_union, card_union_of_disjoint (hdis.mono (filter_subset ..) (filter_subset ..))]
    have self : edges G (insert a (X ∪ Y)) (insert a (X ∪ Y)) =
        edges G (X ∪ Y) (X ∪ Y) + 2 * degTo G (X ∪ Y) a := by
      rw [edges_insert G ha, edges_comm G (X ∪ Y) (insert a _), edges_insert G ha]
      have eq : degTo G (insert a (X ∪ Y)) a = degTo G (X ∪ Y) a := by
        simp [degTo, filter_insert]
      omega
    by_cases h : degTo G X a ≤ degTo G Y a
    · refine ⟨insert a X, Y, disjoint_insert_left.mpr ⟨haY,hdis⟩, by simp, ?_⟩
      rw [self, hs, edges_insert G haX]
      omega
    · refine ⟨X, insert a Y, disjoint_insert_right.mpr ⟨haX,hdis⟩, by simp, ?_⟩
      rw [self, hs, edges_comm G X (insert a Y), edges_insert G haY, edges_comm G Y X]
      omega

theorem half_cut [Fintype V] [DecidableRel G.Adj] : ∃ X Y : Finset V,
    Disjoint X Y ∧ G.edgeFinset.card ≤ 2 * edges G X Y := by
  classical
  obtain ⟨X,Y,hd,_,hc⟩ := cut_aux G univ
  refine ⟨X,Y,hd,?_⟩
  have hdeg (v : V) : degTo G univ v = G.degree v := by
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
    unfold degTo
    congr 1
    ext w
    simp
  have eq : edges G univ univ = 2 * G.edgeFinset.card := by
    simpa only [edges, hdeg]
      using G.sum_degrees_eq_twice_card_edges
  omega

end E571.RG
