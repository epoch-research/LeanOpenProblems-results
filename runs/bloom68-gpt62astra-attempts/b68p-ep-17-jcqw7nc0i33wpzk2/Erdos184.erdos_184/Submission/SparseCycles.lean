import Submission.Counting

/-!
# Removing long cycles

We use mathlib walks to track simplicity and length. The bridge to `Cost` uses
exactly the list of vertices of a closed walk with its final vertex dropped.
-/

namespace EG184.Sparse

open SimpleGraph

/-- The simple graph of a finset of undirected edges, ignoring any loops. -/
def graph (F : Finset Edge) : SimpleGraph ℕ := fromEdgeSet (F : Set Edge)

/-- Circumference bound, also meaningful for forests and the empty graph. -/
def Short (G : SimpleGraph ℕ) (r : ℕ) : Prop :=
  ∀ (v : ℕ) (p : G.Walk v v), p.IsCycle → p.length ≤ r

private theorem close_word (v : ℕ) (l : List ℕ) :
    pathEdges ((v :: l) ++ [v]) = cycleEdges (v :: l) := by
  have h := List.zipWith_append (f := ed) (l₁ := v :: l) (l₁' := [v])
    (l₂ := l ++ [v]) (l₂' := []) (by simp)
  simpa [pathEdges, cycleEdges] using h

/-- A simple closed walk gives one of the actual pieces used by `Cost`. -/
theorem piece_of_cycle {G : SimpleGraph ℕ} {v : ℕ} {p : G.Walk v v} (hp : p.IsCycle) :
    Piece (↑p.edges : Multiset Edge) := by
  refine Or.inr ⟨p.support.dropLast, hp.nodup_dropLast_support, ?_, ?_⟩
  · simpa using hp.three_le_length
  · suffices h : pathEdges p.support = cycleEdges p.support.dropLast by
      change (↑p.edges : Multiset Edge) = _
      rw [Walk.edges_eq_zipWith_support]
      exact congrArg (fun l : List Edge => (↑l : Multiset Edge)) h
    cases p with
    | nil => exact (hp.ne_nil rfl).elim
    | cons ha p =>
      have e : (Walk.cons ha p).support = (v :: p.support.dropLast) ++ [v] :=
        congrArg (List.cons v) p.dropLast_support_concat.symm
      rw [e, List.dropLast_concat]
      exact close_word _ _

/-- Greedily delete cycles of length strictly greater than `r`. The first
inequality charges *edges* to the deletions, not merely vertices. -/
theorem strip_long_cycles (F : Finset Edge) (r : ℕ) :
    ∃ H ⊆ F, ∃ k : ℕ, k * (r+1) + H.card ≤ F.card ∧ Short (graph H) r ∧
      ∀ j, Cost H.val j → Cost F.val (k+j) := by
  classical
  by_cases hshort : Short (graph F) r
  · exact ⟨F, Finset.Subset.rfl, 0, by simp, hshort, by simp⟩
  unfold Short at hshort
  push Not at hshort
  obtain ⟨v, p, hp, hlen⟩ := hshort
  let C : Finset Edge := ⟨↑p.edges, hp.edges_nodup⟩
  have hC : C ⊆ F := by
    intro e he
    have h := p.edges_subset_edgeSet (show e ∈ p.edges from he)
    rw [graph, SimpleGraph.edgeSet_fromEdgeSet] at h
    exact h.1
  have hc : C.card = p.length := by
    change p.edges.length = p.length
    exact p.length_edges
  have hcard := Finset.card_sdiff_add_card_eq_card hC
  have hlt : (F \ C).card < F.card := by omega
  obtain ⟨H, hH, k, hk, hs, lift⟩ := strip_long_cycles (F \ C) r
  refine ⟨H, hH.trans Finset.sdiff_subset, k+1, ?_, hs, ?_⟩
  · rw [Nat.add_mul, Nat.one_mul]; omega
  · intro j hj
    have hcost : Cost C.val 1 := cost_piece (piece_of_cycle hp)
    have h := (lift j hj).disjUnion hcost (Disjoint.symm Finset.disjoint_sdiff)
    rw [Finset.sdiff_union_of_subset hC] at h
    convert h using 1; omega
termination_by F.card

end EG184.Sparse
