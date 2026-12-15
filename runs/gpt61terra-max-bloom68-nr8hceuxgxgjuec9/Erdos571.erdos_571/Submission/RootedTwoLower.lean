import Submission.RootedEmbedding
import Submission.SquareLower

/-!
# Exact lower witnesses for all density-two balanced rooted forests

C₄-freeness bounds the common neighborhood of two vertices by one. The
point–line graph therefore works simultaneously for every integer-balanced
rooted forest of density two, and excludes its two-copy power, including
copies with overlapping internal vertices.
-/

open Finset
open scoped Classical

namespace E571RootedTwoLower

abbrev K22 : SimpleGraph (Fin 2 ⊕ Fin 2) := completeBipartiteGraph (Fin 2) (Fin 2)
abbrev C4 : SimpleGraph (Fin 4) := SimpleGraph.cycleGraph 4

def cycleToK22 : Fin 4 → Fin 2 ⊕ Fin 2 :=
  ![Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1]

/-- The four-cycle embeds in K₂,₂. -/
theorem cycle_four_contained_K22 : C4.IsContained K22 := by
  refine ⟨⟨⟨cycleToK22, ?_⟩, ?_⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [cycleToK22, C4, K22, SimpleGraph.cycleGraph_adj] <;>
      exact (by decide : (-2 : Fin 4) ≠ 1) hij
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [cycleToK22]

theorem K22_free_of_C4_free {V : Type*} (G : SimpleGraph V) (h : C4.Free G) : K22.Free G := by
  intro hc
  exact h (SimpleGraph.IsContained.trans cycle_four_contained_K22 hc)

/-- Every n ≥ 8 admits a bipartite C₄-free graph with Ω(n^(3/2)) edges. -/
theorem exists_dense_C4_free_graph (n : ℕ) (hn : 8 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.IsBipartite ∧ C4.Free G ∧
      n^3 ≤ 512 * (#G.edgeFinset)^2 := by
  classical
  obtain ⟨p, hp, hsmall, hlarge⟩ := E571SquareLower.exists_comparable_prime n hn
  let : Fact p.Prime := ⟨hp⟩
  let I := E571SquareLower.incidenceGraph (ZMod p)
  have hcard : Fintype.card (E571SquareLower.Vertices (ZMod p)) ≤ n := by
    simpa only [E571SquareLower.card_vertices, ZMod.card] using hsmall
  let e : E571SquareLower.Vertices (ZMod p) ↪ Fin n :=
    (Function.Embedding.nonempty_of_card_le (by simpa using hcard)).some
  let G : SimpleGraph (Fin n) := I.map e
  have hbI : I.IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk
      (fun v => match v with | Sum.inl _ => (0 : Fin 2) | Sum.inr _ => 1) ?_⟩
    intro u v huv heq
    cases u <;> cases v <;> simp_all [I, E571SquareLower.incidenceGraph, E571SquareLower.incidenceRel]
  have hb : G.IsBipartite := hbI.map e
  have hfree : C4.Free G := E571SquareLower.free_map_of_no_isolated
    E571SquareLower.cycle_four_no_isolated (E571SquareLower.incidenceGraph_square_free (ZMod p)) e
  have hedges : Nat.card G.edgeSet = p^3 := by
    have hmap := SimpleGraph.card_edgeFinset_map e I
    have hcore := E571SquareLower.card_edges (ZMod p)
    rw [ZMod.card] at hcore
    simp only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] at hmap hcore
    exact hmap.trans hcore
  refine ⟨G, hb, hfree, ?_⟩
  simp only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, hedges]
  calc
    n^3 ≤ (8*p^2)^3 := Nat.pow_le_pow_left hlarge 3
    _ = 512*(p^3)^2 := by ring

/-- Exact density-two lower witness for a balanced rooted forest, excluding its
    complete two-copy power even when the copies overlap. -/
theorem exists_dense_avoiding_rooted_power {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) (hacyc : T.IsAcyclic) (U : Finset W)
    (hbal : E571Greedy.BalancedAtLeast T U 2) (n : ℕ) (hn : 8 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.IsBipartite ∧
      ¬ E571Rooted.HasRootedPower T G U 2 ∧
      n^3 ≤ 512 * (#G.edgeFinset)^2 := by
  obtain ⟨G, hb, hfree, hedges⟩ := exists_dense_C4_free_graph n hn
  have hcopies : ∀ root, (E571Rooted.rootedCopies T G U root).card ≤ 1 := by
    intro root
    have h := E571Rooted.card_rootedCopies_le_of_completeBipartite_free T hacyc G 2 1
      (K22_free_of_C4_free G hfree) U hbal root
    simpa using h
  exact ⟨G, hb, E571Rooted.no_rootedPower_of_card_bound T G U 1 hcopies, hedges⟩

/-- Direct Bukh–Conlon formulation for every balanced rooted tree of density 2. -/
theorem balanced_density_two_tree_lower {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) (htree : T.IsTree) (U : Finset W) (hU : 0 < U.card)
    (hden : T.edgeFinset.card = 2 * U.card) (hbal : E571Greedy.BalancedDensity T U)
    (n : ℕ) (hn : 8 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.IsBipartite ∧
      ¬ E571Rooted.HasRootedPower T G U 2 ∧ n^3 ≤ 512 * (#G.edgeFinset)^2 :=
  exists_dense_avoiding_rooted_power T htree.isAcyclic U
    (E571Greedy.balancedAtLeast_of_integer_density T U 2 hU hden hbal) n hn

end E571RootedTwoLower
