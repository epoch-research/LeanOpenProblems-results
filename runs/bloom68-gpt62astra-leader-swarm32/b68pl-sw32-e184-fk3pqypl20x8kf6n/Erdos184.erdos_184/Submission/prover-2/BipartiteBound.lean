import Submission.OrderedPair
import Submission.InvolutionColor
import Submission.LowDescent
import Submission.TransitionSplit
import Submission.OrbitDescents
import Submission.OrbitParts
import Submission.EvenReduction
import Submission.Assembly

/-! # Bipartite graphs admit a linear cycle-and-edge partition. -/

open SimpleGraph Equiv Equiv.Perm
open scoped Classical
namespace Erdos184

universe u

/-- Pair consecutive neighbors at each vertex and rematch them in ascending order. A simple
bipartite orbit must pay at least two descents, one from each side of the bipartition. -/
theorem bipartite_even_partition {V : Type u} [Fintype V] (G : SimpleGraph V)
    (χ : V → Bool) (hall : ∀ {v w}, G.Adj v w → χ v ≠ χ w)
    (heven : ∀ v, Even (G.degree v)) :
    ∃ D : Finset G.Subgraph, (∀ S ∈ D, S.coe.Connected ∧ S.coe.IsRegularOfDegree 2) ∧
      IsDecomposition G D ∧ D.card ≤ Fintype.card V := by
  classical
  let rank : V → ℕ := fun v ↦ ((Fintype.equivFin V v) : ℕ)
  have hr : Function.Injective rank := Fin.val_injective.comp (Fintype.equivFin V).injective
  obtain ⟨pair, hinv, hpf, hp, hb⟩ := Erdos184Framework.exists_orderedPair G rank hr heven
  let rev : Perm G.Dart := Dart.symm_involutive.toPerm _
  obtain ⟨sign, hs, hpSign⟩ := Tools.twoInvolutionsColor rev pair Dart.symm_involutive hinv
    Dart.symm_ne hpf
  obtain ⟨σ, hcompat, hbudget⟩ := Erdos184Framework.lowDescentSucc G rank hr pair hp hb sign hs hpSign
  let E := {d : G.Dart // sign d = true}
  let tail (e : E) := e.val.fst
  let head (e : E) := e.val.snd
  let edge := Tools.orientedEdgeEquiv G sign hs
  have hcert (τ : Perm E) (hc : ∀ e, tail (τ e) = head e) (e : E) :
      (edge e).1 = s(tail e, tail (τ e)) := by
    rw [hc]
    exact Tools.orientedEdgeEquiv_apply G sign hs e
  have htwice (τ : Perm E) (hc : ∀ e, tail (τ e) = head e) :
      2 * τ.cycleFactorsFinset.card ≤
      (Finset.univ.filter (fun e ↦ rank (tail (τ (τ e))) < rank (tail e))).card := by
    refine OrbitDescents.two_mul_card_cycleFactorsFinset_le τ (rank ∘ tail) (χ ∘ tail) ?_ ?_
    · intro e
      dsimp only [Function.comp_apply]
      rw [hc]
      exact (hall e.val.adj).symm
    · intro e
      exact hr.ne (orbit_nonbacktracking edge (hcert τ hc) e).symm
  obtain ⟨τ, hτ, hi, hc⟩ := split_to_simple_bound tail head rank (fun e ↦ e.val.adj.ne)
    σ hcompat (fun τ hc _ ↦ htwice τ hc)
  obtain ⟨D, hpD, hd, hcard⟩ := decomposition_of_simple_orbits edge (hcert τ hτ) hi
  refine ⟨D, hpD, hd, hcard.trans (hc.trans ?_)⟩
  change (Finset.univ.filter (fun e ↦ rank (σ (σ e)).val.fst < rank e.val.fst)).card ≤ _
  simpa only [hcompat] using hbudget

/-- By removing a parity forest, the bound for even graphs yields at most `2n` parts in any
bipartite graph. `P` is a predicate on parts that accepts every cycle and every singleton edge. -/
theorem bipartite_partitions {V : Type u} [Fintype V] (G : SimpleGraph V)
    (χ : V → Bool) (hall : ∀ {v w}, G.Adj v w → χ v ≠ χ w)
    (P : {X : Type u} → [Fintype X] → SimpleGraph X → Prop)
    (hcycle : ∀ {X : Type u} [Fintype X] (K : SimpleGraph X), K.Connected → K.IsRegularOfDegree 2 → P K)
    (hsingle : ∀ {X : Type u} [Fintype X] (K : SimpleGraph X), K.edgeFinset.card = 1 → P K) :
    ∃ D : Finset G.Subgraph, (∀ S ∈ D, P S.coe) ∧ IsDecomposition G D ∧
      D.card ≤ 2 * Fintype.card V := by
  classical
  obtain ⟨H, hHG, heven, hforest⟩ := exists_even_subgraph_forest G
  obtain ⟨D, hparts, hd, hcard⟩ := bipartite_even_partition H χ (fun ha ↦ hall (hHG ha)) heven
  have hD (S : H.Subgraph) (hs : S ∈ D) : P S.coe := by
    apply hcycle _ (hparts S hs).1
    convert! (hparts S hs).2 using 1
  obtain ⟨D', hD', hd', hsize⟩ := add_singleton_edges hHG P hsingle hD hd
  have hF := forest_edge_bound_ncard hforest
  exact ⟨D', hD', hd', by omega⟩

end Erdos184

namespace Erdos184.Partition

/-- Any bipartite graph admits a decomposition into at most twice its order in cycles and edges. -/
theorem costLE_of_isBipartite {V : Type*} [Fintype V] (G : SimpleGraph V) (h : G.IsBipartite) :
    CostLE G (2 * Fintype.card V) := by
  let C : G.Coloring Bool := h.toColoring (by decide)
  exact Erdos184.bipartite_partitions G C (fun h ↦ C.valid h) @Good
    (fun K hc hr ↦ Or.inl ⟨hc, hr⟩) (fun K he ↦ Or.inr he)

end Erdos184.Partition
