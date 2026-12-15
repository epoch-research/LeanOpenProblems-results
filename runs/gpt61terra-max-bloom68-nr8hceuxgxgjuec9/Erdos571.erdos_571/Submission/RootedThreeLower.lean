import Submission.RootedEmbedding
import Submission.NormThreeLower

/-!
# Exact lower witnesses for all density-three balanced rooted forests

The same quadratic norm graph works simultaneously for every balanced rooted
forest with integer density 3. The graph is padded to exactly n vertices,
retaining its K₃,₃-freeness. The rooted-copy bound counts injective maps and
therefore rules out powers even when their component copies overlap.
-/

open Finset
open scoped Classical

namespace E571RootedThreeLower

abbrev K33 := E571NormLower.K33

noncomputable local instance (priority := 2000) (p : ℕ) : DecidableEq (ZMod p) := Classical.decEq _

set_option maxHeartbeats 1200000 in
/-- Every n ≥ 16 admits one bipartite K₃,₃-free graph with at least a constant
    multiple of n^(5/3) edges, in an explicit polynomial form. -/
theorem exists_dense_K33_free_graph (n : ℕ) (hn : 16 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.IsBipartite ∧ K33.Free G ∧
      n^5 ≤ 67108864 * (#G.edgeFinset)^3 := by
  classical
  obtain ⟨p, hp, hsmall, hlarge⟩ := E571NormLower.exists_comparable_prime n hn
  let : Fact p.Prime := ⟨hp⟩
  let : Fintype (GaloisField p 2) := Fintype.ofFinite _
  let I := E571NormCore.normGraph (F := ZMod p) (L := GaloisField p 2)
  have hprime := E571NormCore.prime_quadratic_norm_graph p
  have hsize : 2 * (p^2 * (p-1)) ≤ n := by
    calc
      _ ≤ 2 * (p^2 * p) := by gcongr; exact Nat.sub_le _ _
      _ = 2 * p^3 := by ring
      _ ≤ n := hsmall
  have hcard : Fintype.card (E571NormCore.TaggedVertex (ZMod p) (GaloisField p 2)) ≤ n := by
    rw [hprime.2.2.1]
    exact hsize
  let e : E571NormCore.TaggedVertex (ZMod p) (GaloisField p 2) ↪ Fin n :=
    (Function.Embedding.nonempty_of_card_le (by simpa using hcard)).some
  let G : SimpleGraph (Fin n) := I.map e
  have hb : G.IsBipartite := hprime.1.map e
  have hfree : K33.Free G := E571SquareLower.free_map_of_no_isolated
    E571NormLower.K33_no_isolated hprime.2.1 e
  have hedges : Nat.card G.edgeSet = (p^2 * (p-1)) * (p^2-1) := by
    have hmap := SimpleGraph.card_edgeFinset_map e I
    have hcore := hprime.2.2.2
    simp only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] at hmap hcore
    exact hmap.trans hcore
  have hp2 : 2 ≤ p := hp.two_le
  have hpsq : 2 ≤ p^2 := by
    have hh : 2^2 ≤ p^2 := Nat.pow_le_pow_left hp2 2
    omega
  have hp_sub : p ≤ 2*(p-1) := by omega
  have hpsq_sub : p^2 ≤ 2*(p^2-1) := by omega
  have hp5 : p^5 ≤ 4 * Nat.card G.edgeSet := by
    rw [hedges]
    calc
      p^5 = p^2 * p * p^2 := by ring
      _ ≤ p^2 * (2*(p-1)) * (2*(p^2-1)) := by gcongr
      _ = 4 * ((p^2*(p-1))*(p^2-1)) := by ring
  refine ⟨G, hb, hfree, ?_⟩
  simp only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card]
  calc
    n^5 ≤ (16*p^3)^5 := Nat.pow_le_pow_left hlarge 5
    _ = 1048576 * (p^5)^3 := by ring
    _ ≤ 1048576 * (4 * Nat.card G.edgeSet)^3 := by gcongr
    _ = 67108864 * (Nat.card G.edgeSet)^3 := by ring

/-- One finite graph has at most 2^a labeled rooted embeddings for any fixed
    roots of the supplied balanced forest and still has Ω(n^(5/3)) edges. -/
theorem exists_dense_balanced_forest_witness {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) (hacyc : T.IsAcyclic) (U : Finset W)
    (hbal : E571Greedy.BalancedAtLeast T U 3) (n : ℕ) (hn : 16 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.IsBipartite ∧
      (∀ root : W → Fin n, (E571Rooted.rootedCopies T G U root).card ≤ 2^U.card) ∧
      n^5 ≤ 67108864 * (#G.edgeFinset)^3 := by
  obtain ⟨G, hb, hfree, hedges⟩ := exists_dense_K33_free_graph n hn
  refine ⟨G, hb, ?_, hedges⟩
  intro root
  exact E571Rooted.card_rootedCopies_le_of_completeBipartite_free T hacyc G 3 2
    hfree U hbal root

/-- Exact-exponent Bukh–Conlon lower witness for a balanced density-three
    rooted forest: it avoids the full power with 2^a + 1 copies, including all
    patterns of overlap. -/
theorem exists_dense_avoiding_rooted_power {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) (hacyc : T.IsAcyclic) (U : Finset W)
    (hbal : E571Greedy.BalancedAtLeast T U 3) (n : ℕ) (hn : 16 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.IsBipartite ∧
      ¬ E571Rooted.HasRootedPower T G U (2^U.card + 1) ∧
      n^5 ≤ 67108864 * (#G.edgeFinset)^3 := by
  obtain ⟨G, hb, hcopies, hedges⟩ := exists_dense_balanced_forest_witness T hacyc U hbal n hn
  exact ⟨G, hb, E571Rooted.no_rootedPower_of_card_bound T G U (2^U.card) hcopies, hedges⟩

/-- Direct Bukh–Conlon formulation for every balanced rooted tree with integer
    density exactly 3. `BalancedDensity` is the cross-multiplied condition
    |U|·e(S) ≥ e(T)·|S|; roots may be taken as the complement of U. -/
theorem balanced_density_three_tree_lower {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) (htree : T.IsTree) (U : Finset W) (hU : 0 < U.card)
    (hden : T.edgeFinset.card = 3 * U.card) (hbal : E571Greedy.BalancedDensity T U)
    (n : ℕ) (hn : 16 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.IsBipartite ∧
      ¬ E571Rooted.HasRootedPower T G U (2^U.card + 1) ∧
      n^5 ≤ 67108864 * (#G.edgeFinset)^3 :=
  exists_dense_avoiding_rooted_power T htree.isAcyclic U
    (E571Greedy.balancedAtLeast_of_integer_density T U 3 hU hden hbal) n hn

end E571RootedThreeLower
