import Submission.Proof.UnbalancedCycle.Reduction
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Genuine unbalanced even-cycle bounds

For two named disjoint covering shores of the original finite carrier, with
actual undirected edges counted once, C6-freeness gives O((mN)^(2/3)+m+N),
and C8-freeness gives O(min(m,N)^(3/4) max(m,N)^(1/2)+m+N).
The absolute constant 256 works in both. Empty shores, empty carriers, and
isolates are included. Copies are ordinary globally injective graph copies.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open SimpleGraph Finset Fintype
namespace UnbalancedCycle
universe u
variable {V : Type u}
noncomputable section
open scoped Classical

/-- C6 bound on named covering shores. `IsBipartiteWith` includes disjointness
and requires every original edge to cross the shores. -/
theorem bipartite_c6free_edge_bound [Fintype V] (G : SimpleGraph V) (U W : Finset V)
    (hparts : G.IsBipartiteWith U W) (_hcover : U ∪ W = univ)
    (hfree : ¬ Nonempty (Copy (cycleGraph 6) G)) :
    (G.edgeFinset.card : ℝ) ≤
      256 * (((U.card : ℝ) * (W.card : ℝ)) ^ (2 / 3 : ℝ) + U.card + W.card) := by
  by_cases hs : G.edgeFinset.card ≤ 256 * (U.card + W.card)
  · have hs' : (G.edgeFinset.card : ℝ) ≤ 256 * ((U.card : ℝ) + W.card) := by exact_mod_cast hs
    have hpos : 0 ≤ ((U.card : ℝ) * (W.card : ℝ)) ^ (2 / 3 : ℝ) := by positivity
    linarith
  · have hpow : (G.edgeFinset.card : ℝ) ^ 3 ≤
        (256 : ℝ) ^ 3 * (U.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 := by
      exact_mod_cast c6free_dense_edges_cubic G U W hparts hfree (Nat.lt_of_not_ge hs)
    have hroot : (((U.card : ℝ) * (W.card : ℝ)) ^ (2 / 3 : ℝ)) ^ 3 =
        ((U.card : ℝ) * (W.card : ℝ)) ^ 2 := by
      rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (U.card : ℝ) * W.card) (2 / 3 : ℝ) 3]
      norm_num [Real.rpow_natCast]
    have he : (G.edgeFinset.card : ℝ) ≤
        256 * (((U.card : ℝ) * (W.card : ℝ)) ^ (2 / 3 : ℝ)) := by
      apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity)
      simpa only [mul_pow, hroot, mul_assoc] using hpow
    have hU : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
    have hW : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
    linarith

/-- Oriented C8 bound: the 3/4 exponent belongs to the root shore U. It is
valid for either orientation, with no relative shore-size assumption. -/
theorem bipartite_c8free_edge_bound_oriented [Fintype V] (G : SimpleGraph V) (U W : Finset V)
    (hparts : G.IsBipartiteWith U W) (_hcover : U ∪ W = univ)
    (hfree : ¬ Nonempty (Copy (cycleGraph 8) G)) :
    (G.edgeFinset.card : ℝ) ≤
      256 * ((U.card : ℝ) ^ (3 / 4 : ℝ) * (W.card : ℝ) ^ (1 / 2 : ℝ) + U.card + W.card) := by
  by_cases hs : G.edgeFinset.card ≤ 256 * (U.card + W.card)
  · have hs' : (G.edgeFinset.card : ℝ) ≤ 256 * ((U.card : ℝ) + W.card) := by exact_mod_cast hs
    have hpos : 0 ≤ (U.card : ℝ) ^ (3 / 4 : ℝ) * (W.card : ℝ) ^ (1 / 2 : ℝ) := by positivity
    linarith
  · have hpow : (G.edgeFinset.card : ℝ) ^ 4 ≤
        (256 : ℝ) ^ 4 * (U.card : ℝ) ^ 3 * (W.card : ℝ) ^ 2 := by
      exact_mod_cast c8free_dense_edges_fourth G U W hparts hfree (Nat.lt_of_not_ge hs)
    have hrootU : ((U.card : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (U.card : ℝ) ^ 3 := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _) (3 / 4 : ℝ) 4]
      norm_num [Real.rpow_natCast]
    have hrootW : ((W.card : ℝ) ^ (1 / 2 : ℝ)) ^ 4 = (W.card : ℝ) ^ 2 := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _) (1 / 2 : ℝ) 4]
      norm_num [Real.rpow_natCast]
    have he : (G.edgeFinset.card : ℝ) ≤
        256 * ((U.card : ℝ) ^ (3 / 4 : ℝ) * (W.card : ℝ) ^ (1 / 2 : ℝ)) := by
      apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by positivity)
      simpa only [mul_pow, hrootU, hrootW, mul_assoc] using hpow
    have hU : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
    have hW : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
    linarith

/-- **Unbalanced C8 bound** with the smaller shore carrying exponent 3/4.
All carriers and all shore sizes, including zero, are quantified here. -/
theorem bipartite_c8free_edge_bound [Fintype V] (G : SimpleGraph V) (U W : Finset V)
    (hparts : G.IsBipartiteWith U W) (hcover : U ∪ W = univ)
    (hfree : ¬ Nonempty (Copy (cycleGraph 8) G)) :
    (G.edgeFinset.card : ℝ) ≤
      256 * ((min U.card W.card : ℝ) ^ (3 / 4 : ℝ) *
        (max U.card W.card : ℝ) ^ (1 / 2 : ℝ) + U.card + W.card) := by
  by_cases h : U.card ≤ W.card
  · have hR : (U.card : ℝ) ≤ W.card := by exact_mod_cast h
    simpa only [min_eq_left hR, max_eq_right hR] using
      bipartite_c8free_edge_bound_oriented G U W hparts hcover hfree
  · have h' : W.card ≤ U.card := Nat.le_of_not_ge h
    have hcov : W ∪ U = univ := by simpa only [union_comm] using hcover
    have he := bipartite_c8free_edge_bound_oriented G W U hparts.symm hcov hfree
    have hR : (W.card : ℝ) ≤ U.card := by exact_mod_cast h'
    simpa only [min_eq_right hR, max_eq_left hR, add_comm, add_left_comm, add_assoc] using he

/-- Finite / `Nat.card` API: no Fintype or decidability choices in the type.
The edge count is the cardinality of the original unordered edge set. -/
theorem bipartite_c6free_edge_bound_finite [Finite V] (G : SimpleGraph V) (U W : Set V)
    (hparts : G.IsBipartiteWith U W) (hcover : U ∪ W = Set.univ)
    (hfree : ¬ Nonempty (Copy (cycleGraph 6) G)) :
    (Nat.card G.edgeSet : ℝ) ≤
      256 * (((Nat.card U : ℝ) * (Nat.card W : ℝ)) ^ (2 / 3 : ℝ) + Nat.card U + Nat.card W) := by
  let := Fintype.ofFinite V
  have hparts' : G.IsBipartiteWith U.toFinset W.toFinset := by simpa using hparts
  have hcover' : U.toFinset ∪ W.toFinset = univ := by
    apply Finset.coe_injective
    simpa only [coe_union, Set.coe_toFinset, coe_univ] using hcover
  have h := bipartite_c6free_edge_bound G U.toFinset W.toFinset hparts' hcover' hfree
  simpa only [SimpleGraph.edgeFinset_card, Set.toFinset_card, Nat.card_eq_fintype_card] using h

/-- Unbalanced C8, finite / `Nat.card` API, with original named disjoint
covering shores and ordinary globally injective forbidden copies. -/
theorem bipartite_c8free_edge_bound_finite [Finite V] (G : SimpleGraph V) (U W : Set V)
    (hparts : G.IsBipartiteWith U W) (hcover : U ∪ W = Set.univ)
    (hfree : ¬ Nonempty (Copy (cycleGraph 8) G)) :
    (Nat.card G.edgeSet : ℝ) ≤
      256 * ((min (Nat.card U) (Nat.card W) : ℝ) ^ (3 / 4 : ℝ) *
        (max (Nat.card U) (Nat.card W) : ℝ) ^ (1 / 2 : ℝ) + Nat.card U + Nat.card W) := by
  let := Fintype.ofFinite V
  have hparts' : G.IsBipartiteWith U.toFinset W.toFinset := by simpa using hparts
  have hcover' : U.toFinset ∪ W.toFinset = univ := by
    apply Finset.coe_injective
    simpa only [coe_union, Set.coe_toFinset, coe_univ] using hcover
  have h := bipartite_c8free_edge_bound G U.toFinset W.toFinset hparts' hcover' hfree
  simpa only [SimpleGraph.edgeFinset_card, Set.toFinset_card, Nat.card_eq_fintype_card] using h

/-- Strict excess produces an ordinary injective six-cycle. -/
theorem copy6_of_many_bipartite_edges [Finite V] (G : SimpleGraph V) (U W : Set V)
    (hparts : G.IsBipartiteWith U W) (hcover : U ∪ W = Set.univ)
    (hlarge : 256 * (((Nat.card U : ℝ) * (Nat.card W : ℝ)) ^ (2 / 3 : ℝ) +
      Nat.card U + Nat.card W) < (Nat.card G.edgeSet : ℝ)) :
    Nonempty (Copy (cycleGraph 6) G) := by
  by_contra hfree
  exact (not_lt_of_ge (bipartite_c6free_edge_bound_finite G U W hparts hcover hfree)) hlarge

/-- Strict excess produces an ordinary injective eight-cycle. -/
theorem copy8_of_many_bipartite_edges [Finite V] (G : SimpleGraph V) (U W : Set V)
    (hparts : G.IsBipartiteWith U W) (hcover : U ∪ W = Set.univ)
    (hlarge : 256 * ((min (Nat.card U) (Nat.card W) : ℝ) ^ (3 / 4 : ℝ) *
      (max (Nat.card U) (Nat.card W) : ℝ) ^ (1 / 2 : ℝ) + Nat.card U + Nat.card W) <
      (Nat.card G.edgeSet : ℝ)) : Nonempty (Copy (cycleGraph 8) G) := by
  by_contra hfree
  exact (not_lt_of_ge (bipartite_c8free_edge_bound_finite G U W hparts hcover hfree)) hlarge

end
end UnbalancedCycle
