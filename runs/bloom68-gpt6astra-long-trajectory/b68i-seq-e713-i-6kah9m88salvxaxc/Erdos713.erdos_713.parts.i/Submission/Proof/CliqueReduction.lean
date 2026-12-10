/-
Portions Copyright (c) 2022 Yaël Dillies, Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in Mathlib's LICENSE.
See the module docstring for the exact Mathlib source and the generalizations.
-/
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Actual uniform, low-density edge deletion

Adapted from `SimpleGraph.unreduced_edges_subset` in `Regularity/Uniform.lean`
and `regularityReduced_edges_card_aux` in `Triangle/Removal.lean`, by Yaël
Dillies and Bhavik Mehta (Apache 2.0), pinned Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`.
The regularity parameter is now independent of the density cutoff. The original
three charge estimates are reused, not postulated. The reduced graph has the
same vertex type as the original graph.
-/
set_option maxHeartbeats 0

open Finset Fintype
namespace SimpleGraph
namespace CliqueRemoval

variable {α : Type*} [DecidableEq α] [Fintype α] {G : SimpleGraph α}
  [DecidableRel G.Adj] {P : Finpartition (univ : Finset α)} {ε ρ d : ℝ}

/-- Every deleted oriented edge is charged to a nonuniform pair, a diagonal
part, or a sparse pair, for independent regularity and density parameters. -/
lemma unreduced_edges_subset_general :
    (univ ×ˢ univ).filter (fun (x, y) => G.Adj x y ∧ ¬(G.regularityReduced P ρ d).Adj x y) ⊆
      (P.nonUniforms G ρ).biUnion (fun (U, V) => U ×ˢ V) ∪ P.parts.biUnion offDiag ∪
        (P.sparsePairs G d).biUnion fun (U, V) => G.interedges U V := by
  rintro ⟨x, y⟩
  simp only [mem_filter, regularityReduced_adj, not_and, not_exists,
    not_le, mem_biUnion, mem_union, mem_product, Prod.exists, mem_offDiag, and_imp,
    or_assoc, and_assoc, P.mk_mem_nonUniforms, Finpartition.mk_mem_sparsePairs, mem_interedges_iff]
  intro hx hy h h'
  replace h' := h' h
  obtain ⟨U, hU, hx⟩ := P.exists_mem hx
  obtain ⟨V, hV, hy⟩ := P.exists_mem hy
  obtain rfl | hUV := eq_or_ne U V
  · exact Or.inr (Or.inl ⟨U, hU, hx, hy, G.ne_of_adj h⟩)
  by_cases h₂ : G.IsUniform ρ U V
  · exact Or.inr <| Or.inr ⟨U, V, hU, hV, hUV, h' _ hU _ hV hx hy hUV h₂, hx, hy, h⟩
  · exact Or.inl ⟨U, V, hU, hV, hUV, h₂, hx, hy⟩

/-- The deletion cost is small even when the regularity parameter must be much
smaller than the density cutoff (as is necessary for general cliques). -/
lemma regularityReduced_edges_card_lt [Nonempty α] (hε : 0 < ε)
    (hρ : 0 < ρ) (hρε : ρ ≤ ε / 8) (hP : P.IsEquipartition)
    (hPρ : P.IsUniform G ρ) (hP' : 4 / ε ≤ #P.parts) :
    (#G.edgeFinset - #(G.regularityReduced P ρ (ε / 4)).edgeFinset : ℝ)
      < ε * (card α : ℝ) ^ 2 := by
  let A := (P.nonUniforms G ρ).biUnion fun (U, V) => U ×ˢ V
  let B := P.parts.biUnion offDiag
  let C := (P.sparsePairs G (ε / 4)).biUnion fun (U, V) => G.interedges U V
  have hcost : 2 * (#G.edgeFinset - #(G.regularityReduced P ρ (ε / 4)).edgeFinset : ℝ)
      < 2 * ε * (card α : ℝ) ^ 2 := by
    calc
      _ = (#((univ ×ˢ univ).filter fun (x, y) =>
            G.Adj x y ∧ ¬(G.regularityReduced P ρ (ε / 4)).Adj x y) : ℝ) := by
        rw [univ_product_univ, mul_sub, filter_and_not, cast_card_sdiff]
        · norm_cast
          rw [two_mul_card_edgeFinset, two_mul_card_edgeFinset]
        · gcongr with xy _
          exact fun hxy => regularityReduced_le hxy
      _ ≤ #(A ∪ B ∪ C) := by gcongr; exact unreduced_edges_subset_general
      _ ≤ #(A ∪ B) + #C := mod_cast (card_union_le _ _)
      _ ≤ #A + #B + #C := by gcongr; exact mod_cast card_union_le _ _
      _ < 4 * ρ * card α ^ 2 + _ + _ := by
        gcongr
        exact hP.sum_nonUniforms_lt univ_nonempty hρ hPρ
      _ ≤ 4 * (ε / 8) * card α ^ 2 + ε / 2 * card α ^ 2 +
          4 * (ε / 4) * card α ^ 2 := by
        gcongr
        · exact hP.card_biUnion_offDiag_le hε hP'
        · exact hP.card_interedges_sparsePairs_le (G := G) (ε := ε / 4) (by positivity)
      _ = _ := by ring
  linarith

end CliqueRemoval
end SimpleGraph
