/-
Portions Copyright (c) 2022 Yaël Dillies, Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in Mathlib's LICENSE.
See the module docstring for the exact Mathlib source and the generalizations.
-/
import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Bad vertices against a large candidate set

The three elementary edge-average arguments below adapt the private
`badVertices` lemmas in Mathlib's `Triangle/Counting.lean` (Yaël Dillies,
Bhavik Mehta, Apache 2.0), at commit
`0df444a360eaa60ab8c11dca51a86af692955474`.
The essential extension is that the target is an arbitrary large subset of
an original regular cluster; regularity is always that of the ORIGINAL pair.
-/
set_option maxHeartbeats 0

open Finset
namespace SimpleGraph
namespace CliqueCounting

variable {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]
  {ε : ℝ} {s t w : Finset α}

/-- Vertices of the original cluster `s` with too few neighbors in a candidate
subset `w` of the original cluster `t`. -/
noncomputable def badVertices (ε : ℝ) (s t w : Finset α) : Finset α :=
  {x ∈ s | #{y ∈ w | G.Adj x y} < (G.edgeDensity s t - ε) * #w}

lemma card_interedges_badVertices_le :
    #(Rel.interedges G.Adj (badVertices G ε s t w) w) ≤
      #(badVertices G ε s t w) * #w * (G.edgeDensity s t - ε) := by
  classical
  refine (Nat.cast_le.2 <| (card_le_card <| subset_of_eq (Rel.interedges_eq_biUnion _)).trans
    card_biUnion_le).trans ?_
  simp_rw [Nat.cast_sum, card_map, ← nsmul_eq_mul, smul_mul_assoc, mul_comm (#w : ℝ)]
  exact sum_le_card_nsmul _ _ _ fun x hx ↦ (mem_filter.1 hx).2.le

lemma edgeDensity_badVertices_le (hd : ε ≤ G.edgeDensity s t) :
    G.edgeDensity (badVertices G ε s t w) w ≤ G.edgeDensity s t - ε := by
  rw [edgeDensity_def]
  push_cast
  refine div_le_of_le_mul₀ (by positivity) (sub_nonneg_of_le hd) ?_
  rw [mul_comm]
  exact card_interedges_badVertices_le G

/-- At most `ε |s|` vertices are bad against any `ε`-large candidate subset of
`t`. No regularity of the candidate subsets is assumed. -/
lemma card_badVertices_le (hd : ε ≤ G.edgeDensity s t)
    (hst : G.IsUniform ε s t) (hwt : w ⊆ t) (hw : #t * ε ≤ #w) :
    #(badVertices G ε s t w) ≤ #s * ε := by
  classical
  by_contra! h
  have hreg := hst (filter_subset _ _) hwt h.le hw
  change |(G.edgeDensity (badVertices G ε s t w) w : ℝ) - G.edgeDensity s t| < ε at hreg
  rw [abs_sub_lt_iff] at hreg
  linarith [edgeDensity_badVertices_le G hd (w := w)]

end CliqueCounting
end SimpleGraph
