import FormalConjecturesUtil
import Submission.Basic
import Submission.Razborov43
import Submission.Decomposition
import Submission.RegimeIII

/-!
# Erdős Problem 128

*Reference:* [erdosproblems.com/128](https://www.erdosproblems.com/128)
-/

variable {V : Type*} {G : SimpleGraph V} [Fintype V]

namespace Erdos128

/--
Let G be a graph with n vertices such that every induced subgraph on ≥ $n/2$
vertices has more than $n^2/50$ edges. Must G contain a triangle?
-/
theorem erdos_128 :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
        50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) → ¬ G.CliqueFree 3 := by
  intro V _ G h_dense hG
  classical
  obtain ⟨A, _, hA_indep, hA_max_univ⟩ := exists_max_indep_subset G Finset.univ
  have hA_max : ∀ J : Finset V, IsIndepFinset G J → J.card ≤ A.card :=
    fun J hJ => hA_max_univ J (Finset.subset_univ J) hJ
  have h_exists :
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
    by_cases h_small : 25 * A.card ≤ 4 * Fintype.card V
    · exact regime_small_alpha G hG A hA_max h_small
    · by_cases h_two_fifths : 2 * Fintype.card V ≤ 5 * A.card
      · exact regime_two_fifths_alpha G hG A hA_indep hA_max h_two_fifths
      · exact regime_mid_alpha G hG A hA_indep hA_max
          (not_le.mp h_small) (not_le.mp h_two_fifths)
  obtain ⟨V', hV'_card, hV'_edges⟩ := h_exists
  have h_gt := h_dense V' hV'_card
  omega

end Erdos128

theorem Erdos128.erdos_128.disproof : ¬ (type_of% @Erdos128.erdos_128) := sorry
