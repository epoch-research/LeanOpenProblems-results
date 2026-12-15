import FormalConjecturesUtil
import Submission.LargeAlpha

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
  intro V _ G hdense hcf
  by_cases hα : 5 * indepNum G ≥ 2 * Fintype.card V
  · rcases exists_induced_set_of_five_mul_indepNum_ge_two G hcf hα with ⟨V', hcard, hedge⟩
    exact not_lt_of_ge hedge (hdense V' hcard)
  · sorry

end Erdos128

theorem Erdos128.erdos_128.disproof : ¬ (type_of% @Erdos128.erdos_128) := sorry
