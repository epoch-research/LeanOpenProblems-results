import FormalConjecturesUtil
import Submission.BipartiteCut
import Submission.DegreeMoments

/-!
# Erdős Problem 23

*References:*
* [erdosproblems.com/23](https://www.erdosproblems.com/23)
* [OEIS A389646](https://oeis.org/A389646)
* [Balogh-Clemen-Lidicky, Max Cuts in Triangle-free Graphs](https://arxiv.org/abs/2103.14179)
* [McKay, Extremal graphs for bipartization of triangle-free graphs](https://users.cecs.anu.edu.au/~bdm/data/graphs.html)
-/

open SimpleGraph BigOperators

namespace Erdos23

/--
The blow-up of the 5-cycle $C_5$: replace each vertex of $C_5$ with an independent set of $n$
vertices, and connect two vertices iff their corresponding vertices in $C_5$ are adjacent.
The vertex set is $\mathbb{Z}/5\mathbb{Z} \times \{0, \ldots, n-1\}$, where $(i, a)$ and $(j, b)$
are adjacent iff $j = i + 1$ or $i = j + 1$ in $\mathbb{Z}/5\mathbb{Z}$.
-/
def blowupC5 (n : ℕ) : SimpleGraph (ZMod 5 × Fin n) :=
  SimpleGraph.fromRel fun (i, _) (j, _) => i + 1 = j ∨ j + 1 = i

open scoped Classical in
/--
Can every triangle-free graph on $5n$ vertices be made bipartite by deleting at most $n^2$ edges?
-/
theorem erdos_23 : 
    ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = 5 * n →
      ∀ (G : SimpleGraph V), G.CliqueFree 3 →
        ∃ (H : SimpleGraph V),
          H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ n^2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ hcard G hcf
    rw [exists_bipartite_le_iff_exists_cut]
    by_cases hn : n ≤ 1
    · exact exists_cut_le_sq_of_le_one G hcard hcf hn
    · by_cases hm_low : G.edgeFinset.card ≤ 2 * n ^ 2
      · exact exists_cut_le_sq_of_le_two_mul_sq G hm_low
      · refine exists_cut_le_sq_of_certificates G hcard hcf ?_
        sorry

-- TODO: add the remaining variants/statements/comments

end Erdos23

theorem Erdos23.erdos_23.disproof : ¬ (type_of% @Erdos23.erdos_23) := sorry
