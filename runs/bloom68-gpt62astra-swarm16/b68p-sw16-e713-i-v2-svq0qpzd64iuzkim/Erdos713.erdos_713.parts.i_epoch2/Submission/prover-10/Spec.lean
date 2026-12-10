import FormalConjecturesUtil
import Submission.RichPrune14
import Submission.MarkChart7
import Submission.BookRound10
import Submission.RoundAt12
import Submission.TableSolved5

/-!
# Erdős Problem 713

*References:*
- [erdosproblems.com/713](https://www.erdosproblems.com/713)
- [Er67d] Erdős, P., *Some recent results on extremal problems in graph theory. {R}esults*. (1967),
  117--123 (English); pp. 124--130 (French).
- [ErSi70] Erdős, P. and Simonovits, M., *Some extremal problems in graph theory*. Combinatorial
  theory and its applications, I-III (Proc. Colloq., Balatonfüred, 1969) (1970), 377-390.
- [FrFu87] Frankl, P. and Füredi, Z., *Exact solution of some Turán-type problems*. J. Combin.
  Theory Ser. A (1987), 226--262.
- [FuGe21] Füredi, Zoltán and Gerbner, Dániel, *Hypergraphs without exponents*. J. Combin. Theory
  Ser. A (2021), Paper No. 105517, 9.
-/

open Filter SimpleGraph

namespace Erdos713

open scoped Classical in
/--
Is it true that, for every bipartite graph $G$, there exists some $\alpha\in [1,2)$ and $c>0$ such that $$\mathrm{ex}(n;G)\sim cn^\alpha?$$

The condition that $G$ have at least two edges excludes degenerate forbidden graphs whose
extremal number is eventually zero, for which the displayed asymptotic with $c>0$ is impossible.
-/
theorem erdos_713.parts.i : 
    ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
      ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
        Asymptotics.IsEquivalent atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => c * (n : ℝ) ^ α) := by
  sorry

end Erdos713

theorem Erdos713.erdos_713.parts.i.disproof : ¬ (type_of% @Erdos713.erdos_713.parts.i) := by
  exact Erdos713.Mark.no_power_of_prune_round_gap Erdos713.Mark.eventually_markNF_pruneAt
    (Erdos713.Mark.roundAt_of_ballStability BookRound10.ballStability
      (fun _ _ _ h ↦ Book713.IsBookFree.D_free h))
    (Erdos713.Mark.gap_of_tableRounding
      ⟨1/1000000000000000000, by norm_num, 1, Plane713.table_rounding_verified⟩)
