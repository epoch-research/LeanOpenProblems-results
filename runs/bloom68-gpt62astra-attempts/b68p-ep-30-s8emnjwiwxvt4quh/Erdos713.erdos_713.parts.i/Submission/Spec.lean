import FormalConjecturesUtil
import Submission.E713.Counterexample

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
  classical
  intro law
  suffices ∀ (n : ℕ) (G : SimpleGraph (Fin n)), (E713.H ≃g G) → False by
    exact this _ _ (SimpleGraph.Iso.map (Fintype.equivFin E713.HV) E713.H)
  intro n G e
  have bip : G.IsBipartite := (SimpleGraph.colorable_congr e).mp E713.H_isBipartite
  have edges : 2 ≤ G.edgeFinset.card := E713.H_card_edges.trans_eq e.card_edgeFinset_eq
  obtain ⟨α, c, hα, hc, he⟩ := law n G bip edges
  apply E713.no_power_H
  refine ⟨α, c, hα, hc, ?_⟩
  simpa only [← SimpleGraph.extremalNumber_congr_right e] using he
