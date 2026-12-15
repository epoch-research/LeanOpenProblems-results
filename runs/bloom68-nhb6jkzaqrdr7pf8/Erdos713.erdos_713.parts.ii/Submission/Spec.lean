import FormalConjecturesUtil
import Submission.Basic
import Submission.Peeling
import Submission.ScaleSelection
import Submission.AmpleKernel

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
Must $\alpha$ be rational?

The same nondegeneracy condition on $G$ is used as in part (i). Rationality means that the real
number $\alpha$ lies in the image of the canonical embedding $\mathbb{Q}\to\mathbb{R}$.
-/
theorem erdos_713.parts.ii : 
    ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
      ∀ α c : ℝ, α ∈ Set.Ico 1 2 → 0 < c →
        Asymptotics.IsEquivalent atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => c * (n : ℝ) ^ α) →
        α ∈ Set.range ((↑) : ℚ → ℝ) := by
  intro q G h_bip h_edges α c hα hc h_equiv
  rcases two_core_dichotomy_of_isEquivalent h_bip hα hc h_equiv with
    h_rat | ⟨hα1, hα2, G_core, _, h_le, h_core_bip, h_core_edges, h_core_deg, h_core_equiv⟩
  · exact h_rat
  · have h_core_pos : 0 < G_core.edgeFinset.card := lt_of_lt_of_le (by decide : 0 < 2) h_core_edges
    obtain ⟨c₁, c₂, η₀, N₁, hc₁, hc₂, hη₀, h_good_scale⟩ :=
      exists_good_scale_extremal_graph h_core_pos hα1 hα2 hc h_core_equiv
    sorry

end Erdos713

theorem Erdos713.erdos_713.parts.ii.disproof : ¬ (type_of% @Erdos713.erdos_713.parts.ii) := sorry
