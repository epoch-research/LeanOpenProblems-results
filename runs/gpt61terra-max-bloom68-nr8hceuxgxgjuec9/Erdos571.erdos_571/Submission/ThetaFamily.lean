import Submission.ThetaFamilyKnown
import Submission.ThetaFamilyEdge
import Submission.ThetaFamilySubpaths
import Submission.ThetaFamilyCoarseUpper
import Submission.ThetaFamilyApexUpper
import Submission.ThetaFamilySpider
import Submission.ThetaFamilyExact

/-!
# Single-graph theta-family exponents

This module gathers the explicit theta graphs, the balanced-tree lower
bound, and the proved sharp upper bound for every length `k ≥ 2`.  Thus
`exists_graph_exponent_one_add_inv` gives the requested exact single-graph
cases.  The separate, weaker upper bounds and the elementary proofs for
lengths two and three remain available as reusable results.
-/

open SimpleGraph Filter Asymptotics

namespace E571ThetaFamily

/-- For every number of threads `p ≥ 2`, the two-edge theta graph itself
witnesses the Erdős 571 single-graph clause at exponent `1 + 1/2`. -/
theorem exists_graph_exponent_two (p : ℕ) (hp : 2 ≤ p) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ)^((1 + 1/(2 : ℚ) : ℚ) : ℝ)) :=
  ⟨2 + p*(2-1), thetaFin 2 (by decide) p, theta_two_exact_all_p p hp⟩

/-- For every number of threads `p ≥ 2`, the three-edge theta graph itself
witnesses the Erdős 571 single-graph clause at exponent `1 + 1/3`. -/
theorem exists_graph_exponent_three (p : ℕ) (hp : 2 ≤ p) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ)^((1 + 1/(3 : ℚ) : ℚ) : ℝ)) :=
  ⟨2 + p*(3-1), thetaFin 3 (by decide) p, theta_three_exact_all_p p hp⟩

/-- A specialized exact single-graph clause for lengths two and three;
these particular witnesses work for every `p ≥ 2`. -/
theorem exists_graph_exponent_two_or_three (k : ℕ) (hk : k = 2 ∨ k = 3) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ)^((1 + 1/(k : ℚ) : ℚ) : ℝ)) := by
  rcases hk with rfl | rfl
  · exact exists_graph_exponent_two 2 (by decide)
  · exact exists_graph_exponent_three 2 (by decide)

/-- At every length and for all sufficiently large fixed thread counts,
the single theta graph has the desired lower bound and an unconditional
`O(n^(3/2))` upper bound.  The two exponents coincide only at `k=2`. -/
theorem all_large_p_two_sided_bounds (k : ℕ) (hk : 2 ≤ k) :
    ∃ P : ℕ, 2 ≤ P ∧ ∀ p ≥ P,
      (thetaFin k hk p).IsBipartite ∧
      (fun n : ℕ => (n : ℝ)^(1 + 1/(k : ℝ))) =O[atTop]
        (fun n : ℕ => (SimpleGraph.extremalNumber n (thetaFin k hk p) : ℝ)) ∧
      (fun n : ℕ => (SimpleGraph.extremalNumber n (thetaFin k hk p) : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ)^((3 : ℝ)/2)) := by
  obtain ⟨P, hP, hlower⟩ := rpow_lower_all_large_p k hk
  refine ⟨P, hP, ?_⟩
  intro p hp
  obtain ⟨hbip, hlow⟩ := hlower p hp
  exact ⟨hbip, hlow, E571ThetaFamilyApex.theta_upper_three_halves k hk p⟩

/-- At every length, the lower bound relates exactness to the sharp upper
bound.  Both sides of this equivalence are now proved in `ThetaFamilyExact`
and `ThetaFamilySharpUpper`, respectively. -/
theorem all_large_p_exact_iff_upper (k : ℕ) (hk : 2 ≤ k) :
    ∃ P : ℕ, 2 ≤ P ∧ ∀ p ≥ P,
      (thetaFin k hk p).IsBipartite ∧
      (Asymptotics.IsTheta atTop
          (fun n : ℕ => (SimpleGraph.extremalNumber n (thetaFin k hk p) : ℝ))
          (fun n : ℕ => (n : ℝ)^((1 + 1/(k : ℚ) : ℚ) : ℝ)) ↔
       (fun n : ℕ => (SimpleGraph.extremalNumber n (thetaFin k hk p) : ℝ)) =O[atTop]
          (fun n : ℕ => (n : ℝ)^((1 + 1/(k : ℚ) : ℚ) : ℝ))) := by
  obtain ⟨P, hP, hlower⟩ := rpow_lower_all_large_p k hk
  refine ⟨P, hP, ?_⟩
  intro p hp
  obtain ⟨hbip, hlow⟩ := hlower p hp
  refine ⟨hbip, ?_⟩
  have hcast : ((1 + 1/(k : ℚ) : ℚ) : ℝ) = 1 + 1/(k : ℝ) := by push_cast; rfl
  rw [hcast]
  exact ⟨fun h => h.1, fun h => ⟨h, hlow⟩⟩

end E571ThetaFamily
