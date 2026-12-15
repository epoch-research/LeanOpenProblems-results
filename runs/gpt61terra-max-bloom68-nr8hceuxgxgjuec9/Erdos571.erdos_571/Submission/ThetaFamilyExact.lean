import Submission.ThetaFamilySharpUpper
import Submission.ThetaFamilyKnown

/-!
# Exact single-graph exponents `1 + 1/k`

The general balanced-rooted-tree construction supplies a fixed lower-bound
witness for each `k`, and the all-length theta upper bound supplies the
matching upper estimate for that same single graph.  All copy-count
thresholds are fixed before the host order varies.
-/

open SimpleGraph Filter Asymptotics

namespace E571ThetaFamily

/-- For every `k ≥ 2`, every sufficiently large fixed `p` gives a single
bipartite theta graph whose extremal number has exponent `1+1/k`. -/
theorem theta_exact_all_large_p (k : ℕ) (hk : 2 ≤ k) :
    ∃ P : ℕ, 2 ≤ P ∧ ∀ p ≥ P,
      (thetaFin k hk p).IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n (thetaFin k hk p) : ℝ))
        (fun n : ℕ => (n : ℝ)^((1 + 1/(k : ℚ) : ℚ) : ℝ)) := by
  obtain ⟨P, hP, hlower⟩ := rpow_lower_all_large_p k hk
  refine ⟨P, hP, ?_⟩
  intro p hp
  obtain ⟨hbip, hlow⟩ := hlower p hp
  have hupper := E571ThetaFamilySharpUpper.theta_upper k hk p (by omega)
  have hcast : ((1 + 1/(k : ℚ) : ℚ) : ℝ) = 1 + 1/(k : ℝ) := by
    push_cast
    rfl
  refine ⟨hbip, ?_⟩
  rw [hcast]
  exact ⟨hupper, hlow⟩

/-- The exact single-graph clause of Erdős 571 holds at every exponent
`1+1/k`, `k ≥ 2`.  The witness is an explicit endpoint-rooted path power. -/
theorem exists_graph_exponent_one_add_inv (k : ℕ) (hk : 2 ≤ k) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ)^((1 + 1/(k : ℚ) : ℚ) : ℝ)) := by
  obtain ⟨P, hP, hexact⟩ := theta_exact_all_large_p k hk
  exact ⟨2 + P*(k-1), thetaFin k hk P, hexact P le_rfl⟩

/-- The same statement with an arbitrary rational exponent constrained to
be one of the reciprocal-integer cases. -/
theorem exists_graph_for_reciprocal_exponent (α : ℚ)
    (hα : ∃ k : ℕ, 2 ≤ k ∧ α = 1 + 1/(k : ℚ)) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ)^(α : ℝ)) := by
  obtain ⟨k, hk, rfl⟩ := hα
  exact exists_graph_exponent_one_add_inv k hk

/-- The known ten-cycle construction upgrades the general sufficiently-large
copy count to every `p ≥ 2` at `k=5`. -/
theorem theta_five_exact_all_p (p : ℕ) (hp : 2 ≤ p) :
    (thetaFin 5 (by decide) p).IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n (thetaFin 5 (by decide) p) : ℝ))
        (fun n : ℕ => (n : ℝ)^((1 + 1/(5 : ℚ) : ℚ) : ℝ)) := by
  refine ⟨thetaFin_bipartite 5 (by decide) p, ?_, ?_⟩
  · have h := E571ThetaFamilySharpUpper.theta_upper 5 (by decide) p (by omega)
    norm_num at h ⊢
    exact h
  · norm_num
    exact theta_five_lower_all_p p hp

end E571ThetaFamily
