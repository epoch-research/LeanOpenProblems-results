import Submission.CombinedFamiliesArithmetic
import Submission.Square
import Submission.FourThirds
import Submission.FiveThirds

/-!
# Merging small explicit witnesses

The main construction gives every exponent in the gap-congruence class,
but the threshold for a path power need not be numerically explicit.  At
several particular exponents, independent finite constructions give
witnesses of order at most ten.  These finite cases do not enlarge the
arithmetic class; the endpoint `1` is already merged separately.
-/

open SimpleGraph Filter Asymptotics

namespace E571CombinedFamilies

/-- Exponents with independently verified small finite witnesses. -/
def SmallKnown (α : ℚ) : Prop :=
  α = 1 ∨ α = 3/2 ∨ α = 4/3 ∨ α = 5/3 ∨ α = 6/5

/-- For these five exponents one can choose a forbidden graph of order at
most ten: respectively the three-vertex star, the four-cycle, the
six-cycle, `K₃,₃`, and the two-fold five-edge theta graph. -/
theorem small_known_explicit (α : ℚ) (h : SmallKnown α) :
    ∃ q : ℕ, q ≤ 10 ∧ ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  rcases h with h | h | h | h | h
  · subst α
    refine ⟨3, by decide, LinearWitness.H, LinearWitness.H_bipartite, ?_⟩
    simpa using LinearWitness.linear_theta
  · subst α
    refine ⟨4, by decide, cycleGraph 4, E571Square.bipartite, ?_⟩
    norm_num
    exact E571Square.theta
  · subst α
    refine ⟨6, by decide, cycleGraph 6, E571FourThirds.bipartite, ?_⟩
    norm_num
    exact E571FourThirds.theta
  · subst α
    refine ⟨6, by decide, E571FiveThirds.K33Fin6, E571FiveThirds.K33Fin6_bipartite, ?_⟩
    norm_num
    exact E571FiveThirds.theta
  · subst α
    have htheta := E571ThetaFamily.theta_five_exact_all_p 2 (by decide)
    refine ⟨10, by decide, E571ThetaFamily.thetaFin 5 (by decide) 2, htheta.1, ?_⟩
    norm_num at htheta ⊢
    exact htheta.2

/-- These explicit cases all satisfy the reduced-gap congruence. -/
theorem small_known_gap_congruent (α : ℚ) (h : SmallKnown α) : GapCongruent α := by
  rcases h with h | h | h | h | h <;> subst α <;> norm_num [GapCongruent]

/-- Merging the explicit finite cases adds no new exponent outside the
previously characterized congruence class, although it improves the
witness size at the displayed special values. -/
theorem explicit_or_family_iff_gap_congruence (α : ℚ)
    (hlo : 1 ≤ α) (hhi : α < 2) :
    (SmallKnown α ∨ InFamily α) ↔ GapCongruent α := by
  constructor
  · rintro (h | h)
    · exact small_known_gap_congruent α h
    · exact (family_or_endpoint_iff_gap_congruence α hlo hhi).1 (Or.inr h)
  · intro h
    rcases (family_or_endpoint_iff_gap_congruence α hlo hhi).2 h with heq | hf
    · exact Or.inl (Or.inl heq)
    · exact Or.inr hf

/-- A single theorem for the complete congruence class, choosing a graph
on at most ten vertices when one of the known small cases applies. -/
theorem realize_class_with_small_witnesses (α : ℚ) (hlo : 1 ≤ α) (hhi : α < 2)
    (hcong : GapCongruent α) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) ∧
      (SmallKnown α → q ≤ 10) := by
  by_cases hsmall : SmallKnown α
  · obtain ⟨q, hq, G, hbip, htheta⟩ := small_known_explicit α hsmall
    exact ⟨q, G, hbip, htheta, fun _ => hq⟩
  · obtain ⟨q, G, hbip, htheta⟩ :=
      realize_gap_congruence_on_spec_range α hlo hhi hcong
    exact ⟨q, G, hbip, htheta, fun h => (hsmall h).elim⟩

end E571CombinedFamilies
