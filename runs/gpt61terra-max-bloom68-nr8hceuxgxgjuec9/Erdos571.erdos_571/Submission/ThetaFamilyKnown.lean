import Submission.ThetaFamilyCycle
import Submission.ThetaFamilyTwo
import Submission.ThetaFamilyThreeUpper
import Submission.WengerLower
import Submission.WengerPentagonLower

/-!
# Exact theta exponents for lengths two and three; lower bounds for five

The generic balanced-tree construction gives the lower bound for all
sufficiently many paths, for every length.  In lengths 2, 3, and 5 the
independently checked dense even-cycle constructions give the matching
lower bound for every `p ≥ 2`.  The new light-path upper bound gives an
exact exponent for every `θ_{3,p}` with `p ≥ 2`.  No `k=5` upper bound is
claimed here.
-/

open SimpleGraph Filter Asymptotics
open scoped Classical

namespace E571ThetaFamily

/-- The six-cycle construction gives the theta lower bound for every
`p ≥ 2`, rather than only for sufficiently large `p`. -/
theorem theta_three_lower_all_p (p : ℕ) (hp : 2 ≤ p) :
    (fun n : ℕ => (n : ℝ)^((4 : ℝ)/3)) =O[atTop]
      (fun n : ℕ => (SimpleGraph.extremalNumber n (thetaFin 3 (by decide) p) : ℝ)) := by
  have hc : (fun n : ℕ => (n : ℝ)^(1+1/(3 : ℝ))) =O[atTop]
      (fun n : ℕ => (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2*3)) : ℝ)) := by
    norm_num
    exact E571WengerLower.rpow_four_thirds_isBigO
  have h := theta_lower_from_cycle 3 (by decide) p hp hc
  norm_num at h ⊢
  exact h

/-- The exact single-graph exponent `4/3` holds for every `θ_{3,p}` with
`p ≥ 2`, not merely for an existentially large number of paths. -/
theorem theta_three_exact_all_p (p : ℕ) (hp : 2 ≤ p) :
    (thetaFin 3 (by decide) p).IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n (thetaFin 3 (by decide) p) : ℝ))
        (fun n : ℕ => (n : ℝ)^((1+1/(3 : ℚ) : ℚ) : ℝ)) := by
  refine ⟨thetaFin_bipartite 3 (by decide) p, ?_, ?_⟩
  · norm_num
    exact E571ThetaFamilyThreeUpper.theta_three_upper p (by omega)
  · norm_num
    exact theta_three_lower_all_p p hp

/-- The checked `C₁₀` construction also gives the `6/5` lower bound for
every `θ_{5,p}`; the matching upper is proved separately in
`ThetaFamilySharpUpper`. -/
theorem theta_five_lower_all_p (p : ℕ) (hp : 2 ≤ p) :
    (fun n : ℕ => (n : ℝ)^((6 : ℝ)/5)) =O[atTop]
      (fun n : ℕ => (SimpleGraph.extremalNumber n (thetaFin 5 (by decide) p) : ℝ)) := by
  have hc : (fun n : ℕ => (n : ℝ)^(1+1/(5 : ℝ))) =O[atTop]
      (fun n : ℕ => (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2*5)) : ℝ)) := by
    norm_num
    exact E571WengerPentagonLower.rpow_six_fifths_isBigO
  have h := theta_lower_from_cycle 5 (by decide) p hp hc
  norm_num at h ⊢
  exact h

/-- Explicit dense bipartite witnesses for all three-edge theta graphs with
at least two paths, with the threshold `n ≥ 16` independent of `p`. -/
theorem dense_theta_three_all_p (p : ℕ) (hp : 2 ≤ p) (n : ℕ) (hn : 16 ≤ n) :
    ∃ H : SimpleGraph (Fin n), H.IsBipartite ∧ (thetaFin 3 (by decide) p).Free H ∧
      n^4 ≤ 65536 * H.edgeFinset.card^3 := by
  obtain ⟨H, hbip, _, hfree, hedges⟩ := E571WengerLower.exists_dense_girth_eight_graph n hn
  refine ⟨H, hbip, ?_, hedges⟩
  intro hc
  exact hfree ((cycle_contained_thetaFin 3 (by decide) p hp).trans hc)

/-- Explicit dense bipartite witnesses for every five-edge theta graph with
at least two paths, with the threshold `n ≥ 64` independent of `p`. -/
theorem dense_theta_five_all_p (p : ℕ) (hp : 2 ≤ p) (n : ℕ) (hn : 64 ≤ n) :
    ∃ H : SimpleGraph (Fin n), H.IsBipartite ∧ (thetaFin 5 (by decide) p).Free H ∧
      n^6 ≤ 1099511627776 * H.edgeFinset.card^5 := by
  obtain ⟨H, hbip, hfree, hedges⟩ := E571WengerPentagonLower.exists_dense_decagon_free_graph n hn
  refine ⟨H, hbip, ?_, hedges⟩
  intro hc
  exact hfree ((cycle_contained_thetaFin 5 (by decide) p hp).trans hc)

end E571ThetaFamily
