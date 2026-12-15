import Submission.CombinedFamiliesExplicit

/-!
# Combined-family regression and axiom audit

These examples exercise the endpoints of the natural parameter ranges,
the zero-densification case, positive densification, exact graph sizes,
the modulus-one case, and an exponent outside this construction.  Axiom
reports below include the transitive dependencies of the main results.
The specification file is not imported.
-/

open SimpleGraph Filter Asymptotics
open E571ThetaFamily E571CombinedFamilies

-- `a=1`, `t=1`: the complete-bipartite branch.
example : ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
    Asymptotics.IsTheta atTop
      (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
      (fun n : ℕ => (n : ℝ)^(((3 : ℚ)/2 : ℚ) : ℝ)) := by
  have h := family 1 1 (by decide) (by decide)
  norm_num at h ⊢
  exact h

-- `a=2`, `t=1`: a three-edge theta, with zero densifications.
example : ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
    Asymptotics.IsTheta atTop
      (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
      (fun n : ℕ => (n : ℝ)^(((4 : ℚ)/3 : ℚ) : ℝ)) := by
  have h := family 2 1 (by decide) (by decide)
  norm_num at h ⊢
  exact h

-- `a=2`, `t=2`: exactly one densification, exponent 8/5.
example : ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
    Asymptotics.IsTheta atTop
      (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
      (fun n : ℕ => (n : ℝ)^(((8 : ℚ)/5 : ℚ) : ℝ)) := by
  have h := family 2 2 (by decide) (by decide)
  norm_num at h ⊢
  exact h

-- A larger interior and two densifications, exercising the natural casts.
example : ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
    Asymptotics.IsTheta atTop
      (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
      (fun n : ℕ => (n : ℝ)^(((17 : ℚ)/10 : ℚ) : ℝ)) := by
  have h := family 3 3 (by decide) (by decide)
  norm_num at h ⊢
  exact h

-- The full constructed power, its exact number of vertices, and the fact
-- that one threshold is fixed before `p` and the host order vary.
example (c : PathVertex 3 → Bool)
    (hc : ∀ ⦃x y⦄, (path 3 (by decide)).Adj x y → c x ≠ c y) :
    ∃ P : ℕ, 2 ≤ P ∧ ∀ p ≥ P,
      ∃ G : SimpleGraph (Fin (4+p*2)),
        Nonempty ((E571RootedPower.graph
          (E571Densification.reduced (path 3 (by decide)) c (interior 3) 1)
          (E571Densification.oldSet (interior 3) 1) p) ≃g G) ∧
        G.IsBipartite ∧ Asymptotics.IsTheta atTop
          (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
          (fun n : ℕ => (n : ℝ)^(((8 : ℚ)/5 : ℚ) : ℝ)) := by
  have h := path_family_exact_size_all_large_p 2 (by decide) 2 (by decide) c hc
  norm_num at h ⊢
  exact h

-- The complete-bipartite branch has a fixed power threshold at least
-- the size of its first part, and keeps the graph isomorphism.
example : ∃ P : ℕ, 4 ≤ P ∧ ∀ p ≥ P,
    ∃ G : SimpleGraph (Fin (4+p)),
      Nonempty (completeBipartiteGraph (Fin 4) (Fin p) ≃g G) ∧
      G.IsBipartite ∧ Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ)^(((7 : ℚ)/4 : ℚ) : ℝ)) := by
  have h := one_family_all_large_p 3 (by decide)
  norm_num at h ⊢
  exact h

example : Fintype.card (E571RootedPower.Vertex
    (E571Densification.oldSet (interior 3) 1) 3) = 10 := by
  exact path_densified_power_vertex_card 2 1 3

example : Nat.ModEq 1 8 1 := by decide
example : (1 : ℕ) ∣ 8 - 1 := by decide
example : GapCongruent (1 : ℚ) := by norm_num [GapCongruent]
example : GapCongruent ((8 : ℚ)/5) := by norm_num [GapCongruent]
example : ¬ GapCongruent ((7 : ℚ)/5) := by norm_num [GapCongruent]
example : ¬ InFamily ((7 : ℚ)/5) := seven_fifths_not_in_family

-- The previously known small 10-vertex theta witness is retained.
example : ∃ q : ℕ, q ≤ 10 ∧ ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
    Asymptotics.IsTheta atTop
      (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
      (fun n : ℕ => (n : ℝ)^(((6 : ℚ)/5 : ℚ) : ℝ)) := by
  exact small_known_explicit ((6 : ℚ)/5) (by simp [SmallKnown])

-- Realization directly from congruence, including modulus one.
example : ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
    Asymptotics.IsTheta atTop
      (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
      (fun n : ℕ => (n : ℝ)^(((15 : ℚ)/8 : ℚ) : ℝ)) := by
  have h := realize_mod_one 1 8 (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

#print axioms E571ThetaFamily.theta_exact_all_large_p
#print axioms E571Densification.balanced_rootedPower_transfer_fin
#print axioms E571CompleteBipartite.fin_labeled_cases_all_large_p
#print axioms LinearWitness.endpoint
#print axioms E571CombinedFamilies.path_rootCover
#print axioms E571CombinedFamilies.path_nonroots_both_sides
#print axioms E571CombinedFamilies.path_power_upper
#print axioms E571CombinedFamilies.path_densified_all_large_p
#print axioms E571CombinedFamilies.densification_denominator
#print axioms E571CombinedFamilies.path_family_all_large_p
#print axioms E571CombinedFamilies.path_densified_power_vertex_card
#print axioms E571CombinedFamilies.path_family_exact_size_all_large_p
#print axioms E571CombinedFamilies.one_family_all_large_p
#print axioms E571CombinedFamilies.family
#print axioms E571CombinedFamilies.family_denominator_gt
#print axioms E571CombinedFamilies.family_coprime
#print axioms E571CombinedFamilies.family_bounds
#print axioms E571CombinedFamilies.congruence_iff_parameters
#print axioms E571CombinedFamilies.congruence_iff_modEq
#print axioms E571CombinedFamilies.family_iff_modular_parameters
#print axioms E571CombinedFamilies.realize_modular_parameters
#print axioms E571CombinedFamilies.realize_mod_one
#print axioms E571CombinedFamilies.contains_reciprocal_theta
#print axioms E571CombinedFamilies.contains_complete_bipartite
#print axioms E571CombinedFamilies.reduced_fraction_num_den
#print axioms E571CombinedFamilies.family_iff_gap_congruence
#print axioms E571CombinedFamilies.family_parameters_unique
#print axioms E571CombinedFamilies.family_or_endpoint_iff_gap_congruence
#print axioms E571CombinedFamilies.realize_gap_congruence
#print axioms E571CombinedFamilies.realize_with_linear_endpoint
#print axioms E571CombinedFamilies.realize_gap_congruence_on_spec_range
#print axioms E571CombinedFamilies.seven_fifths_not_in_family
#print axioms E571CombinedFamilies.small_known_explicit
#print axioms E571CombinedFamilies.small_known_gap_congruent
#print axioms E571CombinedFamilies.explicit_or_family_iff_gap_congruence
#print axioms E571CombinedFamilies.realize_class_with_small_witnesses
