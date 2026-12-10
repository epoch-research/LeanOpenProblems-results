import Submission.StationaryTreeCounting

/-!
# Singleton regression: the irregular host K₁,₂

The center has stationary mass `1/2`, greater than `1/3`. Thus the hypothesis
`1 ≤ |E(T)|` in the full-atom theorem is mathematically necessary; dropping
it would already fail for the singleton tree in this positive-degree host.
-/

noncomputable section

open scoped Classical

namespace Erdos571.StationaryTree.Examples

open SimpleGraph

/-- The three-vertex star is a host with no isolated vertices. -/
theorem threeStar_positive : ∀ v : Fin 3, 0 < (starGraph (0 : Fin 3)).degree v := by
  intro v
  by_cases hv : v = 0
  · subst v
    norm_num [degree_starGraph_center]
  · rw [degree_starGraph_of_ne_center hv]
    omega

/-- Minimum degree one is a valid lower bound for this irregular host. -/
theorem threeStar_minDegree : ∀ v : Fin 3, (1 : ℝ) ≤ (starGraph (0 : Fin 3)).degree v := by
  intro v
  exact_mod_cast threeStar_positive v

theorem threeStar_volume : volume (starGraph (0 : Fin 3)) = 4 := by
  norm_num [volume, Fin.sum_univ_succ, degree_starGraph_of_ne_center, degree_starGraph_center]

theorem threeStar_pi_center : pi (starGraph (0 : Fin 3)) 0 = (1 / 2 : ℝ) := by
  rw [pi, threeStar_volume]
  norm_num [degree_starGraph_center]

theorem singleton_center_atom :
    weight (starGraph (0 : Fin 3)) (⊥ : SimpleGraph Unit) (fun _ => 0) = (1 / 2 : ℝ) := by
  rw [weight_singleton _ _ _ (), threeStar_pi_center]

/-- The false blanket bound `1/(n d^e)` fails for `e = 0`, even with `d = 1`. -/
theorem singleton_counterexample :
    (⊥ : SimpleGraph Unit).IsTree ∧
    (⊥ : SimpleGraph Unit).edgeFinset.card = 0 ∧
    (∀ v : Fin 3, (1 : ℝ) ≤ (starGraph (0 : Fin 3)).degree v) ∧
    1 / ((Fintype.card (Fin 3) : ℝ) * (1 : ℝ) ^ (⊥ : SimpleGraph Unit).edgeFinset.card) <
      weight (starGraph (0 : Fin 3)) (⊥ : SimpleGraph Unit) (fun _ => 0) := by
  refine ⟨SimpleGraph.IsTree.of_subsingleton, by simp, threeStar_minDegree, ?_⟩
  rw [singleton_center_atom]
  norm_num

/-- The singleton source still has total mass one; it simply is not uniform. -/
theorem singleton_normalized :
    ∑ φ : Unit → Fin 3, weight (starGraph (0 : Fin 3)) (⊥ : SimpleGraph Unit) φ = 1 :=
  by
    exact sum_weight (starGraph (0 : Fin 3)) threeStar_positive
      (T := (⊥ : SimpleGraph Unit)) SimpleGraph.IsTree.of_subsingleton

/-- Normalization also applies when the source itself is the three-vertex star. -/
theorem threeStar_source_normalized :
    ∑ φ : Fin 3 → Fin 3, weight (starGraph (0 : Fin 3)) (starGraph (0 : Fin 3)) φ = 1 :=
  by
    exact sum_weight (starGraph (0 : Fin 3)) threeStar_positive
      (isTree_starGraph (0 : Fin 3))

end Erdos571.StationaryTree.Examples
