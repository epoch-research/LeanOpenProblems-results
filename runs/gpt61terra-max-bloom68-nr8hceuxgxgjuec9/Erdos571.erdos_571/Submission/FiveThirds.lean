import Submission.K33Upper
import Submission.NormThreeLower

/-!
# The exponent 5/3 in Erdős problem 571

The witness is K₃,₃, relabeled from `Fin 3 ⊕ Fin 3` to `Fin 6`.  The upper
bound is proved in `K33Upper`, and the matching lower bound is provided by
the quadratic norm-graph construction in `NormThreeLower`.
-/

open Filter SimpleGraph

namespace E571FiveThirds

/-- The complete bipartite graph K₃,₃ with vertices labeled by `Fin 6`. -/
noncomputable def K33Fin6 : SimpleGraph (Fin 6) :=
  E571NormLower.K33.map (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6)

/-- The relabeling is a graph isomorphism, not merely an embedding. -/
noncomputable def relabel : E571NormLower.K33 ≃g K33Fin6 :=
  SimpleGraph.Iso.map (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) E571NormLower.K33

/-- K₃,₃ is bipartite. -/
theorem K33_bipartite : E571NormLower.K33.IsBipartite := by
  change (completeBipartiteGraph (Fin 3) (Fin 3)).Colorable 2
  simpa using (SimpleGraph.CompleteBipartiteGraph.bicoloring (Fin 3) (Fin 3)).colorable

/-- Its relabeling remains bipartite. -/
theorem K33Fin6_bipartite : K33Fin6.IsBipartite :=
  (SimpleGraph.colorable_congr relabel).mp K33_bipartite

/-- Relabeling the forbidden graph does not change extremal numbers. -/
theorem extremalNumber_relabel (n : ℕ) :
    SimpleGraph.extremalNumber n K33Fin6 = SimpleGraph.extremalNumber n E571NormLower.K33 :=
  (SimpleGraph.extremalNumber_congr_right relabel).symm

/-- Explicit pointwise bounds for the relabeled graph (the lower bound holds for n ≥ 16). -/
theorem explicit_bounds (n : ℕ) (hn : 16 ≤ n) :
    (SimpleGraph.extremalNumber n K33Fin6 : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 3) ∧
      (n : ℝ) ^ ((5 : ℝ) / 3) ≤
        512 * (SimpleGraph.extremalNumber n K33Fin6 : ℝ) := by
  rw [extremalNumber_relabel]
  exact ⟨E571K33Upper.extremalNumber_le_rpow_five_thirds n,
    E571NormLower.rpow_le_extremal n hn⟩

/-- Matching upper and lower bounds for the explicitly labeled graph. -/
theorem theta : Asymptotics.IsTheta atTop
    (fun n : ℕ => (SimpleGraph.extremalNumber n K33Fin6 : ℝ))
    (fun n : ℕ => (n : ℝ) ^ ((5 : ℝ) / 3)) := by
  constructor
  · simpa only [extremalNumber_relabel] using E571K33Upper.extremalNumber_isBigO
  · simpa only [extremalNumber_relabel] using E571NormLower.rpow_five_thirds_isBigO

/-- The alpha = 5/3 instance of the existential clause of Erdős problem 571. -/
theorem exponent_five_thirds :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (((5 : ℚ) / 3 : ℚ) : ℝ)) := by
  refine ⟨6, K33Fin6, K33Fin6_bipartite, ?_⟩
  norm_num
  exact theta

end E571FiveThirds
