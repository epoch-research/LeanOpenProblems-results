import Submission.C6Upper
import Submission.WengerLower

/-!
# The exponent 4/3 in Erdős problem 571

The witness is the six-cycle.  Its upper bound is the elementary light-path
count in `C6Upper`; the matching lower bound is the checked Wenger-graph
construction in `WengerLower`.
-/

open Filter SimpleGraph

namespace E571FourThirds

/-- The six-cycle is bipartite, by coloring the vertices by parity. -/
theorem bipartite : (cycleGraph 6).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun v : Fin 6 => ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
  intro u v huv heq
  have h : ∀ u v : Fin 6, (cycleGraph 6).Adj u v → u.val % 2 ≠ v.val % 2 := by decide
  exact h u v huv (congrArg Fin.val heq)

/-- The two pointwise bounds, with the lower bound holding for `n ≥ 16`. -/
theorem explicit_bounds (n : ℕ) (hn : 16 ≤ n) :
    (extremalNumber n (cycleGraph 6) : ℝ) ≤ 12 * (n : ℝ) ^ ((4 : ℝ) / 3) ∧
      (n : ℝ) ^ ((4 : ℝ) / 3) ≤ 64 * (extremalNumber n (cycleGraph 6) : ℝ) :=
  ⟨E571C6Upper.extremalNumber_le_rpow_four_thirds n,
    E571WengerLower.rpow_le_extremal n hn⟩

/-- The six-cycle extremal number is Θ(n^(4/3)). -/
theorem theta : Asymptotics.IsTheta atTop
    (fun n : ℕ => (extremalNumber n (cycleGraph 6) : ℝ))
    (fun n : ℕ => (n : ℝ) ^ ((4 : ℝ) / 3)) :=
  ⟨E571C6Upper.extremalNumber_isBigO, E571WengerLower.rpow_four_thirds_isBigO⟩

/-- The alpha = 4/3 instance of the existential clause of Erdős problem 571. -/
theorem exponent_four_thirds :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (((4 : ℚ) / 3 : ℚ) : ℝ)) := by
  refine ⟨6, cycleGraph 6, bipartite, ?_⟩
  norm_num
  exact theta

end E571FourThirds

#print axioms E571C6Upper.edges_cube_le
#print axioms E571C6Upper.extremalNumber_isBigO
#print axioms E571WengerLower.rpow_four_thirds_isBigO
#print axioms E571FourThirds.bipartite
#print axioms E571FourThirds.theta
#print axioms E571FourThirds.exponent_four_thirds
