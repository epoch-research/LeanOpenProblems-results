import FormalConjecturesUtil
import Submission.SquareUpper
import Submission.SquareLower

open Filter SimpleGraph

namespace E571Square

theorem bipartite : (cycleGraph 4).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun v : Fin 4 => ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
  intro u v huv heq
  have h : ∀ u v : Fin 4, (cycleGraph 4).Adj u v → u.val % 2 ≠ v.val % 2 := by decide
  exact h u v huv (congrArg Fin.val heq)

theorem theta : Asymptotics.IsTheta atTop
    (fun n : ℕ => (extremalNumber n (cycleGraph 4) : ℝ))
    (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) :=
  ⟨E571SquareUpper.extremalNumber_cycle_four_isBigO,
   E571SquareLower.rpow_three_halves_isBigO⟩

/-- A square witnesses the desired asymptotic at the exponent 3/2. -/
theorem exponent_three_halves :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (((3 : ℚ) / 2 : ℚ) : ℝ)) := by
  refine ⟨4, cycleGraph 4, bipartite, ?_⟩
  norm_num at *
  exact theta

end E571Square
