import Submission.HighLift
import Submission.CycleDichotomy

/-! Uniform short-path moment bounds for graphs avoiding the two-apex subdivision. -/

open Finset Function SimpleGraph
open Fintype (card)

namespace Erdos571.HighLift

universe u

/-- With a positive lower degree and maximum degree `D`, all path lengths through `k+1`
have tree-scale second moment if the graph has no copy of the two-apex subdivision.  The
constant `A` depends only on the relation and the subdivision length. -/
theorem exists_moment_constant {X Y : Type*} [Fintype X] [Fintype Y] (R : X → Y → Prop) (k : ℕ) :
    ∃ A : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (D : ℕ), (∀ v, 0 < G.degree v) → (∀ v, G.degree v ≤ D) → (Step.graph R k).Free G →
        ∀ j ≤ k+1, ∑ u, ∑ v, card (Theta.PathWord G j u v)^2 ≤ card V * (A * D)^j := by
  classical
  cases k with
  | zero =>
    refine ⟨1, ?_⟩
    intro V _ _ G _ D _ hD _ j hj
    rw [one_mul, Theta.path_second_eq_mass]
    interval_cases j
    · simp [Theta.mass_zero]
    · simpa [Theta.mass, Theta.moment, pow_two, G.adjMatrix_mul_self_apply_self] using
        (sum_le_sum (fun (u : V) (_ : u ∈ univ) => hD u))
  | succ k =>
    let h := max (card X) (card Y) + 1
    let M := card X + card Y + 2 + card (Step.Edge R) * (k+1)
    let B := (2*h)*(1+2*(M+1)^2)
    refine ⟨B * (2*(k+2))^2, ?_⟩
    intro V _ _ G _ D hpos hD hfree
    rcases isEmpty_or_nonempty V with hE | hN
    · simp
    let : NeZero (2 * (k+2)) := ⟨by omega⟩
    rcases Theta.few_noninj_or_second_cap G (s := k+2) B hpos hD with hfew | hcap
    · obtain ⟨P⟩ := Apex.ports_of_few_collisions G (k+2) h M (by omega) (by dsimp [h]; omega)
        (by simpa only [← Nat.card_eq_fintype_card] using hfew)
      exact False.elim (hfree (contained_of_ports R P
        ((le_max_left _ _).trans (Nat.le_succ _)) ((le_max_right _ _).trans (Nat.le_succ _)) le_rfl))
    · exact hcap

end Erdos571.HighLift
