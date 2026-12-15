import Submission.Orbit
import Submission.Linear
import Submission.Square

/-!
The arithmetic reduction of Erdős 571 to two exponent transformations.
The two graph-theoretic closure hypotheses below are not proved here.
-/

open Filter SimpleGraph

namespace E571Conditional

/-- Realizability of the exponent `1 + x` by one finite bipartite graph. -/
def Attains (x : ℚ) : Prop :=
  ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
    Asymptotics.IsTheta atTop
      (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (((1 + x : ℚ) : ℝ)))

theorem seed : Attains (1 / 2) := by
  unfold Attains
  have h := E571Square.exponent_three_halves
  norm_num at h ⊢
  exact h

/-- Conditional reduction to the two closure properties, with no graph-theoretic
    closure asserted. -/
theorem universal_of_transfers
    (left : ∀ x : ℚ, 0 < x → x < 1 → Attains x → Attains (x / (1 + x)))
    (right : ∀ x : ℚ, 0 < x → x < 1 → Attains x → Attains (1 / (2 - x))) :
    ∀ α : ℚ, 1 ≤ α → α < 2 →
      ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
        Asymptotics.IsTheta atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  have all_orbit : ∀ x : ℚ, E571Orbit.Orbit x → Attains x := by
    intro x h
    induction h with
    | seed => exact seed
    | @left x h ih =>
      obtain ⟨hx0, hx1⟩ := h.mem_unit_interval
      exact left x hx0 hx1 ih
    | @right x h ih =>
      obtain ⟨hx0, hx1⟩ := h.mem_unit_interval
      exact right x hx0 hx1 ih
  intro α hα hα2
  by_cases heq : α = 1
  · subst α
    exact LinearWitness.endpoint
  · have hαlt : 1 < α := lt_of_le_of_ne hα (Ne.symm heq)
    have hx0 : 0 < α - 1 := by linarith
    have hx1 : α - 1 < 1 := by linarith
    have h := all_orbit (α - 1) (E571Orbit.all_rationals_in_unit_interval _ hx0 hx1)
    unfold Attains at h
    have ha : 1 + (α - 1) = α := by ring
    rw [ha] at h
    exact h

end E571Conditional
