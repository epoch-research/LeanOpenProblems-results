import Submission.EG.SpacingBudget
import Submission.EG.SpacingSelect

/-! # The finite probabilistic spacing theorem for EG184

Uniform iid slots suffice, even though the required output has distinct slots:
on a large grid we can charge a penalty for collisions and then select a sample.
The vertex budgets pay for all heights simultaneously.
-/
namespace EG184
open Spacing
universe u

/-- A single absolute constant bounds the total of the vertexwise dyadic spacing budgets. -/
theorem spacing_bound : ∃ C : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    ∃ (K : ℕ) (x : V → ℕ) (A : V → ℝ), Function.Injective x ∧
      (∀ v, x v < 2^K) ∧ (∀ v, 0 ≤ A v) ∧
      (∀ l < K, ∀ v, bill G x l v ≤ A v) ∧
      (∑ v, A v) ≤ C * (Fintype.card V : ℝ) := by
  classical
  refine ⟨7684, ?_⟩
  intro V _ G
  rcases isEmpty_or_nonempty V with h | h
  · refine ⟨0, fun _ => 0, fun _ => 0, fun {v _} _ => isEmptyElim v,
      fun v => isEmptyElim v, fun v => isEmptyElim v, fun _ _ v => isEmptyElim v, ?_⟩
    simp
  obtain ⟨c,hc⟩ := exists_cut G
  let K := 4*(Fintype.card V)^2
  have hK : 4*(Fintype.card V)^2 ≤ 2^K := Nat.lt_two_pow_self.le
  have hn : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  obtain ⟨x,hx,hA⟩ := select_injective hK (fun x => ∑ v, budget G c x v)
    (fun x => Finset.sum_nonneg fun v _ => budget_nn G c x v)
    (by positivity) (avg_total_budget G c hc)
  refine ⟨K, pos x, budget G c x, fun {_ _} he => hx (Fin.ext he), fun v => (x v).isLt,
    budget_nn G c x, fun _ hl v => bill_le_budget G c x v hl, ?_⟩
  norm_num at hA ⊢; linarith

end EG184
