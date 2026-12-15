import Submission.Invariant

/-! # Averaging a kernel with a constant row mean

A greedy finite sampling argument is sufficient. We do not require a
Fubini theorem for finitely additive means. -/

namespace Erdos508.Average.Mean
open Finset
noncomputable section

variable {α : Type} [Nonempty α] (M : Mean α)

omit [Nonempty α] in
lemma below {f : α → ℝ} (h : Bnd f) {d : ℝ} (hd : M f < d) : ∃ a, f a < d := by
  by_contra! h'
  have e := M.mono (Bnd.const d) h h'
  rw [M.const] at e
  exact hd.not_ge e

theorem row_nonneg (K : α → α → ℝ) {d r : ℝ}
    (sym : ∀ u v, K u v = K v u) (diag : ∀ u, K u u = d)
    (bd : ∀ u, Bnd (K u)) (row : ∀ u, M (K u) = r)
    (pos : ∀ (n : ℕ) (x : Fin n → α), 0 ≤ ∑ i, ∑ j, K (x i) (x j)) : 0 ≤ r := by
  by_contra! h
  have step (n : ℕ) (x : Fin n → α) : ∃ y, ∑ i, K (x i) y < (n:ℝ)*r + 1 := by
    apply M.below (Bnd.sum univ (F := fun i => K (x i)) (fun _ _ => bd _))
    rw [M.sum _ (fun i _ => bd (x i))]
    simp [row]
  have go (n : ℕ) : ∃ x : Fin n → α, (∑ i, ∑ j, K (x i) (x j)) ≤
      n * (d + 2 + (n - 1 : ℝ) * r) := by
    induction n with
    | zero => exact ⟨Fin.elim0,by simp⟩
    | succ n ih =>
      obtain ⟨x,hx⟩ := ih
      obtain ⟨y,hy⟩ := step _ x
      refine ⟨Fin.cons y x,?_⟩
      have eq : (∑ j, K y (x j)) = ∑ i, K (x i) y := sum_congr rfl fun _ _ => sym ..
      simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,diag,sum_add_distrib,eq,
        Nat.cast_succ]
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((d + 2) / (-r))
  obtain ⟨x,hx⟩ := go (n+1)
  rw [div_lt_iff₀ (by linarith : 0 < -r)] at hn
  have e := (pos _ x).trans hx
  push_cast at e
  exact (not_le.mpr (mul_neg_of_pos_of_neg (by positivity : 0 < (n:ℝ) + 1)
    (show d + 2 + ((n:ℝ) + 1 - 1) * r < 0 by linarith))) e

end
end Erdos508.Average.Mean
