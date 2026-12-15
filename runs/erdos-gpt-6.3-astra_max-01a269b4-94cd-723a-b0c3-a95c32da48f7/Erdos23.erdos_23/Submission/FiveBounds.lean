import Submission.GeneralCert
import Submission.SparseCert

/-! # Consequences of the five-vertex inequalities -/

open SimpleGraph
namespace Erdos23
noncomputable section

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- A triangle-free graph on `N` vertices admits a bipartization deleting
strictly less than `191 N² / 4000` edges if `N > 0`. -/
theorem five_bound (h : G.CliqueFree 3) (k : ℕ)
    (hk : 191 * Fintype.card V ^ 2 ≤ 4000 * (k + 1)) :
    CanDelete G k := by
  apply Five.of_certificate G h k _ _ Five.General.valid
  · change (Fintype.card V : ℝ)^2 * 191 ≤ 2 * 2000 * ((k : ℝ) + 1)
    have h' : 191 * (Fintype.card V : ℝ)^2 ≤ 4000 * ((k : ℝ) + 1) := by
      exact_mod_cast hk
    linarith only [h']
  · simp [Five.General.rule]

/-- The sharp deletion budget when the ordered edge density is at most `77/400`. -/
theorem five_sparse (h : G.CliqueFree 3) (n : ℕ) (hv : Fintype.card V = 5 * n)
    (hd : 32 * edges G ≤ 77 * (n : ℝ)^2) : CanDelete G (n^2) := by
  apply Five.of_certificate G h _ _ _ Five.Sparse.valid
  · change (Fintype.card V : ℝ)^2 * 2 ≤ 2 * 25 * (((n^2 : ℕ) : ℝ) + 1)
    rw [hv]
    push_cast
    linarith
  · change 2 * edges G * 149869497850000 ≤ (Fintype.card V : ℝ)^2 * 28849878336125
    rw [hv]
    push_cast
    linarith only [hd]

/-- For `n ≤ 2` the general bound suffices by integrality. -/
theorem five_small (h : G.CliqueFree 3) (n : ℕ) (hv : Fintype.card V = 5 * n)
    (hn : n ≤ 2) : CanDelete G (n^2) := by
  apply five_bound G h
  rw [hv, mul_pow]
  have h' := Nat.pow_le_pow_left hn 2
  omega

end
end Erdos23
