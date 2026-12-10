import Submission.EG184.Cost
import Submission.EG184.Separator
import Submission.EG184.InductionDefs
import Submission.EG184.InductionSparse

/-!
# A uniform linear bound conditional on the dense reduction

Strong induction on the vertex count bounds `q` by a constant times `Induction.potential`.
The dense step spends a constant per vertex lost from the total child order. The sparse
step spends one per long cycle peeled, using the potential drop across the separator split.
At bounded orders the partition into singleton edges suffices.
-/

namespace EG184

universe u

open SimpleGraph Induction

private theorem q_le_square {V : Type u} [Fintype V] (G : SimpleGraph V) :
    q G ≤ (Fintype.card V)^2 := by
  classical
  rw [q_eq_cost_edgeFinset G]
  calc
    _ ≤ G.edgeFinset.val.card := cost_le_card _
    _ = G.edgeFinset.card := Finset.card_val _
    _ ≤ (Fintype.card V).choose 2 := card_edgeFinset_le_card_choose_two
    _ ≤ _ := Nat.choose_le_pow ..

/-- Combine child estimates with a charge of `T` per unit of potential saved. -/
private theorem pay {s s₁ s₂ T M a b n r : ℕ} (hs : s ≤ s₁ + s₂ + T*r) (hT : T ≤ M)
    (h₁ : (s₁ : ℝ) ≤ M * potential a) (h₂ : (s₂ : ℝ) ≤ M * potential b)
    (hb : potential a + potential b + r ≤ potential n) : (s : ℝ) ≤ M * potential n := by
  have hcost : (s : ℝ) ≤ (s₁ : ℝ) + s₂ + (M : ℝ) * r := by
    exact_mod_cast hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_right r hT) _)
  calc
    _ ≤ M * potential a + M * potential b + (M : ℝ) * r :=
      hcost.trans (add_le_add (add_le_add h₁ h₂) le_rfl)
    _ = M * (potential a + potential b + r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg M)

open Classical in
/-- A per-saved-vertex reduction for all sufficiently large dense graphs suffices for a
linear bound on the cycle-or-edge partition cost of *all* finite graphs. -/
theorem linear_of_dense (C N0 : ℕ)
    (hdense : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      let n := Fintype.card V
      N0 ≤ n → (n : ℝ)^2 ≤ G.edgeFinset.card * (Real.log n)^8 → Reduces G C) :
    ∃ K : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), q G ≤ K * Fintype.card V := by
  classical
  obtain ⟨N, hN⟩ := exists_cutoff
  let M := C + N0 + N + 1
  have hM : 1 ≤ M ∧ C ≤ M ∧ N0 ≤ M ∧ N ≤ M := by dsimp [M]; omega
  obtain ⟨h1M, hCM, h0M, hNM⟩ := hM
  have aux (n : ℕ) : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → (q G : ℝ) ≤ M * potential n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V _ G hn
      subst n
      by_cases hbig : M ≤ Fintype.card V
      · by_cases hd : (Fintype.card V : ℝ)^2 ≤ G.edgeFinset.card * (Real.log (Fintype.card V))^8
        · obtain ⟨X, Y, _, _, A, B, hsum, hq⟩ := hdense G (h0M.trans hbig) hd
          exact pay hq hCM (ih (Fintype.card X) (by omega) A rfl)
            (ih (Fintype.card Y) (by omega) B rfl) (dense_budget hsum.le)
        · obtain ⟨A, B, G₁, G₂, r, ha, hb, hq, hbudget⟩ :=
            sparse_split G (hN _ (hNM.trans hbig)) (lt_of_not_ge hd)
          exact pay (T := 1) (by simpa only [one_mul] using hq) h1M
            (ih (Fintype.card A) ha G₁ rfl) (ih (Fintype.card B) hb G₂ rfl) hbudget
      · have hsmall : Fintype.card V ≤ M := (lt_of_not_ge hbig).le
        have hq : q G ≤ M * Fintype.card V := (q_le_square G).trans <| by
          rw [sq]; exact Nat.mul_le_mul_right _ hsmall
        exact (show (q G : ℝ) ≤ (M : ℝ) * Fintype.card V by exact_mod_cast hq).trans
          (mul_le_mul_of_nonneg_left (order_le_potential _) (Nat.cast_nonneg M))
  refine ⟨2*M, ?_⟩
  intro V _ G
  have h := (aux (Fintype.card V) G rfl).trans
    (mul_le_mul_of_nonneg_left (potential_le_twice _) (Nat.cast_nonneg M))
  calc
    _ ≤ M * (2 * Fintype.card V) := by exact_mod_cast h
    _ = _ := by ring

end EG184
