import FormalConjecturesUtil

/-! # Turning asymptotic extremal bounds into uniform finite bounds

The finite initial range is absorbed into the multiplicative constant. The
zero-vertex graph causes no obstruction because its extremal number is zero.
-/

namespace Erdos571

open Filter SimpleGraph Asymptotics

/-- An asymptotic real-power upper bound on an extremal number can be chosen
uniformly for every natural argument, including zero. -/
theorem uniform_extremal_bound_of_isBigO {W : Type*} (F : SimpleGraph W) (r : ℝ)
    (h : IsBigO atTop (fun n : ℕ => (extremalNumber n F : ℝ))
      (fun n : ℕ => (n : ℝ) ^ r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (extremalNumber n F : ℝ) ≤ C * (n : ℝ) ^ r := by
  classical
  obtain ⟨C, hC, hbound⟩ := bound_of_isBigO_nat_atTop h
  refine ⟨C, hC, fun n => ?_⟩
  by_cases hn : n = 0
  · subst n
    have hz : extremalNumber 0 F = 0 := by simp [extremalNumber]
    rw [hz, Nat.cast_zero]
    positivity
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hpow : 0 < (n : ℝ) ^ r := Real.rpow_pos_of_pos hnpos r
  simpa only [Real.norm_eq_abs,
    abs_of_nonneg (show (0 : ℝ) ≤ extremalNumber n F from Nat.cast_nonneg _),
    abs_of_pos hpow] using hbound (ne_of_gt hpow)

/-- Uniform extremal bounds apply directly to every finite forbidden-copy-free host. -/
theorem uniform_free_edge_bound_of_isBigO {W : Type*} (F : SimpleGraph W) (r : ℝ)
    (h : IsBigO atTop (fun n : ℕ => (extremalNumber n F : ℝ))
      (fun n : ℕ => (n : ℝ) ^ r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V)
      [DecidableRel G.Adj], F.Free G →
      (G.edgeFinset.card : ℝ) ≤ C * (Fintype.card V : ℝ) ^ r := by
  obtain ⟨C, hC, hbound⟩ := uniform_extremal_bound_of_isBigO F r h
  refine ⟨C, hC, fun V _ G _ hfree => ?_⟩
  exact (Nat.cast_le.mpr (card_edgeFinset_le_extremalNumber hfree)).trans (hbound _)

end Erdos571

