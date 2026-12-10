import Submission.Core
import Submission.AmortPotential
import Submission.AmortGraph

/-! # Amortizing the heavy-cycle / retirement alternative

A graph has an allowance of `c * |V| + ⌊Φ(G)⌋`, where `Φ` is the sum of the
degree credits. The induction measure also counts `|V|`: thus discarding a
nonempty set of isolated vertices is progress even at retirement price zero.
-/

open SimpleGraph Finset
open scoped Classical

namespace EGSolve
open Amort
universe u

private noncomputable def allowance (c : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  c * Fintype.card V + ⌊potential G⌋₊

private lemma enlarge {V : Type*} [Fintype V] {G : SimpleGraph V} {a b : ℕ}
    (h : Budget G a) (hab : a ≤ b) : Budget G b := by
  obtain ⟨D, good, part, bound⟩ := h
  exact ⟨D, good, part, bound.trans hab⟩

private theorem budget_allowance (c : ℕ)
    (step : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), G ≠ ⊥ → Heavy G ∨ Retire G c)
    {V : Type u} [Fintype V] (G : SimpleGraph V) : Budget G (allowance c G) := by
  suffices all : ∀ (n : ℕ) {W : Type u} [Fintype W] (Q : SimpleGraph W),
      allowance c Q + Fintype.card W = n → Budget Q (allowance c Q) from all _ G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ Q hn
    by_cases hempty : Q = ⊥
    · subst Q
      exact ⟨∅, by simp, by simp [IsDecomposition], by simp⟩
    rcases step Q hempty with ⟨v, p, hp, hw⟩ | ⟨T, P, hT, hP, hclear, paid⟩
    · let H := Q \ p.toSubgraph.spanningCoe
      have charge : 1 + allowance c H ≤ allowance c Q := by
        have h := Nat.floor_mono (cycle_saving hp hw)
        rw [Nat.floor_add_one (potential_nonneg _)] at h
        unfold allowance; dsimp only [H]; omega
      have rest := ih (allowance c H + Fintype.card W) (by omega) H rfl
      exact enlarge (restore_cycle hp rest) charge
    · let R : Finset W := Tᶜ
      let H : SimpleGraph R := (Q \ P).induce (R : Set W)
      have size : T.card + Fintype.card R = Fintype.card W := by
        rw [Fintype.card_coe]; exact card_add_card_compl T
      have hpot : ⌊potential H⌋₊ ≤ ⌊potential Q⌋₊ :=
        Nat.floor_mono (potential_induce_le (H := Q \ P) sdiff_le R)
      have charge : c*T.card + allowance c H ≤ allowance c Q := by
        unfold allowance
        rw [← Nat.add_assoc, ← Nat.mul_add, size]
        omega
      have hlt : allowance c H + Fintype.card R < n := by have := hT.card_pos; omega
      have rest := ih _ hlt H rfl
      exact enlarge (restore_retired T hP hclear paid rest) charge

/-- Explicit uniform bound from the one-step alternative. -/
theorem amortize_bound (c : ℕ)
    (step : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), G ≠ ⊥ → Heavy G ∨ Retire G c)
    {V : Type u} [Fintype V] (G : SimpleGraph V) : Budget G ((c+4) * Fintype.card V) := by
  apply enlarge (budget_allowance c step G)
  have h : ⌊potential G⌋₊ ≤ 4 * Fintype.card V := Nat.floor_le_of_le (by exact_mod_cast potential_le_four G)
  unfold allowance; rw [Nat.add_mul]; omega

/-- Final amortization, with no restriction on the vertex type within the given universe. -/
theorem amortize (c : ℕ)
    (step : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), G ≠ ⊥ → Heavy G ∨ Retire G c) :
    ∃ C : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), Budget G (C * Fintype.card V) :=
  ⟨c+4, fun G => amortize_bound c step G⟩

end EGSolve
