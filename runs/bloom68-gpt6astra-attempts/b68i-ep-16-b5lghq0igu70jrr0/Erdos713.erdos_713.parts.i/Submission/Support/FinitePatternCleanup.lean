import Mathlib

/-!
# Cleaning a finite family of partial patterns

After deleting at most `q` vertices per pattern, every pattern still present
survives the further deletion of any `q` permitted vertices. The predicate
expressing presence may be arbitrary, provided deletion is antitone.
-/

namespace Erdos713
namespace FinitePatternCleanup

open scoped Classical

/-- A finite family of antitone predicates can simultaneously be made absent
or robust under any further deletion of at most `q` elements. -/
theorem clean {P W : Type*} (I : Finset P) (A : Finset W) (q : ℕ)
    (Occurs : P → Finset W → Prop)
    (hmono : ∀ p D E, D ⊆ E → Occurs p E → Occurs p D) :
    ∃ D : Finset W, D ⊆ A ∧ D.card ≤ q * I.card ∧
      ∀ p ∈ I, Occurs p D →
        ∀ X : Finset W, X ⊆ A → X.card ≤ q → Occurs p (D ∪ X) := by
  classical
  induction I using Finset.strongInductionOn generalizing Occurs with
  | _ I ih =>
    by_cases hrob : ∀ p ∈ I, Occurs p ∅ →
        ∀ X : Finset W, X ⊆ A → X.card ≤ q → Occurs p X
    · refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
      simpa only [Finset.empty_union] using hrob
    · push Not at hrob
      obtain ⟨p, hp, _, X, hXA, hXq, hX⟩ := hrob
      obtain ⟨D, hDA, hDq, hD⟩ := ih (I.erase p) (Finset.erase_ssubset hp)
        (fun p D => Occurs p (X ∪ D))
        (fun p D E hDE => hmono p _ _ (Finset.union_subset_union_right hDE))
      refine ⟨X ∪ D, Finset.union_subset hXA hDA, ?_, ?_⟩
      · calc
          (X ∪ D).card ≤ X.card + D.card := Finset.card_union_le _ _
          _ ≤ q + q * (I.erase p).card := Nat.add_le_add hXq hDq
          _ = q * I.card := by
            rw [Nat.add_comm, ← Nat.mul_succ, Nat.succ_eq_add_one, Finset.card_erase_add_one hp]
      · intro p' hp' hpres Y hYA hYq
        by_cases heq : p' = p
        · subst p'
          exact (hX (hmono p X (X ∪ D) Finset.subset_union_left hpres)).elim
        · simpa only [Finset.union_assoc] using
            hD p' (Finset.mem_erase.mpr ⟨heq, hp'⟩) hpres Y hYA hYq

end FinitePatternCleanup
end Erdos713
