import Mathlib

/-!
# Absorbing expensive cleanup sets into a bounded boundary

If cleanup outside a boundary has bounded cardinality, one of a fixed number
of iterations has small total weight. This avoids ordering vertices by degree.
-/

namespace Erdos713
namespace WeightedBoundary

open scoped Classical

/-- Cardinality bound after `L` rounds of boundary enlargement. -/
def bound (M : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => bound M L + M (bound M L)

lemma bound_mono (M : ℕ → ℕ) : Monotone (bound M) :=
  monotone_nat_of_le_succ (fun _L => Nat.le_add_right _ _)

/-- Among boundedly many successive cleanup sets, some has weight at most `b`.
The boundary cardinality bound depends only on the cleanup bound and the number
of rounds, not on the size of the underlying finite type. -/
theorem exists_small_cleanup {W : Type*} [Fintype W]
    (M : ℕ → ℕ) (hM : Monotone M) (Good : Finset W → Finset W → Prop)
    (hclean : ∀ S : Finset W, ∃ D : Finset W,
      Disjoint S D ∧ D.card ≤ M S.card ∧ Good S D)
    (w : W → ℝ) (hw : ∀ v, 0 ≤ w v) (L : ℕ) (b : ℝ)
    (hbudget : (∑ v, w v) < (L : ℝ) * b) :
    ∃ S D : Finset W, S.card ≤ bound M L ∧ Disjoint S D ∧
      D.card ≤ M S.card ∧ Good S D ∧ (∑ v ∈ D, w v) ≤ b := by
  classical
  choose d hdisj hcard hgood using hclean
  let S : ℕ → Finset W := fun i => (fun A => A ∪ d A)^[i] ∅
  have hzero : S 0 = ∅ := rfl
  have hsucc (i : ℕ) : S (i + 1) = S i ∪ d (S i) := by
    exact Function.iterate_succ_apply' _ _ _
  have hsize (i : ℕ) : (S i).card ≤ bound M i := by
    induction i with
    | zero => simp [hzero, bound]
    | succ i hi =>
      rw [hsucc, bound]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add hi ((hcard _).trans (hM hi)))
  have hsmall : ∃ i < L, (∑ v ∈ d (S i), w v) ≤ b := by
    by_contra! hn
    have hsum : ∀ i ≤ L, (i : ℝ) * b ≤ ∑ v ∈ S i, w v := by
      intro i hi
      induction i with
      | zero => simp [hzero]
      | succ i ih =>
        rw [hsucc, Finset.sum_union (hdisj _)]
        have := ih (by omega)
        have := hn i (by omega)
        push_cast
        nlinarith
    have hle : (∑ v ∈ S L, w v) ≤ ∑ v, w v :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => hw v)
    linarith [hsum L le_rfl]
  obtain ⟨i, hi, hweight⟩ := hsmall
  exact ⟨S i, d (S i), (hsize i).trans (bound_mono M hi.le),
    hdisj _, hcard _, hgood _, hweight⟩

end WeightedBoundary
end Erdos713
