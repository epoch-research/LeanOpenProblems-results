import Submission.GPY.GallagherAddShift
import Submission.GPY.MassRemainder

/-!
# Finite tuple--shift index sets

The inside- and outside-shift GPY moments are indexed by finite sets of
pairs `(S,h)`.  We identify their sums with the nested moment sums and bound
their cardinalities by `k H^k` and `H^(k+1)` respectively.
-/

open Finset
open scoped BigOperators

namespace GPY.TupleShiftSets

open GPY.MassRemainder

/-- The window and its `k`-subsets. -/
noncomputable def tupleWindow (H k : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 H).powersetCard k

/-- A `k`-subset and one of its own shifts. -/
noncomputable def insidePairs (H k : ℕ) : Finset (Finset ℕ × ℕ) :=
  ((tupleWindow H k).product (Finset.Icc 1 H)).filter (fun sh => sh.2 ∈ sh.1)

/-- A `k`-subset and one window shift not in it. -/
noncomputable def outsidePairs (H k : ℕ) : Finset (Finset ℕ × ℕ) :=
  ((tupleWindow H k).product (Finset.Icc 1 H)).filter (fun sh => sh.2 ∉ sh.1)

/-- Inside-pair sums agree with the nested GPY inside sum. -/
theorem sum_insidePairs_eq (H k : ℕ) (F : Finset ℕ × ℕ → ℝ) :
    (∑ sh ∈ insidePairs H k, F sh) =
      ∑ S ∈ tupleWindow H k, ∑ h ∈ S, F (S, h) := by
  classical
  unfold insidePairs
  rw [Finset.product_eq_sprod, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro S hS
  have hs : S ⊆ Finset.Icc 1 H := (Finset.mem_powersetCard.mp hS).1
  rw [← Finset.sum_filter]
  have hf : (Finset.Icc 1 H).filter (fun h => h ∈ S) = S := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hs]
  rw [hf]

/-- Outside-pair sums agree with the nested GPY outside sum. -/
theorem sum_outsidePairs_eq (H k : ℕ) (F : Finset ℕ × ℕ → ℝ) :
    (∑ sh ∈ outsidePairs H k, F sh) =
      ∑ S ∈ tupleWindow H k, ∑ h ∈ Finset.Icc 1 H \ S, F (S, h) := by
  classical
  unfold outsidePairs
  rw [Finset.product_eq_sprod, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro S hS
  rw [← Finset.sum_filter, ← Finset.sdiff_eq_filter]

/-- Exact inside-pair count. -/
theorem card_insidePairs (H k : ℕ) :
    ((insidePairs H k).card : ℝ) = ((tupleWindow H k).card : ℝ) * (k : ℝ) := by
  classical
  calc
    _ = ∑ sh ∈ insidePairs H k, (1 : ℝ) := by simp
    _ = ∑ S ∈ tupleWindow H k, ∑ h ∈ S, (1 : ℝ) := sum_insidePairs_eq H k (fun _ => 1)
    _ = ∑ _S ∈ tupleWindow H k, (k : ℝ) := by
      apply Finset.sum_congr rfl
      intro S hS
      have hc : S.card = k := (Finset.mem_powersetCard.mp hS).2
      simp [hc]
    _ = _ := by simp

/-- There are at most `k H^k` inside pairs. -/
theorem card_insidePairs_le (H k : ℕ) :
    ((insidePairs H k).card : ℝ) ≤ (k : ℝ) * (H : ℝ) ^ k := by
  have hc : ((tupleWindow H k).card : ℝ) ≤ (H : ℝ) ^ k := by
    exact_mod_cast card_window_subsets_le H k
  rw [card_insidePairs]
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- There are at most `H^(k+1)` outside pairs. -/
theorem card_outsidePairs_le (H k : ℕ) :
    ((outsidePairs H k).card : ℝ) ≤ (H : ℝ) ^ (k + 1) := by
  classical
  have hc : (outsidePairs H k).card ≤ (tupleWindow H k).card * H := by
    calc
      _ ≤ ((tupleWindow H k).product (Finset.Icc 1 H)).card := Finset.card_filter_le _ _
      _ = _ := by simp [Nat.card_Icc]
  have hcR : ((outsidePairs H k).card : ℝ) ≤ ((tupleWindow H k).card : ℝ) * H := by
    exact_mod_cast hc
  have hP : ((tupleWindow H k).card : ℝ) ≤ (H : ℝ) ^ k := by
    exact_mod_cast card_window_subsets_le H k
  calc
    _ ≤ ((tupleWindow H k).card : ℝ) * H := hcR
    _ ≤ (H : ℝ) ^ k * H := mul_le_mul_of_nonneg_right hP (Nat.cast_nonneg H)
    _ = _ := by rw [pow_succ]

#print axioms sum_insidePairs_eq
#print axioms sum_outsidePairs_eq
#print axioms card_insidePairs_le
#print axioms card_outsidePairs_le

end GPY.TupleShiftSets
