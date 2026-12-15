import Submission.GPY.ResidueCounts
import Submission.Maynard.WheelRatio

/-!
# Uniform coprime residue discrepancy

For any positive wheel `W`, the count of integers below `N` that are
coprime to `W` differs from `N φ(W)/W` by at most `φ(W)`.  This follows by
partitioning into the reduced residue classes and using the exact
one-residue error bound.  It is uniform in both `N` and `W` and is an input
for harmonic and logarithmic-coordinate summation.
-/

open Finset
open scoped BigOperators

namespace Maynard.CoprimeResidues

open GPY.SingularBoxes GPY.ResidueCounts

/-- The reduced residue classes represented in `[0,W)`. -/
noncomputable def reducedClasses (W : ℕ) : Finset ℕ :=
  (Finset.range W).filter (Nat.Coprime W)

theorem reducedClasses_card (W : ℕ) : (reducedClasses W).card = W.totient := by
  rw [Nat.totient_eq_card_coprime]
  rfl

/-- Membership of the reduced residue of `n` is exactly coprimality. -/
theorem mem_reducedClasses_mod {W : ℕ} (hW : 0 < W) (n : ℕ) :
    n % W ∈ reducedClasses W ↔ Nat.Coprime W n := by
  simp only [reducedClasses, Finset.mem_filter, Finset.mem_range, Nat.mod_lt _ hW, true_and]
  exact (Nat.periodic_coprime W).map_mod_nat n |>.to_iff

/-- Exact partition of the coprimality indicator into reduced classes. -/
theorem sum_coprime_by_residue {W : ℕ} (hW : 0 < W) (A : Finset ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ A, if Nat.Coprime W n then f n else 0) =
      ∑ a ∈ reducedClasses W, ∑ n ∈ A, if n % W = a then f n else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  have hsingle : (∑ a ∈ reducedClasses W, if n % W = a then f n else 0) =
      if n % W ∈ reducedClasses W then f n else 0 := by
    simpa using (Finset.sum_ite_eq (reducedClasses W) (n % W) (fun _ => f n))
  rw [hsingle]
  simp only [mem_reducedClasses_mod hW]

/-- The prefix count has uniform discrepancy at most `φ(W)`. -/
theorem coprime_prefix_discrepancy {W : ℕ} (hW : 0 < W) (N : ℕ) :
    |(∑ n ∈ Finset.range N, if Nat.Coprime W n then (1 : ℝ) else 0) -
      (W.totient : ℝ) * ((N : ℝ) / (W : ℝ))| ≤ (W.totient : ℝ) := by
  classical
  rw [sum_coprime_by_residue hW]
  have hclass (a : ℕ) (ha : a ∈ reducedClasses W) :
      (∑ n ∈ Finset.range N, if n % W = a then (1 : ℝ) else 0) =
        (residueCount N W a : ℝ) := by
    rw [residueCount_eq_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have halt : a < W := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    simp [Nat.ModEq, Nat.mod_eq_of_lt halt]
  have hmain : (W.totient : ℝ) * ((N : ℝ) / (W : ℝ)) =
      ∑ _a ∈ reducedClasses W, (N : ℝ) / (W : ℝ) := by
    simp [reducedClasses_card]
  rw [hmain, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ reducedClasses W,
        |(∑ n ∈ Finset.range N, if n % W = a then (1 : ℝ) else 0) -
          (N : ℝ) / (W : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ reducedClasses W, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro a ha
      rw [hclass a ha]
      exact residueCount_error_le_one N W a hW
    _ = _ := by simp [reducedClasses_card]

/-- The centered periodic sequence whose prefix sums are uniformly bounded. -/
noncomputable def centeredCoprime (W n : ℕ) : ℝ :=
  (if Nat.Coprime W n then 1 else 0) - (W.totient : ℝ) / (W : ℝ)

theorem wheel_density_bounds {W : ℕ} (hW : 0 < W) :
    0 ≤ (W.totient : ℝ) / (W : ℝ) ∧ (W.totient : ℝ) / (W : ℝ) ≤ 1 := by
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  constructor
  · positivity
  · apply (div_le_one hWr).2
    exact_mod_cast Nat.totient_le W

theorem abs_centeredCoprime_le_one {W : ℕ} (hW : 0 < W) (n : ℕ) :
    |centeredCoprime W n| ≤ 1 := by
  have hρ := wheel_density_bounds hW
  unfold centeredCoprime
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- Every prefix of the centered periodic sequence has size at most `W`. -/
theorem abs_centeredCoprime_prefix_le {W : ℕ} (hW : 0 < W) (N : ℕ) :
    |∑ n ∈ Finset.range N, centeredCoprime W n| ≤ (W : ℝ) := by
  have h := coprime_prefix_discrepancy hW N
  have hφ : (W.totient : ℝ) ≤ (W : ℝ) := by exact_mod_cast Nat.totient_le W
  unfold centeredCoprime
  rw [Finset.sum_sub_distrib]
  have hconst : (∑ _n ∈ Finset.range N, (W.totient : ℝ) / (W : ℝ)) =
      (W.totient : ℝ) * ((N : ℝ) / (W : ℝ)) := by simp; ring
  rw [hconst]
  exact h.trans hφ

#print axioms mem_reducedClasses_mod
#print axioms sum_coprime_by_residue
#print axioms coprime_prefix_discrepancy
#print axioms abs_centeredCoprime_prefix_le

end Maynard.CoprimeResidues
