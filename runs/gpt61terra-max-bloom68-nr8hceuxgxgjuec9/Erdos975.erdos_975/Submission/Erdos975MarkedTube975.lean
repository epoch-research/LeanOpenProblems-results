import Submission.Erdos975PowerTilt975
import Mathlib

/-!
Finite algebra for a smooth marked-divisor tube.  It verifies telescoping
and local-factor identities only; it does not assert any analytic estimate,
probabilistic limit, or the Erdős 975 theorem.
-/

namespace Erdos975MarkedTube975

open scoped BigOperators
open Finset

variable {R : Type*} [CommRing R]

/-- Successive differences with an initial value at zero. -/
def localDelta (g : ℕ → R) : ℕ → R
  | 0 => g 0
  | e + 1 => g (e + 1) - g e

/-- Every finite local weight is the sum of its divisibility differences. -/
theorem local_delta_telescope (g : ℕ → R) (k : ℕ) :
    (∑ e ∈ range (k + 1), localDelta g e) = g k := by
  induction k with
  | zero => simp [localDelta]
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [localDelta]
      ring

/-- Extend the telescoping sum to a common upper bound. -/
theorem local_delta_telescope_to (g : ℕ → R) (k K : ℕ) (hk : k ≤ K) :
    (∑ e ∈ range (K + 1), if e ≤ k then localDelta g e else 0) = g k := by
  rw [← local_delta_telescope g k]
  symm
  calc
    (∑ e ∈ range (k + 1), localDelta g e) =
        ∑ e ∈ range (k + 1), if e ≤ k then localDelta g e else 0 := by
          apply Finset.sum_congr rfl
          intro e he
          simp only [Finset.mem_range] at he
          simp [show e ≤ k by omega]
    _ = ∑ e ∈ range (K + 1), if e ≤ k then localDelta g e else 0 := by
          apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
          intro e he hnot
          have hn : ¬ e ≤ k := by
            simp only [Finset.mem_range, not_lt] at hnot
            omega
          simp [hn]

/-- Finite weighted event decomposition.  Each input of exponent `k` is
charged to all events `e ≤ k`; no independence is assumed. -/
theorem weighted_tail_expansion {ι : Type*} (s : Finset ι)
    (w : ι → R) (k : ι → ℕ) (g : ℕ → R) (K : ℕ)
    (hk : ∀ i ∈ s, k i ≤ K) :
    (∑ i ∈ s, w i * g (k i)) =
      ∑ e ∈ range (K + 1),
        localDelta g e * (∑ i ∈ s, if e ≤ k i then w i else 0) := by
  calc
    (∑ i ∈ s, w i * g (k i)) =
        ∑ i ∈ s, w i * (∑ e ∈ range (K + 1),
          if e ≤ k i then localDelta g e else 0) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [local_delta_telescope_to g (k i) K (hk i hi)]
    _ = ∑ i ∈ s, ∑ e ∈ range (K + 1),
          if e ≤ k i then localDelta g e * w i else 0 := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro e he
          split_ifs <;> simp_all [mul_comm]
    _ = ∑ e ∈ range (K + 1), ∑ i ∈ s,
          if e ≤ k i then localDelta g e * w i else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ e ∈ range (K + 1),
          localDelta g e * (∑ i ∈ s, if e ≤ k i then w i else 0) := by
          apply Finset.sum_congr rfl
          intro e he
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          split_ifs <;> simp_all

/-- If every positive exponent event has the stated finite weighted mass,
then an arbitrary marked local factor follows by summation by parts. -/
theorem weighted_local_factor {ι : Type*} (s : Finset ι)
    (w : ι → R) (k : ι → ℕ) (g : ℕ → R) (K : ℕ)
    (B r : R) (H : ℕ → R)
    (hk : ∀ i ∈ s, k i ≤ K)
    (hbase : (∑ i ∈ s, w i) = B)
    (htail : ∀ e ∈ range K,
      (∑ i ∈ s, if e + 1 ≤ k i then w i else 0) = r * H (e + 1)) :
    (∑ i ∈ s, w i * g (k i)) =
      g 0 * B + r * ∑ e ∈ range K, (g (e + 1) - g e) * H (e + 1) := by
  rw [weighted_tail_expansion s w k g K hk, Finset.sum_range_succ']
  simp only [localDelta, Nat.zero_le, if_true, hbase]
  have hsum :
      (∑ e ∈ range K, (g (e + 1) - g e) *
        (∑ i ∈ s, if e + 1 ≤ k i then w i else 0)) =
        r * ∑ e ∈ range K, (g (e + 1) - g e) * H (e + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    rw [htail e he]
    ring
  rw [hsum]
  ring

/-- Local factor for a primitive cubic after inserting a general root-event
increment `A`; `b` is the inverse prime and `r` the local root series. -/
def primitiveMarkedFactor (b r A : R) : R :=
  ((1 - b) * r + b * (1 - b)) + r * A

/-- At zero marks the increment is the full smooth divisor factor `r-1`. -/
theorem primitive_smooth_factor (b r : R) :
    primitiveMarkedFactor b r (r - 1) = r ^ 2 - (r - 1) * b - b ^ 2 := by
  unfold primitiveMarkedFactor
  ring

/-- Exact algebra behind comparison with the product of the baseline and
smooth-root factors. -/
theorem primitive_smooth_comparison (b r : R) :
    primitiveMarkedFactor b r (r - 1) - ((1 - b) * r + b * (1 - b)) * r =
      (r - 1) * (r - ((1 - b) * r + b * (1 - b))) := by
  unfold primitiveMarkedFactor
  ring

/-- The marked local weight for one copy on each side of a divisor split. -/
def markedWeight (x y : R) (v : ℕ) : R :=
  ∑ a ∈ range (v + 1), x ^ a * y ^ (v - a)

/-- At exponent one the two divisor choices give the two independent colors. -/
theorem marked_weight_one (x y : R) : markedWeight x y 1 = x + y := by
  simp [markedWeight, Finset.sum_range_succ, add_comm]

/-- The event increment at exponent one is `x+y-1`. -/
theorem marked_delta_one (x y : R) :
    localDelta (markedWeight x y) 1 = x + y - 1 := by
  simp [localDelta, markedWeight, Finset.sum_range_succ, add_comm]

#print axioms local_delta_telescope
#print axioms local_delta_telescope_to
#print axioms weighted_tail_expansion
#print axioms weighted_local_factor
#print axioms primitive_smooth_factor
#print axioms primitive_smooth_comparison
#print axioms marked_weight_one
#print axioms marked_delta_one

end Erdos975MarkedTube975
