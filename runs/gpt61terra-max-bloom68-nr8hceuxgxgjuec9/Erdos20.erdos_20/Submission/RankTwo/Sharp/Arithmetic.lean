import Submission.RankTwo.AllK

/-!
# Arithmetic for the Chvátal–Hanson component count

A graph component on `n` vertices has at most `n*d/2` edges by the degree
bound and at most `n*(n-1)/2` edges by simplicity.  Its matching-budget
charge is `n/2`.  Only an odd component with charge at least `ceil(d/2)`
can contribute more than `d` times that charge; its surplus is at most
`floor(d/2)`.  The following statements formalize this calculation.
-/

namespace Erdos20SharpRankTwo

open Finset
open scoped BigOperators

/-- Components that may contribute a positive surplus over `d * (n/2)`. -/
def exceptional (d n : ℕ) : Prop := n % 2 = 1 ∧ (d + 1) / 2 ≤ n / 2

instance (d n : ℕ) : Decidable (exceptional d n) := by
  unfold exceptional
  infer_instance

/-- The local numerical edge bound from the degree and simplicity bounds. -/
theorem component_arithmetic (d n m : ℕ)
    (hdeg : 2 * m ≤ n * d) (hsimple : 2 * m ≤ n * (n - 1)) :
    m ≤ d * (n / 2) + if exceptional d n then d / 2 else 0 := by
  classical
  by_cases hodd : n % 2 = 1
  · by_cases hlarge : (d + 1) / 2 ≤ n / 2
    · have hn : n = 2 * (n / 2) + 1 := by omega
      have hd : d ≤ 2 * (d / 2) + 1 := by omega
      simp only [exceptional, hodd, hlarge, and_self, ↓reduceIte]
      nlinarith
    · have hn : n = 2 * (n / 2) + 1 := by omega
      have hnm : n - 1 = 2 * (n / 2) := by omega
      have hsmall : n ≤ d := by omega
      simp only [exceptional, hodd, hlarge, and_false, ↓reduceIte, add_zero]
      nlinarith
  · have heven : n % 2 = 0 := by omega
    have hn : n = 2 * (n / 2) := by omega
    simp only [exceptional, hodd, false_and, ↓reduceIte, add_zero]
    nlinarith

/-- Componentwise optimization for any matching budget `ν`.  The integer
    division on the right is essential: small components never carry surplus. -/
theorem component_sum_arithmetic {ι : Type} [DecidableEq ι]
    (I : Finset ι) (n m : ι → ℕ) (d ν s : ℕ) (hd : 1 ≤ d)
    (hdeg : ∀ i ∈ I, 2 * m i ≤ n i * d)
    (hsimple : ∀ i ∈ I, 2 * m i ≤ n i * (n i - 1))
    (hbudget : s + ∑ i ∈ I, n i / 2 ≤ ν) :
    s * d + ∑ i ∈ I, m i ≤ d * ν + (d / 2) * (ν / ((d + 1) / 2)) := by
  classical
  let J := I.filter (fun i => exceptional d (n i))
  let k := (d + 1) / 2
  let t := d / 2
  have hk : 0 < k := by dsimp [k]; omega
  have hJsub : J ⊆ I := Finset.filter_subset _ _
  have hJbudget : J.card * k ≤ ∑ i ∈ I, n i / 2 := by
    calc
      J.card * k = ∑ _i ∈ J, k := by simp
      _ ≤ ∑ i ∈ J, n i / 2 := by
        apply Finset.sum_le_sum
        intro i hi
        exact (Finset.mem_filter.mp hi).2.2
      _ ≤ ∑ i ∈ I, n i / 2 := Finset.sum_le_sum_of_subset hJsub
  have hJν : J.card * k ≤ ν := le_trans hJbudget (by omega)
  have hJcard : J.card ≤ ν / k := (Nat.le_div_iff_mul_le hk).mpr hJν
  have hlocal : (∑ i ∈ I, m i) ≤ d * (∑ i ∈ I, n i / 2) + t * J.card := by
    calc
      (∑ i ∈ I, m i) ≤ ∑ i ∈ I, (d * (n i / 2) +
          if exceptional d (n i) then t else 0) := by
        apply Finset.sum_le_sum
        intro i hi
        exact component_arithmetic d (n i) (m i) (hdeg i hi) (hsimple i hi)
      _ = d * (∑ i ∈ I, n i / 2) + t * J.card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have he : (∑ i ∈ I, if exceptional d (n i) then t else 0) = t * J.card := by
          rw [← Finset.sum_filter]
          simp [J, Nat.mul_comm]
        rw [he]
  have hrem : t * J.card ≤ t * (ν / k) := Nat.mul_le_mul_left t hJcard
  have hlinear : s * d + d * (∑ i ∈ I, n i / 2) ≤ d * ν := by
    have hm := Nat.mul_le_mul_left d hbudget
    nlinarith
  dsimp only [k, t] at hlocal hrem ⊢
  omega

end Erdos20SharpRankTwo
