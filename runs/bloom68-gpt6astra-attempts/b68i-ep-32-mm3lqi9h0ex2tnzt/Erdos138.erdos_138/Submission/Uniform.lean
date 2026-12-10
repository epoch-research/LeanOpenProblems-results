import Submission.CRT
import Submission.Threshold
import Submission.PrimeSums
import Submission.MersenneProduct

/-!
# The uniform positive lower bound from the distinct-prime CRT construction

For every `k ≥ 8`, this file proves

`(161/256) * (k-1) * 2^(k-1) ≤ W(k)-1`.

Here `W` is `Erdos138Threshold.W`, whose definitions agree with the original
specification. The unfinished specification itself is not imported or used.
The right-hand side is natural subtraction followed by the cast to the reals.
This is a uniform bound of order `k * 2^k`, not a proof of the root-growth
conjecture.
-/

open scoped BigOperators

namespace Erdos138Uniform

open Erdos138Threshold

/-- Convert the CRT coloring into the specification's set-based AP predicate.
`ZMod 2` is definitionally `Fin 2`; the interval and the progression length are
exactly those of the CRT construction. -/
theorem exists_bad_coloring_of_prime_set (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p) (hM : 1 ≤ ∑ p ∈ s, p) :
    ∃ C : Finset.Icc 1 ((∑ p ∈ s, p) * (∏ p ∈ s, (2 ^ p - 1))) → Fin 2,
      ¬ ContainsMonoAPofLength C ((∑ p ∈ s, p) + 1) := by
  classical
  obtain ⟨c, hc⟩ := Erdos138CRT.exists_coloring_no_monochromatic_AP
    (fun p : s => (p : ℕ)) (fun p => hs p p.property) Subtype.val_injective
  simp only [Finset.sum_coe_sort s (fun p : ℕ => p),
    Finset.prod_coe_sort s (fun p : ℕ => 2 ^ p - 1)] at hc
  let C : Finset.Icc 1 ((∑ p ∈ s, p) * (∏ p ∈ s, (2 ^ p - 1))) → Fin 2 :=
    fun n => c n.val
  refine ⟨C, ?_⟩
  intro h
  obtain ⟨a, d, hd, f, hf, b, hb⟩ :=
    (contains_iff_progression C (by omega : 2 ≤ (∑ p ∈ s, p) + 1)).mp h
  have ha : 1 ≤ a := by
    have h0 := (Finset.mem_Icc.mp (f ⟨0, Nat.zero_lt_succ _⟩).property).1
    simpa only [hf, Fin.val_mk, Nat.zero_mul, Nat.add_zero] using h0
  have hend : a + (∑ p ∈ s, p) * d ≤
      (∑ p ∈ s, p) * (∏ p ∈ s, (2 ^ p - 1)) := by
    have hlast := (Finset.mem_Icc.mp (f ⟨∑ p ∈ s, p, Nat.lt_succ_self _⟩).property).2
    simpa only [hf, Fin.val_mk] using hlast
  apply hc a d ha hd hend
  refine ⟨b, fun j hj => ?_⟩
  have hcol := hb ⟨j, Nat.lt_succ_iff.mpr hj⟩
  change c ((f ⟨j, Nat.lt_succ_iff.mpr hj⟩).val) = b at hcol
  simpa only [hf, Fin.val_mk] using hcol

/-- The strict finite threshold consequence for an arbitrary nonempty prime set. -/
theorem prime_set_mul_period_lt_W (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p) (hM : 1 ≤ ∑ p ∈ s, p) :
    (∑ p ∈ s, p) * (∏ p ∈ s, (2 ^ p - 1)) < W ((∑ p ∈ s, p) + 1) :=
  lt_W_iff_exists_bad_coloring.mpr (exists_bad_coloring_of_prime_set s hs hM)

/-- The interval length is bounded by the natural number `W(M+1)-1`. -/
theorem prime_set_mul_period_le_W_sub_one (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p) (hM : 1 ≤ ∑ p ∈ s, p) :
    (∑ p ∈ s, p) * (∏ p ∈ s, (2 ^ p - 1)) ≤ W ((∑ p ∈ s, p) + 1) - 1 := by
  have := prime_set_mul_period_lt_W s hs hM
  omega

/-- The uniform bound, with the predecessor formed in the natural numbers. -/
theorem uniform_lower_bound_pred (k : ℕ) (hk : 8 ≤ k) :
    (161 : ℝ) / 256 * ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - 1) ≤
      ((W k - 1 : ℕ) : ℝ) := by
  obtain ⟨s, hs, hsum⟩ := Erdos138PrimeSums.exists_sum_distinct_primes (k - 1) (by omega)
  have hQ := Erdos138MersenneProduct.mersenne_product_lower s hs
  have hMQ := prime_set_mul_period_le_W_sub_one s hs (by omega)
  have hsucc : k - 1 + 1 = k := by omega
  rw [hsum] at hQ hMQ
  rw [hsucc] at hMQ
  calc
    (161 : ℝ) / 256 * ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - 1) =
        ((k - 1 : ℕ) : ℝ) * ((161 / 256 : ℝ) * (2 : ℝ) ^ (k - 1)) := by ring
    _ ≤ ((k - 1 : ℕ) : ℝ) * (((∏ p ∈ s, (2 ^ p - 1 : ℕ)) : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg _)
    _ ≤ ((W k - 1 : ℕ) : ℝ) := by exact_mod_cast hMQ

/-- **Uniform positive bound with constant `161/256`, valid for every `k ≥ 8`.**
The factor `k-1` on the left is real subtraction; the right-hand side is the
cast of the natural predecessor of the van der Waerden number. -/
theorem uniform_lower_bound (k : ℕ) (hk : 8 ≤ k) :
    (161 : ℝ) / 256 * ((k : ℝ) - 1) * (2 : ℝ) ^ (k - 1) ≤
      ((W k - 1 : ℕ) : ℝ) := by
  simpa only [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] using
    uniform_lower_bound_pred k hk

end Erdos138Uniform
