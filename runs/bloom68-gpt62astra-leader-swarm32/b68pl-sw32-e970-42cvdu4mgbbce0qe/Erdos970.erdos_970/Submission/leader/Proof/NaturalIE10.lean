import FormalConjecturesUtil
import Submission.Proof.FinalPrice13

/-!
# Finite inclusion–exclusion for natural rough numbers

For a finite set of primes `P`, `rough_sum_eq` expresses the mass avoiding `P` as
an alternating sum of masses on multiples. `rough_compare` sums errors in a
model for those masses, keeping both the main term and the error in product form.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Long10

open Finset

private lemma prod_one_sub_eq {ι : Type*} (P : Finset ι) (g : ι → ℝ) :
    (∏ p ∈ P, (1 - g p)) = ∑ s ∈ P.powerset, (-1 : ℝ) ^ s.card * ∏ p ∈ s, g p := by
  classical
  simpa only [prod_const_one, mul_one] using prod_sub (fun _ : ι ↦ (1 : ℝ)) g P

private lemma prime_prod_dvd_iff {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) :
    (∏ p ∈ s, p) ∣ n ↔ ∀ p ∈ s, p ∣ n := by
  constructor
  · exact fun h p hp ↦ (dvd_prod_of_mem (fun q : ℕ ↦ q) hp).trans h
  · exact prod_dvd_of_isRelPrime fun p hp q hq hpq ↦
      Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq)

/-- Exact inclusion–exclusion for the sum of an arbitrary real weight on the members of
`S` divisible by none of the primes in `P`. The empty subset contributes the full mass. -/
theorem rough_sum_eq (P S : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (f : ℕ → ℝ) :
    (∑ n ∈ S with ∀ p ∈ P, ¬ p ∣ n, f n) =
      ∑ s ∈ P.powerset, (-1 : ℝ) ^ s.card * ∑ n ∈ S with (∏ p ∈ s, p) ∣ n, f n := by
  classical
  have indicator (n : ℕ) : (if ∀ p ∈ P, ¬ p ∣ n then (1 : ℝ) else 0) =
      ∑ s ∈ P.powerset, (-1 : ℝ) ^ s.card * (if (∏ p ∈ s, p) ∣ n then 1 else 0) := by
    calc
      _ = ∏ p ∈ P, (if ¬ p ∣ n then (1 : ℝ) else 0) := prod_boole.symm
      _ = ∏ p ∈ P, (1 - if p ∣ n then (1 : ℝ) else 0) := by
        exact prod_congr rfl fun p _ ↦ by by_cases h : p ∣ n <;> simp [h]
      _ = _ := by
        rw [prod_one_sub_eq]
        refine sum_congr rfl fun s hs ↦ ?_
        simp only [prod_boole, prime_prod_dvd_iff (fun p hp ↦ hP p (mem_powerset.mp hs hp))]
  simp only [sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ ↦ ?_
  calc
    _ = (if ∀ p ∈ P, ¬ p ∣ n then (1 : ℝ) else 0) * f n := by simp [ite_mul]
    _ = _ := by rw [indicator n, sum_mul]; simp only [mul_assoc, ite_mul, one_mul, zero_mul]

/-- If the mass on multiples of each subproduct `d` is within `E * d ^ (-1 + δ)`
of `A / d`, the mass avoiding `P` is within the positive Euler product error of
the sieved main term. No sign assumption on `f` is needed. -/
theorem rough_compare (P S : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (f : ℕ → ℝ) (A E δ : ℝ)
    (h : ∀ s ∈ P.powerset, let d := ∏ p ∈ s, p
      |(∑ n ∈ S with d ∣ n, f n) - A / (d : ℝ)| ≤ E * (d : ℝ) ^ (-1 + δ)) :
    |(∑ n ∈ S with ∀ p ∈ P, ¬ p ∣ n, f n) - A * (∏ p ∈ P, (1 - (p : ℝ)⁻¹))| ≤
      E * (∏ p ∈ P, (1 + (p : ℝ) ^ (-1 + δ))) := by
  classical
  let d (s : Finset ℕ) : ℕ := ∏ p ∈ s, p
  let mass (s : Finset ℕ) : ℝ := ∑ n ∈ S with d s ∣ n, f n
  have model : A * (∏ p ∈ P, (1 - (p : ℝ)⁻¹)) =
      ∑ s ∈ P.powerset, (-1 : ℝ) ^ s.card * (A / (d s : ℝ)) := by
    rw [prod_one_sub_eq, mul_sum]
    refine sum_congr rfl fun s _ ↦ ?_
    simp only [d, Nat.cast_prod, prod_inv_distrib, div_eq_mul_inv]
    ac_rfl
  rw [rough_sum_eq P S hP f, model, ← sum_sub_distrib]
  calc
    _ ≤ ∑ s ∈ P.powerset, |(-1 : ℝ) ^ s.card * mass s - (-1 : ℝ) ^ s.card * (A / (d s : ℝ))| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ P.powerset, E * (d s : ℝ) ^ (-1 + δ) := by
      refine sum_le_sum fun s hs ↦ ?_
      rw [← mul_sub, abs_mul, abs_neg_one_pow, one_mul]
      exact h s hs
    _ = _ := by
      rw [prod_one_add, mul_sum]
      refine sum_congr rfl fun s _ ↦ ?_
      simp only [d, Nat.cast_prod]
      rw [Real.finsetProd_rpow s (fun p : ℕ ↦ (p : ℝ)) (fun p _ ↦ Nat.cast_nonneg p)]

end Erdos970.Long10
