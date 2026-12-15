import Mathlib

/-!
# Harmonic mass avoiding prime divisors

For every finite cutoff, the harmonic sum over numbers coprime to `k` is at
least `φ(k)/k` times the full harmonic sum.  The proof removes prime divisors
one at a time, using a finite reciprocal-sum bound for multiples.
-/

noncomputable section
open scoped BigOperators
open Finset Nat ArithmeticFunction
namespace Erdos821.HarmonicAvoid

/-- Positive integers at most `z` avoiding all divisors in the set. -/
def avoiding (s : Finset ℕ) (z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 z).filter (fun n => ∀ p ∈ s, ¬p ∣ n)

/-- Reciprocal mass of positive integers avoiding the given divisors. -/
def avoidSum (s : Finset ℕ) (z : ℕ) : ℝ :=
  ∑ n ∈ avoiding s z, (n : ℝ)⁻¹

@[simp] theorem mem_avoiding (s : Finset ℕ) (z n : ℕ) :
    n ∈ avoiding s z ↔ 1 ≤ n ∧ n ≤ z ∧ ∀ p ∈ s, ¬ p ∣ n := by
  simp [avoiding, and_assoc]

theorem avoidSum_nonneg (s : Finset ℕ) (z : ℕ) : 0 ≤ avoidSum s z := by
  exact Finset.sum_nonneg fun n _ => by positivity

theorem avoiding_insert (s : Finset ℕ) (z p : ℕ) :
    avoiding (insert p s) z = (avoiding s z).filter (fun n => ¬ p ∣ n) := by
  ext n
  simp only [mem_avoiding, Finset.mem_filter, Finset.forall_mem_insert]
  tauto

/-- Dividing an avoiding number by one of its factors retains the avoidance. -/
theorem div_mem_avoiding {s : Finset ℕ} {z n p : ℕ}
    (hn : n ∈ avoiding s z) (hp : 0 < p) (hpn : p ∣ n) : n / p ∈ avoiding s z := by
  rw [mem_avoiding] at hn ⊢
  have hnpos : 0 < n := by omega
  refine ⟨Nat.div_pos (Nat.le_of_dvd hnpos hpn) hp, (Nat.div_le_self n p).trans hn.2.1, ?_⟩
  intro q hq hqdiv
  exact hn.2.2 q hq (hqdiv.trans (Nat.div_dvd_of_dvd hpn))

/-- Removing the multiples of `p` costs at most `1/p` of the reciprocal mass. -/
theorem avoidSum_insert_lower (s : Finset ℕ) (z p : ℕ) (hp : 0 < p) :
    (1 - (p : ℝ)⁻¹) * avoidSum s z ≤ avoidSum (insert p s) z := by
  let A := avoiding s z
  let B := A.filter (fun n => p ∣ n)
  let C := B.image (fun n => n / p)
  have hsub : C ⊆ A := by
    intro m hm
    obtain ⟨n, hnB, rfl⟩ := Finset.mem_image.mp hm
    exact div_mem_avoiding (Finset.mem_filter.mp hnB).1 hp (Finset.mem_filter.mp hnB).2
  have hinj : Set.InjOn (fun n : ℕ => n / p) (↑B : Set ℕ) := by
    intro a ha b hb hab
    change a / p = b / p at hab
    have had : p ∣ a := (Finset.mem_filter.mp ha).2
    have hbd : p ∣ b := (Finset.mem_filter.mp hb).2
    calc
      a = p * (a / p) := (Nat.mul_div_cancel' had).symm
      _ = p * (b / p) := by rw [hab]
      _ = b := Nat.mul_div_cancel' hbd
  have hsum : (∑ n ∈ B, (n : ℝ)⁻¹) =
      (p : ℝ)⁻¹ * ∑ m ∈ C, (m : ℝ)⁻¹ := by
    dsimp only [C]
    rw [Finset.sum_image hinj, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hpdiv : p ∣ n := (Finset.mem_filter.mp hn).2
    have hn : (n : ℝ) = (p : ℝ) * ((n / p : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hpdiv).symm
    rw [hn, mul_inv_rev, mul_comm]
  have hC : (∑ m ∈ C, (m : ℝ)⁻¹) ≤ avoidSum s z := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro n _ _
    positivity
  have hremoved : (∑ n ∈ B, (n : ℝ)⁻¹) ≤ (p : ℝ)⁻¹ * avoidSum s z := by
    rw [hsum]
    gcongr
  have hpartition := Finset.sum_filter_add_sum_filter_not A (fun n => p ∣ n)
    (fun n => (n : ℝ)⁻¹)
  change (∑ n ∈ B, (n : ℝ)⁻¹) +
    (∑ n ∈ (avoiding s z).filter (fun n => ¬p ∣ n), (n : ℝ)⁻¹) =
      avoidSum s z at hpartition
  rw [← avoiding_insert] at hpartition
  unfold avoidSum at *
  nlinarith

/-- Removing any finite set of primes retains at least the Euler-product fraction
of the full harmonic sum, uniformly for every finite cutoff. -/
theorem avoidSum_lower (s : Finset ℕ) (z : ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, (1 - (p : ℝ)⁻¹)) * (harmonic z : ℝ) ≤ avoidSum s z := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, one_mul]
      have he : avoiding ∅ z = Finset.Icc 1 z := by simp [avoiding]
      rw [avoidSum, he, harmonic_eq_sum_Icc]
      push_cast
      simp
  | @insert p s hp ih =>
      have hpp : p.Prime := hs p (Finset.mem_insert_self _ _)
      have hss : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
      have ih' := ih hss
      rw [Finset.prod_insert hp, mul_assoc]
      have hf : 0 ≤ 1 - (p : ℝ)⁻¹ := by
        have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_le
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
        have : (p : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hp0).2 hpR
        linarith
      exact (mul_le_mul_of_nonneg_left ih' hf).trans (avoidSum_insert_lower s z p hpp.pos)

theorem avoiding_primeFactors_eq_coprime (k z : ℕ) (hk : k ≠ 0) :
    avoiding k.primeFactors z = (Finset.Icc 1 z).filter (fun n => n.Coprime k) := by
  ext n
  simp only [mem_avoiding, Finset.mem_filter, Finset.mem_Icc, and_assoc]
  refine and_congr_right' (and_congr_right' ?_)
  constructor
  · intro h
    apply Nat.Coprime.symm
    apply Nat.coprime_of_dvd
    intro p hp hpk
    exact h p ((Nat.mem_primeFactors_of_ne_zero hk).2 ⟨hp, hpk⟩)
  · intro h p hp hpn
    have hp' := (Nat.mem_primeFactors_of_ne_zero hk).1 hp
    exact (hp'.1.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hp'.2 h.symm)) hpn

/-- Uniform harmonic lower bound for coprimality, including small cutoffs. -/
theorem coprime_harmonic_lower (k z : ℕ) (hk : k ≠ 0) :
    ((k.totient : ℝ) / k) * (harmonic z : ℝ) ≤
      ∑ n ∈ (Finset.Icc 1 z).filter (fun n => n.Coprime k), (n : ℝ)⁻¹ := by
  have h := avoidSum_lower k.primeFactors z (fun p hp => Nat.prime_of_mem_primeFactors hp)
  rw [avoidSum, avoiding_primeFactors_eq_coprime _ _ hk] at h
  have hEuler : (k.totient : ℝ) = (k : ℝ) *
      ∏ p ∈ k.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hQ := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors k)
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub,
      Rat.cast_one, Rat.cast_inv] using hQ
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [hEuler, mul_div_cancel_left₀ _ hkR]
  exact h

#print axioms coprime_harmonic_lower
end Erdos821.HarmonicAvoid
