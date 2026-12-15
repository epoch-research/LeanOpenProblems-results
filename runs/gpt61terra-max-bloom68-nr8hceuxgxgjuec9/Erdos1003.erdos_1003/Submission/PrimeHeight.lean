import FormalConjecturesUtil

/-!
# Prime-indexed completely additive heights

For a fixed prime `r`, the height defined here tracks the appearances of `r`
in predecessor factorizations.  It turns the normalized totient equality
`φ(x)/x = φ(y)/y` into equality of the prime supports of `x` and `y`.
This is a structural result; it does not settle the unit-shift problem.
-/

namespace Erdos1003.PrimeHeight

open scoped Nat
open Finset

/-- Prime weight with an extra unit at the chosen prime. -/
def primeWeightAt (r n : ℕ) : ℕ :=
  (if n = r then 1 else 0) +
    ((n - 1).primeFactors.attach).sum fun q =>
      (n - 1).factorization q.val * primeWeightAt r q.val
termination_by n
decreasing_by
  obtain ⟨_, hqdiv, hnne⟩ := Nat.mem_primeFactors.mp q.property
  have hle : q.val ≤ n - 1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hnne) hqdiv
  omega

/-- The completely additive extension of the prime weight. -/
def heightAt (r n : ℕ) : ℕ := n.factorization.sum fun p e => e * primeWeightAt r p

@[simp] theorem heightAt_one (r : ℕ) : heightAt r 1 = 0 := by
  simp [heightAt]

theorem heightAt_mul (r : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    heightAt r (a*b) = heightAt r a + heightAt r b := by
  rw [heightAt, Nat.factorization_mul ha hb]
  apply Finsupp.sum_add_index <;> simp [add_mul]

theorem heightAt_prime (r : ℕ) {p : ℕ} (hp : Nat.Prime p) :
    heightAt r p = primeWeightAt r p := by
  simp [heightAt, hp.factorization, Finsupp.sum_single_index]

theorem primeWeightAt_step (r n : ℕ) :
    primeWeightAt r n = (if n = r then 1 else 0) + heightAt r (n-1) := by
  rw [primeWeightAt, heightAt, Finsupp.sum]
  congr 1
  exact Finset.sum_attach (n-1).primeFactors
    (fun q => (n-1).factorization q * primeWeightAt r q)

theorem heightAt_prime_step (r : ℕ) {p : ℕ} (hp : Nat.Prime p) :
    heightAt r p = heightAt r (p-1) + if p = r then 1 else 0 := by
  rw [heightAt_prime r hp, primeWeightAt_step]
  omega

theorem heightAt_prod {α : Type*} (r : ℕ) (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, f x ≠ 0) :
    heightAt r (∏ x ∈ s, f x) = ∑ x ∈ s, heightAt r (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, f x ≠ 0 := by
      intro x hx
      exact hf x (Finset.mem_insert_of_mem hx)
    rw [Finset.prod_insert ha, heightAt_mul r hfa (Finset.prod_ne_zero_iff.mpr hfs),
      Finset.sum_insert ha, ih hfs]

/-- Applying the totient removes precisely the indicator for the chosen prime. -/
theorem heightAt_totient {r n : ℕ} (hr : Nat.Prime r) (hn : 0 < n) :
    heightAt r (Nat.totient n) + (if r ∣ n then 1 else 0) = heightAt r n := by
  let S := n.primeFactors
  have hps : ∀ p ∈ S, p ≠ 0 := by
    intro p hp
    exact (Nat.mem_primeFactors.mp hp).1.ne_zero
  have hpms : ∀ p ∈ S, p - 1 ≠ 0 := by
    intro p hp
    have h := (Nat.mem_primeFactors.mp hp).1.two_le
    omega
  have hsum : (∑ p ∈ S, heightAt r p) = (∑ p ∈ S, heightAt r (p-1)) +
      (if r ∈ S then 1 else 0) := by
    calc
      (∑ p ∈ S, heightAt r p) =
          ∑ p ∈ S, (heightAt r (p-1) + if p = r then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro p hp
            exact heightAt_prime_step r (Nat.mem_primeFactors.mp hp).1
      _ = (∑ p ∈ S, heightAt r (p-1)) + (∑ p ∈ S, if p = r then 1 else 0) := by
            rw [Finset.sum_add_distrib]
      _ = _ := by simp
  have hmem : r ∈ S ↔ r ∣ n := by
    simp [S, Nat.mem_primeFactors, hr, hn.ne']
  have heq := congrArg (heightAt r) (Nat.totient_mul_prod_primeFactors n)
  change heightAt r (Nat.totient n * ∏ p ∈ S, p) =
    heightAt r (n * ∏ p ∈ S, (p-1)) at heq
  have hprod1 : heightAt r (∏ p ∈ S, p) = ∑ p ∈ S, heightAt r p := by
    simpa only [id_eq] using heightAt_prod r S id hps
  have hprod2 : heightAt r (∏ p ∈ S, (p-1)) = ∑ p ∈ S, heightAt r (p-1) :=
    heightAt_prod r S (fun p => p-1) hpms
  rw [heightAt_mul r (Nat.totient_pos.mpr hn).ne' (Finset.prod_ne_zero_iff.mpr hps),
    heightAt_mul r hn.ne' (Finset.prod_ne_zero_iff.mpr hpms), hprod1, hprod2] at heq
  have hif : (if r ∈ S then 1 else 0) = (if r ∣ n then 1 else 0) := by
    split_ifs <;> simp_all
  omega

/-- Equal normalized totients force exactly the same prime support. -/
theorem support_eq_of_normalized_totient_eq {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (heq : Nat.totient x * y = Nat.totient y * x) :
    x.primeFactors = y.primeFactors := by
  ext p
  by_cases hp : Nat.Prime p
  · have h := congrArg (heightAt p) heq
    rw [heightAt_mul p (Nat.totient_pos.mpr hx).ne' hy.ne',
      heightAt_mul p (Nat.totient_pos.mpr hy).ne' hx.ne'] at h
    have h1 := heightAt_totient hp hx
    have h2 := heightAt_totient hp hy
    have hxi : p ∈ x.primeFactors ↔ p ∣ x := by
      simp [Nat.mem_primeFactors, hp, hx.ne']
    have hyi : p ∈ y.primeFactors ↔ p ∣ y := by
      simp [Nat.mem_primeFactors, hp, hy.ne']
    rw [hxi, hyi]
    by_cases hxd : p ∣ x <;> by_cases hyd : p ∣ y <;>
      simp_all only [if_pos, if_neg, iff_self, iff_true, iff_false, not_true_eq_false,
        not_false_eq_true] <;> omega
  · simp [Nat.mem_primeFactors, hp]

/-- Conversely, the normalized totient depends only on the prime support. -/
theorem normalized_totient_eq_of_support_eq {x y : ℕ}
    (hxy : x.primeFactors = y.primeFactors) :
    Nat.totient x * y = Nat.totient y * x := by
  let C : ℚ := ∏ p ∈ x.primeFactors, (1 - (p : ℚ)⁻¹)
  have hxC : (Nat.totient x : ℚ) = (x : ℚ) * C := by
    simpa [C] using Nat.totient_eq_mul_prod_factors x
  have hyC : (Nat.totient y : ℚ) = (y : ℚ) * C := by
    simpa [C, ← hxy] using Nat.totient_eq_mul_prod_factors y
  have heq : (Nat.totient x : ℚ) * y = (Nat.totient y : ℚ) * x := by
    rw [hxC, hyC]
    ring
  exact_mod_cast heq

/-- The normalized totient is a complete invariant of prime support. -/
theorem normalized_totient_eq_iff_support_eq {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    Nat.totient x * y = Nat.totient y * x ↔ x.primeFactors = y.primeFactors :=
  ⟨support_eq_of_normalized_totient_eq hx hy, normalized_totient_eq_of_support_eq⟩

end Erdos1003.PrimeHeight
