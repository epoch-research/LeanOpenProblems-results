import FormalConjecturesUtil

/-!
A valuation identity for a finite sum of distinct powers.  For a prime p dividing R, any nonempty sum of
*distinct* powers of R has p-adic valuation equal to the least exponent
 times v_p(R).  This is only an ingredient, not a proof of the full
infinite construction or of Erdos 172.  Spec.lean is not imported or changed.
-/
set_option linter.style.moduleDocstring false
set_option maxRecDepth 1000000
set_option maxHeartbeats 100000000

namespace ValuationRay172

variable {p R : ℕ} [Fact (Nat.Prime p)]

theorem val_pow_mul_one_add (hp : p ∣ R) (hR : R ≠ 0) (e z : ℕ) :
    padicValNat p (R^e * (1 + R*z)) = e * padicValNat p R := by
  have hd : p ∣ R*z := dvd_mul_of_dvd_left hp z
  have hnot : ¬p ∣ 1 + R*z := by
    intro h
    have h1 : p ∣ 1 := (Nat.dvd_add_left hd).mp h
    exact (Fact.out : Nat.Prime p).not_dvd_one h1
  rw [padicValNat.mul (pow_ne_zero e hR) (by omega),
      padicValNat.eq_zero_of_not_dvd hnot, Nat.add_zero, padicValNat.pow]

theorem val_sum_distinct_powers (hp : p ∣ R) (hR : R ≠ 0)
    (F : Finset ℕ) (hne : F.Nonempty) :
    padicValNat p (∑ i ∈ F, R^i) = (F.min' hne) * padicValNat p R := by
  let m := F.min' hne
  have hm : m ∈ F := Finset.min'_mem F hne
  have hdiv : R^(m+1) ∣ ∑ i ∈ F.erase m, R^i := by
    apply Finset.dvd_sum
    intro i hi
    have hmem : i ∈ F := (Finset.mem_erase.mp hi).2
    have hneq : i ≠ m := (Finset.mem_erase.mp hi).1
    have hle : m ≤ i := Finset.min'_le F i hmem
    exact Nat.pow_dvd_pow R (by omega)
  obtain ⟨z, hz⟩ := hdiv
  have hsum : (∑ i ∈ F, R^i) = R^m + ∑ i ∈ F.erase m, R^i := by
    exact (Finset.add_sum_erase F (fun i => R^i) hm).symm
  rw [hsum, hz]
  have heq : R^m + R^(m+1)*z = R^m*(1+R*z) := by
    rw [pow_succ]
    ring
  rw [heq]
  exact val_pow_mul_one_add hp hR m z

#print axioms val_pow_mul_one_add
#print axioms val_sum_distinct_powers
end ValuationRay172
