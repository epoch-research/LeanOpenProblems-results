import Mathlib

namespace Erdos126
open Finset

/-- All prime factors occurring in a restricted pair sum. -/
def primeSet (A : Finset ℕ) : Finset ℕ := (∏ z ∈ A.offDiag, (z.1 + z.2)).primeFactors

theorem primeSet_prime {A : Finset ℕ} {p : ℕ} (hp : p ∈ primeSet A) : p.Prime :=
  Nat.prime_of_mem_primeFactors hp

theorem prod_sums_pos (A : Finset ℕ) : 0 < ∏ z ∈ A.offDiag, (z.1 + z.2) := by
  apply Finset.prod_pos
  intro z hz
  have h := (Finset.mem_offDiag.mp hz).2.2
  omega

theorem pair_support (A : Finset ℕ) {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    ((a+b)/Nat.gcd a b).primeFactors ⊆ primeSet A := by
  apply Nat.primeFactors_mono _ (prod_sums_pos A).ne'
  have hmem : (a,b) ∈ A.offDiag := mem_offDiag.mpr ⟨ha,hb,hab⟩
  exact (Nat.div_dvd_of_dvd (dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))).trans
    (Finset.dvd_prod_of_mem (fun z : ℕ × ℕ => z.1 + z.2) hmem)

theorem logsum_eq (S : Finset ℕ) (m : ℕ) (hs : m.primeFactors ⊆ S) :
    ∑ p ∈ S, Real.log (p : ℝ) * m.factorization p = Real.log (m : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization m, Finsupp.sum, Nat.support_factorization]
  simp_rw [mul_comm (Real.log (_ : ℝ))]
  symm
  apply sum_subset hs
  intro p hp hn
  have h := Finsupp.notMem_support_iff.mp ((Nat.support_factorization m).symm ▸ hn)
  simp [h]

theorem logsum_le (S : Finset ℕ) (m : ℕ) :
    ∑ p ∈ S, Real.log (p : ℝ) * m.factorization p ≤ Real.log (m : ℝ) := by
  rw [← logsum_eq (S ∪ m.primeFactors) m Finset.subset_union_right]
  apply sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
  intro p hp hn
  have hp' := Nat.prime_of_mem_primeFactors ((Finset.mem_union.mp hp).resolve_left hn)
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp'.one_lt.le)
  positivity

theorem normminus_le_normplus (a b : ℕ) : (Nat.dist a b) / Nat.gcd a b ≤ (a+b) / Nat.gcd a b := by
  apply Nat.div_le_div_right
  unfold Nat.dist
  omega

theorem level_weight_le_log {p e m : ℕ} (hp : p.Prime) (hm : 0 < m) (hd : p^e ∣ m) :
    (e : ℝ) * Real.log (p : ℝ) ≤ Real.log (m : ℝ) := by
  rw [← Real.log_pow]
  apply Real.log_le_log (by have := hp.pos; positivity)
  exact_mod_cast Nat.le_of_dvd hm hd

end Erdos126
