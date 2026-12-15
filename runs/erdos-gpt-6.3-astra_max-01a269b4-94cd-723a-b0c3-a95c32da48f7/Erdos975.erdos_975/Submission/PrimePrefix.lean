import Mathlib

namespace Erdos975

/-- Split the ordered prime factors of `m` after the longest prefix with product at most `X`.
If the suffix is empty, use `X + 1` in place of the next prime. -/
lemma prime_prefix {m X : ℕ} (hX : 0 < X) (hm : 0 < m) :
    ∃ a b p : ℕ, m = a * b ∧ a ≤ X ∧ X < a * p ∧
      (∀ q ∈ a.primeFactors, q ≤ p) ∧ (∀ q ∈ b.primeFactors, p ≤ q) := by
  classical
  let P (a : ℕ) := ∃ b : ℕ, m = a * b ∧
    ∀ q ∈ a.primeFactors, ∀ r ∈ b.primeFactors, q ≤ r
  have h1 : P 1 := ⟨m, (one_mul m).symm, by simp⟩
  let a := Nat.findGreatest P X
  have haX : a ≤ X := Nat.findGreatest_le X
  obtain ⟨b, hab, hord⟩ := Nat.findGreatest_spec (P := P) (Nat.succ_le_of_lt hX) h1
  have ha : 0 < a := Nat.le_findGreatest (P := P) (Nat.succ_le_of_lt hX) h1
  by_cases hb1 : b = 1
  · refine ⟨a, b, X + 1, hab, haX, Nat.le_mul_of_pos_left _ ha, ?_, by simp [hb1]⟩
    exact fun q hq => (Nat.le_of_mem_primeFactors hq).trans (haX.trans (Nat.le_succ X))
  have hb : b ≠ 0 := right_ne_zero_of_mul (show a * b ≠ 0 by rw [← hab]; exact hm.ne')
  have hp := Nat.minFac_prime hb1
  have hleft : ∀ q ∈ a.primeFactors, q ≤ b.minFac :=
    fun q hq => hord q hq _ (hp.mem_primeFactors (Nat.minFac_dvd b) hb)
  have hright : ∀ r ∈ b.primeFactors, b.minFac ≤ r :=
    fun r hr => Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hr).two_le
      (Nat.dvd_of_mem_primeFactors hr)
  refine ⟨a, b, b.minFac, hab, haX, ?_, hleft, hright⟩
  -- Moving the least prime of `b` to `a` preserves the ordering, so it must exceed the bound.
  have hlt : a < a * b.minFac := lt_mul_of_one_lt_right ha hp.one_lt
  refine lt_of_not_ge fun hle => Nat.findGreatest_is_greatest hlt hle ?_
  obtain ⟨c, hc⟩ := Nat.minFac_dvd b
  have hcb : c ∣ b := ⟨b.minFac, hc.trans (mul_comm _ _)⟩
  refine ⟨c, by rw [mul_assoc, ← hc, ← hab], ?_⟩
  intro q hq r hr
  refine le_trans ?_ (hright r (Nat.primeFactors_mono hcb hb hr))
  rw [Nat.primeFactors_mul ha.ne' hp.ne_zero, hp.primeFactors, Finset.mem_union,
    Finset.mem_singleton] at hq
  exact hq.elim (hleft q) Eq.le

end Erdos975
