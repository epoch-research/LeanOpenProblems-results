import Submission.SpectralConsequences
import Submission.SpectralEffective

/-!
# Effective fixed-part and doubling corollaries

The computable search also yields explicit (though extremely large) bounds and
complete finite lists for fixed totient parts and fixed odd-multiple doubling
families.
-/

namespace Erdos1003.Spectral

open scoped Nat

/-- Effective index bound for bounded odd-part prime multiplicity. -/
theorem collision_oddOmega_lt_effectiveBound {M n : ℕ}
    (hφ : Nat.totient n = Nat.totient (n+1)) (hΩ : oddOmega (Nat.totient n) ≤ M) :
    n < effectiveCollisionBound M := by
  have hm := (mem_effectiveOddOmegaCollisions M n).mpr ⟨hφ, hΩ⟩
  exact Finset.mem_range.mp (Finset.mem_filter.mp hm).1

/-- Effective index bound for bounded total non-Fermat support. -/
theorem collision_nonFermat_lt_effectiveBound {B n : ℕ}
    (hφ : Nat.totient n = Nat.totient (n+1))
    (hcount : (nonFermatSupport (n*(n+1))).card ≤ B) :
    n < effectiveCollisionBound B := by
  have hm := (mem_effectiveNonFermatCollisions B n).mpr ⟨hφ, hcount⟩
  exact Finset.mem_range.mp (Finset.mem_filter.mp hm).1

/-- The computable bound for a fixed `C` works for all common values `2^k*C`,
without needing `C` to be odd. -/
theorem collision_fixedPart_lt_effectiveBound {C n : ℕ}
    (hφ : Nat.totient n = Nat.totient (n+1))
    (hvalue : ∃ k : ℕ, Nat.totient n = 2^k*C) :
    n < effectiveCollisionBound (oddOmega C) := by
  obtain ⟨k, hk⟩ := hvalue
  have hn : 0 < n := by
    by_contra! hz
    have heq : n = 0 := by omega
    subst n
    norm_num at hφ
  have hC : C ≠ 0 := by
    intro hC0
    simp [hC0] at hk
    exact hn.ne' hk
  apply collision_oddOmega_lt_effectiveBound hφ
  rw [hk, oddOmega_mul (pow_ne_zero k (by norm_num)) hC, oddOmega_two_pow, zero_add]

/-- The exact list for a fixed totient part, obtained by checking finitely many
indices and finitely many exponents. -/
def effectiveFixedPartCollisions (C : ℕ) : Finset ℕ := by
  letI : DecidablePred (fun n : ℕ => Nat.totient n = Nat.totient (n+1) ∧
      ∃ k ∈ Finset.range (Nat.totient n + 1), Nat.totient n = 2^k*C) := fun n => inferInstance
  exact (Finset.range (effectiveCollisionBound (oddOmega C))).filter (fun n =>
    Nat.totient n = Nat.totient (n+1) ∧
      ∃ k ∈ Finset.range (Nat.totient n + 1), Nat.totient n = 2^k*C)

theorem mem_effectiveFixedPartCollisions (C n : ℕ) :
    n ∈ effectiveFixedPartCollisions C ↔
      Nat.totient n = Nat.totient (n+1) ∧ ∃ k : ℕ, Nat.totient n = 2^k*C := by
  constructor
  · intro h
    obtain ⟨hφ, k, _, hk⟩ := (Finset.mem_filter.mp h).2
    exact ⟨hφ, k, hk⟩
  · rintro ⟨hφ, k, hk⟩
    have hn : 0 < n := by
      by_contra! hz
      have heq : n = 0 := by omega
      subst n
      norm_num at hφ
    have hC : 0 < C := by
      have hpos := Nat.totient_pos.mpr hn
      rw [hk] at hpos
      exact Nat.pos_of_mul_pos_left hpos
    have hkpow : k ≤ 2^k := Nat.lt_two_pow_self.le
    have hpow : 2^k ≤ 2^k*C := Nat.le_mul_of_pos_right (2^k) hC
    have hkbound : k ≤ Nat.totient n := by rw [hk]; exact hkpow.trans hpow
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (collision_fixedPart_lt_effectiveBound hφ ⟨k, hk⟩),
      hφ, k, Finset.mem_range.mpr (by omega), hk⟩

/-- A computable bound on the exponent in every collision on the doubling
orbit with fixed odd multiplier `m`. -/
theorem doubling_exponent_lt_effectiveBound (m k : ℕ) (hm : Odd m) (hk : 0 < k)
    (hcollision : Nat.totient (2^k*m) = Nat.totient (2^k*m+1) ∨
      (0 < 2^k*m-1 ∧ Nat.totient (2^k*m) = Nat.totient (2^k*m-1))) :
    k < effectiveCollisionBound (oddOmega (Nat.totient m)) + 1 := by
  let E := 2^k*m
  let T := effectiveCollisionBound (oddOmega (Nat.totient m))
  have hEpos : 0 < E := Nat.mul_pos (Nat.two_pow_pos k) hm.pos
  have hφE : Nat.totient E = 2^(k-1)*Nat.totient m := totient_two_pow_mul_odd m k hm hk
  have hEbound : E ≤ T := by
    rcases hcollision with hplus | ⟨_, hminus⟩
    · have hh := collision_fixedPart_lt_effectiveBound hplus ⟨k-1, hφE⟩
      exact hh.le
    · have heq : E-1+1 = E := Nat.sub_add_cancel (by omega)
      have hφprev : Nat.totient (E-1) = Nat.totient (E-1+1) := by
        simpa [heq] using hminus.symm
      have hvalue : Nat.totient (E-1) = 2^(k-1)*Nat.totient m := hminus.symm.trans hφE
      have hh := collision_fixedPart_lt_effectiveBound hφprev ⟨k-1, hvalue⟩
      omega
  have hkE : k ≤ E := by
    have hkpow : k ≤ 2^k := Nat.lt_two_pow_self.le
    have hpow : 2^k ≤ 2^k*m := Nat.le_mul_of_pos_right (2^k) hm.pos
    exact hkpow.trans hpow
  change k < T + 1
  omega

/-- The exact computable finite list of exponents for a fixed odd multiplier. -/
def effectiveDoublingCollisions (m : ℕ) : Finset ℕ :=
  (Finset.range (effectiveCollisionBound (oddOmega (Nat.totient m)) + 1)).filter (fun k =>
    0 < k ∧ (Nat.totient (2^k*m) = Nat.totient (2^k*m+1) ∨
      (0 < 2^k*m-1 ∧ Nat.totient (2^k*m) = Nat.totient (2^k*m-1))))

theorem mem_effectiveDoublingCollisions (m k : ℕ) (hm : Odd m) :
    k ∈ effectiveDoublingCollisions m ↔
      0 < k ∧ (Nat.totient (2^k*m) = Nat.totient (2^k*m+1) ∨
        (0 < 2^k*m-1 ∧ Nat.totient (2^k*m) = Nat.totient (2^k*m-1))) := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · rintro ⟨hk, hcollision⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (doubling_exponent_lt_effectiveBound m k hm hk hcollision),
      hk, hcollision⟩

end Erdos1003.Spectral
