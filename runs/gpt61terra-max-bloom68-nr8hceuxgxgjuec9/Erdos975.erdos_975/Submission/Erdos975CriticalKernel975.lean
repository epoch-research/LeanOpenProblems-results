import Submission.Erdos975RootResidues
import Submission.Erdos975CriticalCofactor975
import Mathlib

/-!
Finite root-class and power-base bookkeeping for the critical-kernel
elimination.  No analytic root mean, larger sieve, p-adic theorem, moment,
or divisor-sum asymptotic is asserted in this module.  It imports no
admitted declaration from the specification.
-/

open Polynomial Finset
open scoped ArithmeticFunction.Omega
open ArithmeticFunction

namespace Erdos975CriticalKernel975

/-- Polynomial root divisibility is invariant when an input is replaced by
its standard representative modulo the modulus. -/
theorem root_at_mod (f : ℤ[X]) (m n : ℕ)
    (h : (m : ℤ) ∣ f.eval (n : ℤ)) :
    (m : ℤ) ∣ f.eval ((n % m : ℕ) : ℤ) := by
  apply (Erdos975RootResidues.isRoot_natCast_iff_dvd f m (n % m)).1
  have hr := (Erdos975RootResidues.isRoot_natCast_iff_dvd f m n).2 h
  simpa only [ZMod.natCast_mod] using hr

/-- Reduction modulo `m` is injective on an interval whose length is less
than `m`; in particular this holds for `(Y, 2Y]` when `Y < m`. -/
theorem mod_inj_on_dyadic (Y m : ℕ) (hm : Y < m) :
    Set.InjOn (fun n : ℕ => n % m) (↑(Ioc Y (2 * Y)) : Set ℕ) := by
  intro a ha b hb hab
  have ha' := Finset.mem_Ioc.mp ha
  have hb' := Finset.mem_Ioc.mp hb
  have hab' : Nat.ModEq m a b := hab
  apply Nat.le_antisymm
  · apply hab'.le_of_lt_add
    omega
  · apply hab'.symm.le_of_lt_add
    omega

/-- For a modulus exceeding the interval length, actual integer-polynomial
roots in the interval inject into all standard root representatives. -/
theorem dyadic_root_count_le (f : ℤ[X]) (Y m : ℕ) (hm : Y < m) :
    ((Ioc Y (2 * Y)).filter (fun n : ℕ => (m : ℤ) ∣ f.eval (n : ℤ))).card ≤
      Erdos975RootResidues.congruenceRootCount f m := by
  classical
  unfold Erdos975RootResidues.congruenceRootCount
  apply Finset.card_le_card_of_injOn (fun n : ℕ => n % m)
  · intro n hn
    have hn' := Finset.mem_filter.mp hn
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), root_at_mod f m n hn'.2⟩
  · intro a ha b hb hab
    exact mod_inj_on_dyadic Y m hm (Finset.mem_filter.mp ha).1
      (Finset.mem_filter.mp hb).1 hab

/-- Count inputs once, and then overcount by all admissible bases and all
actual root classes.  No coprimality or primality is assumed. -/
theorem dyadic_power_event_le_roots (f : ℤ[X]) (Y k : ℕ)
    (T : Finset ℕ) (hT : ∀ b ∈ T, Y < b ^ k) :
    ((Ioc Y (2 * Y)).filter (fun n : ℕ =>
      ∃ b ∈ T, ((b ^ k : ℕ) : ℤ) ∣ f.eval (n : ℤ))).card ≤
      ∑ b ∈ T, Erdos975RootResidues.congruenceRootCount f (b ^ k) := by
  classical
  calc
    ((Ioc Y (2 * Y)).filter (fun n : ℕ =>
        ∃ b ∈ T, ((b ^ k : ℕ) : ℤ) ∣ f.eval (n : ℤ))).card ≤
      (T.biUnion (fun b => (Ioc Y (2 * Y)).filter (fun n : ℕ =>
        ((b ^ k : ℕ) : ℤ) ∣ f.eval (n : ℤ)))).card := by
          apply Finset.card_le_card
          intro n hn
          obtain ⟨hnI, b, hb, hdiv⟩ := Finset.mem_filter.mp hn
          apply Finset.mem_biUnion.mpr
          exact ⟨b, hb, Finset.mem_filter.mpr ⟨hnI, hdiv⟩⟩
    _ ≤ ∑ b ∈ T, ((Ioc Y (2 * Y)).filter (fun n : ℕ =>
        ((b ^ k : ℕ) : ℤ) ∣ f.eval (n : ℤ))).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ b ∈ T, Erdos975RootResidues.congruenceRootCount f (b ^ k) := by
      apply Finset.sum_le_sum
      intro b hb
      exact dyadic_root_count_le f Y (b ^ k) (hT b hb)

/-- The critical threshold in degree at least three forces the modulus to
exceed the dyadic interval length. -/
theorem critical_power_gt_interval (Y n b d k : ℕ)
    (hd : 3 ≤ d) (hn : Y < n) (hpow : n ^ (d - 1) ≤ b ^ k) :
    Y < b ^ k := by
  have hd' : d - 1 ≠ 0 := by omega
  have hn' : n ≤ n ^ (d - 1) := Nat.le_self_pow hd' n
  omega

/-- At the critical threshold, the root-class union bound holds for an
arbitrary finite set of bases, even when some unused bases have small
powers. -/
theorem critical_power_event_le_roots (f : ℤ[X]) (Y d k : ℕ)
    (T : Finset ℕ) (hd : 3 ≤ d) :
    ((Ioc Y (2 * Y)).filter (fun n : ℕ =>
      ∃ b ∈ T, n ^ (d - 1) ≤ b ^ k ∧
        ((b ^ k : ℕ) : ℤ) ∣ f.eval (n : ℤ))).card ≤
      ∑ b ∈ T, Erdos975RootResidues.congruenceRootCount f (b ^ k) := by
  classical
  let U := T.filter (fun b => Y < b ^ k)
  have hU : ∀ b ∈ U, Y < b ^ k := by
    intro b hb
    exact (Finset.mem_filter.mp hb).2
  calc
    ((Ioc Y (2 * Y)).filter (fun n : ℕ =>
      ∃ b ∈ T, n ^ (d - 1) ≤ b ^ k ∧
        ((b ^ k : ℕ) : ℤ) ∣ f.eval (n : ℤ))).card ≤
      ((Ioc Y (2 * Y)).filter (fun n : ℕ =>
        ∃ b ∈ U, ((b ^ k : ℕ) : ℤ) ∣ f.eval (n : ℤ))).card := by
          apply Finset.card_le_card
          intro n hn
          obtain ⟨hnI, b, hb, hpow, hdiv⟩ := Finset.mem_filter.mp hn
          have hnY := (Finset.mem_Ioc.mp hnI).1
          have hbU : b ∈ U := Finset.mem_filter.mpr
            ⟨hb, critical_power_gt_interval Y n b d k hd hnY hpow⟩
          exact Finset.mem_filter.mpr ⟨hnI, b, hbU, hdiv⟩
    _ ≤ ∑ b ∈ U, Erdos975RootResidues.congruenceRootCount f (b ^ k) :=
      dyadic_power_event_le_roots f Y k U hU
    _ ≤ ∑ b ∈ T, Erdos975RootResidues.congruenceRootCount f (b ^ k) :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- A near-critical base is at most `L*n` whenever `k ≥ d-1`.
This integer-power formulation avoids fractional powers and rounding. -/
theorem near_critical_base_le (n b L d k : ℕ)
    (hn : 0 < n) (hk : 0 < k) (hdk : d - 1 ≤ k)
    (hnear : b ^ k ≤ L ^ k * n ^ (d - 1)) : b ≤ L * n := by
  apply (Nat.pow_le_pow_iff_left (by omega : k ≠ 0)).1
  calc
    b ^ k ≤ L ^ k * n ^ (d - 1) := hnear
    _ ≤ L ^ k * n ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn hdk)
    _ = (L * n) ^ k := (mul_pow L n k).symm

/-- The finite root-weighted Markov step for a factor-count cutoff. -/
theorem root_weighted_omega_markov (f : ℤ[X]) (T : Finset ℕ)
    (k J : ℕ) (v : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    v ^ J * ∑ b ∈ T.filter (fun b => Ω b ≤ J),
      (Erdos975RootResidues.congruenceRootCount f (b ^ k) : ℝ) ≤
    ∑ b ∈ T, (Erdos975RootResidues.congruenceRootCount f (b ^ k) : ℝ) * v ^ Ω b := by
  classical
  rw [Finset.mul_sum]
  calc
    (∑ b ∈ T.filter (fun b => Ω b ≤ J),
      v ^ J * (Erdos975RootResidues.congruenceRootCount f (b ^ k) : ℝ)) ≤
      ∑ b ∈ T.filter (fun b => Ω b ≤ J),
        (Erdos975RootResidues.congruenceRootCount f (b ^ k) : ℝ) * v ^ Ω b := by
          apply Finset.sum_le_sum
          intro b hb
          have hJ : Ω b ≤ J := (Finset.mem_filter.mp hb).2
          have hp : v ^ J ≤ v ^ Ω b := pow_le_pow_of_le_one hv0 hv1 hJ
          simpa only [mul_comm] using
            mul_le_mul_of_nonneg_right hp
              (Nat.cast_nonneg (Erdos975RootResidues.congruenceRootCount f (b ^ k)))
    _ ≤ ∑ b ∈ T,
        (Erdos975RootResidues.congruenceRootCount f (b ^ k) : ℝ) * v ^ Ω b := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro b hb hnot
          exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hv0 _)

/-- Exact algebraic balancing of the near-base root count and the
small-cofactor plane-curve exponent, with no integrality or asymptotic
assertion. -/
theorem power_saving_exponent_balance (d k : ℝ) (hk : k ≠ 0) :
    (d - 1) / k + (1 - (d - 1) / k) / k =
        1 - (k - 1) * (k - d + 1) / k ^ 2 ∧
    (d - 1) / k + (1 - (d - 1) / k) / k =
        1 / k + ((d - 1) / k) * (1 - 1 / k) := by
  constructor <;> field_simp <;> ring

/-- The numerical Hölder exponent has a strict margin below `99/100`
once the displayed elementary bounds on its two real inputs hold. -/
theorem holder_exponent_margin (a kappa : ℝ)
    (ha : a ≤ 23 / 10) (hkappa : 63 / 100 ≤ kappa) :
    (5 / 6 : ℝ) * (a - 1) - kappa / 6 ≤ 587 / 600 ∧
      (587 / 600 : ℝ) < 99 / 100 := by
  constructor <;> nlinarith

#print axioms root_at_mod
#print axioms mod_inj_on_dyadic
#print axioms dyadic_root_count_le
#print axioms dyadic_power_event_le_roots
#print axioms critical_power_gt_interval
#print axioms critical_power_event_le_roots
#print axioms near_critical_base_le
#print axioms root_weighted_omega_markov
#print axioms power_saving_exponent_balance
#print axioms holder_exponent_margin

end Erdos975CriticalKernel975
