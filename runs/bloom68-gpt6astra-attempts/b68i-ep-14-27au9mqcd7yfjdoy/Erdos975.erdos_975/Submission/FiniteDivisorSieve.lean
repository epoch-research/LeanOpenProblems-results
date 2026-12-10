import Submission.DivisorSieveTransfer
import Submission.DivisorSieveTail
import Submission.FiniteRankin

/-!
# A uniform finite-family divisor upper bound

This is the finite Erdős upper-bound sieve. Positive values of polynomial size
are controlled by short-modulus divisibility counts and the harmonic weight.
All constants are uniform in the multiplicative weight and the finite family.
The exceptional set is handled by the elementary divisor subpower estimate,
not by a moment or a compression hypothesis.
-/

open Finset

namespace Erdos975.DivisorSieve

universe u

/-- **Uniform finite-family divisor sieve.** Repeated values are allowed, and
there is no relation required between the index type and the integers. The
constant depends only on `K` and `C`. -/
theorem finite_family_divisor_upper_bound (K C : ℕ) (hK : 1 ≤ K) :
    ∃ U : ℝ, 0 < U ∧ ∀ (ρ : ArithmeticFunction ℕ), ρ.IsMultiplicative →
      (∀ p : ℕ, p.Prime → ∀ e : ℕ, 1 ≤ e → ρ (p ^ e) ≤ C) →
      ∀ {ι : Type u} (s : Finset ι) (m : ι → ℕ) (N : ℕ) (lam : ℝ),
        2 ≤ N → 1 ≤ lam →
        (∀ i ∈ s, 0 < m i) → (∀ i ∈ s, m i ≤ N ^ K) →
        (∀ q ∈ Icc 1 N,
          ((s.filter fun i => q ∣ m i).card : ℝ) ≤ lam * N * ((ρ q : ℝ) / q)) →
        (∑ i ∈ s, ((m i).divisors.card : ℝ)) ≤ U * lam * N * harmonicWeight ρ N := by
  classical
  let A := sieveTilt K
  have hA : 0 < A := sieveTilt_pos K
  let B := finiteRankinConstant C A
  have hB : 0 < B := finiteRankinConstant_pos C A
  obtain ⟨D, hD, hDscale⟩ := exists_divisor_bound_at_scale K hK
  obtain ⟨G, hG, hGsum⟩ := exists_prefix_weight_bound K
  let E := Real.exp (24 * A * (K : ℝ))
  let U := E + (2 : ℝ) ^ (2 * K) + B * G + D * B * Real.exp (A / 4)
  have hU : 0 < U := by dsimp [U, E]; positivity
  refine ⟨U, hU, ?_⟩
  intro ρ hρ hC ι s m N lam hN hlam hm hmK hcount
  have hlam0 : 0 ≤ lam := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hH : 1 ≤ harmonicWeight ρ N := one_le_harmonicWeight ρ hρ (by omega)
  have hH0 : 0 ≤ harmonicWeight ρ N := harmonicWeight_nonneg ρ N
  let X := lam * N * harmonicWeight ρ N
  have hX : 0 ≤ X := mul_nonneg (mul_nonneg hlam0 hN0.le) hH0
  have hcard : (s.card : ℝ) ≤ lam * N := by
    simpa only [one_dvd, filter_true, hρ.map_one, Nat.cast_one, div_one, mul_one] using
      hcount 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)
  by_cases hlarge : 24 * A ≤ Real.log N
  · let R := ⌊Real.log N / (8 * A)⌋₊
    obtain ⟨hR, hscale, hdecay⟩ := sieve_cutoff_bounds A hA (Real.log N) hlarge
    have hRank (r : ℕ) (hr : 2 ≤ r) (hrR : r ≤ R) :
        (∑ q ∈ smoothModuli N r, (ρ q : ℝ) / q) ≤
          B * harmonicWeight ρ N * Real.exp (-A * r / 4) :=
      smooth_weight_le_rankin ρ hρ C hC A hA.le hN hr (hscale r hrR)
    have hband :
        (∑ r ∈ Ico 2 R, (2 : ℝ) ^ (K * (r + 1) + 1) *
          (lam * N * ∑ q ∈ smoothModuli N r, (ρ q : ℝ) / q)) ≤ X * (B * G) := by
      calc
        _ ≤ ∑ r ∈ Ico 2 R, (2 : ℝ) ^ (K * (r + 1) + 1) *
            (lam * N * (B * harmonicWeight ρ N * Real.exp (-A * r / 4))) := by
          apply sum_le_sum
          intro r hr
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left
            (hRank r (mem_Ico.mp hr).1 (mem_Ico.mp hr).2.le) (mul_nonneg hlam0 hN0.le)
        _ = (X * B) * ∑ r ∈ Ico 2 R,
            (2 : ℝ) ^ (K * (r + 1) + 1) * Real.exp (-A * r / 4) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro r hr
          dsimp [X]
          ring
        _ ≤ (X * B) * G := mul_le_mul_of_nonneg_left (hGsum R) (mul_nonneg hX hB.le)
        _ = X * (B * G) := by ring
    have hexception :
        (D * Real.exp (Real.log N / 64)) *
          (lam * N * ∑ q ∈ smoothModuli N R, (ρ q : ℝ) / q) ≤
          X * (D * B * Real.exp (A / 4)) := by
      calc
        _ ≤ (D * Real.exp (Real.log N / 64)) *
            (lam * N * (B * harmonicWeight ρ N * Real.exp (-A * R / 4))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left (hRank R hR le_rfl) (mul_nonneg hlam0 hN0.le)
        _ = X * (D * B) * (Real.exp (Real.log N / 64) * Real.exp (-A * R / 4)) := by
          dsimp [X]
          ring
        _ = X * (D * B) * Real.exp (Real.log N / 64 - A * R / 4) := by
          rw [← Real.exp_add]
          congr 2
          ring
        _ ≤ X * (D * B) * Real.exp (A / 4) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdecay)
            (mul_nonneg hX (mul_nonneg hD.le hB.le))
        _ = X * (D * B * Real.exp (A / 4)) := by ring
    have hprefix := family_prefix_sum_le s m ρ K N R lam
      (D * Real.exp (Real.log N / 64)) hK hN hR (by positivity) hm hmK hcount
      (fun i hi _ => hDscale N (m i) hN (hm i hi) (hmK i hi))
    calc
      _ ≤ (2 : ℝ) ^ (2 * K) * X + X * (B * G) +
          X * (D * B * Real.exp (A / 4)) :=
        hprefix.trans (add_le_add (add_le_add le_rfl hband) hexception)
      _ ≤ U * X := by
        have hEX : 0 ≤ E * X := mul_nonneg (Real.exp_pos _).le hX
        dsimp [U]
        nlinarith
      _ = U * lam * N * harmonicWeight ρ N := by dsimp [X]; ring
  · have hsmall : Real.log N ≤ 24 * A := (not_le.mp hlarge).le
    have hpow : (N : ℝ) ^ K ≤ E := by
      calc
        (N : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log N) := by
          rw [Real.exp_nat_mul, Real.exp_log hN0]
        _ ≤ E := by
          apply Real.exp_le_exp.mpr
          have := mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg (α := ℝ) K)
          nlinarith
    have hvalue (i : ι) (hi : i ∈ s) : ((m i).divisors.card : ℝ) ≤ E := by
      have ht : ((m i).divisors.card : ℝ) ≤ (N : ℝ) ^ K := by
        exact_mod_cast (Nat.card_divisors_le_self (m i)).trans (hmK i hi)
      exact ht.trans hpow
    calc
      _ ≤ ∑ i ∈ s, E := sum_le_sum hvalue
      _ = E * (s.card : ℝ) := by simp [mul_comm]
      _ ≤ E * (lam * N) := mul_le_mul_of_nonneg_left hcard (Real.exp_pos _).le
      _ ≤ E * X := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact le_mul_of_one_le_right (mul_nonneg hlam0 hN0.le) hH
      _ ≤ U * X := by
        apply mul_le_mul_of_nonneg_right _ hX
        have hp : 0 ≤ (2 : ℝ) ^ (2 * K) + B * G + D * B * Real.exp (A / 4) := by
          positivity
        dsimp [U]
        linarith
      _ = U * lam * N * harmonicWeight ρ N := by dsimp [X]; ring

end Erdos975.DivisorSieve
