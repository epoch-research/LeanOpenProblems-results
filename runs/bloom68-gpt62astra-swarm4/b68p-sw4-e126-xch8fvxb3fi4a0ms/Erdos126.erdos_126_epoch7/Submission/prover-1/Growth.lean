import Submission.Height

/-!
# Passing from the finite-set estimate to the conjectured asymptotic
-/

open Filter Asymptotics
namespace Erdos126

/-- A cubic lower bound in implicit form is enough for superlogarithmic growth. -/
theorem cubic_growth (f : ℕ → ℕ) (h : ∀ n, n ≤ (3 * (f n + 1))^3) :
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  have hsmall : (fun n : ℕ => (Real.log n)^3) =o[atTop] (fun n => (n : ℝ)) := by
    simpa only [Function.comp_def, Real.rpow_one, Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop ((3 : ℕ) : ℝ) zero_lt_one).comp_tendsto
        (tendsto_natCast_atTop_atTop (R := ℝ))
  apply tendsto_atTop.mpr
  intro c
  obtain ⟨k, hk⟩ := exists_nat_ge c
  have hev := (isLittleO_iff_nat_mul_le.mp hsmall) ((3 * (k + 1))^3 + 1)
  have hlog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  filter_upwards [hev, hlog] with n hn hl
  change 1 ≤ Real.log n at hl
  have hL : 0 < Real.log n := by linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hn
  push_cast at hn
  refine hk.trans ((le_div_iff₀ hL).mpr ?_)
  by_contra! hbad
  have hcubic : (n : ℝ) ≤ (3 * ((f n : ℝ) + 1))^3 := by exact_mod_cast h n
  have hf : 3 * ((f n : ℝ) + 1) ≤ (3 * ((k : ℝ) + 1)) * Real.log n := by linarith
  have hh := hcubic.trans (pow_le_pow_left₀ (by positivity) hf 3)
  rw [mul_pow] at hh
  nlinarith only [hn, hh, pow_pos hL 3]

/-- Passing from positive elements to all naturals loses at most one element. -/
theorem cubic_card_of_pos_bound
    (hposBound : ∀ (A S : Finset ℕ), (∀ a∈A, 0<a) → (∀ p∈S,p.Prime) →
      (∀ a∈A, ∀ b∈A, a≠b → (a+b).primeFactors⊆S) →
      A.card ≤ 2*(S.card*(1+6*S.card^2))+2) (A : Finset ℕ) :
    A.card ≤ (3 * ((∏ z ∈ A.offDiag, (z.1 + z.2)).primeFactors.card + 1))^3 := by
  classical
  let P := ∏ z ∈ A.offDiag, (z.1 + z.2)
  have hP : P ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    rintro ⟨a,b⟩ hz
    have hab := (Finset.mem_offDiag.mp hz).2.2
    change a + b ≠ 0
    omega
  let A' := A.erase 0
  have hpos a (ha : a ∈ A') : 0 < a :=
    Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1
  have hsmooth a (ha : a ∈ A') b (hb : b ∈ A') (hab : a ≠ b) :
      (a+b).primeFactors ⊆ P.primeFactors := by
    apply Nat.primeFactors_mono _ hP
    have hz : (a,b) ∈ A.offDiag := Finset.mem_offDiag.mpr ⟨Finset.mem_of_mem_erase ha,
      Finset.mem_of_mem_erase hb, hab⟩
    exact Finset.dvd_prod_of_mem (fun z : ℕ × ℕ => z.1+z.2) hz
  have hposc := hposBound A' P.primeFactors hpos (fun _ hp => Nat.prime_of_mem_primeFactors hp) hsmooth
  have hA : A.card ≤ A'.card + 1 := by
    by_cases h0 : 0 ∈ A
    · rw [show A'.card = A.card - 1 from Finset.card_erase_of_mem h0]; omega
    · simp [A', Finset.erase_eq_of_notMem h0]
  change A.card ≤ (3 * (P.primeFactors.card + 1))^3
  nlinarith only [hposc, hA, Nat.zero_le (P.primeFactors.card^3), Nat.zero_le (P.primeFactors.card^2), Nat.zero_le P.primeFactors.card]

end Erdos126
