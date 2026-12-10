import FormalConjecturesUtil

/-! # From a finite polynomial cardinality estimate to growth faster than the logarithm -/

open Filter
namespace Erdos126

/-- Remove a possible zero and use the primes in the full product as a common prime set. -/
theorem bound_all_of_pos (C : ℕ)
    (h : ∀ (B S : Finset ℕ), (∀ x ∈ B, 0 < x) → (∀ p ∈ S, p.Prime) →
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y → (x+y).primeFactors ⊆ S) → B.card ≤ C+C*S.card^3)
    (A : Finset ℕ) : A.card ≤ (C+1) + (C+1) *
      (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card ^ 3 := by
  classical
  let F : ℕ := ∏ ⟨a, b⟩ ∈ A.offDiag, (a+b)
  change A.card ≤ (C+1)+(C+1)*F.primeFactors.card^3
  have hF : F ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    rintro ⟨a,b⟩ hab
    obtain ⟨_,_,hne⟩ := Finset.mem_offDiag.mp hab
    change a+b ≠ 0
    change a ≠ b at hne
    omega
  have hb := h (A.erase 0) F.primeFactors
    (fun x hx => Nat.pos_of_ne_zero (Finset.mem_erase.mp hx).1)
    (fun p hp => (Nat.mem_primeFactors.mp hp).1) (fun x hx y hy hxy => ?_)
  · have hA : A.card ≤ (A.erase 0).card + 1 := by
      by_cases hzero : 0 ∈ A
      · rw [Finset.card_erase_of_mem hzero]; omega
      · rw [Finset.erase_eq_of_notMem hzero]; omega
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · apply Nat.primeFactors_mono _ hF
    exact Finset.dvd_prod_of_mem (fun q : ℕ × ℕ => q.1+q.2) (a := (x,y))
      (Finset.mem_offDiag.mpr ⟨(Finset.mem_erase.mp hx).2, (Finset.mem_erase.mp hy).2,hxy⟩)

theorem tendsto_div_log_of_cube (f : ℕ → ℕ) (C : ℕ) (h : ∀ n, n ≤ C + C*(f n)^3) :
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  have hlim := ((Real.isLittleO_pow_log_id_atTop (n := 3)).const_mul_left
    ((C:ℝ) * b^3)).comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlim.bound (c := 1/2) (by norm_num),
    eventually_ge_atTop (2*C+2)] with n hsmall hn
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  rw [le_div_iff₀ hlog]
  by_contra! hbad
  have hC : (n:ℝ) ≤ C + C * (f n:ℝ)^3 := by exact_mod_cast h n
  have hcmp := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg (f n)) hbad.le 3) (Nat.cast_nonneg (α := ℝ) C)
  have hnorm : |(C:ℝ)*b^3 * (Real.log n)^3| ≤ (1/2) * (n:ℝ) := by
    simpa [Function.comp_def, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using hsmall
  have h := (le_abs_self _).trans hnorm
  have hr : 2*(C:ℝ)+2 ≤ n := by exact_mod_cast hn
  nlinarith

end Erdos126
