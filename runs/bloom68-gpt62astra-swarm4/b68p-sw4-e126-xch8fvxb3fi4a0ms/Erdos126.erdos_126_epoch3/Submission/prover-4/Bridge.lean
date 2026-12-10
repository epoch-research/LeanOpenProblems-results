import Submission.MainBound

/-! # The prime support of the product and the asymptotic conclusion -/

open Filter
namespace E126

def pairProduct (A : Finset ℕ) : ℕ := ∏ ⟨a,b⟩ ∈ A.offDiag, (a+b)

theorem card_le_count (A : Finset ℕ) :
    A.card ≤ 1025 + 10*((pairProduct A).primeFactors.card+1)^3 := by
  let S := (pairProduct A).primeFactors
  have hpos : pairProduct A ≠ 0 := by
    unfold pairProduct
    apply Finset.prod_ne_zero_iff.mpr
    rintro ⟨x,y⟩ hmem
    have := (Finset.mem_offDiag.mp hmem).2.2
    change x+y ≠ 0
    omega
  have hb := main_bound (A.erase 0) S (fun _ ha ↦ (Finset.mem_erase.mp ha).1)
    (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp) (by
      intro x hx y hy hxy
      apply Nat.primeFactors_mono _ hpos
      exact Finset.dvd_prod_of_mem (fun ⟨a,b⟩ ↦ a+b) (a:=(x,y)) (Finset.mem_offDiag.mpr
        ⟨Finset.mem_of_mem_erase hx, Finset.mem_of_mem_erase hy, hxy⟩))
  change A.card ≤ 1025 + 10*(S.card+1)^3
  by_cases h : 0 ∈ A
  · have := Finset.card_erase_add_one h
    omega
  · rw [Finset.erase_eq_of_notMem h] at hb
    omega

/-- A cubic bound on `n` in terms of `f n` suffices: the cube of `log n` is `o(n)`. -/
theorem limit_of_card_le (f : ℕ → ℕ) (h : ∀ n, n ≤ 1025 + 10*(f n + 1)^3) :
    Tendsto (fun n => (f n : ℝ) / Real.log n) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  let K : ℝ := max b 1
  have hK : 1 ≤ K := le_max_right _ _
  let C : ℝ := 10*(K+1)^3
  have hC : 0 < C := by dsimp [C]; positivity
  have hncast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsmall := ((Real.isLittleO_pow_log_id_atTop (n:=3)).comp_tendsto hncast).bound
    (show 0 < (1/(2*C) : ℝ) by positivity)
  filter_upwards [hsmall, (Real.tendsto_log_atTop.comp hncast).eventually_ge_atTop 1,
    hncast.eventually_ge_atTop 2051] with n hs hg hn
  change 1 ≤ Real.log n at hg
  change (2051:ℝ) ≤ n at hn
  change ‖(Real.log n)^3‖ ≤ 1/(2*C) * ‖(n:ℝ)‖ at hs
  simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (Real.log n)^3 by positivity),
    abs_of_nonneg (show 0 ≤ (n:ℝ) by positivity)] at hs
  have hs' : (Real.log n)^3 * (2*C) ≤ n := (le_div_iff₀ (by positivity : 0 < 2*C)).mp
    (by rwa [one_div, inv_mul_eq_div] at hs)
  apply (le_div_iff₀ (by linarith : 0 < Real.log n)).mpr
  by_contra! hlt
  have h1 : (f n : ℝ)+1 ≤ (K+1)*Real.log n := by
    have hb : b ≤ K := le_max_left _ _
    linarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ Real.log n by linarith)]
  have hh : (n:ℝ) ≤ 1025 + 10*((f n : ℝ)+1)^3 := by exact_mod_cast h n
  have hh' : (n:ℝ) ≤ 1025 + C*(Real.log n)^3 := by
    apply hh.trans
    dsimp [C]
    rw [mul_assoc, ← mul_pow]
    gcongr
  linarith only [hs', hn, hh']

end E126
