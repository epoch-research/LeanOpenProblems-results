import FormalConjecturesUtil

/-! # Polynomial cardinal bounds imply superlogarithmic growth of the minimum -/

open Filter Asymptotics
namespace Erdos126

theorem limit1 {g : Finset ℕ → ℕ} {f : ℕ → ℕ} {C : ℝ} {d : ℕ}
    (hcard : ∀ A, (A.card : ℝ) ≤ C * ((g A : ℝ) + 1) ^ d)
    (hf : ∀ n, IsGreatest {k | ∀ A : Finset ℕ, A.card = n → k ≤ g A} (f n)) :
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  have hpoly (n : ℕ) : (n : ℝ) ≤ C * ((f n : ℝ) + 1) ^ d := by
    have h : ∃ A : Finset ℕ, A.card = n ∧ g A = f n := by
      by_contra! hnone
      apply Nat.not_succ_le_self (f n)
      apply (hf n).2
      intro A hA
      exact Nat.succ_le_of_lt (((hf n).1 A hA).lt_of_ne (hnone A hA).symm)
    obtain ⟨A,ha,hs⟩ := h
    simpa only [ha,hs] using hcard A
  refine tendsto_atTop.2 fun b => ?_
  let B : ℝ := max 1 b
  let C' : ℝ := max 1 C
  let K := C' * (B+1)^d
  have hB : 1 ≤ B := le_max_left ..
  have hC : 1 ≤ C' := le_max_left ..
  have hK : 0 < K := by dsimp [K]; positivity
  have ht : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hsmall := (Real.isLittleO_pow_log_id_atTop (n := d)).def (show 0 < (2*K)⁻¹ by positivity)
  have hsmall' := tendsto_natCast_atTop_atTop.eventually hsmall
  filter_upwards [ht, hsmall', eventually_ge_atTop 1] with n hn hs hpos
  have hx : 0 ≤ Real.log n := by linarith
  have hnn : 0 < (n : ℝ) := by exact_mod_cast hpos
  change ‖Real.log (n:ℝ)^d‖ ≤ (2*K)⁻¹ * ‖(n:ℝ)‖ at hs
  rw [Real.norm_of_nonneg (pow_nonneg hx _), Real.norm_of_nonneg hnn.le] at hs
  rw [le_div_iff₀ (by linarith : 0 < Real.log n)]
  by_contra! hbad
  have hfb : (f n : ℝ) + 1 ≤ (B+1)*Real.log n := by
    have := mul_le_mul_of_nonneg_right (le_max_right 1 b) hx
    dsimp [B]; linarith
  have hbig := calc
    (n:ℝ) ≤ C * ((f n:ℝ)+1)^d := hpoly n
    _ ≤ C' * ((f n:ℝ)+1)^d := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _ ≤ C' * (((B+1)*Real.log n)^d) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hfb _) (by linarith)
    _ = K * Real.log n ^ d := by simp [K, mul_pow, mul_assoc]
    _ ≤ K * ((2*K)⁻¹ * (n:ℝ)) := mul_le_mul_of_nonneg_left hs hK.le
  have heq : K * ((2*K)⁻¹ * (n:ℝ)) = n/2 := by field_simp
  linarith

end Erdos126
