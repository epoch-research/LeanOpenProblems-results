import Submission.Base

/-! Elementary bounds used to sum the diagonal of the congruence kernel, and a
limit estimate translating the resulting polynomial bound into the claim. -/

open Filter

namespace Erdos126

lemma primes_subset_of_subset {A B : Finset ℕ} (h : A ⊆ B) : primes A ⊆ primes B := by
  apply Nat.primeFactors_mono (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.offDiag_mono h))
  apply Finset.prod_ne_zero_iff.mpr
  rintro ⟨a, b⟩ hm
  have hab := (Finset.mem_offDiag.mp hm).2.2
  change a + b ≠ 0
  dsimp at hab
  omega

private lemma ker_le_one (p k a b : ℕ) : ker p k a b ≤ 1 := by
  unfold ker
  split_ifs <;> norm_num

lemma diag_energy (S : Finset ℕ) (a : ℕ) {M : ℕ} (hM : 0 < M)
    (hprime : ∀ p ∈ S, Nat.Prime p) :
    (∑ p ∈ S, ∑ i ∈ Finset.range (Nat.log p (2*M)), ker p (i+1) a a * Real.log p) ≤
      (S.card : ℝ) * Real.log (2 * (M:ℝ)) := by
  calc
    _ ≤ ∑ p ∈ S, Real.log (2 * (M:ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' := hprime p hp
      calc
        _ ≤ ∑ _i ∈ Finset.range (Nat.log p (2*M)), Real.log (p:ℝ) := by
          apply Finset.sum_le_sum
          exact fun i _ => (mul_le_mul_of_nonneg_right (ker_le_one _ _ _ _) (Real.log_natCast_nonneg _)).trans_eq (one_mul _)
        _ = ((Nat.log p (2*M):ℕ):ℝ) * Real.log p := by simp
        _ = Real.log ((p:ℝ) ^ (Nat.log p (2*M))) := (Real.log_pow _ _).symm
        _ ≤ Real.log (2*(M:ℝ)) := by
          apply Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp'.pos) _)
          exact_mod_cast Nat.pow_log_le_self p (by positivity : 2*M ≠ 0)
    _ = _ := by simp

lemma pos_rs_of_pos {a b : ℕ} (ha : 0 < a) : 0 < rs a b := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  have hdiv := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hg
  exact Nat.add_pos_left hdiv _

/-- A cube-root lower bound is more than enough to dominate the logarithm. -/
lemma limit_of_cube_bound (f : ℕ → ℕ)
    (h : ∀ᶠ n in atTop, n ≤ 32 * (f n)^3) :
    Tendsto (fun n => (f n : ℝ) / Real.log n) atTop atTop := by
  rw [tendsto_atTop]
  intro C
  let c : ℝ := max 1 C
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have hl := (isLittleO_log_rpow_rpow_atTop 3 (s := 1) zero_lt_one).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := hl.bound (show 0 < 1 / (32*c^3) by positivity)
  filter_upwards [h, he, eventually_ge_atTop 2] with n hn he hn'
  have h₁ : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  change ‖Real.log n ^ (3:ℝ)‖ ≤ _ * ‖(n:ℝ) ^ (1:ℝ)‖ at he
  simp only [Real.rpow_one, Real.norm_natCast] at he
  have he' : Real.log n ^ (3:ℕ) ≤ 1 / (32*c^3) * (n:ℝ) := by
    simpa only [Real.rpow_ofNat, Real.norm_of_nonneg (pow_nonneg h₁.le _)] using he
  have hnR : (n:ℝ) ≤ 32 * (f n : ℝ) ^ 3 := by exact_mod_cast hn
  have he'' : Real.log n ^ (3:ℕ) * (32*c^3) ≤ (n:ℝ) := by
    apply (le_div_iff₀ (by positivity : 0 < 32*c^3)).mp
    simpa only [one_div, div_eq_inv_mul, mul_one] using he'
  apply (le_div_iff₀ h₁).mpr
  apply le_trans (mul_le_mul_of_nonneg_right (le_max_right 1 C) h₁.le)
  apply (pow_le_pow_iff_left₀ (mul_nonneg hc.le h₁.le) (Nat.cast_nonneg (f n)) (by decide : (3:ℕ) ≠ 0)).mp
  rw [mul_pow]
  linarith [mul_comm (Real.log n ^ (3:ℕ)) (32*c^3)]

end Erdos126
