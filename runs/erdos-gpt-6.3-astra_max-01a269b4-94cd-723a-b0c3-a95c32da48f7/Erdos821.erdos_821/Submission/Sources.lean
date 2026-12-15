import Submission.Season

/-! Prime supply for the short divisor average and the sieve patch. -/
namespace E821
open Finset Real
open scoped ArithmeticFunction

/-- Choose a dyadic prime interval inside the lot of index `k^12`. -/
theorem short_choice {d : ℕ} (hd : Stocks d) (k K : ℕ) (hk : 100 ≤ k) (hd' : d ≤ k)
    (hK : k^202 ≤ K) : ∃ (J : ℕ) (S : Finset ℕ), ShortSet k K J S := by
  have hk0 : 0 < k := by omega
  have hi : d ≤ k^12 := hd'.trans (Nat.le_pow (by decide))
  obtain ⟨j, hj, hs⟩ := supply_dyadic 4 d (k^12) (by decide) (hd.2 _ hi).1
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp hj
  have hj₁ : k^11 ≤ j := by
    have := Nat.pow_le_pow_right hk0 (by decide : 11 ≤ 12)
    omega
  have hj₂ : j ≤ k^13 := by
    rw [pow_succ k 12]
    have := Nat.mul_le_mul_left (k^12) hk
    have : 0 < k^12 := pow_pos hk0 _
    omega
  have hbound : 4*d*k^12 ≤ K := calc
    _ ≤ k*k*k^12 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hd')
    _ = k^14 := by rw [← sq, ← pow_add]
    _ ≤ k^202 := Nat.pow_le_pow_right hk0 (by decide)
    _ ≤ K := hK
  refine ⟨2^j, (dy (2^j)).filter Nat.Prime, Nat.pow_le_pow_right (by decide) hj₁,
    Nat.pow_le_pow_right (by decide) hj₂, filter_subset _ _, fun _ h => (mem_filter.mp h).2, ?_⟩
  have hd0 : 0 < d := hd.1
  rw [harm, dy, ← pow_succ' (2:ℕ) j]
  refine le_trans ?_ hs
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hbound)

/-- The last four dyadic intervals below `X` give a full prime lot in the patch. -/
theorem patch_lower {d : ℕ} (hd : Stocks d) (a : Frame) (l : ℕ) (hl : 10 ≤ l)
    (hd' : d ≤ 2^l) (hK : (2^l)^202 ≤ a.K) (hX : a.X = 2^((2^l)^200)) :
    (a.X:ℝ)/a.K^2 ≤ ∑ n ∈ a.patch, Λ n := by
  let k : ℕ := 2^l
  have hk : 10 ≤ k := hl.trans (Nat.lt_two_pow_self (n := l)).le
  have hk0 : 0 < k := by omega
  have hlow : 10*k ≤ k^200 := calc
    _ ≤ k*k := Nat.mul_le_mul_right k hk
    _ = k^2 := (sq k).symm
    _ ≤ k^200 := Nat.pow_le_pow_right hk0 (by decide)
  have h4 : 4 * (k^200 / 4) = k^200 := by
    apply Nat.mul_div_cancel'
    change (2:ℕ)^2 ∣ (2^l)^200
    rw [← pow_mul]
    exact pow_dvd_pow _ (by omega)
  let i := k^200 / 4 - 1
  have htop : 4*(i+1) = k^200 := by unfold i; omega
  have hi : d ≤ i := hd'.trans (show k ≤ i by omega)
  have hbound : d*i ≤ a.K := calc
    _ ≤ k*k^200 := Nat.mul_le_mul hd' (by omega)
    _ = k^201 := (pow_succ' k 200).symm
    _ ≤ k^202 := Nat.pow_le_pow_right hk0 (by decide)
    _ ≤ a.K := hK
  have hmass : 1/(a.K:ℝ) ≤ harm (lot 4 i) := by
    have hd0 : 0 < d := hd.1
    have hi0 := hd0.trans_le hi
    refine le_trans ?_ (hd.2 i hi).1
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hbound)
  have hx : a.X = 2^(4*(i+1)) := by rw [htop]; exact hX
  have hx16 : a.X = 2^(4*i) * 16 := by
    rw [hx, Nat.mul_succ, pow_add, show (2:ℕ)^4 = 16 by decide]
  have hzone : lot 4 i ⊆ a.zone := by
    have hdiv : a.X / 16 = 2^(4*i) := by rw [hx16, Nat.mul_div_cancel _ (by decide)]
    rw [Frame.zone, hdiv, hx]
    exact filter_subset _ _
  have hsub : lot 4 i ⊆ a.patch := by
    classical
    intro p hp
    have hp' := (mem_filter.mp hp).2
    have hy := a.yu'.trans_lt (a.zone_u (hzone hp))
    refine mem_filter.mpr ⟨hzone hp, hp'.pos, fun q hq hqy hqp => ?_⟩
    exact (hqy.trans_lt hy).ne ((Nat.prime_dvd_prime_iff_eq hq hp').mp hqp)
  -- On this lot, `(X/16) / p ≤ 1 ≤ Λ p`.
  have hx0 := a.xpos
  have hK0 := a.kr
  have hK16 : (16:ℝ) ≤ a.K := le_trans (by norm_num) a.k100
  calc
    (a.X:ℝ)/a.K^2 ≤ (a.X:ℝ)/16 * (1/a.K) := by grow [hK16]
    _ ≤ (a.X:ℝ)/16 * harm (lot 4 i) := mul_le_mul_of_nonneg_left hmass (by positivity)
    _ ≤ ∑ p ∈ lot 4 i, Λ p := by
      rw [harm, mul_sum]
      refine sum_le_sum fun p hp => ?_
      have hlow' : (a.X:ℝ)/16 ≤ p := by
        rw [div_le_iff₀ (by norm_num)]
        exact_mod_cast hx16.le.trans (Nat.mul_le_mul_right 16 (mem_Ico.mp (mem_filter.mp hp).1).1)
      refine (mul_inv_le_one_of_le₀ hlow' (by positivity)).trans ?_
      rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2]
      have hp3 : 3 ≤ p := (le_trans (by decide) a.ubig).trans (a.zone_u (hzone hp)).le
      exact (show 1 ≤ log 3 by linarith only [log_three_gt_d9]).trans
        (log_le_log (by norm_num) (by exact_mod_cast hp3))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg

end E821
