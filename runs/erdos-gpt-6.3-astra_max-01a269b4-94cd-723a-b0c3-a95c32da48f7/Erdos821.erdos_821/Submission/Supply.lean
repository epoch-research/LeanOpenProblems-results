import Submission.Basic

/-! Chebyshev bounds for blocks of primes, and their sums in either parity of blocks. -/
namespace E821
open Finset Filter Real

def lot (c : ℕ) (i : ℕ) :=
  (Finset.Ico (2^(c*i)) (2^(c*(i+1)))).filter Nat.Prime

/-- Chebyshev bounds at powers of two, with the factor `log 2` cancelled. -/
private lemma pow_count : ∀ᶠ k : ℕ in atTop,
    (2 : ℝ)^k ≤ 2 * k * (Nat.primeCounting (2^k) : ℝ) ∧
    (k : ℝ) * Nat.primeCounting (2^k) ≤ 3 * (2 : ℝ)^k := by
  have h2 : 0 < log 2 := log_pos one_lt_two
  have ht : Tendsto (fun k : ℕ => ((2^k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (r := (2:ℕ)) one_lt_two)
  filter_upwards [ht.eventually (Chebyshev.eventually_primeCounting_le h2),
    eventually_ge_atTop 4] with k hu hk
  have hk0 : 0 < k := by omega
  have hlog : 0 < (k:ℝ) * log 2 := by positivity
  have hl := Chebyshev.pi_ge (2^k)
  rw [Nat.floor_natCast, show log 4 = 2 * log 2 by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num] at hu
  push_cast at hl hu
  rw [log_pow] at hl hu
  constructor
  · have hsmall : 2 * (k + 1) ≤ 2^k := by
      clear hu hk0 hlog hl
      induction k, hk using Nat.le_induction with
      | base => decide
      | succ k hk ih => rw [pow_succ]; omega
    have hs : 2 * ((k:ℝ) + 1) ≤ 2^k := by exact_mod_cast hsmall
    have hb : log ((2:ℝ)^k + 1) ≤ ((k:ℝ) + 1) * log 2 := by
      calc
        _ ≤ log ((2:ℝ)^(k+1)) := by
          apply log_le_log (by positivity)
          rw [pow_succ]; linarith [one_le_pow₀ (n := k) (by norm_num : (1:ℝ) ≤ 2)]
        _ = _ := by rw [log_pow]; push_cast; rfl
    apply (mul_le_mul_iff_left₀ h2).mp
    linarith only [(div_le_iff₀ hlog).mp hl, hb, mul_le_mul_of_nonneg_right hs h2.le]
  · apply (mul_le_mul_iff_left₀ h2).mp
    linarith only [(le_div_iff₀ hlog).mp hu]

private lemma lot_card (i : ℕ) (hi : 1 ≤ i) :
    (#(lot 4 i) : ℝ) = (Nat.primeCounting (2^(4*(i+1))) : ℝ) - Nat.primeCounting (2^(4*i)) := by
  have h (k : ℕ) (hk : 2 ≤ k) : (2^k : ℕ).primesBelow = (2^k : ℕ).primesLE := by
    rw [Nat.primesLE, Nat.primesBelow_succ, if_neg (Nat.Prime.not_prime_pow hk)]
  have hp : (2:ℕ)^(4*i) ≤ 2^(4*(i+1)) := by gcongr <;> omega
  have he : lot 4 i = (2^(4*(i+1)):ℕ).primesBelow \ (2^(4*i):ℕ).primesBelow := by
    ext p
    rw [lot, mem_filter, mem_Ico, Finset.mem_sdiff, Nat.mem_primesBelow, Nat.mem_primesBelow]
    grind
  rw [he, h _ (by omega), h _ (by omega), card_sdiff_of_subset (Nat.primesLE_mono hp),
    Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting,
    Nat.cast_sub (Nat.monotone_primeCounting hp)]

/-- Four consecutive dyadic intervals suffice to dominate the lower endpoint. -/
theorem supply : ∃ d : ℕ, 1 ≤ d ∧ ∀ i : ℕ, d ≤ i →
    (1:ℝ) / (d * i) ≤ ∑ p ∈ lot 4 i, (p:ℝ)⁻¹ ∧
    (∑ p ∈ lot 4 i, (p:ℝ)⁻¹) ≤ (d:ℝ) / i := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 pow_count
  refine ⟨max 64 K, by omega, ?_⟩
  intro i hi
  have hi0 : 0 < i := by omega
  have hi1 : (1:ℝ) ≤ i := by exact_mod_cast hi0
  have hd : (64:ℝ) ≤ ↑(max 64 K) := by exact_mod_cast le_max_left 64 K
  have h0 := (hK (4*i) (by omega)).2
  obtain ⟨h1,h2⟩ := hK (4*(i+1)) (by omega)
  push_cast at h0 h1 h2
  have he : (2:ℝ)^(4*(i+1)) = 16 * 2^(4*i) := by rw [Nat.mul_succ, pow_add]; ring
  rw [he] at h1 h2
  have hp := Nat.cast_nonneg (α := ℝ) (Nat.primeCounting (2^(4*(i+1))))
  constructor
  · calc
      _ ≤ 1 / (64 * (i:ℝ)) := by gcongr
      _ ≤ #(lot 4 i) • ((2:ℝ)^(4*(i+1)))⁻¹ := by
        rw [nsmul_eq_mul, lot_card i hi0, he]
        field_simp
        linarith only [h0, h1, mul_le_mul_of_nonneg_right hi1 hp]
      _ ≤ _ := card_nsmul_le_sum _ _ _ fun p h => by
        obtain ⟨hm,hp'⟩ := mem_filter.mp h
        have := hp'.pos
        exact (inv_le_inv₀ (by positivity) (by positivity)).2 (by exact_mod_cast (mem_Ico.mp hm).2.le)
  · calc
      _ ≤ #(lot 4 i) • ((2:ℝ)^(4*i))⁻¹ := sum_le_card_nsmul _ _ _ fun p h => by
        obtain ⟨hm,hp'⟩ := mem_filter.mp h
        have := hp'.pos
        exact (inv_le_inv₀ (by positivity) (by positivity)).2 (by exact_mod_cast (mem_Ico.mp hm).1)
      _ ≤ 12 / (i:ℝ) := by
        rw [nsmul_eq_mul, lot_card i hi0]
        field_simp
        linarith only [h2, hp, mul_nonneg (Nat.cast_nonneg (α := ℝ) i)
          (Nat.cast_nonneg (α := ℝ) (Nat.primeCounting (2^(4*i))))]
      _ ≤ _ := by gcongr; linarith

private lemma harmonic_bounds (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n) :
    log ((n:ℝ)/m) ≤ ∑ i ∈ Ico m n, (i:ℝ)⁻¹ ∧
    (∑ i ∈ Ico m n, (i:ℝ)⁻¹) ≤ 1 + log ((n:ℝ)/m) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hanti := inv_antitoneOn_Icc_right (b := (n:ℝ)) hm'
  rw [← integral_inv (a := (m:ℝ)) (b := (n:ℝ)) (by
    rw [Set.uIcc_of_le (by exact_mod_cast hmn)]
    exact fun h => hm'.not_ge h.1)]
  refine ⟨hanti.integral_le_sum_Ico hmn, ?_⟩
  have ht := sum_Ico_sub (fun i : ℕ => (i:ℝ)⁻¹) hmn
  rw [sum_sub_distrib] at ht
  linarith only [ht, hanti.sum_le_integral_Ico hmn, (by positivity : 0 ≤ (n:ℝ)⁻¹),
    inv_le_one_of_one_le₀ (by exact_mod_cast hm : (1:ℝ) ≤ m)]

/-- Each index after the first can use itself or its predecessor of the desired parity. -/
private lemma parity_lower (m n a : ℕ) (hm : 0 < m) (hmn : m ≤ n) (ha : a ≤ 1) :
    log ((n:ℝ)/(m+1)) ≤ 2 * ∑ i ∈ Ico m n with i%2 = a, (i:ℝ)⁻¹ := by
  rcases hmn.eq_or_lt with rfl|hmn
  · refine (log_nonpos (by positivity) ((div_le_one (by positivity)).mpr (by linarith))).trans ?_
    positivity
  let w (i : ℕ) := if i%2 = a then (i:ℝ)⁻¹ else 0
  have hw (i : ℕ) : 0 ≤ w i := by unfold w; split <;> positivity
  rw [sum_filter, two_mul]
  calc
    _ ≤ ∑ i ∈ Ico (m+1) n, (i:ℝ)⁻¹ := by
      simpa only [Nat.cast_add, Nat.cast_one] using (harmonic_bounds (m+1) n (by omega) hmn).1
    _ = ∑ i ∈ Ico m (n-1), ((i+1:ℕ):ℝ)⁻¹ := by
      rw [sum_Ico_add' (fun j : ℕ => (j:ℝ)⁻¹) m (n-1) 1, Nat.sub_add_cancel (by omega)]
    _ ≤ ∑ i ∈ Ico m (n-1), (w i + w (i+1)) := by
      refine sum_le_sum fun i hi => ?_
      have hi0 := hm.trans_le (mem_Ico.mp hi).1
      by_cases he : i%2 = a
      · refine le_add_of_le_of_nonneg ?_ (hw _)
        rw [show w i = (i:ℝ)⁻¹ from if_pos he]
        exact (inv_le_inv₀ (by positivity) (by positivity)).2 (by exact_mod_cast i.le_succ)
      · simp [w, he, show (i+1)%2 = a by omega]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_Ico_add' w, Nat.sub_add_cancel (by omega)]
      exact add_le_add
        (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (by omega)) fun i _ _ => hw i)
        (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (by omega) le_rfl) fun i _ _ => hw i)

/-- Both colours have logarithmic supply, losing just one index at the lower endpoint. -/
theorem supply_sum (c d : ℕ) (hd : 1 ≤ d) (h : ∀ i : ℕ, d ≤ i →
    (1:ℝ) / (d * i) ≤ ∑ p ∈ lot c i, (p:ℝ)⁻¹ ∧
    (∑ p ∈ lot c i, (p:ℝ)⁻¹) ≤ (d:ℝ) / i)
    (m n a : ℕ) (hm : d ≤ m) (hmn : m ≤ n) (ha : a ≤ 1) :
    log ((n:ℝ)/(m+1)) / (2*d) ≤ (∑ i ∈ Ico m n with i%2 = a, ∑ p ∈ lot c i, (p:ℝ)⁻¹) ∧
    (∑ i ∈ Ico m n with i%2 = a, ∑ p ∈ lot c i, (p:ℝ)⁻¹) ≤ d * (1 + log ((n:ℝ)/m)) := by
  have hm0 : 0 < m := hd.trans hm
  constructor
  · calc
      _ ≤ (2 * ∑ i ∈ Ico m n with i%2 = a, (i:ℝ)⁻¹) / (2*d) := by
        gcongr; exact parity_lower m n a hm0 hmn ha
      _ = ∑ i ∈ Ico m n with i%2 = a, (1:ℝ)/(d*i) := by
        rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0), sum_div]
        simp [div_eq_mul_inv, mul_comm]
      _ ≤ _ := sum_le_sum fun i hi => (h i (hm.trans (mem_Ico.mp (mem_filter.mp hi).1).1)).1
  · calc
      _ ≤ ∑ i ∈ Ico m n with i%2 = a, (d:ℝ) * (i:ℝ)⁻¹ := by
        refine sum_le_sum fun i hi => ?_
        rw [← div_eq_mul_inv]
        exact (h i (hm.trans (mem_Ico.mp (mem_filter.mp hi).1).1)).2
      _ ≤ _ := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine le_trans ?_ (harmonic_bounds m n hm0 hmn).2
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

/-- Once the interval has length at least three, the endpoint loss can be absorbed. -/
theorem supply_sum_of_gap (c d : ℕ) (hd : 1 ≤ d) (h : ∀ i : ℕ, d ≤ i →
    (1:ℝ) / (d * i) ≤ ∑ p ∈ lot c i, (p:ℝ)⁻¹ ∧
    (∑ p ∈ lot c i, (p:ℝ)⁻¹) ≤ (d:ℝ) / i)
    (m n a : ℕ) (hm : d ≤ m) (hmn : m + 3 ≤ n) (ha : a ≤ 1) :
    log ((n:ℝ)/m) / (4*d) ≤ (∑ i ∈ Ico m n with i%2 = a, ∑ p ∈ lot c i, (p:ℝ)⁻¹) ∧
    (∑ i ∈ Ico m n with i%2 = a, ∑ p ∈ lot c i, (p:ℝ)⁻¹) ≤ d * (1 + log ((n:ℝ)/m)) := by
  obtain ⟨hl, hu⟩ := supply_sum c d hd h m n a hm (by omega) ha
  refine ⟨le_trans ?_ hl, hu⟩
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hd.trans hm
  have hn : (m:ℝ) + 3 ≤ n := by exact_mod_cast hmn
  have hm0 : 0 < (m:ℝ) := by linarith
  have hn0 : 0 < (n:ℝ) := by linarith
  have hs : ((m:ℝ) + 1)^2 ≤ (m:ℝ) * n := by nlinarith
  have hlog := log_le_log (by positivity) hs
  rw [log_pow, log_mul hm0.ne' hn0.ne'] at hlog
  rw [log_div hn0.ne' hm0.ne', log_div hn0.ne' (by positivity)]
  field_simp
  norm_num at hlog
  linarith

/-- One dyadic subinterval carries at least the average mass of the block. -/
theorem supply_dyadic (c d i : ℕ) (hc : 1 ≤ c)
    (h : (1:ℝ)/(d*i) ≤ ∑ p ∈ lot c i, (p:ℝ)⁻¹) :
    ∃ J ∈ Ico (c*i) (c*(i+1)), (1:ℝ)/(c*d*i) ≤
      ∑ p ∈ Ico ((2:ℕ)^J) (2^(J+1)) with Nat.Prime p, (p:ℝ)⁻¹ := by
  have hlt : c*i < c*(i+1) := by rw [Nat.mul_succ]; omega
  apply exists_le_of_sum_le (f := fun _ => (1:ℝ)/(c*d*i)) ⟨_, left_mem_Ico.mpr hlt⟩
  calc
    _ = (1:ℝ)/(d*i) := by
      rw [sum_const, Nat.card_Ico, Nat.mul_succ, Nat.add_sub_cancel_left, nsmul_eq_mul,
        mul_assoc, ← mul_div_assoc, mul_div_mul_left _ _ (by positivity : (c:ℝ) ≠ 0)]
    _ ≤ _ := h
    _ = _ := by
      let f (p : ℕ) : ℝ := if p.Prime then (p:ℝ)⁻¹ else 0
      rw [lot, sum_filter, sum_Ico_eq_sub _ (by gcongr; omega)]
      symm
      trans ∑ j ∈ Ico (c*i) (c*(i+1)),
        ((∑ p ∈ range (2^(j+1)), f p) - ∑ p ∈ range (2^j), f p)
      · refine sum_congr rfl fun j _ => ?_
        rw [sum_filter, sum_Ico_eq_sub _ (by gcongr <;> omega)]
      exact sum_Ico_sub (fun j : ℕ => ∑ p ∈ range (2^j), f p) hlt.le

end E821
