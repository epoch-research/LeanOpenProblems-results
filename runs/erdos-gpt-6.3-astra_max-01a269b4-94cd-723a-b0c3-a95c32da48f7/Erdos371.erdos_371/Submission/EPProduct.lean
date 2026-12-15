import Submission.EPHits

/-!
# Prime weights and finite Euler products

Double counting the logarithms of distinct prime divisors gives a bound for
`∑ log p / p`. The finite Euler product at exponent one majorizes a harmonic
sum, and above one it is bounded by a convergent zeta sum.
-/

noncomputable section
namespace ET
open Finset Real
namespace EP

lemma sum_log_dvd_le (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) {n : ℕ} (hn : 0 < n) :
    (∑ p ∈ s, if p ∣ n then log p else 0) ≤ log n := by
  rw [← sum_filter]
  calc
    _ ≤ ∑ p ∈ n.primeFactors, log p := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ ↦
        log_nonneg (Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors hp).one_le)
      intro p hp
      obtain ⟨hp, hd⟩ := mem_filter.mp hp
      exact (hs p hp).mem_primeFactors hd hn.ne'
    _ ≤ _ := by
      have hp : ∀ p ∈ n.primeFactors, (0 : ℝ) < p := fun p hp ↦
        Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
      rw [← log_prod (fun p h ↦ (hp p h).ne')]
      apply log_le_log (prod_pos hp)
      rw [← Nat.cast_prod (fun p : ℕ ↦ p) n.primeFactors]
      exact Nat.cast_le.mpr (Nat.le_of_dvd hn n.prod_primeFactors_dvd)

lemma sum_log_floor_le (x : ℝ) (hx : 2 ≤ x) :
    ∑ p ∈ primes 0 x, log p * ⌊x / p⌋₊ ≤ x * log x := by
  calc
    _ = ∑ p ∈ primes 0 x, ∑ n ∈ box 0 x, if p ∣ n then log p else 0 := by
      refine sum_congr rfl fun p hp ↦ ?_
      rw [sum_multiples (prime_of_mem hp).pos x (fun _ ↦ log p), sum_const, card_box,
        nsmul_eq_mul, mul_comm]
    _ = ∑ n ∈ box 0 x, ∑ p ∈ primes 0 x, if p ∣ n then log p else 0 := sum_comm
    _ ≤ ∑ _n ∈ box 0 x, log x := by
      refine sum_le_sum fun n hn ↦ ?_
      exact (sum_log_dvd_le _ (fun _ hp ↦ prime_of_mem hp) (pos_of_mem_box hn)).trans
        (log_le_log (mem_box le_rfl |>.mp hn).1 (mem_box le_rfl |>.mp hn).2)
    _ ≤ _ := by
      rw [sum_const, card_box, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (log_nonneg (by linarith))

lemma prime_log_bound (x : ℝ) (hx : 2 ≤ x) :
    (∑ p ∈ primes 0 x, log p / p) ≤ 2 * log x := by
  apply (mul_le_mul_iff_right₀ (by linarith : 0 < x / 2)).mp
  calc
    _ = ∑ p ∈ primes 0 x, log p * (x / p / 2) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ p ∈ primes 0 x, log p * ⌊x / p⌋₊ := by
      refine sum_le_sum fun p hp ↦ ?_
      have h := ((mem_primes le_rfl).mp hp).1
      exact mul_le_mul_of_nonneg_left (Nat.div_two_lt_floor ((one_le_div h.1).mpr h.2)).le
        (log_nonneg (Nat.one_le_cast.mpr (prime_of_mem hp).one_le))
    _ ≤ x * log x := sum_log_floor_le x hx
    _ = _ := by ring

end EP

theorem prime_log_mass : ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 2 ≤ y →
    (∑ p ∈ primes 0 y, Real.log p / p) ≤ C * Real.log y :=
  ⟨2, by norm_num, EP.prime_log_bound⟩

namespace EP

def euler (s : Finset ℕ) (t : ℝ) : ℝ := ∏ p ∈ s, (1 - 1 / (p : ℝ)^t)⁻¹

/-- The multiplicative function used in the Euler product. -/
def recip (t : ℝ) : ℕ →* ℝ where
  toFun n := 1 / (n : ℝ)^t
  map_one' := by simp
  map_mul' m n := by
    rw [Nat.cast_mul, mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    simp only [one_div, mul_inv]

lemma recip_lt_one {t : ℝ} (ht : 0 < t) {p : ℕ} (hp : p.Prime) : 1 / (p : ℝ)^t < 1 := by
  have h : 1 < (p : ℝ)^t := one_lt_rpow (by exact_mod_cast hp.one_lt) ht
  exact (div_lt_one (zero_lt_one.trans h)).mpr h

lemma factor_pos {t : ℝ} (ht : 0 < t) {p : ℕ} (hp : p.Prime) : 0 < (1 - 1 / (p : ℝ)^t)⁻¹ :=
  inv_pos.mpr (sub_pos.mpr (recip_lt_one ht hp))

lemma euler_pos {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) {t : ℝ} (ht : 0 < t) :
    0 < euler s t := prod_pos fun p hp ↦ factor_pos ht (hs p hp)

lemma log_euler {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) {t : ℝ} (ht : 0 < t) :
    log (euler s t) = ∑ p ∈ s, log (1 - 1 / (p : ℝ)^t)⁻¹ :=
  log_prod fun p hp ↦ (factor_pos ht (hs p hp)).ne'

lemma sum_recip_le_log_euler {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) {t : ℝ} (ht : 0 < t) :
    (∑ p ∈ s, 1 / (p : ℝ)^t) ≤ log (euler s t) := by
  rw [log_euler hs ht]
  exact sum_le_sum fun p hp ↦ by simpa using one_sub_inv_le_log_of_pos (factor_pos ht (hs p hp))

lemma euler_sum {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : Nat.factoredNumbers s ↦ 1 / ((n : ℕ) : ℝ)^t) (euler s t) := by
  have h : ∀ {p : ℕ}, p.Prime → ‖recip t p‖ < 1 := by
    intro p hp
    change ‖1 / (p : ℝ)^t‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact recip_lt_one ht hp
  have hsum := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric h s).2
  rw [filter_true_of_mem hs] at hsum
  exact hsum

/-- All integers up to `x` are included at exponent one. -/
lemma log_le_euler (x : ℝ) (hx : 0 ≤ x) : log x ≤ euler (primes 0 x) 1 := by
  have hp := euler_sum (s := primes 0 x) (fun _ hp ↦ prime_of_mem hp) zero_lt_one
  simp only [rpow_one, one_div] at hp
  let A := Nat.factoredNumbers (primes 0 x)
  let f : ℕ → ℝ := fun n ↦ (n : ℝ)⁻¹
  have ha := (hasSum_subtype_iff_indicator (s := A) (f := f)).mp hp
  refine (log_le_harmonic_floor x hx).trans ?_
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  calc
    _ = ∑ n ∈ Icc 1 ⌊x⌋₊, A.indicator f n := by
      refine sum_congr rfl fun n hn ↦ ?_
      obtain ⟨hn, hnx⟩ := mem_Icc.mp hn
      have hA : n ∈ A := by
        refine Nat.mem_factoredNumbers_iff_forall_le.mpr ⟨Nat.ne_of_gt hn, ?_⟩
        intro p hpn hpr _
        exact (mem_primes le_rfl).mpr ⟨⟨Nat.cast_pos.mpr hpr.pos,
          (Nat.cast_le.mpr (hpn.trans hnx)).trans (Nat.floor_le hx)⟩, hpr⟩
      rw [Set.indicator_of_mem hA, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ _ := (ha.summable.sum_le_tsum _ (fun n _ ↦
      Set.indicator_nonneg (fun n _ ↦ by dsimp [f]; positivity) n)).trans_eq ha.tsum_eq

/-- Above exponent one the unrestricted zeta sum is an upper bound. -/
lemma euler_le {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) {t : ℝ} (ht : 1 < t) :
    euler s t ≤ 1 + 1 / (t - 1) := by
  have ht0 := zero_lt_one.trans ht
  have hsum := Real.summable_one_div_nat_rpow.mpr ht
  calc
    _ = ∑' n : Nat.factoredNumbers s, 1 / ((n : ℕ) : ℝ)^t := (euler_sum hs ht0).tsum_eq.symm
    _ ≤ ∑' n : ℕ, 1 / (n : ℝ)^t :=
      Summable.tsum_subtype_le _ _ (fun _ ↦ by positivity) hsum
    _ ≤ _ := by
      rw [hsum.tsum_eq_zero_add]
      have haux : 0 ≤ ZetaAsymptotics.termTSum t :=
        tsum_nonneg fun n ↦ ZetaAsymptotics.term_nonneg (n + 1) t
      simp only [Nat.cast_zero, Real.zero_rpow ht0.ne', div_zero, zero_add, Nat.cast_add_one]
      linarith only [ZetaAsymptotics.zeta_limit_aux1 ht, mul_nonneg ht0.le haux]

end EP
end ET
