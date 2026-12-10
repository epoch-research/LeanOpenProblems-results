import Mathlib

/-! # Number and charge of the forbidden traces of a single injective test -/

namespace E138.CoarseMask

private def sparse (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun s => 8 * s.card < n

/-- A red trace is forbidden if either it or its complement is too sparse. -/
def bad (n : ℕ) : Finset (Finset (Fin n)) := sparse n ∪ (sparse n).image (·ᶜ)

private theorem sparse_card (n : ℕ) : ((sparse n).card : ℝ) ≤ (25/16 : ℝ)^n := by
  have htilt : ((sparse n).card : ℝ) * (1/4 : ℝ)^(n/8) ≤ (1+1/4 : ℝ)^n := calc
    _ = ∑ _s ∈ sparse n, (1/4 : ℝ)^(n/8) := by simp
    _ ≤ ∑ s ∈ sparse n, (1/4 : ℝ)^s.card := Finset.sum_le_sum fun s hs =>
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := (Finset.mem_filter.mp hs).2; omega)
    _ ≤ ∑ s : Finset (Fin n), (1/4 : ℝ)^s.card :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
    _ = _ := by simpa [add_comm] using Fintype.sum_pow_mul_eq_add_pow (Fin n) (1/4 : ℝ) 1
  have hinv : (4 : ℝ)^(n/8) ≤ (5/4 : ℝ)^n := calc
    _ ≤ ((5/4 : ℝ)^8)^(n/8) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (5/4 : ℝ)^(8*(n/8)) := (pow_mul ..).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (Nat.mul_div_le n 8)
  calc
    _ ≤ (1+1/4 : ℝ)^n / (1/4 : ℝ)^(n/8) := (le_div_iff₀ (by positivity)).mpr htilt
    _ = (1+1/4 : ℝ)^n * (4 : ℝ)^(n/8) := by rw [div_eq_mul_inv, ← inv_pow]; norm_num
    _ ≤ (1+1/4 : ℝ)^n * (5/4 : ℝ)^n := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

private theorem bad_card (n : ℕ) : ((bad n).card : ℝ) ≤ 2 * (25/16 : ℝ)^n := by
  have h : (bad n).card ≤ 2 * (sparse n).card :=
    (Finset.card_union_le _ _).trans (by have := Finset.card_image_le (s := sparse n) (f := (·ᶜ)); omega)
  calc _ ≤ (2 : ℝ) * (sparse n).card := by exact_mod_cast h
       _ ≤ _ := mul_le_mul_of_nonneg_left (sparse_card n) (by norm_num)

/-- Charge per incident test, with growth factor `7/4`. -/
noncomputable def charge (n : ℕ) : ℝ := 4 * (25/28 : ℝ)^n

theorem charge_nonneg (n : ℕ) : 0 ≤ charge n := by unfold charge; positivity

theorem charge_pays {n : ℕ} (hn : 0 < n) : ((bad n).card : ℝ) ≤ charge n * (7/4 : ℝ)^(n-1) := calc
  _ ≤ 2 * (25/16 : ℝ)^n := bad_card _
  _ = (2 * (7/4) * (25/28 : ℝ)^n) * (7/4 : ℝ)^(n-1) := by
    rw [show (25/16 : ℝ) = (25/28)*(7/4) by norm_num, mul_pow, ← pow_sub_one_mul hn.ne' (7/4 : ℝ)]
    ring
  _ ≤ _ := by unfold charge; gcongr; norm_num

/-- Reading membership in the red set gives at least one eighth of each bit. -/
theorem eighths_of_avoids {V : Type*} [DecidableEq V] {n : ℕ} (q : Fin n → V) (X : Finset V)
    (h : (Finset.univ.filter fun j => q j ∈ X) ∉ bad n) (c : Bool) :
    n ≤ 8 * (Finset.univ.filter fun j => decide (q j ∈ X) = c).card := by
  let s := Finset.univ.filter fun j => q j ∈ X
  have hs : s ∉ sparse n := fun h' => h (Finset.mem_union_left _ h')
  have hsc : sᶜ ∉ sparse n := fun h' => h (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨sᶜ, h', compl_compl s⟩))
  cases c with
  | true => simpa [sparse, s] using hs
  | false =>
    have h' : n ≤ 8 * sᶜ.card := by simpa [sparse] using hsc
    rw [show sᶜ = Finset.univ.filter (fun j => decide (q j ∈ X) = false) by ext j; simp [s]] at h'
    exact h'

open Filter

/-- An absolute exponential rate for the number of global tests. -/
noncomputable def rate : ℝ := Real.log (26/25)

theorem rate_pos : 0 < rate := Real.log_pos (by norm_num)

/-- Each class of tests can spend `1/8` per label. In the second bound the
factor `sqrt k` allows all the windows of every anchored word. -/
theorem eventual_budgets (C : ℕ) : ∀ᶠ k : ℕ in atTop,
    2 ≤ k.sqrt ∧ Real.exp (rate * k) * charge k ≤ 1/8 ∧
    (((k+1)^C : ℕ) : ℝ) * k.sqrt * charge k.sqrt ≤ 1/8 := by
  have hg := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (13/14 : ℝ))
    (by norm_num)).eventually_lt_const (by norm_num : (0 : ℝ) < 1/32)
  have hl := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (4*C+1)
    (by norm_num : |(25/28 : ℝ)| < 1)).eventually_lt_const (by norm_num : (0 : ℝ) < 1/32)
  have htop : Tendsto Nat.sqrt atTop atTop := tendsto_atTop_atTop.mpr
    fun n => ⟨n*n, fun _ hk => Nat.le_sqrt.mpr hk⟩
  filter_upwards [htop.eventually (eventually_ge_atTop 2), hg, htop.eventually hl] with k hr hgk hlk
  refine ⟨hr, ?_, ?_⟩
  · rw [mul_comm rate, Real.exp_nat_mul, rate, Real.exp_log (by norm_num : 0 < (26/25 : ℝ))]
    calc
      (26/25 : ℝ)^k * charge k = 4 * (13/14 : ℝ)^k := by
        unfold charge; rw [mul_left_comm, ← mul_pow]; norm_num
      _ ≤ _ := by linarith only [hgk]
  · -- Move the polynomial to the `sqrt k` scale before comparing with the geometric decay.
    have hadd : k.sqrt + 1 ≤ k.sqrt^2 := by
      have := Nat.mul_le_mul_right k.sqrt hr
      rw [pow_two]; omega
    have hsmall : k+1 ≤ k.sqrt^4 := calc
      _ ≤ (k.sqrt+1)^2 := Nat.lt_succ_sqrt' k
      _ ≤ (k.sqrt^2)^2 := Nat.pow_le_pow_left hadd _
      _ = _ := by ring
    have hpow : (k+1)^C * k.sqrt ≤ k.sqrt^(4*C+1) := calc
      _ ≤ (k.sqrt^4)^C * k.sqrt := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsmall C)
      _ = _ := by rw [← pow_mul, pow_succ]
    calc
      _ ≤ (k.sqrt : ℝ)^(4*C+1) * charge k.sqrt :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hpow) (charge_nonneg _)
      _ = 4 * ((k.sqrt : ℝ)^(4*C+1) * (25/28 : ℝ)^k.sqrt) := by unfold charge; ring
      _ ≤ _ := by linarith only [hlk]

end E138.CoarseMask
