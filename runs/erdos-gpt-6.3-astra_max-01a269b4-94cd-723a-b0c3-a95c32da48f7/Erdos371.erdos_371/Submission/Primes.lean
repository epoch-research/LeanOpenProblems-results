import Submission.EPProduct

/-!
# A uniform Mertens estimate

The Euler product at exponent one gives the lower bound, with a telescoping
error after taking logarithms. For the upper bound, shift the exponent to
`1 + 1 / log x`, using the logarithmically weighted prime estimate to bound
the cost of the shift. Subtract the two endpoint estimates for an interval.
-/

noncomputable section
namespace ET
open Finset Real
namespace EP

/-- The excess over `1/p` in the logarithm of a factor is bounded by
`1/(p-1) - 1/p`. Even summed over all integers starting at two this costs at most one. -/
lemma log_euler_one_le (x : ℝ) (hx : 2 ≤ x) :
    log (euler (primes 0 x) 1) ≤ mass (primes 0 x) + 1 := by
  have hs : ∀ p ∈ primes 0 x, Nat.Prime p := fun _ hp ↦ prime_of_mem hp
  let f : ℕ → ℝ := fun n ↦ -(1 / ((n : ℝ) - 1))
  have hf (n : ℕ) (hn : 2 ≤ n) : 0 ≤ f (n + 1) - f n := by
    have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [f]
    rw [Nat.cast_add_one, add_sub_cancel_right, sub_nonneg, neg_le_neg_iff]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have h (p : ℕ) (hp : p ∈ primes 0 x) :
      log (1 - 1 / (p : ℝ)^(1 : ℝ))⁻¹ ≤ 1 / (p : ℝ) + (f (p + 1) - f p) := by
    refine (log_le_sub_one_of_pos (factor_pos zero_lt_one (hs p hp))).trans_eq ?_
    have hp' : 1 < (p : ℝ) := by exact_mod_cast (hs p hp).one_lt
    have hp0 := zero_lt_one.trans hp'
    have hp1 := sub_pos.mpr hp'
    dsimp only [f]
    rw [rpow_one, Nat.cast_add_one, add_sub_cancel_right,
      show 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / p by field_simp, inv_div]
    field_simp
    ring
  rw [log_euler hs zero_lt_one]
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib]
  refine add_le_add le_rfl ?_
  have hfloor : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  calc
    _ ≤ ∑ n ∈ Icc 2 ⌊x⌋₊, (f (n + 1) - f n) := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun n hn _ ↦ hf n (mem_Icc.mp hn).1)
      intro p hp
      exact mem_Icc.mpr ⟨(hs p hp).two_le, (mem_Ioc.mp (mem_filter.mp hp).1).2⟩
    _ = f (⌊x⌋₊ + 1) - f 2 := sum_Icc_sub hfloor f
    _ ≤ 1 := by
      have hf2 : f 2 = -1 := by norm_num [f]
      have hend : f (⌊x⌋₊ + 1) ≤ 0 := by
        dsimp only [f]
        rw [Nat.cast_add_one, add_sub_cancel_right, neg_nonpos]
        positivity
      linarith

lemma mass_lower (x : ℝ) (hx : 2 ≤ x) : log (log x) ≤ mass (primes 0 x) + 1 :=
  (log_le_log (log_pos (by linarith)) (log_le_euler x (by linarith))).trans (log_euler_one_le x hx)

/-- Cost of shifting the exponent in one term. -/
lemma recip_shift {x : ℝ} (hx : 0 < x) (t : ℝ) :
    1 / x ≤ 1 / x^t + (t - 1) * (log x / x) := by
  have h := add_one_le_exp (log x * (1 - t))
  rw [← rpow_def_of_pos hx, rpow_sub hx, rpow_one] at h
  apply (mul_le_mul_iff_right₀ hx).mp
  calc
    _ = 1 := mul_div_cancel₀ _ hx.ne'
    _ ≤ x / x^t + (t - 1) * log x := by linarith
    _ = _ := by rw [mul_add, mul_one_div, mul_left_comm x (t - 1), mul_div_cancel₀ _ hx.ne']

lemma mass_upper (x : ℝ) (hx : 2 ≤ x) : mass (primes 0 x) ≤ log (log x) + 4 := by
  have hl : 0 < log x := log_pos (by linarith)
  have hs : ∀ p ∈ primes 0 x, Nat.Prime p := fun _ hp ↦ prime_of_mem hp
  let t := 1 + 1 / log x
  have ht : 1 < t := lt_add_of_pos_right _ (by positivity)
  have ht0 := zero_lt_one.trans ht
  have hu : euler (primes 0 x) t ≤ 3 * log x := by
    refine (euler_le hs ht).trans ?_
    dsimp only [t]
    rw [add_sub_cancel_left, one_div_one_div]
    have h₂ := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [h₂, log_le_log (by norm_num : (0 : ℝ) < 2) hx]
  calc
    _ ≤ ∑ p ∈ primes 0 x, (1 / (p : ℝ)^t + (t - 1) * (log p / p)) :=
      sum_le_sum fun p hp ↦ recip_shift (Nat.cast_pos.mpr (hs p hp).pos) t
    _ ≤ log (euler (primes 0 x) t) + (t - 1) * (2 * log x) := by
      rw [sum_add_distrib, ← mul_sum]
      exact add_le_add (sum_recip_le_log_euler hs ht0)
        (mul_le_mul_of_nonneg_left (prime_log_bound x hx) (sub_nonneg.mpr ht.le))
    _ ≤ log (3 * log x) + (t - 1) * (2 * log x) :=
      add_le_add (log_le_log (euler_pos hs ht0) hu) le_rfl
    _ ≤ _ := by
      have he : (t - 1) * (2 * log x) = 2 := by
        dsimp only [t]
        rw [add_sub_cancel_left]
        field_simp
      rw [he, log_mul (by norm_num) hl.ne']
      linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]

lemma mass_interval (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    mass (primes x y) + mass (primes 0 x) = mass (primes 0 y) := by
  have hs : primes 0 x ⊆ primes 0 y := by
    intro p hp
    obtain ⟨⟨hp0, hpx⟩, hpr⟩ := (mem_primes le_rfl).mp hp
    exact (mem_primes le_rfl).mpr ⟨⟨hp0, hpx.trans hxy⟩, hpr⟩
  have hd : primes x y = primes 0 y \ primes 0 x := by
    ext p
    rw [mem_primes hx, mem_sdiff, mem_primes le_rfl, mem_primes le_rfl]
    constructor
    · rintro ⟨⟨hxp, hpy⟩, hp⟩
      exact ⟨⟨⟨hx.trans_lt hxp, hpy⟩, hp⟩, fun h ↦ hxp.not_ge h.1.2⟩
    · rintro ⟨⟨⟨hp0, hpy⟩, hp⟩, hn⟩
      exact ⟨⟨lt_of_not_ge (fun h ↦ hn ⟨⟨hp0, h⟩, hp⟩), hpy⟩, hp⟩
  rw [hd]
  exact sum_sdiff hs

end EP

open EP in
theorem mertens : ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 2 ≤ x → x ≤ y →
    |mass (primes x y) - (Real.log (Real.log y) - Real.log (Real.log x))| ≤ C := by
  refine ⟨5, by norm_num, ?_⟩
  intro x y hx hxy
  have hy := hx.trans hxy
  have h := mass_interval x y (by linarith) hxy
  rw [abs_le]
  constructor
  · linarith only [h, mass_upper x hx, mass_lower y hy]
  · linarith only [h, mass_lower x hx, mass_upper y hy]

end ET
