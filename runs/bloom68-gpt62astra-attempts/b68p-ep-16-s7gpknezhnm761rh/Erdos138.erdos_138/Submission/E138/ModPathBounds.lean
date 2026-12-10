import Submission.E138.ModPathMotion

/-! # Factorial, travel, and exponential prices

The factorial estimate needs only `r! ≤ r^r` and `r < exp(εr)` eventually,
applied at `r = Nat.sqrt k`. Parameters are fixed before the eventual `k`. -/

open Filter

namespace E138.ModPath

/-- Any fixed polynomial overhead fits below any positive exponential rate. -/
theorem eventually_poly_lt_exp (C : ℝ) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, C*((k:ℝ)+1)^p < Real.exp (ε*k) := by
  let D := |C| *2^p+1
  have hD : 0 < D := by dsimp [D]; positivity
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) p
    (Real.one_lt_exp_iff.mpr hε)).bound (inv_pos.mpr hD)
  filter_upwards [h, eventually_ge_atTop (1:ℕ)] with k hk hk1
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk1
  have h' : (k:ℝ)^p ≤ D⁻¹*Real.exp (ε*k) := by
    simpa only [norm_pow, Real.norm_natCast, Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_comm ε (k:ℝ), Real.exp_nat_mul] using hk
  calc C*((k:ℝ)+1)^p ≤ |C| *(2*(k:ℝ))^p := by gcongr <;> first | exact le_abs_self _ | linarith
       _ = (|C| *2^p)*(k:ℝ)^p := by rw [mul_pow]; ring
       _ < D*(k:ℝ)^p := mul_lt_mul_of_pos_right (by dsimp [D]; linarith) (pow_pos (by linarith) p)
       _ ≤ D*(D⁻¹*Real.exp (ε*k)) := mul_le_mul_of_nonneg_left h' hD.le
       _ = _ := mul_inv_cancel_left₀ hD.ne' _

/-- Strict rate margins pay all polynomial and constant price factors. -/
theorem eventually_price (C : ℝ) (p : ℕ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ k : ℕ in atTop, C*((k:ℝ)+1)^p * Real.exp (a*k) < Real.exp (b*k) := by
  filter_upwards [eventually_poly_lt_exp C p (sub_pos.mpr hab)] with k hk
  calc _ < Real.exp ((b-a)*k) * Real.exp (a*k) := mul_lt_mul_of_pos_right hk (Real.exp_pos _)
       _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem eventually_nat_lt_exp {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ) < Real.exp (ε*n) := by
  filter_upwards [eventually_poly_lt_exp 1 1 hε] with n hn
  exact (lt_add_one (n:ℝ)).trans (by simpa using hn)

/-- `(⌊√k⌋)!` costs arbitrarily little on the exponential scale. -/
theorem eventually_rectifier_lt_exp {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (rectifier k:ℝ) < Real.exp (ε*k) := by
  have ht : Tendsto Nat.sqrt atTop atTop := tendsto_atTop_atTop.mpr fun n =>
    ⟨n*n, fun _ hk => Nat.le_sqrt.mpr hk⟩
  filter_upwards [ht.eventually (eventually_nat_lt_exp hε), ht.eventually (eventually_ge_atTop 1)] with k hr h1
  calc
    (rectifier k:ℝ) ≤ (k.sqrt:ℝ)^k.sqrt := by exact_mod_cast Nat.factorial_le_pow k.sqrt
    _ < (Real.exp (ε*k.sqrt))^k.sqrt := pow_lt_pow_left₀ hr (Nat.cast_nonneg _) (by omega)
    _ = Real.exp (ε*((k.sqrt:ℝ)*k.sqrt)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sqrt_le k) hε.le)

/-- The shared side count used for rate `s`. -/
noncomputable def sides (s : ℝ) (k : ℕ) : ℕ := ⌈Real.exp (2*s*k)⌉₊

theorem sides_pos (s : ℝ) (k : ℕ) : 0 < sides s k := Nat.ceil_pos.mpr (Real.exp_pos _)

theorem exp_le_sides (s : ℝ) (k : ℕ) : Real.exp (2*s*k) ≤ (sides s k:ℝ) := Nat.le_ceil _

theorem sides_le {s : ℝ} (hs : 0 ≤ s) (k : ℕ) : (sides s k:ℝ) ≤ 2*Real.exp (2*s*k) := by
  have := Nat.ceil_lt_add_one (Real.exp_pos (2*s*k)).le
  have := Real.one_le_exp (show 0 ≤ 2*s*k by positivity)
  unfold sides; linarith

/-- The factorial leaves one full exponential `s` in the speed estimate;
subsequently the *entire* `k`-slot travel is strictly below one period. -/
theorem eventually_motion_bounds {s : ℝ} (hs : 0 < s) : ∀ᶠ k : ℕ in atTop,
    2 ≤ sides s k ∧ (rectifier k:ℝ)/(sides s k:ℝ) ≤ Real.exp (-(s*k)) ∧
    (k:ℝ)*Real.exp (-(s*k)) < 1 := by
  filter_upwards [eventually_rectifier_lt_exp hs, eventually_nat_lt_exp hs, eventually_ge_atTop (1:ℕ)]
    with k hK hk hk1
  have hM : 0 < (sides s k:ℝ) := by exact_mod_cast sides_pos s k
  refine ⟨?_, ?_, ?_⟩
  · have h : (1:ℝ) < sides s k := (Real.one_lt_exp_iff.mpr (show 0 < 2*s*k by positivity)).trans_le (exp_le_sides s k)
    exact_mod_cast h
  · apply (div_le_iff₀ hM).mpr
    calc (rectifier k:ℝ) ≤ Real.exp (s*k) := hK.le
         _ = Real.exp (-(s*k)) * Real.exp (2*s*k) := by rw [← Real.exp_add]; congr 1; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_sides s k) (Real.exp_pos _).le
  · rwa [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]

/-- At all sufficiently large lengths we can use the same prime tuple for all
fitting tests; `K < q_j` is supplied even though coprimality only needs `√k < q_j`. -/
theorem eventually_periods {m : ℕ} (hm : 0 < m) {A γ : ℝ} (hγ : 0 < γ) (hA : A ≤ m*γ) :
    ∀ᶠ k : ℕ in atTop, ∃ q : Fin m → ℕ, Periods q (Real.exp (γ*k)) ⌈Real.exp (A*k)⌉₊ ∧
      (∀ j, k < q j) ∧ (∀ j, rectifier k < q j) ∧ (∀ j, IsCoprime (q j:ℤ) (rectifier k:ℤ)) := by
  filter_upwards [eventually_nat_lt_exp hγ, eventually_rectifier_lt_exp hγ] with k hk hK
  obtain ⟨q, hq⟩ := exists_exp_periods hm hγ.le hA k
  have hkq (j : Fin m) : k < q j := by exact_mod_cast hk.trans (hq.lower j)
  exact ⟨q, hq, hkq, fun j => by exact_mod_cast hK.trans (hq.lower j),
    fun j => (coprime_rectifier (hq.prime j) ((Nat.sqrt_le_self k).trans_lt (hkq j))).isCoprime⟩

end E138.ModPath
