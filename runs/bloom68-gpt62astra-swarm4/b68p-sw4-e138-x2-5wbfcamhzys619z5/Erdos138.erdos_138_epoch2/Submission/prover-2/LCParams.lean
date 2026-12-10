import FormalConjecturesUtil

/-!
# Parameter choices for the log-cut budgets

The interval base fixes the bias. For a fixed bias, one block of `4*t` time steps
pays for one factor of `B^6` in the clock cost, since `B^6 * (1-p)^t < 1`.
Neither the dimension nor the clock function needs to depend on the polynomial
prefactor of the weak-word count.
-/

open Filter Topology

namespace LogCut

/-- Any fixed polynomial monomial times a decaying geometric sequence is eventually
below any prescribed positive rational. -/
theorem eventually_poly_geom_lt (C : ℚ) (J : ℕ) {r ε : ℚ}
    (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℚ) ^ J * r ^ n < ε := by
  have h : Tendsto (fun n : ℕ => (n : ℚ) ^ J * r ^ n) atTop (𝓝 0) := by
    apply Rat.isEmbedding_coe_real.tendsto_nhds_iff.mpr
    simpa [Function.comp_def] using tendsto_pow_const_mul_const_pow_of_lt_one J
      (r := (r : ℝ)) (by exact_mod_cast hr₀) (by exact_mod_cast hr₁)
  simpa only [← mul_assoc] using
    (h.const_mul C).eventually_lt_const (show C * 0 < ε by simpa using hε)

/-- The bias for the all-progressions term depends only on the interval base. -/
private theorem exists_cap_bias (B : ℕ) (hB : 2 ≤ B) :
    ∃ p : ℚ, 0 < p ∧ p < 1 ∧ ∀ᶠ k : ℕ in atTop,
      (((B ^ k) ^ 2 : ℕ) : ℚ) * 2 ^ k * p ^ (k / 512) < 1 / 2 := by
  let a : ℚ := 1 / (4 * (B : ℚ) ^ 2)
  have hB₂ : (2 : ℚ) ≤ B := by exact_mod_cast hB
  have hB₀ : 0 < (B : ℚ) := by linarith
  have ha₀ : 0 < a := by dsimp [a]; positivity
  have ha₁ : a < 1 := by
    dsimp [a]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((B : ℚ) - 2)]
  refine ⟨a ^ 1024, pow_pos ha₀ _, pow_lt_one₀ ha₀.le ha₁ (by decide), ?_⟩
  have hhalf : ∀ᶠ k : ℕ in atTop, (1 / 2 : ℚ) ^ k < 1 / 2 :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually_lt_const
      (by norm_num)
  filter_upwards [eventually_ge_atTop (512 : ℕ), hhalf] with k hk hsmall
  have hpow : (a ^ 1024) ^ (k / 512) ≤ a ^ k := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one ha₀.le ha₁.le (by omega)
  have heq : (B : ℚ) ^ 2 * 2 * a = 1 / 2 := by
    dsimp [a]
    field_simp [hB₀.ne']
    ring
  calc
    _ ≤ (((B ^ k) ^ 2 : ℕ) : ℚ) * 2 ^ k * a ^ k :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (1 / 2 : ℚ) ^ k := by
      push_cast
      rw [pow_right_comm (B : ℚ) k 2, ← mul_pow, ← mul_pow, heq]
    _ < _ := hsmall

/-- Given the bias, choose a dimension and an entire clock function. The clock
covers the interval for *every* `k`; its miss term is eventually small for *each*
fixed polynomial prefactor. -/
theorem exists_miss_clock (B : ℕ) (hB : 2 ≤ B) {p : ℚ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∃ D : ℕ, 1 ≤ D ∧ ∃ P : ℕ → ℕ,
      (∀ k, 2 ≤ P k ∧ k * B ^ k < (P k) ^ D) ∧
      ∀ J H : ℕ, ∀ᶠ k : ℕ in atTop,
        ((H * (k + 1) ^ J * (2 * P k) ^ 6 : ℕ) : ℚ) * (1 - p) ^ (k / 4) < 1 / 2 := by
  let x : ℚ := 1 - p
  have hx₀ : 0 < x := sub_pos.mpr hp₁
  have hx₁ : x < 1 := sub_lt_self _ hp₀
  have hB₀ : 0 < (B : ℚ) := by exact_mod_cast (show 0 < B by omega)
  have hB₆ : 0 < (B : ℚ) ^ 6 := pow_pos hB₀ _
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hx₀.le hx₁
  obtain ⟨t, ht, ht'⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    (htend.eventually_lt_const (show 0 < 1 / (B : ℚ) ^ 6 by positivity))).exists
  let S := 4 * t
  have hS : 0 < S := by dsimp [S]; omega
  let r : ℚ := (B : ℚ) ^ 6 * x ^ t
  have hr₀ : 0 ≤ r := mul_nonneg hB₆.le (pow_nonneg hx₀.le _)
  have hr₁ : r < 1 := by
    simpa only [r, mul_comm] using (lt_div_iff₀ hB₆).mp ht'
  let P (k : ℕ) := B ^ (k / S + 1)
  refine ⟨2 * S, by omega, P, ?_, ?_⟩
  · intro k
    refine ⟨hB.trans (Nat.le_pow (Nat.succ_pos _)), ?_⟩
    have hk : k < B ^ k := Nat.lt_pow_self (by omega)
    calc
      k * B ^ k ≤ B ^ k * B ^ k := Nat.mul_le_mul_right _ hk.le
      _ = B ^ (2 * k) := by rw [two_mul, pow_add]
      _ < (P k) ^ (2 * S) := by
        dsimp [P]
        rw [← pow_mul]
        apply Nat.pow_lt_pow_right (by omega)
        calc
          2 * k < 2 * (S * (k / S + 1)) := by gcongr; exact Nat.lt_mul_div_succ k hS
          _ = _ := by ring
  · intro J H
    let C := H * (2 * S) ^ J * (2 * B) ^ 6
    have hpoly := eventually_poly_geom_lt (C : ℚ) J hr₀ hr₁
      (show (0 : ℚ) < 1 / 2 by norm_num)
    have hdiv := Nat.tendsto_div_const_atTop hS.ne'
    filter_upwards [hdiv.eventually hpoly, hdiv.eventually (eventually_ge_atTop (1 : ℕ))]
      with k hsmall hn
    let n := k / S
    change (C : ℚ) * (n : ℚ) ^ J * r ^ n < 1 / 2 at hsmall
    change 1 ≤ n at hn
    have hk : k + 1 ≤ (2 * S) * n := calc
      k + 1 ≤ S * (n + 1) := Nat.lt_mul_div_succ k hS
      _ ≤ S * (2 * n) := Nat.mul_le_mul_left _ (by omega)
      _ = (2 * S) * n := by ring
    have hexp : t * n ≤ k / 4 := (Nat.le_div_iff_mul_le (by decide)).mpr <| calc
      t * n * 4 = n * S := by dsimp [S]; ring
      _ ≤ k := Nat.div_mul_le_self k S
    have hxpow : x ^ (k / 4) ≤ (x ^ t) ^ n := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hx₀.le hx₁.le hexp
    have hclock : (2 * P k) ^ 6 = (2 * B) ^ 6 * (B ^ 6) ^ n := by
      change (2 * B ^ (n + 1)) ^ 6 = _
      rw [pow_succ B n, show 2 * (B ^ n * B) = (2 * B) * B ^ n by ring,
        mul_pow, pow_right_comm B n 6]
    have hcard : H * (k + 1) ^ J * (2 * P k) ^ 6 ≤ C * n ^ J * (B ^ 6) ^ n := calc
      _ ≤ H * ((2 * S) * n) ^ J * ((2 * B) ^ 6 * (B ^ 6) ^ n) := by rw [hclock]; gcongr
      _ = _ := by dsimp [C]; rw [mul_pow]; ring
    calc
      _ ≤ ((C * n ^ J * (B ^ 6) ^ n : ℕ) : ℚ) * (x ^ t) ^ n :=
        mul_le_mul (by exact_mod_cast hcard) hxpow (pow_nonneg hx₀.le _) (by positivity)
      _ = (C : ℚ) * (n : ℚ) ^ J * r ^ n := by
        simp only [Nat.cast_mul, Nat.cast_pow, r, mul_pow]; ring
      _ < _ := hsmall

/-- Strong quantifier order: even the whole clock function is fixed before `J,H`. -/
theorem exists_sparse_param_clock (B : ℕ) (hB : 2 ≤ B) :
    ∃ p : ℚ, 0 < p ∧ p < 1 ∧ ∃ D : ℕ, 1 ≤ D ∧ ∃ P : ℕ → ℕ,
      (∀ k, 2 ≤ P k ∧ k * B ^ k < (P k) ^ D) ∧
      ∀ J H : ℕ, ∀ᶠ k : ℕ in atTop,
        (((B ^ k) ^ 2 : ℕ) : ℚ) * 2 ^ k * p ^ (k / 512) +
          ((H * (k + 1) ^ J * (2 * P k) ^ 6 : ℕ) : ℚ) * (1 - p) ^ (k / 4) < 1 := by
  obtain ⟨p, hp₀, hp₁, hcap⟩ := exists_cap_bias B hB
  obtain ⟨D, hD, P, hP, hmiss⟩ := exists_miss_clock B hB hp₀ hp₁
  refine ⟨p, hp₀, hp₁, D, hD, P, hP, fun J H => ?_⟩
  filter_upwards [hcap, hmiss J H] with k h₁ h₂
  linarith

/-- For `N = B^k` and shell resolution `R = 2*P`, both sparse error terms fit
in budget. The eventual threshold may depend on `J,H` (which may depend on `D`). -/
theorem exists_sparse_params (B : ℕ) (hB : 2 ≤ B) :
    ∃ p : ℚ, 0 < p ∧ p < 1 ∧ ∃ D : ℕ, 1 ≤ D ∧
      ∀ J H : ℕ, ∀ᶠ k : ℕ in atTop, ∃ P : ℕ, 2 ≤ P ∧ k * B ^ k < P ^ D ∧
        (((B ^ k) ^ 2 : ℕ) : ℚ) * 2 ^ k * p ^ (k / 512) +
          ((H * (k + 1) ^ J * (2 * P) ^ 6 : ℕ) : ℚ) * (1 - p) ^ (k / 4) < 1 := by
  obtain ⟨p, hp₀, hp₁, D, hD, P, hP, hsmall⟩ := exists_sparse_param_clock B hB
  refine ⟨p, hp₀, hp₁, D, hD, fun J H => ?_⟩
  filter_upwards [hsmall J H] with k hk
  exact ⟨P k, (hP k).1, (hP k).2, hk⟩

/-- The coarse-word budget with `m = 1024*L^3` works at all sufficiently large lengths. -/
theorem eventually_coarse_small (D : ℕ) :
    ∀ᶠ L : ℕ in atTop,
      (((128 * (1024 * L ^ 3 + 1) * (L + 1)) ^ (65 * D) : ℕ) : ℚ) * 2 * (99 / 100 : ℚ) ^ L < 1 := by
  let C : ℕ := 128 * 1025 * 2
  let E := 65 * D
  have hdec := eventually_poly_geom_lt ((C ^ E * 2 : ℕ) : ℚ) (4 * E)
    (show 0 ≤ (99 / 100 : ℚ) by norm_num) (by norm_num) (show (0 : ℚ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hdec] with L hL hsmall
  have hcube : 1 ≤ L ^ 3 := Nat.one_le_pow 3 L hL
  have hbase : 128 * (1024 * L ^ 3 + 1) * (L + 1) ≤ C * L ^ 4 := calc
    _ ≤ 128 * (1025 * L ^ 3) * (2 * L) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    _ = _ := by dsimp [C]; ring
  calc
    _ ≤ (((C * L ^ 4) ^ E : ℕ) : ℚ) * 2 * (99 / 100 : ℚ) ^ L := by gcongr
    _ = ((C ^ E * 2 : ℕ) : ℚ) * (L : ℚ) ^ (4 * E) * (99 / 100 : ℚ) ^ L := by
      simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_pow, pow_mul]; ring
    _ < _ := hsmall

/-- Choose a coarse length after choosing the dimension. -/
theorem exists_coarse_length (D : ℕ) : ∃ L : ℕ, 2 ≤ L ∧
    (((128 * (1024 * L ^ 3 + 1) * (L + 1)) ^ (65 * D) : ℕ) : ℚ) * 2 * (99 / 100 : ℚ) ^ L < 1 :=
  ((eventually_ge_atTop (2 : ℕ)).and (eventually_coarse_small D)).exists

end LogCut
