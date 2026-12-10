import Submission.Interfaces

/-! Interpolating lower bounds for extremal numbers between consecutive binary-field sizes. -/

open Filter SimpleGraph
namespace Erdos571.Work

/-- The first scale above `n` overshoots it by at most the ratio of consecutive scales. -/
private theorem exists_scale_above {b k₀ n : ℕ} (hb : 0 < b) (hn : 2 * (2 ^ k₀) ^ b < n) :
    ∃ k ≥ k₀, n ≤ 2 * (2 ^ k) ^ b ∧ 2 * (2 ^ k) ^ b ≤ 2 ^ b * n := by
  let N (i : ℕ) : ℕ := 2 * (2 ^ i) ^ b
  have hmono : Monotone N := fun _ _ hij => Nat.mul_le_mul_left 2 <|
    Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2) hij) b
  have hex : ∃ i, n ≤ N i := by
    refine ⟨n, n.lt_two_pow_self.le.trans ?_⟩
    exact (Nat.le_self_pow hb.ne' (2 ^ n)).trans (by dsimp only [N]; omega)
  let k := Nat.find hex
  have hnk : n ≤ N k := Nat.find_spec hex
  have hk : k₀ < k := lt_of_not_ge fun hle => hn.not_ge (hnk.trans (hmono hle))
  have hprev : N (k - 1) < n :=
    lt_of_not_ge (Nat.find_min hex (show k - 1 < k by omega))
  refine ⟨k, hk.le, hnk, ?_⟩
  calc
    N k = N (k - 1 + 1) := congrArg N (by omega)
    _ = 2 ^ b * N (k - 1) := by
      dsimp only [N]
      rw [pow_succ (2 : ℕ) (k - 1), mul_pow]
      ac_rfl
    _ ≤ 2 ^ b * n := Nat.mul_le_mul_left _ hprev.le

/-- Use edge density, not monotonicity of the extremal number, to pass to a smaller order. -/
private theorem extremal_le_scaled {V : Type} (H : SimpleGraph V) {n N D : ℕ}
    (hn : 2 ≤ n) (hlo : n ≤ N) (hhi : N ≤ D * n) :
    (extremalNumber N H : ℝ) ≤ (2 * (D : ℝ) ^ 2) * extremalNumber n H := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hhi' : (N : ℝ) ≤ (D : ℝ) * n := by exact_mod_cast hhi
  have hchoose : (N.choose 2 : ℝ) ≤ (2 * (D : ℝ) ^ 2) * (n.choose 2 : ℝ) := calc
    (N.choose 2 : ℝ) = (N : ℝ) * (N - 1) / 2 := Nat.cast_choose_two ℝ N
    _ ≤ (N : ℝ) ^ 2 / 2 := by nlinarith only [Nat.cast_nonneg (α := ℝ) N]
    _ ≤ ((D : ℝ) * n) ^ 2 / 2 := by gcongr
    _ = (D : ℝ) ^ 2 / 2 * (n : ℝ) ^ 2 := by ring
    _ ≤ (D : ℝ) ^ 2 / 2 * (4 * (n.choose 2 : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Nat.cast_choose_two]
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hn')]
    _ = _ := by ring
  have hc : (0 : ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos hn
  have hC : (0 : ℝ) < N.choose 2 := by exact_mod_cast Nat.choose_pos (hn.trans hlo)
  have hdens := antitoneOn_extremalNumber_div_choose_two H hn (hn.trans hlo) hlo
  refine le_of_mul_le_mul_right ?_ hc
  calc
    _ ≤ (extremalNumber n H : ℝ) * (N.choose 2 : ℝ) := (div_le_div_iff₀ hC hc).mp hdens
    _ ≤ (extremalNumber n H : ℝ) * (2 * (D : ℝ) ^ 2 * (n.choose 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hchoose (by positivity)
    _ = _ := by ring

/-- A lower bound at all sufficiently large binary-field sizes implies one at all sizes
in the asymptotic sense. -/
theorem all_sizes {V : Type} (H : SimpleGraph V) (a b : ℕ) (ha : 0 < a) (hab : a ≤ b)
    (k₀ : ℕ) (h : ∀ k ≥ k₀, let q := 2^k; q^(2*b-a) ≤ extremalNumber (2*q^b) H) :
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (n : ℝ) ^ (2 - (a : ℝ)/b))
      (fun n : ℕ => (extremalNumber n H : ℝ)) := by
  let r : ℝ := 2 - (a : ℝ) / b
  let D : ℕ := 2 ^ b
  have hb := ha.trans_le hab
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hr : 0 ≤ r := by
    have : (a : ℝ) / b ≤ 1 := (div_le_one hb').mpr (by exact_mod_cast hab)
    dsimp only [r]; linarith
  have hbr : (b : ℝ) * r = ((2 * b - a : ℕ) : ℝ) := by
    rw [Nat.cast_sub (show a ≤ 2 * b by omega)]
    push_cast
    dsimp only [r]
    field_simp [hb'.ne']
  refine Asymptotics.isBigO_iff.mpr ⟨(2 : ℝ) ^ r * (2 * (D : ℝ) ^ 2), ?_⟩
  filter_upwards [eventually_gt_atTop (2 * (2 ^ k₀ : ℕ) ^ b), eventually_ge_atTop (2 : ℕ)]
    with n hn₀ hn
  obtain ⟨k, hk, hlo, hhi⟩ := exists_scale_above hb hn₀
  let q : ℕ := 2 ^ k
  let N : ℕ := 2 * q ^ b
  change n ≤ N at hlo
  change N ≤ D * n at hhi
  have hspecial : (q : ℝ) ^ (2*b-a) ≤ (extremalNumber N H : ℝ) := by
    exact_mod_cast (show q ^ (2*b-a) ≤ extremalNumber N H from h k hk)
  change ‖(n : ℝ) ^ r‖ ≤ ((2 : ℝ) ^ r * (2 * (D : ℝ) ^ 2)) * ‖(extremalNumber n H : ℝ)‖
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) r),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc
    (n : ℝ) ^ r ≤ (N : ℝ) ^ r := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlo) hr
    _ = (2 : ℝ) ^ r * (q : ℝ) ^ (2*b-a) := by
      dsimp only [N]
      push_cast
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (pow_nonneg (Nat.cast_nonneg q) b),
        ← Real.rpow_natCast_mul (Nat.cast_nonneg q) b r, hbr, Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ r * ((2 * (D : ℝ) ^ 2) * (extremalNumber n H : ℝ)) :=
      mul_le_mul_of_nonneg_left (hspecial.trans (extremal_le_scaled H hn hlo hhi)) (by positivity)
    _ = _ := (mul_assoc ..).symm

end Erdos571.Work
