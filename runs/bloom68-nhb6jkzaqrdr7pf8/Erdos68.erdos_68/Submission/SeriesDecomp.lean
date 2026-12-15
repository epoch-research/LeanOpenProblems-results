import FormalConjecturesUtil
import Submission.IrrationalityCriterion

/-!
# Series Decomposition for Erdős Problem 68
-/

namespace Erdos68

/-- The n-th term `1 / ((n + 2)! - 1)` of the Erdős 68 series. -/
noncomputable def erdosTerm (n : ℕ) : ℝ :=
  1 / ((n + 2).factorial - 1 : ℝ)

/-- The shifted tail `S^{[> 5]} = ∑_{k=0}^∞ 1 / ((k + 6)! - 1)`. -/
noncomputable def S_tail : ℝ :=
  ∑' k : ℕ, 1 / ((k + 6).factorial - 1 : ℝ)

/-- The r-th pure factorial power series `f_r(1) = ∑_{k=0}^∞ 1 / ((k + 6)!)^r`. -/
noncomputable def f_val (r : ℕ) : ℝ :=
  ∑' k : ℕ, 1 / (((k + 6).factorial : ℝ) ^ r)

/-- The truncated geometric expansion `S_{≤ R}^{[> 5]} = ∑_{r=1}^R f_r(1)`. -/
noncomputable def S_le (R : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 R, f_val r

/-- The geometric remainder `Tail_{> R}(1) = ∑_{k=0}^∞ 1 / (((k + 6)!)^R ((k + 6)! - 1))`. -/
noncomputable def tail_gt (R : ℕ) : ℝ :=
  ∑' k : ℕ, 1 / ((((k + 6).factorial : ℝ) ^ R) * ((k + 6).factorial - 1 : ℝ))

lemma two_le_factorial_add_two (n : ℕ) : 2 ≤ (n + 2).factorial := by
  have h1 : 2 ≤ n + 2 := by omega
  calc 2 = (2).factorial := by rfl
    _ ≤ (n + 2).factorial := Nat.factorial_le h1

lemma factorial_add_two_sub_one_pos (n : ℕ) : (0 : ℝ) < ((n + 2).factorial - 1 : ℝ) := by
  have h : (2 : ℝ) ≤ ((n + 2).factorial : ℝ) := by exact_mod_cast two_le_factorial_add_two n
  linarith

lemma factorial_add_six_ge (k : ℕ) : 720 * 2 ^ k ≤ (k + 6).factorial := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 : (k + 1 + 6).factorial = (k + 7) * (k + 6).factorial := by
      rw [show k + 1 + 6 = (k + 6) + 1 by omega, Nat.factorial_succ]
    rw [h1, pow_succ]
    calc 720 * (2 ^ k * 2) = 2 * (720 * 2 ^ k) := by ring
      _ ≤ (k + 7) * (k + 6).factorial := Nat.mul_le_mul (by omega) ih

lemma factorial_add_six_sub_one_pos (k : ℕ) : (0 : ℝ) < ((k + 6).factorial - 1 : ℝ) := by
  have h := factorial_add_two_sub_one_pos (k + 4)
  rwa [show k + 4 + 2 = k + 6 by omega] at h

lemma summable_erdosTerm : Summable erdosTerm := by
  have h_Shift : ∀ k : ℕ, ‖erdosTerm (k + 4)‖ ≤ (1 / 719 : ℝ) * (1 / 2 : ℝ) ^ k := by
    intro k
    unfold erdosTerm
    have h_fact : (720 : ℝ) * (2 : ℝ) ^ k ≤ ((k + 6).factorial : ℝ) := by
      exact_mod_cast factorial_add_six_ge k
    have h_eq : k + 4 + 2 = k + 6 := by omega
    rw [Real.norm_of_nonneg (le_of_lt (div_pos one_pos (factorial_add_two_sub_one_pos (k + 4))))]
    rw [h_eq, one_div_pow]
    have h_denom : (719 : ℝ) * (2 : ℝ) ^ k ≤ ((k + 6).factorial : ℝ) - 1 := by
      have hk : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      linarith
    have h_pos : (0 : ℝ) < (719 : ℝ) * (2 : ℝ) ^ k := by positivity
    calc 1 / (((k + 6).factorial : ℝ) - 1)
      _ ≤ 1 / ((719 : ℝ) * (2 : ℝ) ^ k) := one_div_le_one_div_of_le h_pos h_denom
      _ = (1 / 719 : ℝ) * (1 / (2 : ℝ) ^ k) := by ring
  rw [← summable_nat_add_iff 4]
  exact Summable.of_norm_bounded ((summable_geometric_two).mul_left (1 / 719 : ℝ)) h_Shift

lemma summable_S_tail_term : Summable (fun k : ℕ ↦ 1 / ((k + 6).factorial - 1 : ℝ)) := by
  have h := (summable_nat_add_iff 4).mpr summable_erdosTerm
  refine h.congr (fun k ↦ ?_)
  dsimp [erdosTerm]

theorem erdos_series_eq_rat_add_S_tail :
    ∃ q : ℚ, (∑' n : ℕ, 1 / ((n + 2).factorial - 1 : ℝ)) = (q : ℝ) + S_tail := by
  use ∑ n ∈ Finset.range 4, (1 / ((n + 2).factorial - 1 : ℚ))
  have h_split := (summable_erdosTerm.sum_add_tsum_nat_add 4).symm
  unfold erdosTerm at h_split
  rw [h_split]
  congr 1
  push_cast
  rfl

theorem irrational_erdos_of_irrational_S_tail (h : Irrational S_tail) :
    Irrational (∑' n : ℕ, 1 / ((n + 2).factorial - 1 : ℝ)) := by
  obtain ⟨q, hq⟩ := erdos_series_eq_rat_add_S_tail
  rw [hq]
  exact h.ratCast_add q

/-- Algebraic finite geometric identity:
`1 / (N - 1) = (∑_{r=1}^R 1 / N^r) + 1 / (N^R * (N - 1))`. -/
lemma inv_sub_one_geom_decomp (N : ℝ) (hN : 1 < N) (R : ℕ) :
    1 / (N - 1) = (∑ r ∈ Finset.Icc 1 R, 1 / (N ^ r)) + 1 / (N ^ R * (N - 1)) := by
  induction R with
  | zero =>
    simp
  | succ R ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, add_assoc]
    congr 1
    have hN0 : N ≠ 0 := by linarith
    have hN1 : N - 1 ≠ 0 := by linarith
    have hNR : N ^ R ≠ 0 := pow_ne_zero R hN0
    rw [pow_succ]
    field_simp
    ring

lemma summable_f_val_term (r : ℕ) (hr : 1 ≤ r) :
    Summable (fun k : ℕ ↦ 1 / (((k + 6).factorial : ℝ) ^ r)) := by
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) summable_S_tail_term
  have h_fact : (2 : ℝ) ≤ ((k + 6).factorial : ℝ) := by
    have := factorial_add_six_ge k
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have h2 : 720 ≤ (k + 6).factorial := by nlinarith
    exact_mod_cast (by omega : 2 ≤ (k + 6).factorial)
  have h_pow : ((k + 6).factorial : ℝ) ≤ ((k + 6).factorial : ℝ) ^ r := by
    simpa using le_self_pow₀ (by linarith) (by omega : r ≠ 0)
  have h_sub_pos : (0 : ℝ) < ((k + 6).factorial : ℝ) - 1 := by linarith
  exact one_div_le_one_div_of_le h_sub_pos (by linarith)

lemma summable_tail_gt_term (R : ℕ) :
    Summable (fun k : ℕ ↦ 1 / ((((k + 6).factorial : ℝ) ^ R) * ((k + 6).factorial - 1 : ℝ))) := by
  refine Summable.of_nonneg_of_le (fun k ↦ le_of_lt (div_pos one_pos
    (mul_pos (by positivity) (factorial_add_six_sub_one_pos k)))) (fun k ↦ ?_) summable_S_tail_term
  have h_fact : (2 : ℝ) ≤ ((k + 6).factorial : ℝ) := by
    have := factorial_add_six_ge k
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have h2 : 720 ≤ (k + 6).factorial := by nlinarith
    exact_mod_cast (by omega : 2 ≤ (k + 6).factorial)
  have h_pow : (1 : ℝ) ≤ ((k + 6).factorial : ℝ) ^ R := one_le_pow₀ (by linarith)
  have h_sub_pos : (0 : ℝ) < ((k + 6).factorial : ℝ) - 1 := factorial_add_six_sub_one_pos k
  exact one_div_le_one_div_of_le h_sub_pos (le_mul_of_one_le_left (le_of_lt h_sub_pos) h_pow)

/-- Exact series decomposition: `S_tail = S_le R + tail_gt R`. -/
theorem S_tail_eq_S_le_add_tail_gt (R : ℕ) :
    S_tail = S_le R + tail_gt R := by
  unfold S_tail S_le f_val tail_gt
  have h_sum_each : ∀ r ∈ Finset.Icc 1 R,
      Summable (fun k : ℕ ↦ 1 / (((k + 6).factorial : ℝ) ^ r)) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    exact summable_f_val_term r hr.1
  rw [← Summable.tsum_finsetSum h_sum_each]
  have h_sum_fin : Summable (fun k : ℕ ↦ ∑ r ∈ Finset.Icc 1 R, 1 / (((k + 6).factorial : ℝ) ^ r)) :=
    summable_sum h_sum_each
  rw [← h_sum_fin.tsum_add (summable_tail_gt_term R)]
  congr 1
  ext k
  have hN : (1 : ℝ) < ((k + 6).factorial : ℝ) := by
    have := factorial_add_six_ge k
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have h2 : 720 ≤ (k + 6).factorial := by nlinarith
    exact_mod_cast (by omega : 1 < (k + 6).factorial)
  exact inv_sub_one_geom_decomp ((k + 6).factorial : ℝ) hN R

/-- Lower bound on `tail_gt R`: at least the `k = 0` term `1 / (720^R * 719)`. -/
theorem tail_gt_ge (R : ℕ) :
    1 / ((720 : ℝ) ^ R * 719) ≤ tail_gt R := by
  unfold tail_gt
  have h0 : 1 / ((720 : ℝ) ^ R * 719) =
      (fun k : ℕ ↦ 1 / ((((k + 6).factorial : ℝ) ^ R) * ((k + 6).factorial - 1 : ℝ))) 0 := by
    have h6 : (6).factorial = 720 := by decide
    simp [h6]
    norm_num
  rw [h0]
  exact (summable_tail_gt_term R).le_tsum 0 (fun k _ ↦ le_of_lt (div_pos one_pos
    (mul_pos (by positivity) (factorial_add_six_sub_one_pos k))))

/-- Upper bound on `tail_gt R`: at most `2 / (720^R * 719)`. -/
theorem tail_gt_le (R : ℕ) :
    tail_gt R ≤ 2 / ((720 : ℝ) ^ R * 719) := by
  unfold tail_gt
  have h_geom : Summable (fun k : ℕ ↦ (1 / ((720 : ℝ) ^ R * 719)) * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_two).mul_left (1 / ((720 : ℝ) ^ R * 719))
  calc (∑' k : ℕ, 1 / ((((k + 6).factorial : ℝ) ^ R) * ((k + 6).factorial - 1 : ℝ)))
    _ ≤ ∑' k : ℕ, (1 / ((720 : ℝ) ^ R * 719)) * (1 / 2 : ℝ) ^ k := by
      refine Summable.tsum_le_tsum (fun k ↦ ?_) (summable_tail_gt_term R) h_geom
      have h_fact : (720 : ℝ) * (2 : ℝ) ^ k ≤ ((k + 6).factorial : ℝ) := by
        exact_mod_cast factorial_add_six_ge k
      have hk : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have h_fact_720 : (720 : ℝ) ≤ ((k + 6).factorial : ℝ) := by nlinarith
      have h_pow : (720 : ℝ) ^ R ≤ ((k + 6).factorial : ℝ) ^ R :=
        pow_le_pow_left₀ (by norm_num) h_fact_720 R
      have h_sub : (719 : ℝ) * (2 : ℝ) ^ k ≤ ((k + 6).factorial : ℝ) - 1 := by linarith
      have h_prod : ((720 : ℝ) ^ R * 719) * (2 : ℝ) ^ k ≤
          (((k + 6).factorial : ℝ) ^ R) * (((k + 6).factorial : ℝ) - 1) := by
        calc ((720 : ℝ) ^ R * 719) * (2 : ℝ) ^ k
          _ = (720 : ℝ) ^ R * ((719 : ℝ) * (2 : ℝ) ^ k) := by ring
          _ ≤ (((k + 6).factorial : ℝ) ^ R) * (((k + 6).factorial : ℝ) - 1) :=
            mul_le_mul h_pow h_sub (by positivity) (by positivity)
      rw [one_div_pow]
      calc 1 / ((((k + 6).factorial : ℝ) ^ R) * (((k + 6).factorial : ℝ) - 1))
        _ ≤ 1 / (((720 : ℝ) ^ R * 719) * (2 : ℝ) ^ k) :=
          one_div_le_one_div_of_le (by positivity) h_prod
        _ = (1 / ((720 : ℝ) ^ R * 719)) * (1 / (2 : ℝ) ^ k) := by ring
    _ = (1 / ((720 : ℝ) ^ R * 719)) * (∑' k : ℕ, (1 / 2 : ℝ) ^ k) := tsum_mul_left
    _ = 2 / ((720 : ℝ) ^ R * 719) := by
      rw [tsum_geometric_two]
      ring

end Erdos68
