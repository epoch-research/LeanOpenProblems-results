import Submission.FlatDegenerate773
import Submission.FrameMultiplicity773
import Submission.OverlapDivisor
import Submission.SlowBudget
import Submission.SplitPool

/-!
# Canonical good scales for the flat frame law

All parameters use the *same* sequence of favorable split-prime dyads, not a
different subsequence for each exponent. `N` is the physical cutoff, `S` the
relaxed product height, and `V` the second long radius. The loss `K` is the
numerator of the crossed-pair cap (the cap itself is `K / N²`).

For the uniform divisor loss, first raise the divisor count to a fixed natural
power `r`. On the whole interval `[0,C*n]` its `r`-th power is at most `B*n`
with `B` independent of `n`. Eventually this is at most `n²`; `r` is chosen
large enough that `2 ≤ ε*r`. In particular the estimate permits small divisors,
zero, nonmonotone sequences of cutoffs, and arbitrary initial values.
-/

namespace Erdos773.FlatScale

open Filter Finset
open FrameMultiplicity (divisorMax card_divisors_le_divisorMax)

noncomputable section

def M (k : ℕ) : ℕ := SplitPool.scale k
def N (k : ℕ) : ℕ := M k ^ 1000
def P (k : ℕ) : Finset ℕ := SplitPool.pool (M k)
def J (k : ℕ) : ℕ := (P k).card
def S (k : ℕ) : ℕ := 2 * M k * N k
def V (k : ℕ) : ℕ := M k ^ 999

def K (k : ℕ) : ℝ :=
  16 * (divisorMax (2 * N k) : ℝ)^2 * ((M k : ℝ) / (P k).card)^2

theorem M_dyadic (k : ℕ) : M k = 2 ^ SplitPool.exponent k := SplitPool.scale_eq k

theorem N_eq_pow (k : ℕ) : N k = M k ^ 1000 := rfl
theorem V_eq_pow (k : ℕ) : V k = M k ^ 999 := rfl
theorem S_eq_mul (k : ℕ) : S k = 2 * M k * N k := rfl

theorem N_eq_mul (k : ℕ) : N k = M k * V k := by
  rw [N_eq_pow, V_eq_pow, show (1000 : ℕ) = 999 + 1 by decide, pow_succ']

theorem S_eq_match (k : ℕ) : S k = 2 * M k * (M k * V k) := by rw [S_eq_mul, N_eq_mul]

theorem S_eq_two_mul_pow (k : ℕ) : S k = 2 * M k ^ 1001 := by
  rw [S_eq_mul, N_eq_pow, pow_succ' (M k) 1000, mul_assoc]

theorem two_le_M (k : ℕ) : 2 ≤ M k := SplitPool.one_lt_scale k
theorem M_pos (k : ℕ) : 0 < M k := Nat.zero_lt_one.trans (two_le_M k)
theorem N_pos (k : ℕ) : 0 < N k := pow_pos (M_pos k) _
theorem V_pos (k : ℕ) : 0 < V k := pow_pos (M_pos k) _
theorem S_pos (k : ℕ) : 0 < S k := Nat.mul_pos (Nat.mul_pos (by decide) (M_pos k)) (N_pos k)

theorem P_nonempty (k : ℕ) : (P k).Nonempty := SplitPool.pool_scale_nonempty k
theorem J_pos (k : ℕ) : 0 < J k := (P_nonempty k).card_pos
theorem J_le_M (k : ℕ) : J k ≤ M k := SplitPool.card_pool_le (M k)

@[simp] theorem mem_P {k p : ℕ} : p ∈ P k ↔ M k < p ∧ p ≤ 2 * M k ∧ p.Prime ∧ p % 4 = 1 :=
  SplitPool.mem_pool

theorem P_bounds (k : ℕ) : ∀ p ∈ P k, M k ≤ p ∧ p ≤ 2 * M k :=
  fun _ hp => ⟨(mem_P.mp hp).1.le, (mem_P.mp hp).2.1⟩

theorem P_pos_bounds (k : ℕ) : ∀ p ∈ P k, 0 < p ∧ p ≤ 2 * M k :=
  fun p hp => ⟨(M_pos k).trans_le (P_bounds k p hp).1, (P_bounds k p hp).2⟩

theorem tendsto_M : Tendsto M atTop atTop := SplitPool.tendsto_scale

theorem tendsto_N : Tendsto N atTop atTop :=
  (tendsto_pow_atTop (by decide : (1000 : ℕ) ≠ 0)).comp tendsto_M

theorem V_eq_div (k : ℕ) : V k = N k / M k := by
  rw [N_eq_mul, Nat.mul_div_cancel_left _ (M_pos k)]

theorem S_div_N (k : ℕ) : S k / N k = 2 * M k := Nat.mul_div_cancel _ (N_pos k)

theorem S_mul_V (k : ℕ) : S k * V k = 2 * N k ^ 2 := by
  rw [S_eq_mul, N_eq_mul]; ring

theorem N_le_S (k : ℕ) : N k ≤ S k :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide : 0 < 2) (M_pos k))

theorem S_le_N_sq (k : ℕ) : S k ≤ N k ^ 2 := by
  have hV : 2 ≤ V k := by
    rw [V_eq_pow, show (999 : ℕ) = 998 + 1 by decide, pow_succ']
    exact (two_le_M k).trans (Nat.le_mul_of_pos_right _ (pow_pos (M_pos k) _))
  have h : 2 * M k ≤ N k := by
    rw [N_eq_mul, Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ hV
  simpa only [sq, S_eq_mul] using Nat.mul_le_mul_right (N k) h

/-- Convert any real power of the physical cutoff to the short dyadic height. -/
theorem N_rpow (k : ℕ) (a : ℝ) : (N k : ℝ)^a = (M k : ℝ)^(1000 * a) := by
  rw [N_eq_pow, Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg _)]
  norm_num

theorem M_eq_N_rpow (k : ℕ) : (M k : ℝ) = (N k : ℝ)^(1 / 1000 : ℝ) := by
  rw [N_rpow]; norm_num

theorem V_eq_N_rpow (k : ℕ) : (V k : ℝ) = (N k : ℝ)^(999 / 1000 : ℝ) := by
  rw [N_rpow, V_eq_pow, Nat.cast_pow]; norm_num

theorem S_eq_N_rpow (k : ℕ) : (S k : ℝ) = 2 * (N k : ℝ)^(1001 / 1000 : ℝ) := by
  rw [N_rpow, S_eq_two_mul_pow, Nat.cast_mul, Nat.cast_pow]; norm_num

/-- Subpower losses may be budgeted at either height, without changing subsequences. -/
theorem slow_S_iff {x : ℕ → ℝ} : Slow S x ↔ Slow N x := by
  constructor
  · intro hx
    refine ⟨hx.one_le, fun ε hε => ?_⟩
    filter_upwards [hx.bound (half_pos hε)] with k hk
    calc x k ≤ (S k : ℝ)^(ε / 2) := hk
         _ ≤ ((N k : ℝ)^2)^(ε / 2) := Real.rpow_le_rpow (Nat.cast_nonneg _)
               (by exact_mod_cast S_le_N_sq k) (half_pos hε).le
         _ = (N k : ℝ)^ε := by
               rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _) 2]
               congr 1; ring
  · intro hx
    refine ⟨hx.one_le, fun ε hε => ?_⟩
    filter_upwards [hx.bound hε] with k hk
    exact hk.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast N_le_S k) hε.le)

/-- Both single-prime sides have radius between `N` and `2N`, even after flooring. -/
theorem side_heights (k : ℕ) {p : ℕ} (hp : p ∈ P k) :
    (N k ≤ S k / p ∧ S k / p ≤ 2 * N k) ∧ (N k ≤ p * V k ∧ p * V k ≤ 2 * N k) := by
  obtain ⟨hl, hu⟩ := P_bounds k p hp
  constructor
  · constructor
    · exact (Nat.le_div_iff_mul_le ((M_pos k).trans_le hl)).2
        ((Nat.mul_le_mul_left (N k) hu).trans_eq (Nat.mul_comm ..))
    · calc S k / p ≤ S k / M k := Nat.div_le_div_left hl (M_pos k)
           _ = 2 * N k := by
             rw [show S k = 2 * N k * M k by rw [S_eq_mul]; ac_rfl, Nat.mul_div_cancel _ (M_pos k)]
  · rw [N_eq_mul]
    exact ⟨Nat.mul_le_mul_right _ hl, (Nat.mul_le_mul_right (V k) hu).trans_eq (Nat.mul_assoc ..)⟩

/-- The genuine row law, not a rectangular envelope. -/
theorem z_bound (k : ℕ) {u : FlatLaw.Row} (hu : u ∈ FlatLaw.support (P k) (S k) (V k))
    (i : Fin 4) : |FlatLaw.z u i| ≤ (6 * N k : ℕ) := by
  rw [S_eq_match] at hu
  rw [N_eq_mul]
  exact FlatLaw.z_bound (M_pos k) (P_bounds k) hu i

/-- In particular every observed argument lies in the squared-cutoff window. -/
theorem z_bound_sq (k : ℕ) {u : FlatLaw.Row} (hu : u ∈ FlatLaw.support (P k) (S k) (V k))
    (i : Fin 4) : |FlatLaw.z u i| ≤ (N k ^ 2 : ℕ) := by
  have h : 6 ≤ N k := calc
    6 ≤ 2^3 := by decide
    _ ≤ M k ^ 3 := Nat.pow_le_pow_left (two_le_M k) _
    _ ≤ M k ^ 1000 := by
      rw [show (1000 : ℕ) = 3 + 997 by decide, pow_add]
      exact Nat.le_mul_of_pos_right _ (pow_pos (M_pos k) 997)
    _ = N k := rfl
  apply (z_bound k hu i).trans
  exact_mod_cast (show 6 * N k ≤ N k ^ 2 by simpa only [sq] using Nat.mul_le_mul_right (N k) h)

/-- The upstream pool guarantee pulled back to the common canonical sequence. -/
theorem eventually_card_P {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, (M k : ℝ)^(1 - δ) ≤ ((P k).card : ℝ) := SplitPool.eventually_card_pool δ hδ

theorem one_le_pool_ratio (k : ℕ) : 1 ≤ (M k : ℝ) / (P k).card :=
  (one_le_div (Nat.cast_pos.mpr (J_pos k))).2 (by exact_mod_cast J_le_M k)

theorem slow_pool_ratio : Slow N (fun k => (M k : ℝ) / (P k).card) := by
  refine ⟨Eventually.of_forall one_le_pool_ratio, fun ε hε => ?_⟩
  filter_upwards [eventually_card_P (δ := 1000 * ε) (by positivity)] with k hj
  have hm : 0 < (M k : ℝ) := Nat.cast_pos.mpr (M_pos k)
  rw [N_rpow, div_le_iff₀ (Nat.cast_pos.mpr (J_pos k))]
  calc (M k : ℝ) = (M k : ℝ)^(1000 * ε) * (M k : ℝ)^(1 - 1000 * ε) := by
         rw [← Real.rpow_add hm, show 1000 * ε + (1 - 1000 * ε) = 1 by ring, Real.rpow_one]
       _ ≤ _ := mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hm.le _)

/-- Alternate convention, excluding zero (`0.divisors` is empty). -/
theorem divisorMax_eq_sup_Icc (H : ℕ) : divisorMax H = (Icc 1 H).sup (fun n => n.divisors.card) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simp
    · exact Finset.le_sup (f := fun n : ℕ => n.divisors.card)
        (mem_Icc.mpr ⟨hn', Nat.le_of_lt_succ (mem_range.mp hn)⟩)
  · exact Finset.sup_le fun _ hn => card_divisors_le_divisorMax (mem_Icc.mp hn).2

theorem one_le_divisorMax {H : ℕ} (hH : 0 < H) : 1 ≤ divisorMax H := by
  simpa using card_divisors_le_divisorMax (k := 1) hH

/-- A fixed power of the *maximum*, with the same constant as for each positive input. -/
theorem divisorMax_pow_le (H r : ℕ) (hr : 0 < r) :
    divisorMax H ^ r ≤ (r^r)^(2^r) * H := by
  obtain ⟨n, hn, he⟩ := exists_mem_eq_sup (range (H + 1)) nonempty_range_add_one (fun n => n.divisors.card)
  rw [divisorMax, he]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp [hr.ne']
  · exact (Overlap.divisor_pow_le r n hr hpos).trans
      (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (mem_range.mp hn)))

/-- The upper bound includes `C=0`. The cutoff sequence need not be monotone. -/
theorem eventually_divisorMax_mul_le {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (C : ℕ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop, (divisorMax (C * n k) : ℝ) ≤ (n k : ℝ)^ε := by
  obtain ⟨r, hr⟩ := exists_nat_gt (2 / ε)
  have hr' : 0 < r := by exact_mod_cast (show (0 : ℝ) < 2 / ε by positivity).trans hr
  have h2 : 2 ≤ ε * (r : ℝ) := by simpa only [mul_comm ε] using ((div_lt_iff₀ hε).mp hr).le
  let B := (r^r)^(2^r) * C
  filter_upwards [hn.eventually_ge_atTop B, hn.eventually_ge_atTop 1] with k hB h1
  have hpow : divisorMax (C * n k) ^ r ≤ n k ^ 2 := calc
    _ ≤ (r^r)^(2^r) * (C * n k) := divisorMax_pow_le _ _ hr'
    _ = B * n k := (Nat.mul_assoc ..).symm
    _ ≤ _ := by simpa only [sq] using Nat.mul_le_mul_right (n k) hB
  apply le_of_pow_le_pow_left₀ hr'.ne' (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  calc (divisorMax (C * n k) : ℝ)^r ≤ (n k : ℝ)^2 := by exact_mod_cast hpow
       _ ≤ ((n k : ℝ)^ε)^r := by
         rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), ← Real.rpow_natCast (n k : ℝ) 2]
         exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1) (by exact_mod_cast h2)

theorem slow_divisorMax_mul {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {C : ℕ} (hC : 0 < C) :
    Slow n (fun k => (divisorMax (C * n k) : ℝ)) := by
  refine ⟨?_, fun _ hε => eventually_divisorMax_mul_le hn C hε⟩
  filter_upwards [hn.eventually_gt_atTop 0] with k hk
  exact_mod_cast one_le_divisorMax (Nat.mul_pos hC hk)

/-- A simultaneous estimate for every individual divisor count at or below the cutoff. -/
theorem eventually_card_divisors_le {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (C : ℕ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop, ∀ j ≤ C * n k, (j.divisors.card : ℝ) ≤ (n k : ℝ)^ε := by
  filter_upwards [eventually_divisorMax_mul_le hn C hε] with k hk j hj
  exact le_trans (by exact_mod_cast card_divisors_le_divisorMax hj) hk

theorem slow_divisorMax : Slow N (fun k => (divisorMax (2 * N k) : ℝ)) :=
  slow_divisorMax_mul tendsto_N (by decide)

theorem slow_K : Slow N K :=
  ((Slow.const tendsto_N (by norm_num : (1 : ℝ) ≤ 16)).mul (slow_divisorMax.pow 2)).mul (slow_pool_ratio.pow 2)

theorem K_pos (k : ℕ) : 0 < K k := by
  have hD : 0 < (divisorMax (2 * N k) : ℝ) :=
    Nat.cast_pos.mpr (one_le_divisorMax (Nat.mul_pos (by decide) (N_pos k)))
  have hP : 0 < (M k : ℝ) / (P k).card := zero_lt_one.trans_le (one_le_pool_ratio k)
  exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hD)) (sq_pos_of_pos hP)

/-- Use the pool lower bound just with `δ=1/2`: `N^(1/2000) = M^(1/2)`. -/
theorem eventually_root_le_card : ∀ᶠ k in atTop, (N k : ℝ)^(1 / 2000 : ℝ) ≤ ((P k).card : ℝ) := by
  filter_upwards [eventually_card_P (δ := 1 / 2) (by norm_num)] with k hk
  rw [N_rpow]; norm_num at hk ⊢; exact hk

theorem root_le_V (k : ℕ) : (N k : ℝ)^(1 / 2000 : ℝ) ≤ (V k : ℝ) := by
  rw [V_eq_N_rpow]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast N_pos k) (by norm_num)

theorem eventually_degenerate_budget : ∀ᶠ k in atTop,
    1 / ((P k).card : ℝ) + 16 / (V k : ℝ) ≤ 17 / (N k : ℝ)^(1 / 2000 : ℝ) := by
  filter_upwards [eventually_root_le_card] with k hj
  have hd := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (N_pos k) : 0 < (N k : ℝ)) (1 / 2000)
  calc _ ≤ 1 / (N k : ℝ)^(1 / 2000 : ℝ) + 16 / (N k : ℝ)^(1 / 2000 : ℝ) :=
          add_le_add (one_div_le_one_div_of_le hd hj) (div_le_div_of_nonneg_left (by norm_num) hd (root_le_V k))
       _ = _ := by rw [← add_div]; norm_num

/-- Loss under the original probability law, without conditioning on a good row. -/
theorem eventually_mass_bad_le : ∀ᶠ k in atTop, FlatDegenerate.mass (P k) (S k) (V k) FlatDegenerate.Bad ≤
    17 / (N k : ℝ)^(1 / 2000 : ℝ) := by
  filter_upwards [eventually_degenerate_budget] with k hk
  rw [S_eq_match]
  exact (FlatDegenerate.mass_bad_le (V_pos k) (P_pos_bounds k)).trans hk

end

end Erdos773.FlatScale
