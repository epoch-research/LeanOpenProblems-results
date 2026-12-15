import Submission.Quadrant

/-!
# Band Correlation Identities, Support-Restricted Cauchy-Schwarz, and Dyadic Wavelet Variance

This module establishes the core correlation machinery for Erdős Problem 371:
1. All-integer rescaling invariance of the band correlation under multiplication by any `d` with `P d ≤ a`.
2. Shift-symmetry reorganization of the band correlation into `∑ bandInd a b k * (smoothInd a (k - r) - smoothInd a (k + r))` up to `O(r)` boundary terms.
3. Support-restricted Cauchy-Schwarz on `bandInd a b`, factoring out the sparse band density `∑ bandInd a b k` and eliminating `bandInd a b` from the second factor.
4. The universal dyadic Haar wavelet variance telescope (`sum_dyadicDiff_sq_le`), proved in 6 lines from `(A - B)² = 2(A² + B²) - 4((A + B)/2)²`.
5. Exact bilinear factorizations of `bandInd` and `smoothInd` sums over `Ioc (X / 2) X` at any threshold `1 ≤ Y ≤ X / 2` via `prefixAboveSet Y X`.
-/

open Filter Topology BigOperators Set

namespace Erdos371

/-- The shifted band-correlation summand at shift `r`:
`u_a(n) θ_{a,b}(n + r) - θ_{a,b}(n) u_a(n + r)`. -/
noncomputable def bandCorrTerm (a b : ℝ) (r n : ℕ) : ℝ :=
  smoothInd a n * bandInd a b (n + r) - bandInd a b n * smoothInd a (n + r)

/-- All-integer rescaling identity: for any `d ≥ 1` with `P d ≤ a`, multiplying both arguments
by `d` leaves `bandCorrTerm a b 1 m` invariant:
`bandCorrTerm a b d (d * m) = bandCorrTerm a b 1 m`. -/
theorem bandCorrTerm_mul_of_P_le {a b : ℝ} (hab : a ≤ b) {d m : ℕ}
    (hd : d ≠ 0) (hPd : (P d : ℝ) ≤ a) :
    bandCorrTerm a b d (d * m) = bandCorrTerm a b 1 m := by
  unfold bandCorrTerm
  have h1 : d * m + d = d * (m + 1) := by ring
  rw [h1,
    smoothInd_mul_of_P_le hd hPd m,
    smoothInd_mul_of_P_le hd hPd (m + 1),
    bandInd_mul_of_P_le hab hd hPd m,
    bandInd_mul_of_P_le hab hd hPd (m + 1)]

/-- Rescaling identity summed over `m ∈ Ico 1 K` for any `d ≥ 1` with `P d ≤ a`. -/
theorem sum_bandCorrTerm_mul_of_P_le {a b : ℝ} (hab : a ≤ b) {d : ℕ}
    (hd : d ≠ 0) (hPd : (P d : ℝ) ≤ a) (K : ℕ) :
    ∑ m ∈ Finset.Ico 1 K, bandCorrTerm a b d (d * m) =
      ∑ m ∈ Finset.Ico 1 K, bandCorrTerm a b 1 m := by
  refine Finset.sum_congr rfl fun m _ => bandCorrTerm_mul_of_P_le hab hd hPd

/-- Pointwise bound `|bandCorrTerm a b r n| ≤ 1`. -/
lemma abs_bandCorrTerm_le_one (a b : ℝ) (r n : ℕ) :
    |bandCorrTerm a b r n| ≤ 1 := by
  unfold bandCorrTerm
  have h1 : 0 ≤ smoothInd a n * bandInd a b (n + r) :=
    mul_nonneg (smoothInd_nonneg a n) (bandInd_nonneg a b (n + r))
  have h2 : smoothInd a n * bandInd a b (n + r) ≤ 1 :=
    mul_le_one₀ (smoothInd_le_one a n) (bandInd_nonneg a b (n + r)) (bandInd_le_one a b (n + r))
  have h3 : 0 ≤ bandInd a b n * smoothInd a (n + r) :=
    mul_nonneg (bandInd_nonneg a b n) (smoothInd_nonneg a (n + r))
  have h4 : bandInd a b n * smoothInd a (n + r) ≤ 1 :=
    mul_le_one₀ (bandInd_le_one a b n) (smoothInd_nonneg a (n + r)) (smoothInd_le_one a (n + r))
  rw [abs_le]
  constructor <;> linarith

/-- Shift-symmetry identity: for `1 ≤ r` and `r + 1 ≤ X`,
`∑_{n ∈ Ico 1 X} bandCorrTerm a b r n` differs from
`∑_{k ∈ Ico (r + 1) X} bandInd a b k * (smoothInd a (k - r) - smoothInd a (k + r))`
by at most `2 * r`. -/
theorem abs_sum_bandCorrTerm_sub_le (a b : ℝ) {r X : ℕ} (hrX : r + 1 ≤ X) :
    |(∑ n ∈ Finset.Ico 1 X, bandCorrTerm a b r n) -
      (∑ k ∈ Finset.Ico (r + 1) X,
        bandInd a b k * (smoothInd a (k - r) - smoothInd a (k + r)))| ≤ 2 * (r : ℝ) := by
  have h_split1 :
      ∑ n ∈ Finset.Ico 1 X, bandCorrTerm a b r n =
        (∑ n ∈ Finset.Ico 1 X, smoothInd a n * bandInd a b (n + r)) -
        (∑ n ∈ Finset.Ico 1 X, bandInd a b n * smoothInd a (n + r)) := by
    simp only [bandCorrTerm, Finset.sum_sub_distrib]
  have h_shift :
      ∑ n ∈ Finset.Ico 1 (X - r), smoothInd a n * bandInd a b (n + r) =
        ∑ k ∈ Finset.Ico (r + 1) X, bandInd a b k * smoothInd a (k - r) := by
    refine Finset.sum_bij (fun n _ => n + r) ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_Ico] at hn ⊢
      omega
    · intro n₁ _ n₂ _ h
      omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      refine ⟨k - r, ?_, by omega⟩
      rw [Finset.mem_Ico]
      omega
    · intro n _
      rw [Nat.add_sub_cancel, mul_comm]
  have h_part1 :
      ∑ n ∈ Finset.Ico 1 X, smoothInd a n * bandInd a b (n + r) =
        (∑ n ∈ Finset.Ico 1 (X - r), smoothInd a n * bandInd a b (n + r)) +
        (∑ n ∈ Finset.Ico (X - r) X, smoothInd a n * bandInd a b (n + r)) := by
    exact (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
  have h_part2 :
      ∑ n ∈ Finset.Ico 1 X, bandInd a b n * smoothInd a (n + r) =
        (∑ n ∈ Finset.Ico 1 (r + 1), bandInd a b n * smoothInd a (n + r)) +
        (∑ k ∈ Finset.Ico (r + 1) X, bandInd a b k * smoothInd a (k + r)) := by
    exact (Finset.sum_Ico_consecutive _ (by omega) hrX).symm
  have h_comb :
      (∑ k ∈ Finset.Ico (r + 1) X, bandInd a b k * smoothInd a (k - r)) -
      (∑ k ∈ Finset.Ico (r + 1) X, bandInd a b k * smoothInd a (k + r)) =
        ∑ k ∈ Finset.Ico (r + 1) X,
          bandInd a b k * (smoothInd a (k - r) - smoothInd a (k + r)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have h_diff :
      (∑ n ∈ Finset.Ico 1 X, bandCorrTerm a b r n) -
      (∑ k ∈ Finset.Ico (r + 1) X,
        bandInd a b k * (smoothInd a (k - r) - smoothInd a (k + r))) =
        (∑ n ∈ Finset.Ico (X - r) X, smoothInd a n * bandInd a b (n + r)) -
        (∑ n ∈ Finset.Ico 1 (r + 1), bandInd a b n * smoothInd a (n + r)) := by
    rw [h_split1, h_part1, h_shift, h_part2, ← h_comb]
    ring
  have h_b1 :
      |∑ n ∈ Finset.Ico (X - r) X, smoothInd a n * bandInd a b (n + r)| ≤ (r : ℝ) := by
    have h_nonneg : 0 ≤ ∑ n ∈ Finset.Ico (X - r) X, smoothInd a n * bandInd a b (n + r) :=
      Finset.sum_nonneg fun n _ => mul_nonneg (smoothInd_nonneg a n) (bandInd_nonneg a b (n + r))
    rw [abs_of_nonneg h_nonneg]
    calc
      ∑ n ∈ Finset.Ico (X - r) X, smoothInd a n * bandInd a b (n + r) ≤
          ∑ _n ∈ Finset.Ico (X - r) X, (1 : ℝ) :=
        Finset.sum_le_sum fun n _ =>
          mul_le_one₀ (smoothInd_le_one a n) (bandInd_nonneg a b (n + r)) (bandInd_le_one a b (n + r))
      _ = ((X - (X - r) : ℕ) : ℝ) := by simp
      _ = (r : ℝ) := by
        have : X - (X - r) = r := by omega
        exact_mod_cast this
  have h_b2 :
      |∑ n ∈ Finset.Ico 1 (r + 1), bandInd a b n * smoothInd a (n + r)| ≤ (r : ℝ) := by
    have h_nonneg : 0 ≤ ∑ n ∈ Finset.Ico 1 (r + 1), bandInd a b n * smoothInd a (n + r) :=
      Finset.sum_nonneg fun n _ => mul_nonneg (bandInd_nonneg a b n) (smoothInd_nonneg a (n + r))
    rw [abs_of_nonneg h_nonneg]
    calc
      ∑ n ∈ Finset.Ico 1 (r + 1), bandInd a b n * smoothInd a (n + r) ≤
          ∑ _n ∈ Finset.Ico 1 (r + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun n _ =>
          mul_le_one₀ (bandInd_le_one a b n) (smoothInd_nonneg a (n + r)) (smoothInd_le_one a (n + r))
      _ = (((r + 1) - 1 : ℕ) : ℝ) := by simp
      _ = (r : ℝ) := by simp
  rw [h_diff]
  have h_tri := abs_sub
    (∑ n ∈ Finset.Ico (X - r) X, smoothInd a n * bandInd a b (n + r))
    (∑ n ∈ Finset.Ico 1 (r + 1), bandInd a b n * smoothInd a (n + r))
  linarith

/-- `bandInd a b k` is idempotent (`(bandInd a b k) ^ 2 = bandInd a b k`). -/
lemma sq_bandInd (a b : ℝ) (k : ℕ) :
    (bandInd a b k) ^ 2 = bandInd a b k := by
  unfold bandInd
  split_ifs <;> norm_num

/-- Support-Restricted Cauchy-Schwarz Inequality on `bandInd a b`:
factors out the sparse band count `∑_{k ∈ S} bandInd a b k` and eliminates `bandInd a b`
from the second factor `∑_{k ∈ S} w k ^ 2`. -/
theorem sq_sum_bandInd_mul_le (a b : ℝ) (S : Finset ℕ) (w : ℕ → ℝ) :
    (∑ k ∈ S, bandInd a b k * w k) ^ 2 ≤
      (∑ k ∈ S, bandInd a b k) * (∑ k ∈ S, w k ^ 2) := by
  have h_cs := Finset.sum_mul_sq_le_sq_mul_sq S (fun k => bandInd a b k) (fun k => bandInd a b k * w k)
  have h_lhs :
      ∑ k ∈ S, bandInd a b k * (bandInd a b k * w k) =
        ∑ k ∈ S, bandInd a b k * w k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    calc
      bandInd a b k * (bandInd a b k * w k) = (bandInd a b k) ^ 2 * w k := by ring
      _ = bandInd a b k * w k := by rw [sq_bandInd a b k]
  have h_rhs1 :
      ∑ k ∈ S, (bandInd a b k) ^ 2 = ∑ k ∈ S, bandInd a b k :=
    Finset.sum_congr rfl fun k _ => sq_bandInd a b k
  have h_rhs2 :
      ∑ k ∈ S, (bandInd a b k * w k) ^ 2 ≤ ∑ k ∈ S, w k ^ 2 := by
    refine Finset.sum_le_sum fun k _ => ?_
    calc
      (bandInd a b k * w k) ^ 2 = bandInd a b k * w k ^ 2 := by
        rw [mul_pow, sq_bandInd a b k]
      _ ≤ 1 * w k ^ 2 :=
        mul_le_mul_of_nonneg_right (bandInd_le_one a b k) (sq_nonneg (w k))
      _ = w k ^ 2 := one_mul _
  rw [h_lhs, h_rhs1] at h_cs
  exact h_cs.trans (mul_le_mul_of_nonneg_left h_rhs2
    (Finset.sum_nonneg fun k _ => bandInd_nonneg a b k))

/-- Dyadic block average of `f` of length `2 ^ m` starting at `k`. -/
noncomputable def dyadicAvg (f : ℕ → ℝ) (m k : ℕ) : ℝ :=
  (1 / (2 ^ m : ℝ)) * ∑ i ∈ Finset.range (2 ^ m), f (k + i)

/-- Dyadic Haar wavelet difference at scale `2 ^ m`:
`dyadicAvg f m k - dyadicAvg f m (k + 2 ^ m)`. -/
noncomputable def dyadicDiff (f : ℕ → ℝ) (m k : ℕ) : ℝ :=
  dyadicAvg f m k - dyadicAvg f m (k + 2 ^ m)

/-- Recursive midpoint property of dyadic block averages:
`dyadicAvg f (m + 1) k = (dyadicAvg f m k + dyadicAvg f m (k + 2 ^ m)) / 2`. -/
lemma dyadicAvg_succ (f : ℕ → ℝ) (m k : ℕ) :
    dyadicAvg f (m + 1) k = (dyadicAvg f m k + dyadicAvg f m (k + 2 ^ m)) / 2 := by
  unfold dyadicAvg
  have h_two : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
  rw [h_two, Finset.sum_range_add]
  have h_shift :
      ∑ i ∈ Finset.range (2 ^ m), f (k + (2 ^ m + i)) =
        ∑ i ∈ Finset.range (2 ^ m), f (k + 2 ^ m + i) :=
    Finset.sum_congr rfl fun i _ => by rw [Nat.add_assoc]
  rw [h_shift]
  ring

/-- Pointwise parallelogram identity for `dyadicDiff`:
`(dyadicDiff f m k) ^ 2 = 2 * ((dyadicAvg f m k) ^ 2 + (dyadicAvg f m (k + 2 ^ m)) ^ 2) - 4 * (dyadicAvg f (m + 1) k) ^ 2`. -/
lemma sq_dyadicDiff (f : ℕ → ℝ) (m k : ℕ) :
    (dyadicDiff f m k) ^ 2 =
      2 * ((dyadicAvg f m k) ^ 2 + (dyadicAvg f m (k + 2 ^ m)) ^ 2) -
      4 * (dyadicAvg f (m + 1) k) ^ 2 := by
  unfold dyadicDiff
  rw [dyadicAvg_succ]
  ring

/-- If `|f n| ≤ 1` for all `n`, then `|dyadicAvg f m k| ≤ 1` and `(dyadicAvg f m k) ^ 2 ≤ 1`. -/
lemma sq_dyadicAvg_le_one {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1) (m k : ℕ) :
    (dyadicAvg f m k) ^ 2 ≤ 1 := by
  have h_abs : |dyadicAvg f m k| ≤ 1 := by
    unfold dyadicAvg
    rw [abs_mul, abs_of_pos (by positivity)]
    have h_sum : |∑ i ∈ Finset.range (2 ^ m), f (k + i)| ≤ (2 ^ m : ℝ) := by
      calc
        |∑ i ∈ Finset.range (2 ^ m), f (k + i)| ≤
            ∑ i ∈ Finset.range (2 ^ m), |f (k + i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.range (2 ^ m), (1 : ℝ) := Finset.sum_le_sum fun i _ => hf (k + i)
        _ = (2 ^ m : ℝ) := by simp
    calc
      1 / (2 ^ m : ℝ) * |∑ i ∈ Finset.range (2 ^ m), f (k + i)| ≤
          1 / (2 ^ m : ℝ) * (2 ^ m : ℝ) :=
        mul_le_mul_of_nonneg_left h_sum (by positivity)
      _ = 1 := one_div_mul_cancel (by positivity)
  nlinarith [abs_le.mp h_abs]

/-- Single-scale spatial telescope for `∑_{k ∈ Ico 1 Y} (dyadicDiff f m k) ^ 2`. -/
lemma sum_sq_dyadicDiff_le {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1) (m : ℕ) {Y : ℕ} (hY : 1 ≤ Y) :
    ∑ k ∈ Finset.Ico 1 Y, (dyadicDiff f m k) ^ 2 ≤
      4 * (∑ k ∈ Finset.Ico 1 Y, (dyadicAvg f m k) ^ 2 -
           ∑ k ∈ Finset.Ico 1 Y, (dyadicAvg f (m + 1) k) ^ 2) +
      2 * (2 ^ m : ℝ) := by
  have h_pt :
      ∑ k ∈ Finset.Ico 1 Y, (dyadicDiff f m k) ^ 2 =
        2 * (∑ k ∈ Finset.Ico 1 Y, (dyadicAvg f m k) ^ 2 +
             ∑ k ∈ Finset.Ico 1 Y, (dyadicAvg f m (k + 2 ^ m)) ^ 2) -
        4 * ∑ k ∈ Finset.Ico 1 Y, (dyadicAvg f (m + 1) k) ^ 2 := by
    calc
      ∑ k ∈ Finset.Ico 1 Y, (dyadicDiff f m k) ^ 2 =
          ∑ k ∈ Finset.Ico 1 Y,
            (2 * ((dyadicAvg f m k) ^ 2 + (dyadicAvg f m (k + 2 ^ m)) ^ 2) -
             4 * (dyadicAvg f (m + 1) k) ^ 2) :=
        Finset.sum_congr rfl fun k _ => sq_dyadicDiff f m k
      _ = 2 * (∑ k ∈ Finset.Ico 1 Y, (dyadicAvg f m k) ^ 2 +
               ∑ k ∈ Finset.Ico 1 Y, (dyadicAvg f m (k + 2 ^ m)) ^ 2) -
          4 * ∑ k ∈ Finset.Ico 1 Y, (dyadicAvg f (m + 1) k) ^ 2 := by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
  have h_shift_le :
      ∑ k ∈ Finset.Ico 1 Y, (dyadicAvg f m (k + 2 ^ m)) ^ 2 ≤
        ∑ k ∈ Finset.Ico 1 Y, (dyadicAvg f m k) ^ 2 + (2 ^ m : ℝ) := by
    have h_bij :
        ∑ k ∈ Finset.Ico 1 Y, (dyadicAvg f m (k + 2 ^ m)) ^ 2 =
          ∑ j ∈ Finset.Ico (1 + 2 ^ m) (Y + 2 ^ m), (dyadicAvg f m j) ^ 2 := by
      refine Finset.sum_bij (fun k _ => k + 2 ^ m) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Ico] at hk ⊢
        omega
      · intro k₁ _ k₂ _ h
        omega
      · intro j hj
        rw [Finset.mem_Ico] at hj
        refine ⟨j - 2 ^ m, ?_, by omega⟩
        rw [Finset.mem_Ico]
        omega
      · intro _ _
        rfl
    have h_add :
        ∑ j ∈ Finset.Ico 1 (Y + 2 ^ m), (dyadicAvg f m j) ^ 2 =
          (∑ j ∈ Finset.Ico 1 Y, (dyadicAvg f m j) ^ 2) +
          (∑ j ∈ Finset.Ico Y (Y + 2 ^ m), (dyadicAvg f m j) ^ 2) :=
      (Finset.sum_Ico_consecutive _ hY (Nat.le_add_right Y (2 ^ m))).symm
    have h_sub :
        ∑ j ∈ Finset.Ico (1 + 2 ^ m) (Y + 2 ^ m), (dyadicAvg f m j) ^ 2 ≤
          ∑ j ∈ Finset.Ico 1 (Y + 2 ^ m), (dyadicAvg f m j) ^ 2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => sq_nonneg _)
      intro j hj
      rw [Finset.mem_Ico] at hj ⊢
      exact ⟨le_trans (Nat.le_add_right 1 (2 ^ m)) hj.1, hj.2⟩
    have h_tail :
        ∑ j ∈ Finset.Ico Y (Y + 2 ^ m), (dyadicAvg f m j) ^ 2 ≤ (2 ^ m : ℝ) := by
      calc
        ∑ j ∈ Finset.Ico Y (Y + 2 ^ m), (dyadicAvg f m j) ^ 2 ≤
            ∑ _j ∈ Finset.Ico Y (Y + 2 ^ m), (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => sq_dyadicAvg_le_one hf m j
        _ = (2 ^ m : ℝ) := by simp
    linarith
  linarith

private lemma sum_pow_two_le (M : ℕ) :
    ∑ m ∈ Finset.range M, (2 ^ m : ℝ) ≤ (2 ^ M : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

/-- Universal Dyadic Haar Wavelet Variance Telescope:
for any `f : ℕ → ℝ` with `|f n| ≤ 1`, the sum over `m < M` and `k ∈ Ico 1 Y` of
`(dyadicDiff f m k) ^ 2` is at most `4 * Y + 2 * 2 ^ M`. -/
theorem sum_dyadicDiff_sq_le {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1)
    (M : ℕ) {Y : ℕ} (hY : 1 ≤ Y) :
    ∑ m ∈ Finset.range M, ∑ k ∈ Finset.Ico 1 Y, (dyadicDiff f m k) ^ 2 ≤
      4 * (Y : ℝ) + 2 * (2 ^ M : ℝ) := by
  have h_sum :
      ∑ m ∈ Finset.range M, ∑ k ∈ Finset.Ico 1 Y, (dyadicDiff f m k) ^ 2 ≤
        ∑ m ∈ Finset.range M,
          (4 * (∑ k ∈ Finset.Ico 1 Y, (dyadicAvg f m k) ^ 2 -
                ∑ k ∈ Finset.Ico 1 Y, (dyadicAvg f (m + 1) k) ^ 2) +
           2 * (2 ^ m : ℝ)) :=
    Finset.sum_le_sum fun m _ => sum_sq_dyadicDiff_le hf m hY
  have h_tel :
      ∑ m ∈ Finset.range M,
        (∑ k ∈ Finset.Ico 1 Y, (dyadicAvg f m k) ^ 2 -
         ∑ k ∈ Finset.Ico 1 Y, (dyadicAvg f (m + 1) k) ^ 2) =
        (∑ k ∈ Finset.Ico 1 Y, (dyadicAvg f 0 k) ^ 2) -
        (∑ k ∈ Finset.Ico 1 Y, (dyadicAvg f M k) ^ 2) := by
    rw [← Nat.Ico_zero_eq_range]
    exact sum_Ico_sub (fun m => ∑ k ∈ Finset.Ico 1 Y, (dyadicAvg f m k) ^ 2) (Nat.zero_le M)
  have h_m0 :
      ∑ k ∈ Finset.Ico 1 Y, (dyadicAvg f 0 k) ^ 2 ≤ (Y : ℝ) := by
    calc
      ∑ k ∈ Finset.Ico 1 Y, (dyadicAvg f 0 k) ^ 2 ≤
          ∑ _k ∈ Finset.Ico 1 Y, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => sq_dyadicAvg_le_one hf 0 k
      _ = ((Y - 1 : ℕ) : ℝ) := by simp
      _ ≤ (Y : ℝ) := by exact_mod_cast Nat.sub_le Y 1
  have h_mM : 0 ≤ ∑ k ∈ Finset.Ico 1 Y, (dyadicAvg f M k) ^ 2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have h_geom : ∑ m ∈ Finset.range M, (2 ^ m : ℝ) ≤ (2 ^ M : ℝ) := sum_pow_two_le M
  have h_rhs :
      ∑ m ∈ Finset.range M,
        (4 * (∑ k ∈ Finset.Ico 1 Y, (dyadicAvg f m k) ^ 2 -
              ∑ k ∈ Finset.Ico 1 Y, (dyadicAvg f (m + 1) k) ^ 2) +
         2 * (2 ^ m : ℝ)) =
        4 * ((∑ k ∈ Finset.Ico 1 Y, (dyadicAvg f 0 k) ^ 2) -
             (∑ k ∈ Finset.Ico 1 Y, (dyadicAvg f M k) ^ 2)) +
        2 * ∑ m ∈ Finset.range M, (2 ^ m : ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h_tel]
  linarith

/-- Exact bilinear factorization of `∑_{k ∈ Ioc (X / 2) X} bandInd a b k * w k`
at any threshold `1 ≤ Y ≤ X / 2`: `bandInd a b u` factors out of the inner sum over `m`. -/
theorem sum_Ioc_bandInd_mul_eq_sum_prefixAboveSet {Y X : ℕ}
    (hY : 1 ≤ Y) (hYX : Y ≤ X / 2) (a b : ℝ) (w : ℕ → ℝ) :
    ∑ k ∈ Finset.Ioc (X / 2) X, bandInd a b k * w k =
      ∑ u ∈ prefixAboveSet Y X,
        bandInd a b u *
          ∑ m ∈ Finset.Ioc (X / (2 * u)) (X / u),
            smoothInd (u.minFac : ℝ) m * w (u * m) := by
  rw [sum_Ioc_half_eq_sum_prefixAboveSet hY hYX (fun k => bandInd a b k * w k)]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_Ioc] at hm
  have hm1 : 1 ≤ m := Nat.zero_lt_of_lt hm.1
  have hm0 : m ≠ 0 := by omega
  have hu_pos : 0 < u := by
    have := (mem_prefixAboveSet_iff.mp hu).1
    omega
  have hum0 : u * m ≠ 0 := by positivity
  by_cases hPm : P m ≤ u.minFac
  · have hPmR : (P m : ℝ) ≤ (u.minFac : ℝ) := by exact_mod_cast hPm
    have hP_eq : P (u * m) = P u := P_mul_eq_P_of_mem_prefixAboveSet hY hu hm1 hPm
    have hband_eq : bandInd a b (u * m) = bandInd a b u := by
      unfold bandInd
      rw [if_neg hum0, if_neg hu_pos.ne', hP_eq]
    rw [if_pos hPm, smoothInd_eq_one hm0 hPmR, hband_eq]
    ring
  · have hPmR : (u.minFac : ℝ) < (P m : ℝ) := by exact_mod_cast not_le.mp hPm
    rw [if_neg hPm, smoothInd_eq_zero_of_gt hPmR]
    ring

/-- Exact bilinear factorization of `∑_{n ∈ Ioc (X / 2) X} smoothInd a n * w n`
at any threshold `1 ≤ Y ≤ X / 2`: `smoothInd a u` factors out of the inner sum over `m`. -/
theorem sum_Ioc_smoothInd_mul_eq_sum_prefixAboveSet {Y X : ℕ}
    (hY : 1 ≤ Y) (hYX : Y ≤ X / 2) (a : ℝ) (w : ℕ → ℝ) :
    ∑ n ∈ Finset.Ioc (X / 2) X, smoothInd a n * w n =
      ∑ u ∈ prefixAboveSet Y X,
        smoothInd a u *
          ∑ m ∈ Finset.Ioc (X / (2 * u)) (X / u),
            smoothInd (u.minFac : ℝ) m * w (u * m) := by
  rw [sum_Ioc_half_eq_sum_prefixAboveSet hY hYX (fun n => smoothInd a n * w n)]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_Ioc] at hm
  have hm1 : 1 ≤ m := Nat.zero_lt_of_lt hm.1
  have hm0 : m ≠ 0 := by omega
  have hu_pos : 0 < u := by
    have := (mem_prefixAboveSet_iff.mp hu).1
    omega
  have hum0 : u * m ≠ 0 := by positivity
  by_cases hPm : P m ≤ u.minFac
  · have hPmR : (P m : ℝ) ≤ (u.minFac : ℝ) := by exact_mod_cast hPm
    have hP_eq : P (u * m) = P u := P_mul_eq_P_of_mem_prefixAboveSet hY hu hm1 hPm
    have hsmooth_eq : smoothInd a (u * m) = smoothInd a u := by
      unfold smoothInd
      rw [if_neg hum0, if_neg hu_pos.ne', hP_eq]
    rw [if_pos hPm, smoothInd_eq_one hm0 hPmR, hsmooth_eq]
    ring
  · have hPmR : (u.minFac : ℝ) < (P m : ℝ) := by exact_mod_cast not_le.mp hPm
    rw [if_neg hPm, smoothInd_eq_zero_of_gt hPmR]
    ring

/-- Sum of reciprocals `∑_{p ∈ A} 1 / p` for a finite set of primes `A`. -/
noncomputable def primeSum (A : Finset ℕ) : ℝ :=
  ∑ p ∈ A, (1 : ℝ) / (p : ℝ)

/-- Number of primes `p ∈ A` dividing `m`. -/
noncomputable def primeCount (A : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ p ∈ A, if p ∣ m then (1 : ℝ) else 0

lemma primeSum_nonneg (A : Finset ℕ) : 0 ≤ primeSum A :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- Lower bound on the number of multiples of `d ≥ 1` in `Finset.Ico 1 X`:
`((X : ℝ) / d) - 1 ≤ # { m ∈ Ico 1 X | d ∣ m }`. -/
lemma sub_one_le_card_Ico_dvd (X : ℕ) {d : ℕ} (hd : 0 < d) :
    (X : ℝ) / (d : ℝ) - 1 ≤ (((Finset.Ico 1 X).filter (fun m => d ∣ m)).card : ℝ) := by
  let k := (X - 1) / d
  have hsub : Finset.image (fun j => d * (j + 1)) (Finset.range k) ⊆
      (Finset.Ico 1 X).filter (fun m => d ∣ m) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_Ico]
    have hjk : j + 1 ≤ k := by omega
    have hmul_le : d * (j + 1) ≤ d * k := Nat.mul_le_mul_left d hjk
    have hdk : d * k ≤ X - 1 := Nat.mul_div_le (X - 1) d
    have hX1 : 1 ≤ X := by
      have : 0 < k := by omega
      have : d ≤ X - 1 := by nlinarith
      omega
    refine ⟨⟨by nlinarith, by omega⟩, dvd_mul_right d (j + 1)⟩
  have hinj : Set.InjOn (fun j => d * (j + 1)) (Finset.range k) := by
    intro j₁ _ j₂ _ h
    have := mul_left_cancel₀ (by omega : d ≠ 0) h
    omega
  have hcard_ge : k ≤ ((Finset.Ico 1 X).filter (fun m => d ∣ m)).card := by
    calc
      k = (Finset.range k).card := Finset.card_range k |>.symm
      _ = (Finset.image (fun j => d * (j + 1)) (Finset.range k)).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.Ico 1 X).filter (fun m => d ∣ m)).card := Finset.card_le_card hsub
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h_lhs : (X : ℝ) / (d : ℝ) - 1 ≤ (k : ℝ) := by
    rw [div_sub_one hdR.ne', div_le_iff₀ hdR]
    have hmod : X - 1 < (k + 1) * d := by
      rw [mul_comm]
      exact Nat.lt_mul_div_succ (X - 1) hd
    have hX_le : X ≤ k * d + d := by
      have : (k + 1) * d = k * d + d := by ring
      omega
    have hX_cast : (X : ℝ) ≤ (k : ℝ) * (d : ℝ) + (d : ℝ) := by exact_mod_cast hX_le
    linarith
  exact h_lhs.trans (by exact_mod_cast hcard_ge)

/-- First moment of `primeCount A` over `Finset.Ico 1 X`:
`(X : ℝ) * primeSum A - A.card ≤ ∑_{m ∈ Ico 1 X} primeCount A m`. -/
lemma le_sum_primeCount (X : ℕ) {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) :
    (X : ℝ) * primeSum A - (A.card : ℝ) ≤ ∑ m ∈ Finset.Ico 1 X, primeCount A m := by
  unfold primeCount primeSum
  rw [Finset.sum_comm]
  have h_sum :
      ∑ p ∈ A, ∑ m ∈ Finset.Ico 1 X, (if p ∣ m then (1 : ℝ) else 0) =
        ∑ p ∈ A, (((Finset.Ico 1 X).filter (fun m => p ∣ m)).card : ℝ) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ => by split_ifs <;> simp
  have h_card : (A.card : ℝ) = ∑ _p ∈ A, (1 : ℝ) := by simp
  rw [h_sum, Finset.mul_sum, h_card, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  have hp_pos : 0 < p := (hA p hp).pos
  have h_eq : (X : ℝ) * ((1 : ℝ) / (p : ℝ)) - (1 : ℝ) = (X : ℝ) / (p : ℝ) - 1 := by ring
  rw [h_eq]
  exact sub_one_le_card_Ico_dvd X hp_pos

/-- Second moment of `primeCount A` over `Finset.Ico 1 X`, proved with zero `+ |A|²` error term:
`∑_{m ∈ Ico 1 X} (primeCount A m) ^ 2 ≤ X * (primeSum A) ^ 2 + X * primeSum A`. -/
lemma sum_sq_primeCount_le (X : ℕ) {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) :
    ∑ m ∈ Finset.Ico 1 X, (primeCount A m) ^ 2 ≤
      (X : ℝ) * (primeSum A) ^ 2 + (X : ℝ) * primeSum A := by
  have h_expand :
      ∑ m ∈ Finset.Ico 1 X, (primeCount A m) ^ 2 =
        ∑ p ∈ A, ∑ q ∈ A,
          ∑ m ∈ Finset.Ico 1 X, (if p ∣ m ∧ q ∣ m then (1 : ℝ) else 0) := by
    calc
      ∑ m ∈ Finset.Ico 1 X, (primeCount A m) ^ 2 =
          ∑ m ∈ Finset.Ico 1 X,
            ∑ p ∈ A, ∑ q ∈ A,
              (if p ∣ m then (1 : ℝ) else 0) * (if q ∣ m then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        unfold primeCount
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
      _ = ∑ m ∈ Finset.Ico 1 X,
            ∑ p ∈ A, ∑ q ∈ A, (if p ∣ m ∧ q ∣ m then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun m _ =>
          Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        by_cases hp : p ∣ m <;> by_cases hq : q ∣ m <;> simp [hp, hq]
      _ = ∑ p ∈ A, ∑ m ∈ Finset.Ico 1 X,
            ∑ q ∈ A, (if p ∣ m ∧ q ∣ m then (1 : ℝ) else 0) := Finset.sum_comm
      _ = ∑ p ∈ A, ∑ q ∈ A,
            ∑ m ∈ Finset.Ico 1 X, (if p ∣ m ∧ q ∣ m then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have h_pair :
      ∀ p ∈ A, ∀ q ∈ A,
        ∑ m ∈ Finset.Ico 1 X, (if p ∣ m ∧ q ∣ m then (1 : ℝ) else 0) ≤
          (X : ℝ) * (((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ))) +
          (if p = q then (X : ℝ) * ((1 : ℝ) / (p : ℝ)) else 0) := by
    intro p hp q hq
    have hp_prime := hA p hp
    have hq_prime := hA q hq
    by_cases hpq : p = q
    · subst hpq
      rw [if_pos rfl]
      have h_diag :
          ∑ m ∈ Finset.Ico 1 X, (if p ∣ m ∧ p ∣ m then (1 : ℝ) else 0) =
            (((Finset.Ico 1 X).filter (fun m => p ∣ m)).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun m _ => by by_cases h : p ∣ m <;> simp [h]
      rw [h_diag]
      have hc1 : (((Finset.Ico 1 X).filter (fun m => p ∣ m)).card : ℝ) ≤
          ((X / p : ℕ) : ℝ) := by exact_mod_cast card_Ico_dvd_le X hp_prime.pos
      have hc2 : ((X / p : ℕ) : ℝ) ≤ (X : ℝ) * ((1 : ℝ) / (p : ℝ)) := by
        simpa [div_eq_mul_inv] using (Nat.cast_div_le : ((X / p : ℕ) : ℝ) ≤ (X : ℝ) / (p : ℝ))
      have h_nonneg : 0 ≤ (X : ℝ) * (((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (p : ℝ))) := by positivity
      linarith
    · rw [if_neg hpq, add_zero]
      have hcop : Nat.Coprime p q :=
        (Nat.coprime_primes hp_prime hq_prime).mpr hpq
      have h_off :
          ∑ m ∈ Finset.Ico 1 X, (if p ∣ m ∧ q ∣ m then (1 : ℝ) else 0) =
            (((Finset.Ico 1 X).filter (fun m => p * q ∣ m)).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hdvd_iff : p ∣ m ∧ q ∣ m ↔ p * q ∣ m :=
          ⟨fun h => hcop.mul_dvd_of_dvd_of_dvd h.1 h.2,
           fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩⟩
        by_cases h : p * q ∣ m
        · rw [if_pos (hdvd_iff.mpr h), if_pos h]; simp
        · rw [if_neg (mt hdvd_iff.mp h), if_neg h]; simp
      rw [h_off]
      have hpq_pos : 0 < p * q := Nat.mul_pos hp_prime.pos hq_prime.pos
      have hc1 : (((Finset.Ico 1 X).filter (fun m => p * q ∣ m)).card : ℝ) ≤
          ((X / (p * q) : ℕ) : ℝ) := by exact_mod_cast card_Ico_dvd_le X hpq_pos
      have hc2 : ((X / (p * q) : ℕ) : ℝ) ≤ (X : ℝ) / ((p * q : ℕ) : ℝ) := Nat.cast_div_le
      have hc3 : (X : ℝ) / ((p * q : ℕ) : ℝ) =
          (X : ℝ) * (((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ))) := by
        push_cast; ring
      linarith
  have h_sum_le :
      ∑ p ∈ A, ∑ q ∈ A,
        ∑ m ∈ Finset.Ico 1 X, (if p ∣ m ∧ q ∣ m then (1 : ℝ) else 0) ≤
        ∑ p ∈ A, ∑ q ∈ A,
          ((X : ℝ) * (((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ))) +
           (if p = q then (X : ℝ) * ((1 : ℝ) / (p : ℝ)) else 0)) :=
    Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => h_pair p hp q hq
  have h_rhs :
      ∑ p ∈ A, ∑ q ∈ A,
        ((X : ℝ) * (((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ))) +
         (if p = q then (X : ℝ) * ((1 : ℝ) / (p : ℝ)) else 0)) =
        (X : ℝ) * (primeSum A) ^ 2 + (X : ℝ) * primeSum A := by
    unfold primeSum
    simp only [Finset.sum_add_distrib]
    congr 1
    · rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.sum_ite_eq A p (fun _ => (X : ℝ) * ((1 : ℝ) / (p : ℝ))), if_pos hp]
  linarith

/-- Sieve-free Turán-Kubilius variance inequality on `Finset.Ico 1 X` with zero `+ |A|²` error term:
`∑_{m ∈ Ico 1 X} (primeCount A m - primeSum A) ^ 2 ≤ (X + 2 * A.card) * primeSum A`. -/
theorem sum_turanKubilius_sq_le (X : ℕ) {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) :
    ∑ m ∈ Finset.Ico 1 X, (primeCount A m - primeSum A) ^ 2 ≤
      ((X : ℝ) + 2 * (A.card : ℝ)) * primeSum A := by
  have h_id :
      ∑ m ∈ Finset.Ico 1 X, (primeCount A m - primeSum A) ^ 2 =
        (∑ m ∈ Finset.Ico 1 X, (primeCount A m) ^ 2) -
        2 * primeSum A * (∑ m ∈ Finset.Ico 1 X, primeCount A m) +
        ((X - 1 : ℕ) : ℝ) * (primeSum A) ^ 2 := by
    have h1 :
        ∑ m ∈ Finset.Ico 1 X, (primeCount A m - primeSum A) ^ 2 =
          ∑ m ∈ Finset.Ico 1 X,
            ((primeCount A m) ^ 2 - 2 * primeSum A * primeCount A m + (primeSum A) ^ 2) :=
      Finset.sum_congr rfl fun m _ => by ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Nat.card_Ico, nsmul_eq_mul]
  have h_m1 := le_sum_primeCount X hA
  have h_m2 := sum_sq_primeCount_le X hA
  have hS : 0 ≤ primeSum A := primeSum_nonneg A
  have h_mul1 :
      2 * primeSum A * ((X : ℝ) * primeSum A - (A.card : ℝ)) ≤
        2 * primeSum A * (∑ m ∈ Finset.Ico 1 X, primeCount A m) :=
    mul_le_mul_of_nonneg_left h_m1 (by linarith)
  have h_X : ((X - 1 : ℕ) : ℝ) * (primeSum A) ^ 2 ≤ (X : ℝ) * (primeSum A) ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast Nat.sub_le X 1
  nlinarith

/-- Sign-flipping dilation identity (part 1): for `2 ≤ q`, `1 ≤ s`, and `(s * q - 1 : ℝ) ≤ a`,
`smoothInd a (q * m + 1) = smoothInd a (q * ((s * q - 1) * m + s) - 1)`. -/
theorem smoothInd_mul_add_one_eq_sub_one {a : ℝ} {q s m : ℕ}
    (hq : 2 ≤ q) (hs : 1 ≤ s) (ha : ((s * q - 1 : ℕ) : ℝ) ≤ a) :
    smoothInd a (q * m + 1) = smoothInd a (q * ((s * q - 1) * m + s) - 1) := by
  set d := s * q - 1
  have hsq : 2 ≤ s * q := by nlinarith
  have hd_ne : d ≠ 0 := by omega
  have hPd : (P d : ℝ) ≤ a := by
    have : P d ≤ d := P_le_self d
    exact (Nat.cast_le.mpr this).trans ha
  have h_alg : d * (q * m + 1) = q * (d * m + s) - 1 := by
    have h_eq : d * (q * m + 1) + 1 = q * (d * m + s) := by
      calc d * (q * m + 1) + 1 = q * (d * m) + (d + 1) := by ring
        _ = q * (d * m) + s * q := by rw [Nat.sub_add_cancel (by omega : 1 ≤ s * q)]
        _ = q * (d * m + s) := by ring
    omega
  rw [← smoothInd_mul_of_P_le hd_ne hPd (q * m + 1), h_alg]

/-- Sign-flipping dilation identity (part 2): for `2 ≤ q`, `1 ≤ s`, `1 ≤ m`, and `(s * q - 1 : ℝ) ≤ a`,
`smoothInd a (q * m - 1) = smoothInd a (q * ((s * q - 1) * m - s) + 1)`. -/
theorem smoothInd_mul_sub_one_eq_add_one {a : ℝ} {q s m : ℕ}
    (hq : 2 ≤ q) (hs : 1 ≤ s) (hm : 1 ≤ m) (ha : ((s * q - 1 : ℕ) : ℝ) ≤ a) :
    smoothInd a (q * m - 1) = smoothInd a (q * ((s * q - 1) * m - s) + 1) := by
  set d := s * q - 1
  have hsq : 2 ≤ s * q := by nlinarith
  have hd_ne : d ≠ 0 := by omega
  have hPd : (P d : ℝ) ≤ a := by
    have : P d ≤ d := P_le_self d
    exact (Nat.cast_le.mpr this).trans ha
  have h_alg : d * (q * m - 1) = q * (d * m - s) + 1 := by
    have hsq1 : 1 ≤ s * q := by omega
    have hqm : 1 ≤ q * m := by nlinarith
    have hdms : s ≤ (s * q - 1) * m := by
      have h1 : s + 1 ≤ s * q := by nlinarith
      have h2 : s ≤ s * q - 1 := by omega
      nlinarith
    change (s * q - 1) * (q * m - 1) = q * ((s * q - 1) * m - s) + 1
    zify [hsq1, hqm, hdms]
    ring
  rw [← smoothInd_mul_of_P_le hd_ne hPd (q * m - 1), h_alg]

/-- Sign-preserving dilation identity (part 1): for `(s * q + 1 : ℝ) ≤ a`,
`smoothInd a (q * m + 1) = smoothInd a (q * ((s * q + 1) * m + s) + 1)`. -/
theorem smoothInd_mul_add_one_eq_add_one {a : ℝ} {q s m : ℕ}
    (ha : ((s * q + 1 : ℕ) : ℝ) ≤ a) :
    smoothInd a (q * m + 1) = smoothInd a (q * ((s * q + 1) * m + s) + 1) := by
  set d := s * q + 1
  have hd_ne : d ≠ 0 := by omega
  have hPd : (P d : ℝ) ≤ a := by
    have : P d ≤ d := P_le_self d
    exact (Nat.cast_le.mpr this).trans ha
  have h_alg : d * (q * m + 1) = q * (d * m + s) + 1 := by
    change (s * q + 1) * (q * m + 1) = q * ((s * q + 1) * m + s) + 1
    ring
  rw [← smoothInd_mul_of_P_le hd_ne hPd (q * m + 1), h_alg]

/-- Sign-preserving dilation identity (part 2): for `1 ≤ q`, `1 ≤ m`, and `(s * q + 1 : ℝ) ≤ a`,
`smoothInd a (q * m - 1) = smoothInd a (q * ((s * q + 1) * m - s) - 1)`. -/
theorem smoothInd_mul_sub_one_eq_sub_one {a : ℝ} {q s m : ℕ}
    (hq : 1 ≤ q) (hm : 1 ≤ m) (ha : ((s * q + 1 : ℕ) : ℝ) ≤ a) :
    smoothInd a (q * m - 1) = smoothInd a (q * ((s * q + 1) * m - s) - 1) := by
  set d := s * q + 1
  have hd_ne : d ≠ 0 := by omega
  have hPd : (P d : ℝ) ≤ a := by
    have : P d ≤ d := P_le_self d
    exact (Nat.cast_le.mpr this).trans ha
  have h_alg : d * (q * m - 1) = q * (d * m - s) - 1 := by
    have hqm : 1 ≤ q * m := Nat.mul_pos hq hm
    have hdms : s ≤ (s * q + 1) * m := by nlinarith
    have h1 : (s * q + 1) * (q * m - 1) = (s * q + 1) * (q * m) - (s * q + 1) * 1 :=
      Nat.mul_sub_left_distrib (s * q + 1) (q * m) 1
    have h2 : q * ((s * q + 1) * m - s) = q * ((s * q + 1) * m) - q * s :=
      Nat.mul_sub_left_distrib q ((s * q + 1) * m) s
    have h3 : (s * q + 1) * (q * m) = q * ((s * q + 1) * m) := by ring
    have h4 : q * s = s * q := Nat.mul_comm q s
    change (s * q + 1) * (q * m - 1) = q * ((s * q + 1) * m - s) - 1
    omega
  rw [← smoothInd_mul_of_P_le hd_ne hPd (q * m - 1), h_alg]

/-- Quotient-coordinate identity for the `- 1` shift: with `x = (s * q - 1) * m - s`,
`bandInd a b m * smoothInd a (q * m - 1) = bandInd a b (x + s) * smoothInd a (q * x + 1)`. -/
theorem bandInd_mul_smoothInd_sub_one_eq {a b : ℝ} {q s m : ℕ}
    (hab : a ≤ b) (hq : 2 ≤ q) (hs : 1 ≤ s) (hm : 1 ≤ m) (ha : ((s * q - 1 : ℕ) : ℝ) ≤ a) :
    bandInd a b m * smoothInd a (q * m - 1) =
      bandInd a b (((s * q - 1) * m - s) + s) *
        smoothInd a (q * ((s * q - 1) * m - s) + 1) := by
  set d := s * q - 1
  have hsq : 2 ≤ s * q := by nlinarith
  have hd_ne : d ≠ 0 := by omega
  have hPd : (P d : ℝ) ≤ a := (Nat.cast_le.mpr (P_le_self d)).trans ha
  have hdms : s ≤ d * m := by
    have h1 : s + 1 ≤ s * q := by nlinarith
    have h2 : s ≤ d := by omega
    nlinarith
  have h_band : bandInd a b m = bandInd a b ((d * m - s) + s) := by
    rw [Nat.sub_add_cancel hdms, ← bandInd_mul_of_P_le hab hd_ne hPd m]
  rw [h_band, smoothInd_mul_sub_one_eq_add_one hq hs hm ha]

/-- Quotient-coordinate identity for the `+ 1` shift: with `x = (s * q + 1) * m + s`,
`bandInd a b m * smoothInd a (q * m + 1) = bandInd a b (x - s) * smoothInd a (q * x + 1)`. -/
theorem bandInd_mul_smoothInd_add_one_eq {a b : ℝ} {q s m : ℕ}
    (hab : a ≤ b) (ha : ((s * q + 1 : ℕ) : ℝ) ≤ a) :
    bandInd a b m * smoothInd a (q * m + 1) =
      bandInd a b (((s * q + 1) * m + s) - s) *
        smoothInd a (q * ((s * q + 1) * m + s) + 1) := by
  set d := s * q + 1
  have hd_ne : d ≠ 0 := by omega
  have hPd : (P d : ℝ) ≤ a := (Nat.cast_le.mpr (P_le_self d)).trans ha
  have h_band : bandInd a b m = bandInd a b ((d * m + s) - s) := by
    rw [Nat.add_sub_cancel, ← bandInd_mul_of_P_le hab hd_ne hPd m]
  rw [h_band, smoothInd_mul_add_one_eq_add_one ha]

/-- Pointwise relation between consecutive dyadic scales:
`dyadicAvg f m k - dyadicAvg f (m + 1) k = dyadicDiff f m k / 2`. -/
lemma dyadicAvg_sub_dyadicAvg_succ (f : ℕ → ℝ) (m k : ℕ) :
    dyadicAvg f m k - dyadicAvg f (m + 1) k = dyadicDiff f m k / 2 := by
  rw [dyadicAvg_succ]
  unfold dyadicDiff
  ring

/-- Unit-shift telescoping of `dyadicAvg`:
`dyadicAvg f m (k + 1) - dyadicAvg f m k = (f (k + 2 ^ m) - f k) / 2 ^ m`. -/
lemma dyadicAvg_add_one_sub (f : ℕ → ℝ) (m k : ℕ) :
    dyadicAvg f m (k + 1) - dyadicAvg f m k = (f (k + 2 ^ m) - f k) / (2 ^ m : ℝ) := by
  have h_eq :
      ∑ i ∈ Finset.range (2 ^ m), f (k + 1 + i) - ∑ i ∈ Finset.range (2 ^ m), f (k + i) =
        f (k + 2 ^ m) - f k := by
    have h1 :
        ∑ i ∈ Finset.range (2 ^ m), f (k + 1 + i) - ∑ i ∈ Finset.range (2 ^ m), f (k + i) =
          ∑ i ∈ Finset.range (2 ^ m), (f (k + (i + 1)) - f (k + i)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : k + 1 + i = k + (i + 1) := by omega
      rw [this]
    rw [h1, Finset.sum_range_sub (fun i => f (k + i)) (2 ^ m), Nat.add_zero]
  unfold dyadicAvg
  rw [← mul_sub, h_eq, one_div_mul_eq_div]

/-- Shift-invariance bound for `dyadicAvg`: if `|f n| ≤ 1` for all `n`, then
`|dyadicAvg f m (k + s) - dyadicAvg f m k| ≤ 2 * s / 2 ^ m`. -/
theorem abs_dyadicAvg_add_sub_le {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1) (m k s : ℕ) :
    |dyadicAvg f m (k + s) - dyadicAvg f m k| ≤ 2 * (s : ℝ) / (2 ^ m : ℝ) := by
  have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  induction s with
  | zero =>
    simp
  | succ s ih =>
    have h_split :
        dyadicAvg f m (k + (s + 1)) - dyadicAvg f m k =
          (dyadicAvg f m (k + s) - dyadicAvg f m k) +
          (dyadicAvg f m ((k + s) + 1) - dyadicAvg f m (k + s)) := by
      have : k + (s + 1) = (k + s) + 1 := by omega
      rw [this]
      ring
    have h_step :
        |dyadicAvg f m ((k + s) + 1) - dyadicAvg f m (k + s)| ≤ 2 / (2 ^ m : ℝ) := by
      rw [dyadicAvg_add_one_sub, abs_div, abs_of_pos h2m_pos]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt h2m_pos)
      calc
        |f (k + s + 2 ^ m) - f (k + s)| ≤ |f (k + s + 2 ^ m)| + |f (k + s)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (hf _) (hf _)
        _ = 2 := by ring
    calc
      |dyadicAvg f m (k + (s + 1)) - dyadicAvg f m k| ≤
          |dyadicAvg f m (k + s) - dyadicAvg f m k| +
          |dyadicAvg f m ((k + s) + 1) - dyadicAvg f m (k + s)| := by
        rw [h_split]
        exact abs_add_le _ _
      _ ≤ 2 * (s : ℝ) / (2 ^ m : ℝ) + 2 / (2 ^ m : ℝ) := add_le_add ih h_step
      _ = 2 * ((s + 1 : ℕ) : ℝ) / (2 ^ m : ℝ) := by push_cast; ring

/-- The symmetrized band-correlation summand at shift `r` and center `k`:
`bandInd a b k * (smoothInd a (k - r) - smoothInd a (k + r))`.
Because `smoothInd a 0 = 0` and natural subtraction truncates at `0`, this expression
satisfies exact all-integer dilation invariance on all of `ℕ` and matches `bandCorrTerm`
on `Ico 1 X` up to `r` boundary terms. -/
noncomputable def symmCorrTerm (a b : ℝ) (r k : ℕ) : ℝ :=
  bandInd a b k * (smoothInd a (k - r) - smoothInd a (k + r))

/-- Pointwise bound `|symmCorrTerm a b r k| ≤ bandInd a b k`. -/
lemma abs_symmCorrTerm_le_bandInd (a b : ℝ) (r k : ℕ) :
    |symmCorrTerm a b r k| ≤ bandInd a b k := by
  unfold symmCorrTerm
  rw [abs_mul, abs_of_nonneg (bandInd_nonneg a b k)]
  have h_sub : |smoothInd a (k - r) - smoothInd a (k + r)| ≤ 1 := by
    have h1 := smoothInd_nonneg a (k - r)
    have h2 := smoothInd_le_one a (k - r)
    have h3 := smoothInd_nonneg a (k + r)
    have h4 := smoothInd_le_one a (k + r)
    rw [abs_le]
    constructor <;> linarith
  calc
    bandInd a b k * |smoothInd a (k - r) - smoothInd a (k + r)| ≤ bandInd a b k * 1 :=
      mul_le_mul_of_nonneg_left h_sub (bandInd_nonneg a b k)
    _ = bandInd a b k := mul_one _

/-- Pointwise bound `|symmCorrTerm a b r k| ≤ 1`. -/
lemma abs_symmCorrTerm_le_one (a b : ℝ) (r k : ℕ) :
    |symmCorrTerm a b r k| ≤ 1 :=
  (abs_symmCorrTerm_le_bandInd a b r k).trans (bandInd_le_one a b k)

/-- Exact all-integer dilation identity for `symmCorrTerm`: for any `d ≥ 1` with `P d ≤ a`
and ALL `r, q : ℕ` (including `q ≤ r`), `symmCorrTerm a b (d * r) (d * q) = symmCorrTerm a b r q`. -/
theorem symmCorrTerm_mul_of_P_le {a b : ℝ} (hab : a ≤ b) {d : ℕ}
    (hd : d ≠ 0) (hPd : (P d : ℝ) ≤ a) (r q : ℕ) :
    symmCorrTerm a b (d * r) (d * q) = symmCorrTerm a b r q := by
  unfold symmCorrTerm
  rw [← Nat.mul_sub_left_distrib d q r, ← Nat.mul_add d q r,
    bandInd_mul_of_P_le hab hd hPd q,
    smoothInd_mul_of_P_le hd hPd (q - r),
    smoothInd_mul_of_P_le hd hPd (q + r)]

/-- Uniform shift-symmetry identity over `Ico 1 X`: for all `r, X : ℕ`,
`∑_{n ∈ Ico 1 X} bandCorrTerm a b r n` differs from
`∑_{k ∈ Ico 1 X} symmCorrTerm a b r k` by at most `r` (and both have the exact same
summation domain `Ico 1 X`, independent of `r`). -/
theorem abs_sum_bandCorrTerm_sub_sum_symmCorrTerm_le (a b : ℝ) (r X : ℕ) :
    |(∑ n ∈ Finset.Ico 1 X, bandCorrTerm a b r n) -
      (∑ k ∈ Finset.Ico 1 X, symmCorrTerm a b r k)| ≤ (r : ℝ) := by
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · simp
  have h_split1 :
      ∑ n ∈ Finset.Ico 1 X, bandCorrTerm a b r n =
        (∑ n ∈ Finset.Ico 1 X, smoothInd a n * bandInd a b (n + r)) -
        (∑ n ∈ Finset.Ico 1 X, bandInd a b n * smoothInd a (n + r)) := by
    simp only [bandCorrTerm, Finset.sum_sub_distrib]
  have h_split2 :
      ∑ k ∈ Finset.Ico 1 X, symmCorrTerm a b r k =
        (∑ k ∈ Finset.Ico 1 X, bandInd a b k * smoothInd a (k - r)) -
        (∑ k ∈ Finset.Ico 1 X, bandInd a b k * smoothInd a (k + r)) := by
    simp only [symmCorrTerm, mul_sub, Finset.sum_sub_distrib]
  have h_zero_low :
      ∑ k ∈ Finset.Ico 1 (min X (r + 1)), bandInd a b k * smoothInd a (k - r) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have hkr : k - r = 0 := by omega
    rw [hkr, smoothInd_zero, mul_zero]
  have h_part_k :
      ∑ k ∈ Finset.Ico 1 X, bandInd a b k * smoothInd a (k - r) =
        ∑ k ∈ Finset.Ico (min X (r + 1)) X, bandInd a b k * smoothInd a (k - r) := by
    have h_consec := (Finset.sum_Ico_consecutive
      (fun k => bandInd a b k * smoothInd a (k - r))
      (by omega : 1 ≤ min X (r + 1)) (Nat.min_le_left X (r + 1))).symm
    rw [h_consec, h_zero_low, zero_add]
  have h_shift :
      ∑ n ∈ Finset.Ico 1 (max 1 (X - r)), smoothInd a n * bandInd a b (n + r) =
        ∑ k ∈ Finset.Ico (min X (r + 1)) X, bandInd a b k * smoothInd a (k - r) := by
    refine Finset.sum_bij (fun n _ => n + r) ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_Ico] at hn ⊢
      omega
    · intro n₁ _ n₂ _ h
      omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      refine ⟨k - r, ?_, by omega⟩
      rw [Finset.mem_Ico]
      omega
    · intro n _
      rw [Nat.add_sub_cancel, mul_comm]
  have h_part_n :
      ∑ n ∈ Finset.Ico 1 X, smoothInd a n * bandInd a b (n + r) =
        (∑ n ∈ Finset.Ico 1 (max 1 (X - r)), smoothInd a n * bandInd a b (n + r)) +
        (∑ n ∈ Finset.Ico (max 1 (X - r)) X, smoothInd a n * bandInd a b (n + r)) := by
    exact (Finset.sum_Ico_consecutive _ (Nat.le_max_left 1 (X - r)) (by omega)).symm
  have h_diff :
      (∑ n ∈ Finset.Ico 1 X, bandCorrTerm a b r n) -
      (∑ k ∈ Finset.Ico 1 X, symmCorrTerm a b r k) =
        ∑ n ∈ Finset.Ico (max 1 (X - r)) X, smoothInd a n * bandInd a b (n + r) := by
    rw [h_split1, h_split2, h_part_n, h_shift, h_part_k]
    ring
  rw [h_diff]
  have h_nonneg :
      0 ≤ ∑ n ∈ Finset.Ico (max 1 (X - r)) X, smoothInd a n * bandInd a b (n + r) :=
    Finset.sum_nonneg fun n _ => mul_nonneg (smoothInd_nonneg a n) (bandInd_nonneg a b (n + r))
  rw [abs_of_nonneg h_nonneg]
  calc
    ∑ n ∈ Finset.Ico (max 1 (X - r)) X, smoothInd a n * bandInd a b (n + r) ≤
        ∑ _n ∈ Finset.Ico (max 1 (X - r)) X, (1 : ℝ) :=
      Finset.sum_le_sum fun n _ =>
        mul_le_one₀ (smoothInd_le_one a n) (bandInd_nonneg a b (n + r)) (bandInd_le_one a b (n + r))
    _ = ((X - max 1 (X - r) : ℕ) : ℝ) := by simp
    _ ≤ (r : ℝ) := by
      have : X - max 1 (X - r) ≤ r := by omega
      exact_mod_cast this

/-- Divisor-restricted sum of `symmCorrTerm`: for any `d ≥ 1` with `P d ≤ a` and `1 ≤ Y`,
summing `symmCorrTerm a b (d * r) k` over multiples of `d` in `Ico 1 Y` equals
summing `symmCorrTerm a b r q` over `q ∈ Ico 1 ((Y - 1) / d + 1)`. -/
theorem sum_filter_dvd_symmCorrTerm_eq {a b : ℝ} (hab : a ≤ b) {d : ℕ}
    (hd : d ≠ 0) (hPd : (P d : ℝ) ≤ a) (r : ℕ) {Y : ℕ} (hY : 1 ≤ Y) :
    ∑ k ∈ (Finset.Ico 1 Y).filter (fun k => d ∣ k), symmCorrTerm a b (d * r) k =
      ∑ q ∈ Finset.Ico 1 ((Y - 1) / d + 1), symmCorrTerm a b r q := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  refine (Finset.sum_bij (fun q _ => d * q) ?_ ?_ ?_ ?_).symm
  · intro q hq
    rw [Finset.mem_Ico] at hq
    rw [Finset.mem_filter, Finset.mem_Ico]
    have hq_le : q ≤ (Y - 1) / d := by omega
    have hdq_le : d * q ≤ Y - 1 := by
      calc
        d * q ≤ d * ((Y - 1) / d) := Nat.mul_le_mul_left d hq_le
        _ ≤ Y - 1 := Nat.mul_div_le (Y - 1) d
    refine ⟨⟨?_, ?_⟩, dvd_mul_right d q⟩
    · exact Nat.le_mul_of_pos_left q hd_pos |>.trans' hq.1
    · omega
  · intro q₁ _ q₂ _ h
    exact Nat.eq_of_mul_eq_mul_left hd_pos h
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Ico] at hk
    rcases hk.2 with ⟨q, rfl⟩
    refine ⟨q, ?_, rfl⟩
    rw [Finset.mem_Ico]
    have hq_pos : 1 ≤ q := by
      by_contra hq0
      have : q = 0 := by omega
      subst this
      omega
    have hdq_le : q * d ≤ Y - 1 := by
      rw [Nat.mul_comm]
      omega
    have hq_le : q ≤ (Y - 1) / d := (Nat.le_div_iff_mul_le hd_pos).mpr hdq_le
    omega
  · intro q _
    exact (symmCorrTerm_mul_of_P_le hab hd hPd r q).symm

/-- Exact scale-locking bounds in `ℕ`: for `Y = ℓ * 2 ^ m * X` (`1 ≤ ℓ`, `1 ≤ X`) and
`d ∈ Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m)`, the quotient endpoint `q₀ = (Y - 1) / d + 1`
satisfies `1 ≤ q₀ ≤ X` and `X - q₀ ≤ X / ℓ` with zero `+ 1` rounding error. -/
lemma scaleLock_div_bounds {ℓ m X d : ℕ} (hℓ : 1 ≤ ℓ) (hX : 1 ≤ X)
    (hd : d ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m)) :
    (ℓ * 2 ^ m * X - 1) / d + 1 ≤ X ∧
      X - ((ℓ * 2 ^ m * X - 1) / d + 1) ≤ X / ℓ := by
  rw [Finset.mem_Ioc] at hd
  have h2m_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hd_pos : 0 < d := by nlinarith
  have hY_pos : 1 ≤ ℓ * 2 ^ m * X :=
    Nat.mul_pos (Nat.mul_pos hℓ h2m_pos) hX
  set Y := ℓ * 2 ^ m * X
  set q := (Y - 1) / d + 1
  have hq_le_X : q ≤ X := by
    by_contra h_gt
    have hq_ge : X ≤ (Y - 1) / d := by omega
    have h_mul : d * X ≤ Y - 1 := by
      calc
        d * X ≤ d * ((Y - 1) / d) := Nat.mul_le_mul_left d hq_ge
        _ ≤ Y - 1 := Nat.mul_div_le (Y - 1) d
    have hd_ge : ℓ * 2 ^ m + 1 ≤ d := hd.1
    have h_mul2 : (ℓ * 2 ^ m + 1) * X ≤ d * X := Nat.mul_le_mul_right X hd_ge
    have h_expand : (ℓ * 2 ^ m + 1) * X = Y + X := by ring
    omega
  refine ⟨hq_le_X, ?_⟩
  rw [Nat.le_div_iff_mul_le (by omega : 0 < ℓ)]
  have h_div_mod := Nat.div_add_mod (Y - 1) d
  have h_mod_lt : (Y - 1) % d < d := Nat.mod_lt (Y - 1) hd_pos
  have hY_le_dq : Y ≤ d * q := by
    have : d * ((Y - 1) / d) + d = d * q := by
      dsimp [q]
      ring
    omega
  have hdq_le : d * q ≤ (ℓ + 1) * 2 ^ m * q := Nat.mul_le_mul_right q hd.2
  have h_ineq : ℓ * 2 ^ m * X ≤ (ℓ + 1) * 2 ^ m * q := le_trans hY_le_dq hdq_le
  have h_sub : (X - q) * ℓ * 2 ^ m ≤ 2 ^ m * q := by
    have h_x : (X - q) * ℓ * 2 ^ m + ℓ * 2 ^ m * q = ℓ * 2 ^ m * X := by
      have : (X - q) + q = X := Nat.sub_add_cancel hq_le_X
      calc
        (X - q) * ℓ * 2 ^ m + ℓ * 2 ^ m * q = ℓ * 2 ^ m * ((X - q) + q) := by ring
        _ = ℓ * 2 ^ m * X := by rw [this]
    have h_rhs : (ℓ + 1) * 2 ^ m * q = ℓ * 2 ^ m * q + 2 ^ m * q := by ring
    omega
  have h_sub2 : (X - q) * ℓ * 2 ^ m ≤ X * 2 ^ m := by
    calc
      (X - q) * ℓ * 2 ^ m ≤ 2 ^ m * q := h_sub
      _ ≤ 2 ^ m * X := Nat.mul_le_mul_left (2 ^ m) hq_le_X
      _ = X * 2 ^ m := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_right h_sub2 h2m_pos

/-- Scale-locked divisor sum approximation: for `Y = ℓ * 2 ^ m * X` and
`d ∈ Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m)` with `P d ≤ a`, the divisor-restricted sum of
`symmCorrTerm a b (d * r) k` over `k ∈ Ico 1 Y` differs from `∑_{q ∈ Ico 1 X} symmCorrTerm a b r q`
by at most `X / ℓ`. -/
theorem abs_sum_filter_dvd_symmCorrTerm_sub_le {a b : ℝ} (hab : a ≤ b)
    {ℓ m X d : ℕ} (hℓ : 1 ≤ ℓ) (hX : 1 ≤ X)
    (hd : d ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m))
    (hPd : (P d : ℝ) ≤ a) (r : ℕ) :
    |(∑ k ∈ (Finset.Ico 1 (ℓ * 2 ^ m * X)).filter (fun k => d ∣ k),
        symmCorrTerm a b (d * r) k) -
      (∑ q ∈ Finset.Ico 1 X, symmCorrTerm a b r q)| ≤ ((X / ℓ : ℕ) : ℝ) := by
  have hd_mem := Finset.mem_Ioc.mp hd
  have h2m_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hd_ne : d ≠ 0 := by nlinarith
  have hY : 1 ≤ ℓ * 2 ^ m * X :=
    Nat.mul_pos (Nat.mul_pos hℓ h2m_pos) hX
  rw [sum_filter_dvd_symmCorrTerm_eq hab hd_ne hPd r hY]
  have ⟨hq_le, hq_sub⟩ := scaleLock_div_bounds hℓ hX hd
  set q₀ := (ℓ * 2 ^ m * X - 1) / d + 1
  have hq₀_ge : 1 ≤ q₀ := Nat.le_add_left 1 _
  have h_split :
      ∑ q ∈ Finset.Ico 1 X, symmCorrTerm a b r q =
        (∑ q ∈ Finset.Ico 1 q₀, symmCorrTerm a b r q) +
        (∑ q ∈ Finset.Ico q₀ X, symmCorrTerm a b r q) :=
    (Finset.sum_Ico_consecutive _ hq₀_ge hq_le).symm
  have h_diff :
      (∑ q ∈ Finset.Ico 1 q₀, symmCorrTerm a b r q) -
      (∑ q ∈ Finset.Ico 1 X, symmCorrTerm a b r q) =
        -(∑ q ∈ Finset.Ico q₀ X, symmCorrTerm a b r q) := by
    rw [h_split]
    ring
  rw [h_diff, abs_neg]
  calc
    |∑ q ∈ Finset.Ico q₀ X, symmCorrTerm a b r q| ≤
        ∑ q ∈ Finset.Ico q₀ X, |symmCorrTerm a b r q| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ Finset.Ico q₀ X, (1 : ℝ) :=
      Finset.sum_le_sum fun q _ => abs_symmCorrTerm_le_one a b r q
    _ = ((X - q₀ : ℕ) : ℝ) := by simp
    _ ≤ ((X / ℓ : ℕ) : ℝ) := by exact_mod_cast hq_sub

/-- Telescoping of `dyadicAvg` across `s` consecutive blocks of length `2 ^ m`:
`dyadicAvg f m k - dyadicAvg f m (k + s * 2 ^ m) = ∑ j ∈ range s, dyadicDiff f m (k + j * 2 ^ m)`. -/
lemma dyadicAvg_sub_dyadicAvg_add_mul (f : ℕ → ℝ) (m k s : ℕ) :
    dyadicAvg f m k - dyadicAvg f m (k + s * 2 ^ m) =
      ∑ j ∈ Finset.range s, dyadicDiff f m (k + j * 2 ^ m) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold dyadicDiff
    have h_eq : k + s * 2 ^ m + 2 ^ m = k + (s + 1) * 2 ^ m := by ring
    rw [h_eq]
    ring

/-- Average of `f (k + d)` over `d ∈ Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m)` as a `dyadicAvg`. -/
lemma avg_Ioc_add_eq_dyadicAvg (f : ℕ → ℝ) (ℓ m k : ℕ) :
    1 / (2 ^ m : ℝ) * ∑ d ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), f (k + d) =
      dyadicAvg f m (k + ℓ * 2 ^ m + 1) := by
  unfold dyadicAvg
  congr 1
  refine Finset.sum_bij (fun d _ => d - (ℓ * 2 ^ m + 1)) ?_ ?_ ?_ ?_
  · intro d hd
    rw [Finset.mem_Ioc] at hd
    rw [Finset.mem_range]
    have : (ℓ + 1) * 2 ^ m = ℓ * 2 ^ m + 2 ^ m := by ring
    omega
  · intro d₁ hd₁ d₂ hd₂ h
    rw [Finset.mem_Ioc] at hd₁ hd₂
    omega
  · intro i hi
    rw [Finset.mem_range] at hi
    refine ⟨ℓ * 2 ^ m + 1 + i, ?_, by omega⟩
    rw [Finset.mem_Ioc]
    have : (ℓ + 1) * 2 ^ m = ℓ * 2 ^ m + 2 ^ m := by ring
    omega
  · intro d hd
    rw [Finset.mem_Ioc] at hd
    have : k + ℓ * 2 ^ m + 1 + (d - (ℓ * 2 ^ m + 1)) = k + d := by omega
    rw [this]

/-- Average of `f (k - d)` over `d ∈ Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m)` as a `dyadicAvg`
whenever `(ℓ + 1) * 2 ^ m ≤ k`. -/
lemma avg_Ioc_sub_eq_dyadicAvg (f : ℕ → ℝ) {ℓ m k : ℕ} (hk : (ℓ + 1) * 2 ^ m ≤ k) :
    1 / (2 ^ m : ℝ) * ∑ d ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), f (k - d) =
      dyadicAvg f m (k - (ℓ + 1) * 2 ^ m) := by
  unfold dyadicAvg
  congr 1
  refine Finset.sum_bij (fun d _ => (ℓ + 1) * 2 ^ m - d) ?_ ?_ ?_ ?_
  · intro d hd
    rw [Finset.mem_Ioc] at hd
    rw [Finset.mem_range]
    have : (ℓ + 1) * 2 ^ m = ℓ * 2 ^ m + 2 ^ m := by ring
    omega
  · intro d₁ hd₁ d₂ hd₂ h
    rw [Finset.mem_Ioc] at hd₁ hd₂
    omega
  · intro i hi
    rw [Finset.mem_range] at hi
    refine ⟨(ℓ + 1) * 2 ^ m - i, ?_, ?_⟩
    · rw [Finset.mem_Ioc]
      have : (ℓ + 1) * 2 ^ m = ℓ * 2 ^ m + 2 ^ m := by ring
      omega
    · have : (ℓ + 1) * 2 ^ m = ℓ * 2 ^ m + 2 ^ m := by ring
      omega
  · intro d hd
    rw [Finset.mem_Ioc] at hd
    have : k - (ℓ + 1) * 2 ^ m + ((ℓ + 1) * 2 ^ m - d) = k - d := by omega
    rw [this]

/-- Exact dyadic-average representation of the all-integer shift average of `symmCorrTerm`:
for `(ℓ + 1) * 2 ^ m ≤ k`, averaging `symmCorrTerm a b d k` over
`d ∈ Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m)` equals
`bandInd a b k * (dyadicAvg (smoothInd a) m (k - (ℓ + 1) * 2 ^ m) - dyadicAvg (smoothInd a) m (k + ℓ * 2 ^ m + 1))`. -/
theorem avg_Ioc_symmCorrTerm_eq (a b : ℝ) {ℓ m k : ℕ} (hk : (ℓ + 1) * 2 ^ m ≤ k) :
    1 / (2 ^ m : ℝ) * ∑ d ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), symmCorrTerm a b d k =
      bandInd a b k *
        (dyadicAvg (smoothInd a) m (k - (ℓ + 1) * 2 ^ m) -
         dyadicAvg (smoothInd a) m (k + ℓ * 2 ^ m + 1)) := by
  have h_sum :
      ∑ d ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), symmCorrTerm a b d k =
        bandInd a b k *
          ((∑ d ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), smoothInd a (k - d)) -
           (∑ d ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), smoothInd a (k + d))) := by
    unfold symmCorrTerm
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [h_sum, ← mul_left_comm, mul_sub, avg_Ioc_sub_eq_dyadicAvg (smoothInd a) hk,
    avg_Ioc_add_eq_dyadicAvg (smoothInd a) ℓ m k]

/-- For `(ℓ + 1) * 2 ^ m ≤ k`, the all-integer shift average of `symmCorrTerm a b d k` over
`d ∈ Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m)` differs from
`bandInd a b k * ∑ j ∈ range (2 * ℓ + 1), dyadicDiff (smoothInd a) m (k - (ℓ + 1) * 2 ^ m + j * 2 ^ m)`
by at most `bandInd a b k / 2 ^ m`. -/
lemma abs_avg_Ioc_symmCorrTerm_sub_sum_dyadicDiff_le (a b : ℝ) {ℓ m k : ℕ}
    (hk : (ℓ + 1) * 2 ^ m ≤ k) :
    |(1 / (2 ^ m : ℝ) * ∑ d ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), symmCorrTerm a b d k) -
      bandInd a b k *
        ∑ j ∈ Finset.range (2 * ℓ + 1),
          dyadicDiff (smoothInd a) m (k - (ℓ + 1) * 2 ^ m + j * 2 ^ m)| ≤
      bandInd a b k / (2 ^ m : ℝ) := by
  rw [avg_Ioc_symmCorrTerm_eq a b hk]
  have h_tel := dyadicAvg_sub_dyadicAvg_add_mul (smoothInd a) m (k - (ℓ + 1) * 2 ^ m) (2 * ℓ + 1)
  have h_idx : k - (ℓ + 1) * 2 ^ m + (2 * ℓ + 1) * 2 ^ m = k + ℓ * 2 ^ m := by
    have : (2 * ℓ + 1) * 2 ^ m = (ℓ + 1) * 2 ^ m + ℓ * 2 ^ m := by ring
    omega
  rw [h_idx] at h_tel
  have h_diff :
      bandInd a b k *
        (dyadicAvg (smoothInd a) m (k - (ℓ + 1) * 2 ^ m) -
         dyadicAvg (smoothInd a) m (k + ℓ * 2 ^ m + 1)) -
      bandInd a b k *
        ∑ j ∈ Finset.range (2 * ℓ + 1),
          dyadicDiff (smoothInd a) m (k - (ℓ + 1) * 2 ^ m + j * 2 ^ m) =
      -(bandInd a b k *
        (dyadicAvg (smoothInd a) m (k + ℓ * 2 ^ m + 1) -
         dyadicAvg (smoothInd a) m (k + ℓ * 2 ^ m))) := by
    rw [← h_tel]
    ring
  rw [h_diff, abs_neg, abs_mul, abs_of_nonneg (bandInd_nonneg a b k), dyadicAvg_add_one_sub]
  have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  rw [abs_div, abs_of_pos h2m_pos]
  have h_sub : |smoothInd a (k + ℓ * 2 ^ m + 2 ^ m) - smoothInd a (k + ℓ * 2 ^ m)| ≤ 1 := by
    have h1 := smoothInd_nonneg a (k + ℓ * 2 ^ m + 2 ^ m)
    have h2 := smoothInd_le_one a (k + ℓ * 2 ^ m + 2 ^ m)
    have h3 := smoothInd_nonneg a (k + ℓ * 2 ^ m)
    have h4 := smoothInd_le_one a (k + ℓ * 2 ^ m)
    rw [abs_le]
    constructor <;> linarith
  calc
    bandInd a b k * (|smoothInd a (k + ℓ * 2 ^ m + 2 ^ m) - smoothInd a (k + ℓ * 2 ^ m)| / (2 ^ m : ℝ)) ≤
        bandInd a b k * (1 / (2 ^ m : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (bandInd_nonneg a b k)
      exact div_le_div_of_nonneg_right h_sub (le_of_lt h2m_pos)
    _ = bandInd a b k / (2 ^ m : ℝ) := mul_one_div _ _

/-- Shifted variance bound for `dyadicDiff`: for any `j < 2 * ℓ + 1`, the sum over
`k ∈ Ico ((ℓ + 1) * 2 ^ m + 1) Y` of `(dyadicDiff f m (k - (ℓ + 1) * 2 ^ m + j * 2 ^ m)) ^ 2`
is at most `∑ k' ∈ Ico 1 (Y + ℓ * 2 ^ m), (dyadicDiff f m k') ^ 2`. -/
lemma sum_Ico_sq_dyadicDiff_shift_le (f : ℕ → ℝ) (ℓ m Y : ℕ) {j : ℕ}
    (hj : j ∈ Finset.range (2 * ℓ + 1)) :
    ∑ k ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y,
        (dyadicDiff f m (k - (ℓ + 1) * 2 ^ m + j * 2 ^ m)) ^ 2 ≤
      ∑ k' ∈ Finset.Ico 1 (Y + ℓ * 2 ^ m), (dyadicDiff f m k') ^ 2 := by
  rw [Finset.mem_range] at hj
  by_cases hY : (ℓ + 1) * 2 ^ m + 1 < Y
  · have h_bij :
        ∑ k ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y,
          (dyadicDiff f m (k - (ℓ + 1) * 2 ^ m + j * 2 ^ m)) ^ 2 =
        ∑ k' ∈ Finset.Ico (1 + j * 2 ^ m) (Y - (ℓ + 1) * 2 ^ m + j * 2 ^ m),
          (dyadicDiff f m k') ^ 2 := by
      refine Finset.sum_bij (fun k _ => k - (ℓ + 1) * 2 ^ m + j * 2 ^ m) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Ico] at hk ⊢
        omega
      · intro k₁ hk₁ k₂ hk₂ h
        rw [Finset.mem_Ico] at hk₁ hk₂
        omega
      · intro k' hk'
        rw [Finset.mem_Ico] at hk'
        refine ⟨k' - j * 2 ^ m + (ℓ + 1) * 2 ^ m, ?_, by omega⟩
        rw [Finset.mem_Ico]
        omega
      · intro _ _
        rfl
    rw [h_bij]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro k' hk'
    rw [Finset.mem_Ico] at hk' ⊢
    have h_j_le : j * 2 ^ m ≤ 2 * ℓ * 2 ^ m :=
      Nat.mul_le_mul_right (2 ^ m) (by omega)
    refine ⟨by omega, ?_⟩
    calc
      k' < Y - (ℓ + 1) * 2 ^ m + j * 2 ^ m := hk'.2
      _ ≤ Y - (ℓ + 1) * 2 ^ m + 2 * ℓ * 2 ^ m := Nat.add_le_add_left h_j_le _
      _ ≤ Y - (ℓ + 1) * 2 ^ m + ((ℓ + 1) * 2 ^ m + ℓ * 2 ^ m) := by
        refine Nat.add_le_add_left ?_ _
        have h_eq : 2 * ℓ * 2 ^ m + 2 ^ m = (ℓ + 1) * 2 ^ m + ℓ * 2 ^ m := by ring
        rw [← h_eq]
        exact Nat.le_add_right _ _
      _ = Y - (ℓ + 1) * 2 ^ m + (ℓ + 1) * 2 ^ m + ℓ * 2 ^ m := by omega
      _ = Y + ℓ * 2 ^ m := by rw [Nat.sub_add_cancel (by omega)]
  · rw [Finset.Ico_eq_empty hY, Finset.sum_empty]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Spatial sum bound for the all-integer shift average of `symmCorrTerm`:
the sum over `k ∈ Ico 1 Y` of the shift average over `d ∈ Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m)`
is bounded by the sum over `j < 2 * ℓ + 1` of the `dyadicDiff` inner products with `bandInd a b`,
plus `((ℓ + 1) * 2 ^ m : ℝ) + (∑ k ∈ Ico 1 Y, bandInd a b k) / 2 ^ m`. -/
theorem abs_sum_Ico_avg_Ioc_symmCorrTerm_le (a b : ℝ) (ℓ m Y : ℕ) :
    |∑ k ∈ Finset.Ico 1 Y,
        1 / (2 ^ m : ℝ) * ∑ d ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), symmCorrTerm a b d k| ≤
      (∑ j ∈ Finset.range (2 * ℓ + 1),
        |∑ k ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y,
          bandInd a b k *
            dyadicDiff (smoothInd a) m (k - (ℓ + 1) * 2 ^ m + j * 2 ^ m)|) +
      ((ℓ + 1) * 2 ^ m : ℝ) +
      (∑ k ∈ Finset.Ico 1 Y, bandInd a b k) / (2 ^ m : ℝ) := by
  set F : ℕ → ℝ := fun k =>
    1 / (2 ^ m : ℝ) * ∑ d ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), symmCorrTerm a b d k
  have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hF_le : ∀ k, |F k| ≤ bandInd a b k := by
    intro k
    dsimp [F]
    rw [abs_mul, abs_of_pos (by positivity)]
    have h_sum :
        |∑ d ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), symmCorrTerm a b d k| ≤
          (2 ^ m : ℝ) * bandInd a b k := by
      calc
        |∑ d ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), symmCorrTerm a b d k| ≤
            ∑ d ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), |symmCorrTerm a b d k| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), bandInd a b k :=
          Finset.sum_le_sum fun d _ => abs_symmCorrTerm_le_bandInd a b d k
        _ = (2 ^ m : ℝ) * bandInd a b k := by
          have h_card : ((ℓ + 1) * 2 ^ m - ℓ * 2 ^ m : ℕ) = 2 ^ m := by
            have h_add : (ℓ + 1) * 2 ^ m = ℓ * 2 ^ m + 2 ^ m := by ring
            rw [h_add, Nat.add_sub_cancel_left]
          simp [h_card]
    calc
      1 / (2 ^ m : ℝ) * |∑ d ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), symmCorrTerm a b d k| ≤
          1 / (2 ^ m : ℝ) * ((2 ^ m : ℝ) * bandInd a b k) :=
        mul_le_mul_of_nonneg_left h_sum (by positivity)
      _ = bandInd a b k := by
        rw [← mul_assoc, one_div_mul_cancel (ne_of_gt h2m_pos), one_mul]
  by_cases hY : (ℓ + 1) * 2 ^ m + 1 ≤ Y
  · have h1_le : 1 ≤ (ℓ + 1) * 2 ^ m + 1 := Nat.le_add_left 1 _
    have h_split :
        ∑ k ∈ Finset.Ico 1 Y, F k =
          (∑ k ∈ Finset.Ico 1 ((ℓ + 1) * 2 ^ m + 1), F k) +
          (∑ k ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y, F k) :=
      (Finset.sum_Ico_consecutive F h1_le hY).symm
    have h_low :
        |∑ k ∈ Finset.Ico 1 ((ℓ + 1) * 2 ^ m + 1), F k| ≤ ((ℓ + 1) * 2 ^ m : ℝ) := by
      calc
        |∑ k ∈ Finset.Ico 1 ((ℓ + 1) * 2 ^ m + 1), F k| ≤
            ∑ k ∈ Finset.Ico 1 ((ℓ + 1) * 2 ^ m + 1), |F k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.Ico 1 ((ℓ + 1) * 2 ^ m + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun k _ => (hF_le k).trans (bandInd_le_one a b k)
        _ = ((ℓ + 1) * 2 ^ m : ℝ) := by simp
    set G : ℕ → ℝ := fun k =>
      bandInd a b k *
        ∑ j ∈ Finset.range (2 * ℓ + 1),
          dyadicDiff (smoothInd a) m (k - (ℓ + 1) * 2 ^ m + j * 2 ^ m)
    have h_high_diff :
        |(∑ k ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y, F k) -
          (∑ k ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y, G k)| ≤
          (∑ k ∈ Finset.Ico 1 Y, bandInd a b k) / (2 ^ m : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      calc
        |∑ k ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y, (F k - G k)| ≤
            ∑ k ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y, |F k - G k| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y, bandInd a b k / (2 ^ m : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_Ico] at hk
          exact abs_avg_Ioc_symmCorrTerm_sub_sum_dyadicDiff_le a b (by omega)
        _ = (∑ k ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y, bandInd a b k) / (2 ^ m : ℝ) :=
          (Finset.sum_div _ _ _).symm
        _ ≤ (∑ k ∈ Finset.Ico 1 Y, bandInd a b k) / (2 ^ m : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt h2m_pos)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => bandInd_nonneg a b k)
          intro k hk
          rw [Finset.mem_Ico] at hk ⊢
          exact ⟨le_trans h1_le hk.1, hk.2⟩
    have h_G_bound :
        |∑ k ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y, G k| ≤
          ∑ j ∈ Finset.range (2 * ℓ + 1),
            |∑ k ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y,
              bandInd a b k *
                dyadicDiff (smoothInd a) m (k - (ℓ + 1) * 2 ^ m + j * 2 ^ m)| := by
      have h_swap :
          ∑ k ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y, G k =
            ∑ j ∈ Finset.range (2 * ℓ + 1),
              ∑ k ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y,
                bandInd a b k *
                  dyadicDiff (smoothInd a) m (k - (ℓ + 1) * 2 ^ m + j * 2 ^ m) := by
        dsimp [G]
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      rw [h_swap]
      exact Finset.abs_sum_le_sum_abs _ _
    have h_tri :
        |∑ k ∈ Finset.Ico 1 Y, F k| ≤
          |∑ k ∈ Finset.Ico 1 ((ℓ + 1) * 2 ^ m + 1), F k| +
          |(∑ k ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y, F k) -
            (∑ k ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y, G k)| +
          |∑ k ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y, G k| := by
      rw [h_split]
      have h1 := abs_add_le (∑ k ∈ Finset.Ico 1 ((ℓ + 1) * 2 ^ m + 1), F k)
        (∑ k ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y, F k)
      have h2 := abs_sub_le (∑ k ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y, F k)
        (∑ k ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y, G k) 0
      simp only [sub_zero] at h2
      linarith
    linarith
  · have h_low :
        |∑ k ∈ Finset.Ico 1 Y, F k| ≤ ((ℓ + 1) * 2 ^ m : ℝ) := by
      calc
        |∑ k ∈ Finset.Ico 1 Y, F k| ≤ ∑ k ∈ Finset.Ico 1 Y, |F k| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.Ico 1 Y, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ => (hF_le k).trans (bandInd_le_one a b k)
        _ = ((Y - 1 : ℕ) : ℝ) := by simp
        _ ≤ ((ℓ + 1) * 2 ^ m : ℝ) := by
          have : Y - 1 ≤ (ℓ + 1) * 2 ^ m := by omega
          exact_mod_cast this
    have h_nonneg1 :
        0 ≤ ∑ j ∈ Finset.range (2 * ℓ + 1),
          |∑ k ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y,
            bandInd a b k *
              dyadicDiff (smoothInd a) m (k - (ℓ + 1) * 2 ^ m + j * 2 ^ m)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h_nonneg2 : 0 ≤ (∑ k ∈ Finset.Ico 1 Y, bandInd a b k) / (2 ^ m : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun k _ => bandInd_nonneg a b k) (le_of_lt h2m_pos)
    linarith

/-- Multi-scale Haar wavelet Cauchy-Schwarz bound for shifted `dyadicDiff (smoothInd a)` against `bandInd a b`:
for any `m₀ ≤ M`, `1 ≤ Y`, and `j < 2 * ℓ + 1`, the squared sum over `m ∈ Ico m₀ M` of the
spatial inner products is bounded by
`(M - m₀) * (∑ k ∈ Ico 1 Y, bandInd a b k) * (4 * (Y + ℓ * 2 ^ M) + 2 * 2 ^ M)`. -/
theorem sq_sum_Ico_abs_sum_bandInd_mul_dyadicDiff_shift_le (a b : ℝ) (ℓ m₀ M : ℕ)
    {Y : ℕ} (hY : 1 ≤ Y) {j : ℕ} (hj : j ∈ Finset.range (2 * ℓ + 1)) :
    (∑ m ∈ Finset.Ico m₀ M,
      |∑ k ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y,
        bandInd a b k *
          dyadicDiff (smoothInd a) m (k - (ℓ + 1) * 2 ^ m + j * 2 ^ m)|) ^ 2 ≤
      ((M - m₀ : ℕ) : ℝ) * (∑ k ∈ Finset.Ico 1 Y, bandInd a b k) *
        (4 * ((Y + ℓ * 2 ^ M : ℕ) : ℝ) + 2 * (2 ^ M : ℝ)) := by
  set I : ℕ → ℝ := fun m =>
    |∑ k ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y,
      bandInd a b k *
        dyadicDiff (smoothInd a) m (k - (ℓ + 1) * 2 ^ m + j * 2 ^ m)|
  have h_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico m₀ M) (fun _ => (1 : ℝ)) I
  simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at h_cs
  have h_term : ∀ m ∈ Finset.Ico m₀ M,
      I m ^ 2 ≤
        (∑ k ∈ Finset.Ico 1 Y, bandInd a b k) *
          (∑ k' ∈ Finset.Ico 1 (Y + ℓ * 2 ^ M), (dyadicDiff (smoothInd a) m k') ^ 2) := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    dsimp [I]
    rw [sq_abs]
    have h_band_cs := sq_sum_bandInd_mul_le a b (Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y)
      (fun k => dyadicDiff (smoothInd a) m (k - (ℓ + 1) * 2 ^ m + j * 2 ^ m))
    have h_sub1 :
        ∑ k ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y, bandInd a b k ≤
          ∑ k ∈ Finset.Ico 1 Y, bandInd a b k := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => bandInd_nonneg a b k)
      intro k hk
      rw [Finset.mem_Ico] at hk ⊢
      exact ⟨le_trans (Nat.le_add_left 1 _) hk.1, hk.2⟩
    have h_sub2 :
        ∑ k ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y,
          (dyadicDiff (smoothInd a) m (k - (ℓ + 1) * 2 ^ m + j * 2 ^ m)) ^ 2 ≤
          ∑ k' ∈ Finset.Ico 1 (Y + ℓ * 2 ^ M), (dyadicDiff (smoothInd a) m k') ^ 2 := by
      refine (sum_Ico_sq_dyadicDiff_shift_le (smoothInd a) ℓ m Y hj).trans ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k' _ _ => sq_nonneg _)
      intro k' hk'
      rw [Finset.mem_Ico] at hk' ⊢
      have h_pow : 2 ^ m ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (le_of_lt hm.2)
      have h_mul : ℓ * 2 ^ m ≤ ℓ * 2 ^ M := Nat.mul_le_mul_left ℓ h_pow
      exact ⟨hk'.1, lt_of_lt_of_le hk'.2 (Nat.add_le_add_left h_mul Y)⟩
    exact h_band_cs.trans (mul_le_mul h_sub1 h_sub2
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun k _ => bandInd_nonneg a b k))
  have h_sum_I :
      ∑ m ∈ Finset.Ico m₀ M, I m ^ 2 ≤
        (∑ k ∈ Finset.Ico 1 Y, bandInd a b k) *
          (4 * ((Y + ℓ * 2 ^ M : ℕ) : ℝ) + 2 * (2 ^ M : ℝ)) := by
    calc
      ∑ m ∈ Finset.Ico m₀ M, I m ^ 2 ≤
          ∑ m ∈ Finset.Ico m₀ M,
            (∑ k ∈ Finset.Ico 1 Y, bandInd a b k) *
              (∑ k' ∈ Finset.Ico 1 (Y + ℓ * 2 ^ M), (dyadicDiff (smoothInd a) m k') ^ 2) :=
        Finset.sum_le_sum h_term
      _ = (∑ k ∈ Finset.Ico 1 Y, bandInd a b k) *
            ∑ m ∈ Finset.Ico m₀ M,
              ∑ k' ∈ Finset.Ico 1 (Y + ℓ * 2 ^ M), (dyadicDiff (smoothInd a) m k') ^ 2 :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ (∑ k ∈ Finset.Ico 1 Y, bandInd a b k) *
            ∑ m ∈ Finset.range M,
              ∑ k' ∈ Finset.Ico 1 (Y + ℓ * 2 ^ M), (dyadicDiff (smoothInd a) m k') ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun k _ => bandInd_nonneg a b k)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun m _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        intro m hm
        rw [Finset.mem_Ico] at hm
        exact Finset.mem_range.mpr hm.2
      _ ≤ (∑ k ∈ Finset.Ico 1 Y, bandInd a b k) *
            (4 * ((Y + ℓ * 2 ^ M : ℕ) : ℝ) + 2 * (2 ^ M : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun k _ => bandInd_nonneg a b k)
        have hY' : 1 ≤ Y + ℓ * 2 ^ M := le_trans hY (Nat.le_add_right Y _)
        have hf : ∀ n, |smoothInd a n| ≤ 1 := fun n => by
          rw [abs_of_nonneg (smoothInd_nonneg a n)]
          exact smoothInd_le_one a n
        exact sum_dyadicDiff_sq_le hf M hY'
  calc
    (∑ m ∈ Finset.Ico m₀ M, I m) ^ 2 ≤ ((M - m₀ : ℕ) : ℝ) * ∑ m ∈ Finset.Ico m₀ M, I m ^ 2 := h_cs
    _ ≤ ((M - m₀ : ℕ) : ℝ) *
          ((∑ k ∈ Finset.Ico 1 Y, bandInd a b k) *
            (4 * ((Y + ℓ * 2 ^ M : ℕ) : ℝ) + 2 * (2 ^ M : ℝ))) :=
      mul_le_mul_of_nonneg_left h_sum_I (Nat.cast_nonneg _)
    _ = ((M - m₀ : ℕ) : ℝ) * (∑ k ∈ Finset.Ico 1 Y, bandInd a b k) *
          (4 * ((Y + ℓ * 2 ^ M : ℕ) : ℝ) + 2 * (2 ^ M : ℝ)) := by ring

/-- Multi-scale bound for the scale-summed all-integer shift averages of `symmCorrTerm`:
for any `m₀ ≤ M` and `1 ≤ Y`, the sum over `m ∈ Ico m₀ M` of
`|∑_{k ∈ Ico 1 Y} 1 / 2 ^ m * ∑_{d ∈ Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m)} symmCorrTerm a b d k|`
is at most
`(2 * ℓ + 1) * √((M - m₀) * (∑ k ∈ Ico 1 Y, bandInd a b k) * (4 * (Y + ℓ * 2 ^ M) + 2 * 2 ^ M)) + (ℓ + 1) * 2 ^ M + (M - m₀) * (∑ k ∈ Ico 1 Y, bandInd a b k) / 2 ^ m₀`. -/
theorem sum_Ico_abs_sum_Ico_avg_Ioc_symmCorrTerm_le (a b : ℝ) (ℓ m₀ M : ℕ)
    {Y : ℕ} (hY : 1 ≤ Y) :
    ∑ m ∈ Finset.Ico m₀ M,
      |∑ k ∈ Finset.Ico 1 Y,
        1 / (2 ^ m : ℝ) * ∑ d ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), symmCorrTerm a b d k| ≤
      ((2 * ℓ + 1 : ℕ) : ℝ) *
        Real.sqrt (((M - m₀ : ℕ) : ℝ) * (∑ k ∈ Finset.Ico 1 Y, bandInd a b k) *
          (4 * ((Y + ℓ * 2 ^ M : ℕ) : ℝ) + 2 * (2 ^ M : ℝ))) +
      ((ℓ + 1 : ℕ) : ℝ) * (2 ^ M : ℝ) +
      ((M - m₀ : ℕ) : ℝ) * (∑ k ∈ Finset.Ico 1 Y, bandInd a b k) / (2 ^ m₀ : ℝ) := by
  set B : ℝ := ∑ k ∈ Finset.Ico 1 Y, bandInd a b k
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun k _ => bandInd_nonneg a b k
  have h_step1 :
      ∑ m ∈ Finset.Ico m₀ M,
        |∑ k ∈ Finset.Ico 1 Y,
          1 / (2 ^ m : ℝ) * ∑ d ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), symmCorrTerm a b d k| ≤
      (∑ j ∈ Finset.range (2 * ℓ + 1),
        ∑ m ∈ Finset.Ico m₀ M,
          |∑ k ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y,
            bandInd a b k *
              dyadicDiff (smoothInd a) m (k - (ℓ + 1) * 2 ^ m + j * 2 ^ m)|) +
      (∑ m ∈ Finset.Ico m₀ M, ((ℓ + 1) * 2 ^ m : ℝ)) +
      (∑ m ∈ Finset.Ico m₀ M, B / (2 ^ m : ℝ)) := by
    calc
      ∑ m ∈ Finset.Ico m₀ M,
          |∑ k ∈ Finset.Ico 1 Y,
            1 / (2 ^ m : ℝ) * ∑ d ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), symmCorrTerm a b d k| ≤
          ∑ m ∈ Finset.Ico m₀ M,
            ((∑ j ∈ Finset.range (2 * ℓ + 1),
              |∑ k ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y,
                bandInd a b k *
                  dyadicDiff (smoothInd a) m (k - (ℓ + 1) * 2 ^ m + j * 2 ^ m)|) +
             ((ℓ + 1) * 2 ^ m : ℝ) +
             B / (2 ^ m : ℝ)) :=
        Finset.sum_le_sum fun m _ => abs_sum_Ico_avg_Ioc_symmCorrTerm_le a b ℓ m Y
      _ = (∑ j ∈ Finset.range (2 * ℓ + 1),
            ∑ m ∈ Finset.Ico m₀ M,
              |∑ k ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y,
                bandInd a b k *
                  dyadicDiff (smoothInd a) m (k - (ℓ + 1) * 2 ^ m + j * 2 ^ m)|) +
          (∑ m ∈ Finset.Ico m₀ M, ((ℓ + 1) * 2 ^ m : ℝ)) +
          (∑ m ∈ Finset.Ico m₀ M, B / (2 ^ m : ℝ)) := by
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm]
  have h_j : ∀ j ∈ Finset.range (2 * ℓ + 1),
      ∑ m ∈ Finset.Ico m₀ M,
        |∑ k ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y,
          bandInd a b k *
            dyadicDiff (smoothInd a) m (k - (ℓ + 1) * 2 ^ m + j * 2 ^ m)| ≤
        Real.sqrt (((M - m₀ : ℕ) : ℝ) * B *
          (4 * ((Y + ℓ * 2 ^ M : ℕ) : ℝ) + 2 * (2 ^ M : ℝ))) := by
    intro j hj
    have h_sq := sq_sum_Ico_abs_sum_bandInd_mul_dyadicDiff_shift_le a b ℓ m₀ M hY hj
    have h_nonneg : 0 ≤ ∑ m ∈ Finset.Ico m₀ M,
        |∑ k ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y,
          bandInd a b k *
            dyadicDiff (smoothInd a) m (k - (ℓ + 1) * 2 ^ m + j * 2 ^ m)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [← Real.sqrt_sq h_nonneg]
    exact Real.sqrt_le_sqrt h_sq
  have h_term1 :
      ∑ j ∈ Finset.range (2 * ℓ + 1),
        ∑ m ∈ Finset.Ico m₀ M,
          |∑ k ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y,
            bandInd a b k *
              dyadicDiff (smoothInd a) m (k - (ℓ + 1) * 2 ^ m + j * 2 ^ m)| ≤
      ((2 * ℓ + 1 : ℕ) : ℝ) *
        Real.sqrt (((M - m₀ : ℕ) : ℝ) * B *
          (4 * ((Y + ℓ * 2 ^ M : ℕ) : ℝ) + 2 * (2 ^ M : ℝ))) := by
    calc
      ∑ j ∈ Finset.range (2 * ℓ + 1),
          ∑ m ∈ Finset.Ico m₀ M,
            |∑ k ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y,
              bandInd a b k *
                dyadicDiff (smoothInd a) m (k - (ℓ + 1) * 2 ^ m + j * 2 ^ m)| ≤
          ∑ _j ∈ Finset.range (2 * ℓ + 1),
            Real.sqrt (((M - m₀ : ℕ) : ℝ) * B *
              (4 * ((Y + ℓ * 2 ^ M : ℕ) : ℝ) + 2 * (2 ^ M : ℝ))) :=
        Finset.sum_le_sum h_j
      _ = ((2 * ℓ + 1 : ℕ) : ℝ) *
            Real.sqrt (((M - m₀ : ℕ) : ℝ) * B *
              (4 * ((Y + ℓ * 2 ^ M : ℕ) : ℝ) + 2 * (2 ^ M : ℝ))) := by
        simp
  have h_term2 :
      ∑ m ∈ Finset.Ico m₀ M, ((ℓ + 1) * 2 ^ m : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) * (2 ^ M : ℝ) := by
    have h_eq :
        ∑ m ∈ Finset.Ico m₀ M, ((ℓ + 1) * 2 ^ m : ℝ) =
          ((ℓ + 1 : ℕ) : ℝ) * ∑ m ∈ Finset.Ico m₀ M, (2 ^ m : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by push_cast; ring
    rw [h_eq]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)).trans
      (sum_pow_two_le M)
    intro m hm
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2
  have h_term3 :
      ∑ m ∈ Finset.Ico m₀ M, B / (2 ^ m : ℝ) ≤ ((M - m₀ : ℕ) : ℝ) * B / (2 ^ m₀ : ℝ) := by
    calc
      ∑ m ∈ Finset.Ico m₀ M, B / (2 ^ m : ℝ) ≤
          ∑ _m ∈ Finset.Ico m₀ M, B / (2 ^ m₀ : ℝ) := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [Finset.mem_Ico] at hm
        have h_pow : (2 ^ m₀ : ℝ) ≤ (2 ^ m : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) hm.1
        exact div_le_div_of_nonneg_left hB_nonneg (by positivity) h_pow
      _ = ((M - m₀ : ℕ) : ℝ) * B / (2 ^ m₀ : ℝ) := by
        simp [mul_div_assoc]
  linarith

/-- For any threshold `y < 1` and all `n : ℕ`, `smoothInd y n = 0`. -/
lemma smoothInd_of_lt_one {y : ℝ} (hy : y < 1) (n : ℕ) :
    smoothInd y n = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact smoothInd_zero y
  · have hP : (1 : ℝ) ≤ (P n : ℝ) := by exact_mod_cast one_le_P (Nat.pos_of_ne_zero hn)
    exact smoothInd_eq_zero_of_gt (lt_of_lt_of_le hy hP)

/-- For any threshold `y < 1`, `bandCorrTerm y z r n = 0` identically. -/
lemma bandCorrTerm_of_lt_one {y : ℝ} (hy : y < 1) (z : ℝ) (r n : ℕ) :
    bandCorrTerm y z r n = 0 := by
  unfold bandCorrTerm
  rw [smoothInd_of_lt_one hy n, smoothInd_of_lt_one hy (n + r)]
  ring

/-- For any threshold `y < 1`, `symmCorrTerm y z r n = 0` identically. -/
lemma symmCorrTerm_of_lt_one {y : ℝ} (hy : y < 1) (z : ℝ) (r n : ℕ) :
    symmCorrTerm y z r n = 0 := by
  unfold symmCorrTerm
  rw [smoothInd_of_lt_one hy (n - r), smoothInd_of_lt_one hy (n + r)]
  ring

/-- For `y < 1` and `y ≤ z`, `bandInd y z n = smoothInd z n`. -/
lemma bandInd_eq_smoothInd_of_lt_one {y z : ℝ} (hy : y < 1) (hyz : y ≤ z) (n : ℕ) :
    bandInd y z n = smoothInd z n := by
  rw [bandInd_eq_sub y z hyz n, smoothInd_of_lt_one hy n, sub_zero]

/-- Master reduction of `|∑_{n ∈ Ico 1 X} delta n|` to:
1. Off-diagonal `symmCorrTerm (y k) (y (k + 1)) 1` sums for `k ∈ Ico 1 K` (the `k = 0` off-diagonal
   term vanishes identically since `y 0 < 1`),
2. Small-smoothness count `∑_{n ∈ Ico 1 X} smoothInd (y 1) n` for the `k = 0` band,
3. Diagonal collision sums `∑_{n ∈ Ico 1 X} bandInd (y k) (y (k + 1)) n * bandInd (y k) (y (k + 1)) (n + 1)`
   for `k ∈ Ico 1 K`, plus `K` boundary error. -/
theorem abs_sum_delta_le_sum_symmCorrTerm (X : ℕ) {K : ℕ} (hK : 1 ≤ K) (y : ℕ → ℝ)
    (hmono : ∀ k < K, y k ≤ y (k + 1))
    (hy0 : y 0 < 1) (hyK : (X : ℝ) ≤ y K) :
    |∑ n ∈ Finset.Ico 1 X, delta n| ≤
      (∑ k ∈ Finset.Ico 1 K, |∑ n ∈ Finset.Ico 1 X, symmCorrTerm (y k) (y (k + 1)) 1 n|) +
      (∑ n ∈ Finset.Ico 1 X, smoothInd (y 1) n) +
      (∑ k ∈ Finset.Ico 1 K, ∑ n ∈ Finset.Ico 1 X,
        bandInd (y k) (y (k + 1)) n * bandInd (y k) (y (k + 1)) (n + 1)) +
      (K : ℝ) := by
  have h_base := abs_sum_delta_le_sum_band X K y hmono hy0 hyK
  have h_range : Finset.range K = insert 0 (Finset.Ico 1 K) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0_not_mem : (0 : ℕ) ∉ Finset.Ico 1 K := by simp
  have h_off :
      ∑ k ∈ Finset.range K, |∑ n ∈ Finset.Ico 1 X,
        (smoothInd (y k) n * bandInd (y k) (y (k + 1)) (n + 1) -
          bandInd (y k) (y (k + 1)) n * smoothInd (y k) (n + 1))| ≤
      (∑ k ∈ Finset.Ico 1 K, |∑ n ∈ Finset.Ico 1 X, symmCorrTerm (y k) (y (k + 1)) 1 n|) +
      (K : ℝ) := by
    rw [h_range, Finset.sum_insert h0_not_mem]
    have h0_zero :
        |∑ n ∈ Finset.Ico 1 X,
          (smoothInd (y 0) n * bandInd (y 0) (y 1) (n + 1) -
            bandInd (y 0) (y 1) n * smoothInd (y 0) (n + 1))| = 0 := by
      have : ∀ n ∈ Finset.Ico 1 X,
          smoothInd (y 0) n * bandInd (y 0) (y 1) (n + 1) -
            bandInd (y 0) (y 1) n * smoothInd (y 0) (n + 1) = 0 :=
        fun n _ => bandCorrTerm_of_lt_one hy0 (y 1) 1 n
      rw [Finset.sum_eq_zero this, abs_zero]
    rw [h0_zero, zero_add]
    have h_step :
        ∑ k ∈ Finset.Ico 1 K, |∑ n ∈ Finset.Ico 1 X,
          (smoothInd (y k) n * bandInd (y k) (y (k + 1)) (n + 1) -
            bandInd (y k) (y (k + 1)) n * smoothInd (y k) (n + 1))| ≤
        ∑ k ∈ Finset.Ico 1 K,
          (|∑ n ∈ Finset.Ico 1 X, symmCorrTerm (y k) (y (k + 1)) 1 n| + 1) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have h_diff := abs_sum_bandCorrTerm_sub_sum_symmCorrTerm_le (y k) (y (k + 1)) 1 X
      have h_eq :
          ∑ n ∈ Finset.Ico 1 X,
            (smoothInd (y k) n * bandInd (y k) (y (k + 1)) (n + 1) -
              bandInd (y k) (y (k + 1)) n * smoothInd (y k) (n + 1)) =
          ∑ n ∈ Finset.Ico 1 X, bandCorrTerm (y k) (y (k + 1)) 1 n := rfl
      rw [h_eq]
      have h_tri := abs_add_le
        ((∑ n ∈ Finset.Ico 1 X, bandCorrTerm (y k) (y (k + 1)) 1 n) -
          (∑ n ∈ Finset.Ico 1 X, symmCorrTerm (y k) (y (k + 1)) 1 n))
        (∑ n ∈ Finset.Ico 1 X, symmCorrTerm (y k) (y (k + 1)) 1 n)
      rw [sub_add_cancel] at h_tri
      norm_num at h_diff
      linarith
    calc
      ∑ k ∈ Finset.Ico 1 K, |∑ n ∈ Finset.Ico 1 X,
          (smoothInd (y k) n * bandInd (y k) (y (k + 1)) (n + 1) -
            bandInd (y k) (y (k + 1)) n * smoothInd (y k) (n + 1))| ≤
          ∑ k ∈ Finset.Ico 1 K,
            (|∑ n ∈ Finset.Ico 1 X, symmCorrTerm (y k) (y (k + 1)) 1 n| + 1) := h_step
      _ = (∑ k ∈ Finset.Ico 1 K, |∑ n ∈ Finset.Ico 1 X, symmCorrTerm (y k) (y (k + 1)) 1 n|) +
          ((K - 1 : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      _ ≤ (∑ k ∈ Finset.Ico 1 K, |∑ n ∈ Finset.Ico 1 X, symmCorrTerm (y k) (y (k + 1)) 1 n|) +
          (K : ℝ) := by
        have : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K 1
        linarith
  have h_diag :
      ∑ k ∈ Finset.range K, ∑ n ∈ Finset.Ico 1 X,
        bandInd (y k) (y (k + 1)) n * bandInd (y k) (y (k + 1)) (n + 1) ≤
      (∑ n ∈ Finset.Ico 1 X, smoothInd (y 1) n) +
      (∑ k ∈ Finset.Ico 1 K, ∑ n ∈ Finset.Ico 1 X,
        bandInd (y k) (y (k + 1)) n * bandInd (y k) (y (k + 1)) (n + 1)) := by
    rw [h_range, Finset.sum_insert h0_not_mem]
    refine add_le_add ?_ le_rfl
    refine Finset.sum_le_sum fun n _ => ?_
    rw [bandInd_eq_smoothInd_of_lt_one hy0 (hmono 0 hK) n,
      bandInd_eq_smoothInd_of_lt_one hy0 (hmono 0 hK) (n + 1)]
    exact mul_le_of_le_one_right (smoothInd_nonneg (y 1) n) (smoothInd_le_one (y 1) (n + 1))
  linarith

/-- Decoupled symmetrized correlation summand using `decoupledBandInd a b k`:
`decoupledBandInd a b k * (smoothInd a (k - r) - smoothInd a (k + r))`. -/
noncomputable def decoupledSymmCorrTerm (a b : ℕ) (r k : ℕ) : ℝ :=
  decoupledBandInd a b k * (smoothInd (a : ℝ) (k - r) - smoothInd (a : ℝ) (k + r))

/-- `L¹` approximation bound replacing `symmCorrTerm (a : ℝ) (b : ℝ) r` by `decoupledSymmCorrTerm a b r`
across `k ∈ Ico 1 X`. -/
theorem abs_sum_symmCorrTerm_sub_sum_decoupledSymmCorrTerm_le
    (X : ℕ) {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (r : ℕ) :
    |(∑ k ∈ Finset.Ico 1 X, symmCorrTerm (a : ℝ) (b : ℝ) r k) -
      (∑ k ∈ Finset.Ico 1 X, decoupledSymmCorrTerm a b r k)| ≤
      (X : ℝ) * ((Real.log (b : ℝ) - Real.log (a : ℝ) + 2 * mertensConst) / Real.log (a : ℝ)) ^ 2 := by
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ k ∈ Finset.Ico 1 X, (symmCorrTerm (a : ℝ) (b : ℝ) r k - decoupledSymmCorrTerm a b r k)| ≤
        ∑ k ∈ Finset.Ico 1 X, |symmCorrTerm (a : ℝ) (b : ℝ) r k - decoupledSymmCorrTerm a b r k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Ico 1 X, |bandInd (a : ℝ) (b : ℝ) k - decoupledBandInd a b k| := by
      refine Finset.sum_le_sum fun k _ => ?_
      have h_factor :
          symmCorrTerm (a : ℝ) (b : ℝ) r k - decoupledSymmCorrTerm a b r k =
            (bandInd (a : ℝ) (b : ℝ) k - decoupledBandInd a b k) *
              (smoothInd (a : ℝ) (k - r) - smoothInd (a : ℝ) (k + r)) := by
        unfold symmCorrTerm decoupledSymmCorrTerm
        ring
      have h_sub : |smoothInd (a : ℝ) (k - r) - smoothInd (a : ℝ) (k + r)| ≤ 1 := by
        have h1 := smoothInd_nonneg (a : ℝ) (k - r)
        have h2 := smoothInd_le_one (a : ℝ) (k - r)
        have h3 := smoothInd_nonneg (a : ℝ) (k + r)
        have h4 := smoothInd_le_one (a : ℝ) (k + r)
        rw [abs_le]
        constructor <;> linarith
      rw [h_factor, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) h_sub
    _ ≤ (X : ℝ) * ((Real.log (b : ℝ) - Real.log (a : ℝ) + 2 * mertensConst) / Real.log (a : ℝ)) ^ 2 :=
      sum_abs_bandInd_sub_decoupledBandInd_le X ha hab

/-- Exact prime-cofactor decomposition of `∑_{k ∈ Ico 1 X} decoupledSymmCorrTerm a b r k`:
for every prime `p ∈ (a, b]`, the multiples `k = p * m ∈ Ico 1 X` run over `m ∈ Ico 1 ((X - 1) / p + 1)`
with summand `smoothInd a m * (smoothInd a (p * m - r) - smoothInd a (p * m + r))`. -/
theorem sum_decoupledSymmCorrTerm_eq {X : ℕ} (hX : 1 ≤ X) (a b r : ℕ) :
    ∑ k ∈ Finset.Ico 1 X, decoupledSymmCorrTerm a b r k =
      ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
        ∑ m ∈ Finset.Ico 1 ((X - 1) / p + 1),
          smoothInd (a : ℝ) m *
            (smoothInd (a : ℝ) (p * m - r) - smoothInd (a : ℝ) (p * m + r)) := by
  have h_comm :
      ∑ k ∈ Finset.Ico 1 X, decoupledSymmCorrTerm a b r k =
        ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
          ∑ k ∈ Finset.Ico 1 X,
            (if p ∣ k then
              smoothInd (a : ℝ) (k / p) *
                (smoothInd (a : ℝ) (k - r) - smoothInd (a : ℝ) (k + r))
             else 0) := by
    calc
      ∑ k ∈ Finset.Ico 1 X, decoupledSymmCorrTerm a b r k =
          ∑ k ∈ Finset.Ico 1 X,
            ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
              (if p ∣ k then
                smoothInd (a : ℝ) (k / p) *
                  (smoothInd (a : ℝ) (k - r) - smoothInd (a : ℝ) (k + r))
               else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold decoupledSymmCorrTerm decoupledBandInd
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        split_ifs <;> ring
      _ = ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
            ∑ k ∈ Finset.Ico 1 X,
              (if p ∣ k then
                smoothInd (a : ℝ) (k / p) *
                  (smoothInd (a : ℝ) (k - r) - smoothInd (a : ℝ) (k + r))
               else 0) := Finset.sum_comm
  rw [h_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_pos : 0 < p := (Finset.mem_filter.mp hp).2.pos
  rw [← Finset.sum_filter]
  refine (Finset.sum_bij (fun m _ => p * m) ?_ ?_ ?_ ?_).symm
  · intro m hm
    rw [Finset.mem_Ico] at hm
    rw [Finset.mem_filter, Finset.mem_Ico]
    have hm_le : m ≤ (X - 1) / p := by omega
    have hpm_le : p * m ≤ X - 1 := by
      calc
        p * m ≤ p * ((X - 1) / p) := Nat.mul_le_mul_left p hm_le
        _ ≤ X - 1 := Nat.mul_div_le (X - 1) p
    refine ⟨⟨?_, ?_⟩, dvd_mul_right p m⟩
    · exact (Nat.le_mul_of_pos_left m hp_pos).trans' hm.1
    · omega
  · intro m₁ _ m₂ _ h
    exact Nat.eq_of_mul_eq_mul_left hp_pos h
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Ico] at hk
    rcases hk.2 with ⟨m, rfl⟩
    refine ⟨m, ?_, rfl⟩
    rw [Finset.mem_Ico]
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      have : m = 0 := by omega
      subst this
      omega
    have hpm_le : m * p ≤ X - 1 := by
      rw [Nat.mul_comm]
      omega
    have hm_le : m ≤ (X - 1) / p := (Nat.le_div_iff_mul_le hp_pos).mpr hpm_le
    omega
  · intro m _
    rw [Nat.mul_div_right m hp_pos]

/-- In the upper quadrant (`X ≤ a * a`), `decoupledBandInd a b k = bandInd a b k` holds
pointwise with zero error for all `k ∈ Ico 1 X`. -/
theorem decoupledBandInd_eq_bandInd_of_le_sq {X a b k : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hX : X ≤ a * a) (hk : k ∈ Finset.Ico 1 X) :
    decoupledBandInd a b k = bandInd (a : ℝ) (b : ℝ) k := by
  rw [Finset.mem_Ico] at hk
  have h_sub := bandInd_sub_decoupledBandInd_eq ha hab k
  suffices h0 : bandInd (a : ℝ) (b : ℝ) k * bandInd (a : ℝ) (b : ℝ) (k / P k) = 0 by
    linarith
  by_cases h1 : (a : ℝ) < (P k : ℝ)
  · have hPk_gt : a < P k := Nat.cast_lt.mp h1
    have hdiv_le : k / P k ≤ a := by
      apply Nat.div_le_of_le_mul
      have : a * a ≤ P k * a := Nat.mul_le_mul_right a (le_of_lt hPk_gt)
      omega
    have hP_div_le : (P (k / P k) : ℝ) ≤ (a : ℝ) := by
      exact_mod_cast (P_le_self (k / P k)).trans hdiv_le
    have hb2 : bandInd (a : ℝ) (b : ℝ) (k / P k) = 0 := by
      unfold bandInd
      split_ifs with h0 hband
      · rfl
      · exfalso
        exact not_lt_of_ge hP_div_le hband.1
      · rfl
    rw [hb2, mul_zero]
  · have hb1 : bandInd (a : ℝ) (b : ℝ) k = 0 := by
      unfold bandInd
      split_ifs with h0 hband
      · rfl
      · exact absurd hband.1 h1
      · rfl
    rw [hb1, zero_mul]

/-- Exact upper-quadrant correlation formula (`X ≤ a * a`): the cofactor weight `smoothInd a m`
equals `1` identically for all `m ∈ Ico 1 ((X - 1) / p + 1)` and `decoupledBandInd` equals
`bandInd` with zero error. -/
theorem sum_symmCorrTerm_eq_of_le_sq {X a b : ℕ}
    (hX : 1 ≤ X) (ha : 1 ≤ a) (hab : a ≤ b) (hXsq : X ≤ a * a) (r : ℕ) :
    ∑ k ∈ Finset.Ico 1 X, symmCorrTerm (a : ℝ) (b : ℝ) r k =
      ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
        ∑ m ∈ Finset.Ico 1 ((X - 1) / p + 1),
          (smoothInd (a : ℝ) (p * m - r) - smoothInd (a : ℝ) (p * m + r)) := by
  have h_eq1 :
      ∑ k ∈ Finset.Ico 1 X, symmCorrTerm (a : ℝ) (b : ℝ) r k =
        ∑ k ∈ Finset.Ico 1 X, decoupledSymmCorrTerm a b r k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    unfold symmCorrTerm decoupledSymmCorrTerm
    rw [decoupledBandInd_eq_bandInd_of_le_sq ha hab hXsq hk]
  rw [h_eq1, sum_decoupledSymmCorrTerm_eq hX a b r]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_Ico] at hm
  have hm0 : m ≠ 0 := by omega
  have hm_le_div : m ≤ (X - 1) / p := by omega
  have hpm_le : p * m ≤ X - 1 :=
    (Nat.mul_le_mul_left p hm_le_div).trans (Nat.mul_div_le (X - 1) p)
  have hm_le_a : m ≤ a := by
    have h1 : (a + 1) * m ≤ p * m := Nat.mul_le_mul_right m hp.1.1
    have h2 : p * m < a * a := lt_of_le_of_lt hpm_le (lt_of_lt_of_le (by omega : X - 1 < X) hXsq)
    nlinarith
  have hPm_le_a : (P m : ℝ) ≤ (a : ℝ) := by
    exact_mod_cast (P_le_self m).trans hm_le_a
  rw [smoothInd_eq_one hm0 hPm_le_a, one_mul]

/-- Exact prime-divisor inclusion-exclusion for `smoothInd a k` in the upper quadrant (`X ≤ a * a`):
for every `k ∈ Ico 1 X`, `smoothInd a k = 1 - ∑_{q ∈ (a, X] prime} 1_{q ∣ k}` with zero error. -/
theorem smoothInd_eq_one_sub_sum_prime_dvd_of_le_sq {X a k : ℕ}
    (ha : 1 ≤ a) (hXsq : X ≤ a * a) (hk : k ∈ Finset.Ico 1 X) :
    smoothInd (a : ℝ) k =
      1 - ∑ q ∈ (Finset.Ioc a X).filter Nat.Prime, if q ∣ k then (1 : ℝ) else 0 := by
  rw [Finset.mem_Ico] at hk
  have hk0 : k ≠ 0 := by omega
  rcases lt_or_ge X a with hXa | haX
  · have h_empty : (Finset.Ioc a X).filter Nat.Prime = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro q hq
      rw [Finset.mem_Ioc] at hq
      omega
    rw [h_empty, Finset.sum_empty, sub_zero]
    have hPk : (P k : ℝ) ≤ (a : ℝ) := by
      have : P k ≤ a := (P_le_self k).trans (by omega)
      exact_mod_cast this
    exact smoothInd_eq_one hk0 hPk
  · have h_sum : smoothInd (a : ℝ) k + bandInd (a : ℝ) (X : ℝ) k = 1 := by
      rw [bandInd_eq_sub (a : ℝ) (X : ℝ) (by exact_mod_cast haX) k, add_sub_cancel]
      have hPk : (P k : ℝ) ≤ (X : ℝ) := by
        have : P k ≤ X := (P_le_self k).trans (by omega)
        exact_mod_cast this
      exact smoothInd_eq_one hk0 hPk
    have h_band : bandInd (a : ℝ) (X : ℝ) k = decoupledBandInd a X k :=
      (decoupledBandInd_eq_bandInd_of_le_sq ha haX hXsq (Finset.mem_Ico.mpr hk)).symm
    have h_dec :
        decoupledBandInd a X k =
          ∑ q ∈ (Finset.Ioc a X).filter Nat.Prime, if q ∣ k then (1 : ℝ) else 0 := by
      unfold decoupledBandInd
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.mem_filter, Finset.mem_Ioc] at hq
      split_ifs with hdvd
      · have hqk : q * (k / q) = k := Nat.mul_div_cancel' hdvd
        have hdiv0 : k / q ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hqk
          exact hk0 hqk.symm
        have hdiv_le : k / q ≤ a := by
          have h1 : (a + 1) * (k / q) ≤ q * (k / q) := Nat.mul_le_mul_right (k / q) hq.1.1
          nlinarith
        have hPdiv : (P (k / q) : ℝ) ≤ (a : ℝ) := by
          exact_mod_cast (P_le_self (k / q)).trans hdiv_le
        exact smoothInd_eq_one hdiv0 hPdiv
      · rfl
    linarith

/-- Exact prime-divisor expansion of `∑_{k ∈ Ico 1 X} primeCount A k * symmCorrTerm a b r k`:
for any set of primes `A` with `∀ q ∈ A, (q : ℝ) ≤ a` (`a ≤ b`), `bandInd a b (q * m)` reduces
to `bandInd a b m` on each quotient `m ∈ Ico 1 ((X - 1) / q + 1)`. -/
theorem sum_primeCount_mul_symmCorrTerm_eq {X : ℕ} (hX : 1 ≤ X) {a b : ℝ} (hab : a ≤ b)
    {A : Finset ℕ} (hA_prime : ∀ q ∈ A, q.Prime) (hA_le : ∀ q ∈ A, (q : ℝ) ≤ a) (r : ℕ) :
    ∑ k ∈ Finset.Ico 1 X, primeCount A k * symmCorrTerm a b r k =
      ∑ q ∈ A,
        ∑ m ∈ Finset.Ico 1 ((X - 1) / q + 1),
          bandInd a b m * (smoothInd a (q * m - r) - smoothInd a (q * m + r)) := by
  have h_comm :
      ∑ k ∈ Finset.Ico 1 X, primeCount A k * symmCorrTerm a b r k =
        ∑ q ∈ A, ∑ k ∈ Finset.Ico 1 X, (if q ∣ k then symmCorrTerm a b r k else 0) := by
    calc
      ∑ k ∈ Finset.Ico 1 X, primeCount A k * symmCorrTerm a b r k =
          ∑ k ∈ Finset.Ico 1 X, ∑ q ∈ A, (if q ∣ k then symmCorrTerm a b r k else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold primeCount
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs <;> ring
      _ = ∑ q ∈ A, ∑ k ∈ Finset.Ico 1 X, (if q ∣ k then symmCorrTerm a b r k else 0) :=
        Finset.sum_comm
  rw [h_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq_prime : q.Prime := hA_prime q hq
  have hq_pos : 0 < q := hq_prime.pos
  have hq_ne : q ≠ 0 := hq_prime.ne_zero
  have hPq : (P q : ℝ) ≤ a :=
    (Nat.cast_le.mpr (P_le_self q)).trans (hA_le q hq)
  rw [← Finset.sum_filter]
  refine (Finset.sum_bij (fun m _ => q * m) ?_ ?_ ?_ ?_).symm
  · intro m hm
    rw [Finset.mem_Ico] at hm
    rw [Finset.mem_filter, Finset.mem_Ico]
    have hm_le : m ≤ (X - 1) / q := by omega
    have hqm_le : q * m ≤ X - 1 :=
      (Nat.mul_le_mul_left q hm_le).trans (Nat.mul_div_le (X - 1) q)
    refine ⟨⟨(Nat.le_mul_of_pos_left m hq_pos).trans' hm.1, by omega⟩, dvd_mul_right q m⟩
  · intro m₁ _ m₂ _ h
    exact Nat.eq_of_mul_eq_mul_left hq_pos h
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Ico] at hk
    rcases hk.2 with ⟨m, rfl⟩
    refine ⟨m, ?_, rfl⟩
    rw [Finset.mem_Ico]
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      have : m = 0 := by omega
      subst this
      omega
    have hqm_le : m * q ≤ X - 1 := by
      rw [Nat.mul_comm]
      omega
    have hm_le : m ≤ (X - 1) / q := (Nat.le_div_iff_mul_le hq_pos).mpr hqm_le
    omega
  · intro m _
    unfold symmCorrTerm
    rw [bandInd_mul_of_P_le hab hq_ne hPq m]

/-- Turán-Kubilius Cauchy-Schwarz bound for `symmCorrTerm`:
`(∑_{k ∈ Ico 1 X} (primeCount A k - primeSum A) * symmCorrTerm a b r k) ^ 2 ≤ X * (X + 2 * |A|) * primeSum A`. -/
theorem sq_sum_primeCount_sub_primeSum_mul_symmCorrTerm_le (X : ℕ) (a b : ℝ) (r : ℕ)
    {A : Finset ℕ} (hA : ∀ q ∈ A, q.Prime) :
    (∑ k ∈ Finset.Ico 1 X, (primeCount A k - primeSum A) * symmCorrTerm a b r k) ^ 2 ≤
      (X : ℝ) * ((X : ℝ) + 2 * (A.card : ℝ)) * primeSum A := by
  have h_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico 1 X)
    (fun k => primeCount A k - primeSum A) (fun k => symmCorrTerm a b r k)
  have h_tk := sum_turanKubilius_sq_le X hA
  have h_symm : ∑ k ∈ Finset.Ico 1 X, (symmCorrTerm a b r k) ^ 2 ≤ (X : ℝ) := by
    calc
      ∑ k ∈ Finset.Ico 1 X, (symmCorrTerm a b r k) ^ 2 ≤
          ∑ _k ∈ Finset.Ico 1 X, (1 : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h_abs := abs_symmCorrTerm_le_one a b r k
        nlinarith [abs_le.mp h_abs]
      _ = ((X - 1 : ℕ) : ℝ) := by simp
      _ ≤ (X : ℝ) := by exact_mod_cast Nat.sub_le X 1
  have h_nonneg1 : 0 ≤ ∑ k ∈ Finset.Ico 1 X, (primeCount A k - primeSum A) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h_nonneg2 : 0 ≤ ((X : ℝ) + 2 * (A.card : ℝ)) * primeSum A :=
    mul_nonneg (by positivity) (primeSum_nonneg A)
  calc
    (∑ k ∈ Finset.Ico 1 X, (primeCount A k - primeSum A) * symmCorrTerm a b r k) ^ 2 ≤
        (∑ k ∈ Finset.Ico 1 X, (primeCount A k - primeSum A) ^ 2) *
          (∑ k ∈ Finset.Ico 1 X, (symmCorrTerm a b r k) ^ 2) := h_cs
    _ ≤ (((X : ℝ) + 2 * (A.card : ℝ)) * primeSum A) * (X : ℝ) :=
      mul_le_mul h_tk h_symm (Finset.sum_nonneg fun _ _ => sq_nonneg _) h_nonneg2
    _ = (X : ℝ) * ((X : ℝ) + 2 * (A.card : ℝ)) * primeSum A := by ring

/-- Direct absolute-value Turán-Kubilius approximation for `primeSum A * ∑ symmCorrTerm`:
replaces `primeSum A * ∑_{k ∈ Ico 1 X} symmCorrTerm a b r k` by the prime-quotient double sum
with error at most `√(X * (X + 2 * |A|) * primeSum A)`. -/
theorem abs_primeSum_mul_sum_symmCorrTerm_sub_le {X : ℕ} (hX : 1 ≤ X) {a b : ℝ} (hab : a ≤ b)
    {A : Finset ℕ} (hA_prime : ∀ q ∈ A, q.Prime) (hA_le : ∀ q ∈ A, (q : ℝ) ≤ a) (r : ℕ) :
    |primeSum A * (∑ k ∈ Finset.Ico 1 X, symmCorrTerm a b r k) -
      ∑ q ∈ A, ∑ m ∈ Finset.Ico 1 ((X - 1) / q + 1),
        bandInd a b m * (smoothInd a (q * m - r) - smoothInd a (q * m + r))| ≤
      Real.sqrt ((X : ℝ) * ((X : ℝ) + 2 * (A.card : ℝ)) * primeSum A) := by
  rw [← sum_primeCount_mul_symmCorrTerm_eq hX hab hA_prime hA_le r]
  have h_eq :
      primeSum A * (∑ k ∈ Finset.Ico 1 X, symmCorrTerm a b r k) -
        ∑ k ∈ Finset.Ico 1 X, primeCount A k * symmCorrTerm a b r k =
        -(∑ k ∈ Finset.Ico 1 X, (primeCount A k - primeSum A) * symmCorrTerm a b r k) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h_eq, abs_neg, ← Real.sqrt_sq (abs_nonneg _), sq_abs]
  exact Real.sqrt_le_sqrt (sq_sum_primeCount_sub_primeSum_mul_symmCorrTerm_le X a b r hA_prime)

/-- Combined sign-preserving quotient-coordinate dilation (`d_+ = s * q + 1 ≤ a`):
`bandInd a b m * (smoothInd a (q * m - 1) - smoothInd a (q * m + 1))` equals
`bandInd a b ((s * q + 1) * m) * (smoothInd a (q * ((s * q + 1) * m - s) - 1) - smoothInd a (q * ((s * q + 1) * m + s) + 1))`. -/
theorem bandInd_mul_smoothInd_sub_At_add_one_eq {a b : ℝ} {q s m : ℕ}
    (hab : a ≤ b) (hq : 1 ≤ q) (hm : 1 ≤ m) (ha : ((s * q + 1 : ℕ) : ℝ) ≤ a) :
    bandInd a b m * (smoothInd a (q * m - 1) - smoothInd a (q * m + 1)) =
      bandInd a b ((s * q + 1) * m) *
        (smoothInd a (q * ((s * q + 1) * m - s) - 1) -
         smoothInd a (q * ((s * q + 1) * m + s) + 1)) := by
  set d := s * q + 1
  have hd_ne : d ≠ 0 := by omega
  have hPd : (P d : ℝ) ≤ a := (Nat.cast_le.mpr (P_le_self d)).trans ha
  rw [← bandInd_mul_of_P_le hab hd_ne hPd m,
    smoothInd_mul_sub_one_eq_sub_one hq hm ha,
    smoothInd_mul_add_one_eq_add_one ha]

/-- Combined sign-flipping quotient-coordinate dilation (`d_- = s * q - 1 ≤ a`):
`bandInd a b m * (smoothInd a (q * m - 1) - smoothInd a (q * m + 1))` equals
`bandInd a b ((s * q - 1) * m) * (smoothInd a (q * ((s * q - 1) * m - s) + 1) - smoothInd a (q * ((s * q - 1) * m + s) - 1))`. -/
theorem bandInd_mul_smoothInd_sub_At_sub_one_eq {a b : ℝ} {q s m : ℕ}
    (hab : a ≤ b) (hq : 2 ≤ q) (hs : 1 ≤ s) (hm : 1 ≤ m) (ha : ((s * q - 1 : ℕ) : ℝ) ≤ a) :
    bandInd a b m * (smoothInd a (q * m - 1) - smoothInd a (q * m + 1)) =
      bandInd a b ((s * q - 1) * m) *
        (smoothInd a (q * ((s * q - 1) * m - s) + 1) -
         smoothInd a (q * ((s * q - 1) * m + s) - 1)) := by
  set d := s * q - 1
  have hsq : 2 ≤ s * q := by nlinarith
  have hd_ne : d ≠ 0 := by omega
  have hPd : (P d : ℝ) ≤ a := (Nat.cast_le.mpr (P_le_self d)).trans ha
  have h1 := smoothInd_mul_sub_one_eq_add_one hq hs hm ha
  have h2 := smoothInd_mul_add_one_eq_sub_one (m := m) hq hs ha
  rw [← bandInd_mul_of_P_le hab hd_ne hPd m, h1, h2]

/-- Divisor-restricted sum identity for `d_+ = s * q + 1`: summing
`bandInd a b y * (smoothInd a (q * (y - s) - 1) - smoothInd a (q * (y + s) + 1))`
over multiples of `s * q + 1` in `Ico 1 Y` equals summing
`bandInd a b m * (smoothInd a (q * m - 1) - smoothInd a (q * m + 1))`
over `m ∈ Ico 1 ((Y - 1) / (s * q + 1) + 1)`. -/
theorem sum_filter_dvd_add_one_eq {a b : ℝ} (hab : a ≤ b) {q s Y : ℕ}
    (hq : 1 ≤ q) (hY : 1 ≤ Y) (ha : ((s * q + 1 : ℕ) : ℝ) ≤ a) :
    ∑ y ∈ (Finset.Ico 1 Y).filter (fun y => (s * q + 1) ∣ y),
      bandInd a b y * (smoothInd a (q * (y - s) - 1) - smoothInd a (q * (y + s) + 1)) =
    ∑ m ∈ Finset.Ico 1 ((Y - 1) / (s * q + 1) + 1),
      bandInd a b m * (smoothInd a (q * m - 1) - smoothInd a (q * m + 1)) := by
  set d := s * q + 1
  have hd_pos : 0 < d := by omega
  refine (Finset.sum_bij (fun m _ => d * m) ?_ ?_ ?_ ?_).symm
  · intro m hm
    rw [Finset.mem_Ico] at hm
    rw [Finset.mem_filter, Finset.mem_Ico]
    have hm_le : m ≤ (Y - 1) / d := by omega
    have hdm_le : d * m ≤ Y - 1 :=
      (Nat.mul_le_mul_left d hm_le).trans (Nat.mul_div_le (Y - 1) d)
    refine ⟨⟨(Nat.le_mul_of_pos_left m hd_pos).trans' hm.1, by omega⟩, dvd_mul_right d m⟩
  · intro m₁ _ m₂ _ h
    exact Nat.eq_of_mul_eq_mul_left hd_pos h
  · intro y hy
    rw [Finset.mem_filter, Finset.mem_Ico] at hy
    rcases hy.2 with ⟨m, rfl⟩
    refine ⟨m, ?_, rfl⟩
    rw [Finset.mem_Ico]
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      have : m = 0 := by omega
      subst this
      omega
    have hdm_le : m * d ≤ Y - 1 := by
      rw [Nat.mul_comm]
      omega
    have hm_le : m ≤ (Y - 1) / d := (Nat.le_div_iff_mul_le hd_pos).mpr hdm_le
    omega
  · intro m hm
    rw [Finset.mem_Ico] at hm
    exact bandInd_mul_smoothInd_sub_At_add_one_eq hab hq hm.1 ha

/-- Divisor-restricted sum identity for `d_- = s * q - 1`: summing
`bandInd a b y * (smoothInd a (q * (y - s) + 1) - smoothInd a (q * (y + s) - 1))`
over multiples of `s * q - 1` in `Ico 1 Y` equals summing
`bandInd a b m * (smoothInd a (q * m - 1) - smoothInd a (q * m + 1))`
over `m ∈ Ico 1 ((Y - 1) / (s * q - 1) + 1)`. -/
theorem sum_filter_dvd_sub_one_eq {a b : ℝ} (hab : a ≤ b) {q s Y : ℕ}
    (hq : 2 ≤ q) (hs : 1 ≤ s) (hY : 1 ≤ Y) (ha : ((s * q - 1 : ℕ) : ℝ) ≤ a) :
    ∑ y ∈ (Finset.Ico 1 Y).filter (fun y => (s * q - 1) ∣ y),
      bandInd a b y * (smoothInd a (q * (y - s) + 1) - smoothInd a (q * (y + s) - 1)) =
    ∑ m ∈ Finset.Ico 1 ((Y - 1) / (s * q - 1) + 1),
      bandInd a b m * (smoothInd a (q * m - 1) - smoothInd a (q * m + 1)) := by
  set d := s * q - 1
  have hsq : 2 ≤ s * q := by nlinarith
  have hd_pos : 0 < d := by omega
  refine (Finset.sum_bij (fun m _ => d * m) ?_ ?_ ?_ ?_).symm
  · intro m hm
    rw [Finset.mem_Ico] at hm
    rw [Finset.mem_filter, Finset.mem_Ico]
    have hm_le : m ≤ (Y - 1) / d := by omega
    have hdm_le : d * m ≤ Y - 1 :=
      (Nat.mul_le_mul_left d hm_le).trans (Nat.mul_div_le (Y - 1) d)
    refine ⟨⟨(Nat.le_mul_of_pos_left m hd_pos).trans' hm.1, by omega⟩, dvd_mul_right d m⟩
  · intro m₁ _ m₂ _ h
    exact Nat.eq_of_mul_eq_mul_left hd_pos h
  · intro y hy
    rw [Finset.mem_filter, Finset.mem_Ico] at hy
    rcases hy.2 with ⟨m, rfl⟩
    refine ⟨m, ?_, rfl⟩
    rw [Finset.mem_Ico]
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      have : m = 0 := by omega
      subst this
      omega
    have hdm_le : m * d ≤ Y - 1 := by
      rw [Nat.mul_comm]
      omega
    have hm_le : m ≤ (Y - 1) / d := (Nat.le_div_iff_mul_le hd_pos).mpr hdm_le
    omega
  · intro m hm
    rw [Finset.mem_Ico] at hm
    exact bandInd_mul_smoothInd_sub_At_sub_one_eq hab hq hs hm.1 ha

/-- The symmetrized modulus-`q` indicator `1/2 * (smoothInd a (q * y - 1) + smoothInd a (q * y + 1))`
for `y ≥ 1` (and `0` at `y = 0`). Combining the `(s * q + 1)` and `(s * q - 1)` quotient dilations
produces `bandInd a b y * (smoothIndModAvg a q (y - s) - smoothIndModAvg a q (y + s))` with the
same function `smoothIndModAvg a q` at both `y - s` and `y + s`. -/
noncomputable def smoothIndModAvg (a : ℝ) (q y : ℕ) : ℝ :=
  if y = 0 then 0 else (smoothInd a (q * y - 1) + smoothInd a (q * y + 1)) / 2

lemma smoothIndModAvg_zero (a : ℝ) (q : ℕ) :
    smoothIndModAvg a q 0 = 0 := by
  simp [smoothIndModAvg]

lemma smoothIndModAvg_nonneg (a : ℝ) (q y : ℕ) :
    0 ≤ smoothIndModAvg a q y := by
  unfold smoothIndModAvg
  split_ifs
  · norm_num
  · linarith [smoothInd_nonneg a (q * y - 1), smoothInd_nonneg a (q * y + 1)]

lemma smoothIndModAvg_le_one (a : ℝ) (q y : ℕ) :
    smoothIndModAvg a q y ≤ 1 := by
  unfold smoothIndModAvg
  split_ifs
  · norm_num
  · linarith [smoothInd_le_one a (q * y - 1), smoothInd_le_one a (q * y + 1)]

lemma abs_smoothIndModAvg_le_one (a : ℝ) (q y : ℕ) :
    |smoothIndModAvg a q y| ≤ 1 := by
  rw [abs_of_nonneg (smoothIndModAvg_nonneg a q y)]
  exact smoothIndModAvg_le_one a q y

/-- Pointwise identity combining the `(s * q + 1)` and `(s * q - 1)` quotient-coordinate summands
into a single symmetric difference of `smoothIndModAvg a q` whenever `s < y`:
`((smoothInd a (q * (y - s) - 1) - smoothInd a (q * (y + s) + 1)) +
  (smoothInd a (q * (y - s) + 1) - smoothInd a (q * (y + s) - 1))) / 2 =
  smoothIndModAvg a q (y - s) - smoothIndModAvg a q (y + s)`. -/
theorem smoothIndModAvg_sub_eq {a : ℝ} {q s y : ℕ} (hsy : s < y) :
    ((smoothInd a (q * (y - s) - 1) - smoothInd a (q * (y + s) + 1)) +
     (smoothInd a (q * (y - s) + 1) - smoothInd a (q * (y + s) - 1))) / 2 =
      smoothIndModAvg a q (y - s) - smoothIndModAvg a q (y + s) := by
  have h1 : y - s ≠ 0 := by omega
  have h2 : y + s ≠ 0 := by omega
  unfold smoothIndModAvg
  rw [if_neg h1, if_neg h2]
  ring

/-- Universal dyadic Haar wavelet variance bound for `smoothIndModAvg a q`:
for all `a : ℝ`, `q, M : ℕ`, and `1 ≤ Y`,
`∑_{m < M} ∑_{y ∈ Ico 1 Y} (dyadicDiff (smoothIndModAvg a q) m y) ^ 2 ≤ 4 * Y + 2 * 2 ^ M`. -/
theorem sum_dyadicDiff_smoothIndModAvg_sq_le (a : ℝ) (q M : ℕ) {Y : ℕ} (hY : 1 ≤ Y) :
    ∑ m ∈ Finset.range M, ∑ y ∈ Finset.Ico 1 Y,
      (dyadicDiff (smoothIndModAvg a q) m y) ^ 2 ≤
      4 * (Y : ℝ) + 2 * (2 ^ M : ℝ) :=
  sum_dyadicDiff_sq_le (abs_smoothIndModAvg_le_one a q) M hY

/-- Exact natural-division identity: for any `1 ≤ L` and `1 ≤ X`,
`(L * X - 1) / (L * q) = (X - 1) / q` with zero rounding error. -/
lemma mul_sub_one_div_mul_eq {L X : ℕ} (hL : 1 ≤ L) (hX : 1 ≤ X) (q : ℕ) :
    (L * X - 1) / (L * q) = (X - 1) / q := by
  rw [← Nat.div_div_eq_div_mul]
  congr 1
  have h_decomp : L * X - 1 = (L - 1) + (X - 1) * L := by
    have h1 : (X - 1) * L + L = L * X := by
      calc
        (X - 1) * L + L = ((X - 1) + 1) * L := by ring
        _ = X * L := by rw [Nat.sub_add_cancel hX]
        _ = L * X := Nat.mul_comm X L
    omega
  rw [h_decomp, Nat.add_mul_div_right (L - 1) (X - 1) hL,
    Nat.div_eq_of_lt (by omega : L - 1 < L), zero_add]

/-- Exact quotient upper bounds for `d_- = s * q - 1` and `d_+ = s * q + 1` at `Y = ℓ * 2 ^ m * X`:
for `1 ≤ ℓ`, `1 ≤ X`, `1 ≤ q`, and `ℓ * 2 ^ m < s`, both `(Y - 1) / (s * q + 1) + 1` and
`(Y - 1) / (s * q - 1) + 1` are at most `(X - 1) / q + 1` with zero overshoot. -/
lemma quotient_scaleLock_le {ℓ m X q s : ℕ} (hℓ : 1 ≤ ℓ) (hX : 1 ≤ X)
    (hq : 1 ≤ q) (hs : ℓ * 2 ^ m < s) :
    (ℓ * 2 ^ m * X - 1) / (s * q + 1) + 1 ≤ (X - 1) / q + 1 ∧
      (ℓ * 2 ^ m * X - 1) / (s * q - 1) + 1 ≤ (X - 1) / q + 1 := by
  set L := ℓ * 2 ^ m
  have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hL : 1 ≤ L := Nat.mul_pos hℓ h2m
  have hLq_pos : 0 < L * q := Nat.mul_pos hL hq
  have h_le_minus : L * q ≤ s * q - 1 := by
    have : (L + 1) * q ≤ s * q := Nat.mul_le_mul_right q hs
    have : L * q + q = (L + 1) * q := by ring
    omega
  have h_le_plus : L * q ≤ s * q + 1 := by omega
  have h_eq := mul_sub_one_div_mul_eq hL hX q
  refine ⟨?_, ?_⟩
  · have h1 := Nat.div_le_div_left (a := L * X - 1) h_le_plus hLq_pos
    omega
  · have h1 := Nat.div_le_div_left (a := L * X - 1) h_le_minus hLq_pos
    omega

/-- Quotient endpoint approximation bound for `d_+ = s * q + 1` and `d_- = s * q - 1`
at `Y = ℓ * 2 ^ m * X`: for `1 ≤ ℓ`, `1 ≤ X`, `1 ≤ q`, and `s ∈ Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m)`,
with `q₀ = (X - 1) / q + 1`, both `q₀ - ((Y - 1) / (s * q + 1) + 1)` and
`q₀ - ((Y - 1) / (s * q - 1) + 1)` are at most `(2 * q₀) / ℓ + 1`. -/
lemma quotient_scaleLock_sub_le {ℓ m X q s : ℕ} (hℓ : 1 ≤ ℓ) (hX : 1 ≤ X)
    (hq : 1 ≤ q) (hs : s ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m)) :
    ((X - 1) / q + 1) - ((ℓ * 2 ^ m * X - 1) / (s * q + 1) + 1) ≤
      (2 * ((X - 1) / q + 1)) / ℓ + 1 ∧
    ((X - 1) / q + 1) - ((ℓ * 2 ^ m * X - 1) / (s * q - 1) + 1) ≤
      (2 * ((X - 1) / q + 1)) / ℓ + 1 := by
  rw [Finset.mem_Ioc] at hs
  have h2m_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  set Y := ℓ * 2 ^ m * X
  set q₀ := (X - 1) / q + 1
  set q_plus := (Y - 1) / (s * q + 1) + 1
  set q_minus := (Y - 1) / (s * q - 1) + 1
  have ⟨hq_plus_le, hq_minus_le⟩ := quotient_scaleLock_le hℓ hX hq hs.1
  have h_plus_le_minus : q_plus ≤ q_minus := by
    have hs2 : 2 ≤ s := by nlinarith
    have hsq2 : 2 ≤ s * q := by nlinarith
    have h_sub_pos : 0 < s * q - 1 := by omega
    have h_le : s * q - 1 ≤ s * q + 1 := by omega
    have h1 := Nat.div_le_div_left (a := Y - 1) h_le h_sub_pos
    omega
  suffices h_bound : q₀ - q_plus ≤ (2 * q₀) / ℓ + 1 by
    refine ⟨h_bound, (by omega : q₀ - q_minus ≤ q₀ - q_plus).trans h_bound⟩
  have hY_pos : 1 ≤ Y := Nat.mul_pos (Nat.mul_pos hℓ h2m_pos) hX
  have hd_pos : 0 < s * q + 1 := by omega
  have h_div_mod := Nat.div_add_mod (Y - 1) (s * q + 1)
  have h_mod_lt : (Y - 1) % (s * q + 1) < s * q + 1 := Nat.mod_lt (Y - 1) hd_pos
  have hY_le : Y ≤ (s * q + 1) * q_plus := by
    have : (s * q + 1) * ((Y - 1) / (s * q + 1)) + (s * q + 1) = (s * q + 1) * q_plus := by
      dsimp [q_plus]
      ring
    omega
  have h_sq_le : s * q + 1 ≤ (ℓ + 2) * 2 ^ m * q := by
    have h1 : s * q ≤ (ℓ + 1) * 2 ^ m * q := Nat.mul_le_mul_right q hs.2
    have h2 : 1 ≤ 2 ^ m * q := Nat.mul_pos h2m_pos hq
    have h3 : (ℓ + 1) * 2 ^ m * q + 2 ^ m * q = (ℓ + 2) * 2 ^ m * q := by ring
    omega
  have h_mul1 : ℓ * X * 2 ^ m ≤ (ℓ + 2) * q_plus * q * 2 ^ m := by
    calc
      ℓ * X * 2 ^ m = Y := by dsimp [Y]; ring
      _ ≤ (s * q + 1) * q_plus := hY_le
      _ ≤ ((ℓ + 2) * 2 ^ m * q) * q_plus := Nat.mul_le_mul_right q_plus h_sq_le
      _ = (ℓ + 2) * q_plus * q * 2 ^ m := by ring
  have h_mul2 : ℓ * X ≤ (ℓ + 2) * q_plus * q :=
    Nat.le_of_mul_le_mul_right h_mul1 h2m_pos
  have h_q0 : (q₀ - 1) * q ≤ X := by
    dsimp [q₀]
    exact (Nat.div_mul_le_self (X - 1) q).trans (Nat.sub_le X 1)
  have h_mul3 : (ℓ * (q₀ - 1)) * q ≤ ((ℓ + 2) * q_plus) * q := by
    calc
      (ℓ * (q₀ - 1)) * q = ℓ * ((q₀ - 1) * q) := by ring
      _ ≤ ℓ * X := Nat.mul_le_mul_left ℓ h_q0
      _ ≤ (ℓ + 2) * q_plus * q := h_mul2
  have h_mul4 : ℓ * (q₀ - 1) ≤ (ℓ + 2) * q_plus :=
    Nat.le_of_mul_le_mul_right h_mul3 hq
  have h_sub_mul : (q₀ - q_plus) * ℓ ≤ 2 * q₀ + ℓ := by
    have h1 : (q₀ - q_plus) * ℓ + ℓ * q_plus = ℓ * q₀ := by
      have : (q₀ - q_plus) + q_plus = q₀ := Nat.sub_add_cancel hq_plus_le
      calc
        (q₀ - q_plus) * ℓ + ℓ * q_plus = ℓ * ((q₀ - q_plus) + q_plus) := by ring
        _ = ℓ * q₀ := by rw [this]
    have h2 : (ℓ + 2) * q_plus = ℓ * q_plus + 2 * q_plus := by ring
    have h3 : 2 * q_plus ≤ 2 * q₀ := Nat.mul_le_mul_left 2 hq_plus_le
    have h4 : ℓ * (q₀ - 1) + ℓ = ℓ * q₀ := by
      have : q₀ - 1 + 1 = q₀ := Nat.sub_add_cancel (Nat.le_add_left 1 _)
      calc
        ℓ * (q₀ - 1) + ℓ = ℓ * (q₀ - 1 + 1) := by ring
        _ = ℓ * q₀ := by rw [this]
    omega
  have h_div : (q₀ - q_plus) ≤ (2 * q₀ + ℓ) / ℓ :=
    (Nat.le_div_iff_mul_le hℓ).mpr h_sub_mul
  rwa [Nat.add_div_right (2 * q₀) hℓ] at h_div

/-- Pointwise bound `|bandInd a b m * (smoothInd a n₁ - smoothInd a n₂)| ≤ 1`. -/
lemma abs_bandInd_mul_smoothInd_sub_le_one (a b : ℝ) (m n₁ n₂ : ℕ) :
    |bandInd a b m * (smoothInd a n₁ - smoothInd a n₂)| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg (bandInd_nonneg a b m)]
  have h_sub : |smoothInd a n₁ - smoothInd a n₂| ≤ 1 := by
    have h1 := smoothInd_nonneg a n₁
    have h2 := smoothInd_le_one a n₁
    have h3 := smoothInd_nonneg a n₂
    have h4 := smoothInd_le_one a n₂
    rw [abs_le]
    constructor <;> linarith
  exact (mul_le_of_le_one_right (bandInd_nonneg a b m) h_sub).trans (bandInd_le_one a b m)

/-- Scale-locked divisor sum approximation for `d_+ = s * q + 1` at `Y = ℓ * 2 ^ m * X`:
for `s ∈ Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m)` with `s * q + 1 ≤ a`, the divisor-restricted sum
over `y ∈ Ico 1 (ℓ * 2 ^ m * X)` differs from the quotient sum over `m ∈ Ico 1 ((X - 1) / q + 1)`
by at most `(2 * ((X - 1) / q + 1)) / ℓ + 1`. -/
theorem abs_sum_filter_dvd_add_one_sub_le {a b : ℝ} (hab : a ≤ b)
    {ℓ m X q s : ℕ} (hℓ : 1 ≤ ℓ) (hX : 1 ≤ X) (hq : 1 ≤ q)
    (hs : s ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m))
    (ha : ((s * q + 1 : ℕ) : ℝ) ≤ a) :
    |(∑ y ∈ (Finset.Ico 1 (ℓ * 2 ^ m * X)).filter (fun y => (s * q + 1) ∣ y),
        bandInd a b y * (smoothInd a (q * (y - s) - 1) - smoothInd a (q * (y + s) + 1))) -
      (∑ m ∈ Finset.Ico 1 ((X - 1) / q + 1),
        bandInd a b m * (smoothInd a (q * m - 1) - smoothInd a (q * m + 1)))| ≤
      (((2 * ((X - 1) / q + 1)) / ℓ + 1 : ℕ) : ℝ) := by
  have hs_mem := Finset.mem_Ioc.mp hs
  have hY : 1 ≤ ℓ * 2 ^ m * X := Nat.mul_pos (Nat.mul_pos hℓ (Nat.two_pow_pos m)) hX
  rw [sum_filter_dvd_add_one_eq hab hq hY ha]
  have hq_le := (quotient_scaleLock_le hℓ hX hq hs_mem.1).1
  have hq_sub := (quotient_scaleLock_sub_le hℓ hX hq hs).1
  set q₀ := (X - 1) / q + 1
  set q_plus := (ℓ * 2 ^ m * X - 1) / (s * q + 1) + 1
  have hq_plus_ge : 1 ≤ q_plus := Nat.le_add_left 1 _
  have h_split :
      ∑ m ∈ Finset.Ico 1 q₀,
        bandInd a b m * (smoothInd a (q * m - 1) - smoothInd a (q * m + 1)) =
      (∑ m ∈ Finset.Ico 1 q_plus,
        bandInd a b m * (smoothInd a (q * m - 1) - smoothInd a (q * m + 1))) +
      (∑ m ∈ Finset.Ico q_plus q₀,
        bandInd a b m * (smoothInd a (q * m - 1) - smoothInd a (q * m + 1))) :=
    (Finset.sum_Ico_consecutive _ hq_plus_ge hq_le).symm
  have h_diff :
      (∑ m ∈ Finset.Ico 1 q_plus,
        bandInd a b m * (smoothInd a (q * m - 1) - smoothInd a (q * m + 1))) -
      (∑ m ∈ Finset.Ico 1 q₀,
        bandInd a b m * (smoothInd a (q * m - 1) - smoothInd a (q * m + 1))) =
      -(∑ m ∈ Finset.Ico q_plus q₀,
        bandInd a b m * (smoothInd a (q * m - 1) - smoothInd a (q * m + 1))) := by
    rw [h_split]
    ring
  rw [h_diff, abs_neg]
  calc
    |∑ m ∈ Finset.Ico q_plus q₀,
        bandInd a b m * (smoothInd a (q * m - 1) - smoothInd a (q * m + 1))| ≤
      ∑ m ∈ Finset.Ico q_plus q₀,
        |bandInd a b m * (smoothInd a (q * m - 1) - smoothInd a (q * m + 1))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ Finset.Ico q_plus q₀, (1 : ℝ) :=
      Finset.sum_le_sum fun m _ => abs_bandInd_mul_smoothInd_sub_le_one a b m _ _
    _ = ((q₀ - q_plus : ℕ) : ℝ) := by simp
    _ ≤ (((2 * q₀) / ℓ + 1 : ℕ) : ℝ) := by exact_mod_cast hq_sub

/-- Scale-locked divisor sum approximation for `d_- = s * q - 1` at `Y = ℓ * 2 ^ m * X`:
for `s ∈ Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m)` with `2 ≤ q` and `s * q - 1 ≤ a`, the divisor-restricted
sum over `y ∈ Ico 1 (ℓ * 2 ^ m * X)` differs from the quotient sum over `m ∈ Ico 1 ((X - 1) / q + 1)`
by at most `(2 * ((X - 1) / q + 1)) / ℓ + 1`. -/
theorem abs_sum_filter_dvd_sub_one_sub_le {a b : ℝ} (hab : a ≤ b)
    {ℓ m X q s : ℕ} (hℓ : 1 ≤ ℓ) (hX : 1 ≤ X) (hq : 2 ≤ q)
    (hs : s ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m))
    (ha : ((s * q - 1 : ℕ) : ℝ) ≤ a) :
    |(∑ y ∈ (Finset.Ico 1 (ℓ * 2 ^ m * X)).filter (fun y => (s * q - 1) ∣ y),
        bandInd a b y * (smoothInd a (q * (y - s) + 1) - smoothInd a (q * (y + s) - 1))) -
      (∑ m ∈ Finset.Ico 1 ((X - 1) / q + 1),
        bandInd a b m * (smoothInd a (q * m - 1) - smoothInd a (q * m + 1)))| ≤
      (((2 * ((X - 1) / q + 1)) / ℓ + 1 : ℕ) : ℝ) := by
  have hs_mem := Finset.mem_Ioc.mp hs
  have hs1 : 1 ≤ s := by
    have : 1 ≤ ℓ * 2 ^ m := Nat.mul_pos hℓ (Nat.two_pow_pos m)
    omega
  have hY : 1 ≤ ℓ * 2 ^ m * X := Nat.mul_pos (Nat.mul_pos hℓ (Nat.two_pow_pos m)) hX
  rw [sum_filter_dvd_sub_one_eq hab hq hs1 hY ha]
  have hq1 : 1 ≤ q := by omega
  have hq_le := (quotient_scaleLock_le hℓ hX hq1 hs_mem.1).2
  have hq_sub := (quotient_scaleLock_sub_le hℓ hX hq1 hs).2
  set q₀ := (X - 1) / q + 1
  set q_minus := (ℓ * 2 ^ m * X - 1) / (s * q - 1) + 1
  have hq_minus_ge : 1 ≤ q_minus := Nat.le_add_left 1 _
  have h_split :
      ∑ m ∈ Finset.Ico 1 q₀,
        bandInd a b m * (smoothInd a (q * m - 1) - smoothInd a (q * m + 1)) =
      (∑ m ∈ Finset.Ico 1 q_minus,
        bandInd a b m * (smoothInd a (q * m - 1) - smoothInd a (q * m + 1))) +
      (∑ m ∈ Finset.Ico q_minus q₀,
        bandInd a b m * (smoothInd a (q * m - 1) - smoothInd a (q * m + 1))) :=
    (Finset.sum_Ico_consecutive _ hq_minus_ge hq_le).symm
  have h_diff :
      (∑ m ∈ Finset.Ico 1 q_minus,
        bandInd a b m * (smoothInd a (q * m - 1) - smoothInd a (q * m + 1))) -
      (∑ m ∈ Finset.Ico 1 q₀,
        bandInd a b m * (smoothInd a (q * m - 1) - smoothInd a (q * m + 1))) =
      -(∑ m ∈ Finset.Ico q_minus q₀,
        bandInd a b m * (smoothInd a (q * m - 1) - smoothInd a (q * m + 1))) := by
    rw [h_split]
    ring
  rw [h_diff, abs_neg]
  calc
    |∑ m ∈ Finset.Ico q_minus q₀,
        bandInd a b m * (smoothInd a (q * m - 1) - smoothInd a (q * m + 1))| ≤
      ∑ m ∈ Finset.Ico q_minus q₀,
        |bandInd a b m * (smoothInd a (q * m - 1) - smoothInd a (q * m + 1))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ Finset.Ico q_minus q₀, (1 : ℝ) :=
      Finset.sum_le_sum fun m _ => abs_bandInd_mul_smoothInd_sub_le_one a b m _ _
    _ = ((q₀ - q_minus : ℕ) : ℝ) := by simp
    _ ≤ (((2 * q₀) / ℓ + 1 : ℕ) : ℝ) := by exact_mod_cast hq_sub

/-- Combined scale-locked divisor sum approximation for `d_+ = s * q + 1` and `d_- = s * q - 1`
at `Y = ℓ * 2 ^ m * X`: for `s ∈ Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m)` with `2 ≤ q` and `s * q + 1 ≤ a`,
the average of the `(s * q + 1)`-divisor-restricted and `(s * q - 1)`-divisor-restricted sums over
`y ∈ Ico 1 (ℓ * 2 ^ m * X)` differs from the quotient sum over `m ∈ Ico 1 ((X - 1) / q + 1)`
by at most `(2 * ((X - 1) / q + 1)) / ℓ + 1`. -/
theorem abs_avg_filter_dvd_add_sub_one_sub_le {a b : ℝ} (hab : a ≤ b)
    {ℓ m X q s : ℕ} (hℓ : 1 ≤ ℓ) (hX : 1 ≤ X) (hq : 2 ≤ q)
    (hs : s ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m))
    (ha : ((s * q + 1 : ℕ) : ℝ) ≤ a) :
    |((∑ y ∈ (Finset.Ico 1 (ℓ * 2 ^ m * X)).filter (fun y => (s * q + 1) ∣ y),
          bandInd a b y * (smoothInd a (q * (y - s) - 1) - smoothInd a (q * (y + s) + 1))) +
       (∑ y ∈ (Finset.Ico 1 (ℓ * 2 ^ m * X)).filter (fun y => (s * q - 1) ∣ y),
          bandInd a b y * (smoothInd a (q * (y - s) + 1) - smoothInd a (q * (y + s) - 1)))) / 2 -
      (∑ m ∈ Finset.Ico 1 ((X - 1) / q + 1),
        bandInd a b m * (smoothInd a (q * m - 1) - smoothInd a (q * m + 1)))| ≤
      (((2 * ((X - 1) / q + 1)) / ℓ + 1 : ℕ) : ℝ) := by
  have hq1 : 1 ≤ q := by omega
  have ha_minus : ((s * q - 1 : ℕ) : ℝ) ≤ a := by
    refine le_trans ?_ ha
    exact_mod_cast (Nat.sub_le (s * q) 1).trans (Nat.le_succ (s * q))
  have h_plus := abs_sum_filter_dvd_add_one_sub_le hab hℓ hX hq1 hs ha
  have h_minus := abs_sum_filter_dvd_sub_one_sub_le hab hℓ hX hq hs ha_minus
  set S_plus := ∑ y ∈ (Finset.Ico 1 (ℓ * 2 ^ m * X)).filter (fun y => (s * q + 1) ∣ y),
    bandInd a b y * (smoothInd a (q * (y - s) - 1) - smoothInd a (q * (y + s) + 1))
  set S_minus := ∑ y ∈ (Finset.Ico 1 (ℓ * 2 ^ m * X)).filter (fun y => (s * q - 1) ∣ y),
    bandInd a b y * (smoothInd a (q * (y - s) + 1) - smoothInd a (q * (y + s) - 1))
  set Q := ∑ m ∈ Finset.Ico 1 ((X - 1) / q + 1),
    bandInd a b m * (smoothInd a (q * m - 1) - smoothInd a (q * m + 1))
  have h_eq : (S_plus + S_minus) / 2 - Q = ((S_plus - Q) + (S_minus - Q)) / 2 := by ring
  rw [h_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h_tri := abs_add_le (S_plus - Q) (S_minus - Q)
  linarith

/-- Symmetrized modulus-`q` band correlation summand at shift `s` and center `y`:
`bandInd a b y * (smoothIndModAvg a q (y - s) - smoothIndModAvg a q (y + s))`. -/
noncomputable def modSymmCorrTerm (a b : ℝ) (q s y : ℕ) : ℝ :=
  bandInd a b y * (smoothIndModAvg a q (y - s) - smoothIndModAvg a q (y + s))

/-- For all `s < y`, `modSymmCorrTerm a b q s y` is the exact average of the `(s * q + 1)`
and `(s * q - 1)` quotient-coordinate summands. -/
theorem modSymmCorrTerm_eq_avg (a b : ℝ) {q s y : ℕ} (hsy : s < y) :
    modSymmCorrTerm a b q s y =
      (bandInd a b y * (smoothInd a (q * (y - s) - 1) - smoothInd a (q * (y + s) + 1)) +
       bandInd a b y * (smoothInd a (q * (y - s) + 1) - smoothInd a (q * (y + s) - 1))) / 2 := by
  unfold modSymmCorrTerm
  rw [← smoothIndModAvg_sub_eq hsy]
  ring

/-- Pointwise bound: `|modSymmCorrTerm a b q s y| ≤ bandInd a b y`. -/
lemma abs_modSymmCorrTerm_le_bandInd (a b : ℝ) (q s y : ℕ) :
    |modSymmCorrTerm a b q s y| ≤ bandInd a b y := by
  unfold modSymmCorrTerm
  rw [abs_mul, abs_of_nonneg (bandInd_nonneg a b y)]
  have h1 := smoothIndModAvg_nonneg a q (y - s)
  have h2 := smoothIndModAvg_le_one a q (y - s)
  have h3 := smoothIndModAvg_nonneg a q (y + s)
  have h4 := smoothIndModAvg_le_one a q (y + s)
  have h_sub : |smoothIndModAvg a q (y - s) - smoothIndModAvg a q (y + s)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  calc
    bandInd a b y * |smoothIndModAvg a q (y - s) - smoothIndModAvg a q (y + s)| ≤
        bandInd a b y * 1 :=
      mul_le_mul_of_nonneg_left h_sub (bandInd_nonneg a b y)
    _ = bandInd a b y := mul_one _

/-- Exact dyadic-average representation of the shift average of `modSymmCorrTerm`:
for `(ℓ + 1) * 2 ^ m ≤ y`, averaging `modSymmCorrTerm a b q s y` over
`s ∈ Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m)` equals
`bandInd a b y * (dyadicAvg (smoothIndModAvg a q) m (y - (ℓ + 1) * 2 ^ m) - dyadicAvg (smoothIndModAvg a q) m (y + ℓ * 2 ^ m + 1))`. -/
theorem avg_Ioc_modSymmCorrTerm_eq (a b : ℝ) (q : ℕ) {ℓ m y : ℕ} (hy : (ℓ + 1) * 2 ^ m ≤ y) :
    1 / (2 ^ m : ℝ) * ∑ s ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), modSymmCorrTerm a b q s y =
      bandInd a b y *
        (dyadicAvg (smoothIndModAvg a q) m (y - (ℓ + 1) * 2 ^ m) -
         dyadicAvg (smoothIndModAvg a q) m (y + ℓ * 2 ^ m + 1)) := by
  have h_sum :
      ∑ s ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), modSymmCorrTerm a b q s y =
        bandInd a b y *
          ((∑ s ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), smoothIndModAvg a q (y - s)) -
           (∑ s ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), smoothIndModAvg a q (y + s))) := by
    unfold modSymmCorrTerm
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [h_sum, ← mul_left_comm, mul_sub, avg_Ioc_sub_eq_dyadicAvg (smoothIndModAvg a q) hy,
    avg_Ioc_add_eq_dyadicAvg (smoothIndModAvg a q) ℓ m y]

/-- For `(ℓ + 1) * 2 ^ m ≤ y`, the shift average of `modSymmCorrTerm a b q s y` over
`s ∈ Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m)` differs from
`bandInd a b y * ∑ j ∈ range (2 * ℓ + 1), dyadicDiff (smoothIndModAvg a q) m (y - (ℓ + 1) * 2 ^ m + j * 2 ^ m)`
by at most `bandInd a b y / 2 ^ m`. -/
lemma abs_avg_Ioc_modSymmCorrTerm_sub_sum_dyadicDiff_le (a b : ℝ) (q : ℕ) {ℓ m y : ℕ}
    (hy : (ℓ + 1) * 2 ^ m ≤ y) :
    |(1 / (2 ^ m : ℝ) * ∑ s ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), modSymmCorrTerm a b q s y) -
      bandInd a b y *
        ∑ j ∈ Finset.range (2 * ℓ + 1),
          dyadicDiff (smoothIndModAvg a q) m (y - (ℓ + 1) * 2 ^ m + j * 2 ^ m)| ≤
      bandInd a b y / (2 ^ m : ℝ) := by
  rw [avg_Ioc_modSymmCorrTerm_eq a b q hy]
  have h_tel := dyadicAvg_sub_dyadicAvg_add_mul (smoothIndModAvg a q) m
    (y - (ℓ + 1) * 2 ^ m) (2 * ℓ + 1)
  have h_idx : y - (ℓ + 1) * 2 ^ m + (2 * ℓ + 1) * 2 ^ m = y + ℓ * 2 ^ m := by
    have : (2 * ℓ + 1) * 2 ^ m = (ℓ + 1) * 2 ^ m + ℓ * 2 ^ m := by ring
    omega
  rw [h_idx] at h_tel
  have h_diff :
      bandInd a b y *
        (dyadicAvg (smoothIndModAvg a q) m (y - (ℓ + 1) * 2 ^ m) -
         dyadicAvg (smoothIndModAvg a q) m (y + ℓ * 2 ^ m + 1)) -
      bandInd a b y *
        ∑ j ∈ Finset.range (2 * ℓ + 1),
          dyadicDiff (smoothIndModAvg a q) m (y - (ℓ + 1) * 2 ^ m + j * 2 ^ m) =
      -(bandInd a b y *
        (dyadicAvg (smoothIndModAvg a q) m (y + ℓ * 2 ^ m + 1) -
         dyadicAvg (smoothIndModAvg a q) m (y + ℓ * 2 ^ m))) := by
    rw [← h_tel]
    ring
  rw [h_diff, abs_neg, abs_mul, abs_of_nonneg (bandInd_nonneg a b y), dyadicAvg_add_one_sub]
  have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  rw [abs_div, abs_of_pos h2m_pos]
  have h_sub :
      |smoothIndModAvg a q (y + ℓ * 2 ^ m + 2 ^ m) - smoothIndModAvg a q (y + ℓ * 2 ^ m)| ≤ 1 := by
    have h1 := smoothIndModAvg_nonneg a q (y + ℓ * 2 ^ m + 2 ^ m)
    have h2 := smoothIndModAvg_le_one a q (y + ℓ * 2 ^ m + 2 ^ m)
    have h3 := smoothIndModAvg_nonneg a q (y + ℓ * 2 ^ m)
    have h4 := smoothIndModAvg_le_one a q (y + ℓ * 2 ^ m)
    rw [abs_le]
    constructor <;> linarith
  calc
    bandInd a b y *
        (|smoothIndModAvg a q (y + ℓ * 2 ^ m + 2 ^ m) - smoothIndModAvg a q (y + ℓ * 2 ^ m)| /
          (2 ^ m : ℝ)) ≤
        bandInd a b y * (1 / (2 ^ m : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (bandInd_nonneg a b y)
      exact div_le_div_of_nonneg_right h_sub (le_of_lt h2m_pos)
    _ = bandInd a b y / (2 ^ m : ℝ) := mul_one_div _ _

/-- Spatial sum bound for the shift average of `modSymmCorrTerm`:
the sum over `y ∈ Ico 1 Y` of the shift average over `s ∈ Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m)`
is bounded by the sum over `j < 2 * ℓ + 1` of the `dyadicDiff (smoothIndModAvg a q)` inner products
with `bandInd a b`, plus `((ℓ + 1) * 2 ^ m : ℝ) + (∑ y ∈ Ico 1 Y, bandInd a b y) / 2 ^ m`. -/
theorem abs_sum_Ico_avg_Ioc_modSymmCorrTerm_le (a b : ℝ) (q ℓ m Y : ℕ) :
    |∑ y ∈ Finset.Ico 1 Y,
        1 / (2 ^ m : ℝ) * ∑ s ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), modSymmCorrTerm a b q s y| ≤
      (∑ j ∈ Finset.range (2 * ℓ + 1),
        |∑ y ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y,
          bandInd a b y *
            dyadicDiff (smoothIndModAvg a q) m (y - (ℓ + 1) * 2 ^ m + j * 2 ^ m)|) +
      ((ℓ + 1) * 2 ^ m : ℝ) +
      (∑ y ∈ Finset.Ico 1 Y, bandInd a b y) / (2 ^ m : ℝ) := by
  set F : ℕ → ℝ := fun y =>
    1 / (2 ^ m : ℝ) * ∑ s ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), modSymmCorrTerm a b q s y
  have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hF_le : ∀ y, |F y| ≤ bandInd a b y := by
    intro y
    dsimp [F]
    rw [abs_mul, abs_of_pos (by positivity)]
    have h_sum :
        |∑ s ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), modSymmCorrTerm a b q s y| ≤
          (2 ^ m : ℝ) * bandInd a b y := by
      calc
        |∑ s ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), modSymmCorrTerm a b q s y| ≤
            ∑ s ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), |modSymmCorrTerm a b q s y| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _s ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), bandInd a b y :=
          Finset.sum_le_sum fun s _ => abs_modSymmCorrTerm_le_bandInd a b q s y
        _ = (2 ^ m : ℝ) * bandInd a b y := by
          have h_card : ((ℓ + 1) * 2 ^ m - ℓ * 2 ^ m : ℕ) = 2 ^ m := by
            have h_add : (ℓ + 1) * 2 ^ m = ℓ * 2 ^ m + 2 ^ m := by ring
            rw [h_add, Nat.add_sub_cancel_left]
          simp [h_card]
    calc
      1 / (2 ^ m : ℝ) * |∑ s ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), modSymmCorrTerm a b q s y| ≤
          1 / (2 ^ m : ℝ) * ((2 ^ m : ℝ) * bandInd a b y) :=
        mul_le_mul_of_nonneg_left h_sum (by positivity)
      _ = bandInd a b y := by
        rw [← mul_assoc, one_div_mul_cancel (ne_of_gt h2m_pos), one_mul]
  by_cases hY : (ℓ + 1) * 2 ^ m + 1 ≤ Y
  · have h1_le : 1 ≤ (ℓ + 1) * 2 ^ m + 1 := Nat.le_add_left 1 _
    have h_split :
        ∑ y ∈ Finset.Ico 1 Y, F y =
          (∑ y ∈ Finset.Ico 1 ((ℓ + 1) * 2 ^ m + 1), F y) +
          (∑ y ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y, F y) :=
      (Finset.sum_Ico_consecutive F h1_le hY).symm
    have h_low :
        |∑ y ∈ Finset.Ico 1 ((ℓ + 1) * 2 ^ m + 1), F y| ≤ ((ℓ + 1) * 2 ^ m : ℝ) := by
      calc
        |∑ y ∈ Finset.Ico 1 ((ℓ + 1) * 2 ^ m + 1), F y| ≤
            ∑ y ∈ Finset.Ico 1 ((ℓ + 1) * 2 ^ m + 1), |F y| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _y ∈ Finset.Ico 1 ((ℓ + 1) * 2 ^ m + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun y _ => (hF_le y).trans (bandInd_le_one a b y)
        _ = ((ℓ + 1) * 2 ^ m : ℝ) := by simp
    set G : ℕ → ℝ := fun y =>
      bandInd a b y *
        ∑ j ∈ Finset.range (2 * ℓ + 1),
          dyadicDiff (smoothIndModAvg a q) m (y - (ℓ + 1) * 2 ^ m + j * 2 ^ m)
    have h_high_diff :
        |(∑ y ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y, F y) -
          (∑ y ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y, G y)| ≤
          (∑ y ∈ Finset.Ico 1 Y, bandInd a b y) / (2 ^ m : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      calc
        |∑ y ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y, (F y - G y)| ≤
            ∑ y ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y, |F y - G y| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ y ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y, bandInd a b y / (2 ^ m : ℝ) := by
          refine Finset.sum_le_sum fun y hy => ?_
          rw [Finset.mem_Ico] at hy
          exact abs_avg_Ioc_modSymmCorrTerm_sub_sum_dyadicDiff_le a b q (by omega)
        _ = (∑ y ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y, bandInd a b y) / (2 ^ m : ℝ) :=
          (Finset.sum_div _ _ _).symm
        _ ≤ (∑ y ∈ Finset.Ico 1 Y, bandInd a b y) / (2 ^ m : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt h2m_pos)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => bandInd_nonneg a b y)
          intro y hy
          rw [Finset.mem_Ico] at hy ⊢
          exact ⟨le_trans h1_le hy.1, hy.2⟩
    have h_G_bound :
        |∑ y ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y, G y| ≤
          ∑ j ∈ Finset.range (2 * ℓ + 1),
            |∑ y ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y,
              bandInd a b y *
                dyadicDiff (smoothIndModAvg a q) m (y - (ℓ + 1) * 2 ^ m + j * 2 ^ m)| := by
      have h_swap :
          ∑ y ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y, G y =
            ∑ j ∈ Finset.range (2 * ℓ + 1),
              ∑ y ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y,
                bandInd a b y *
                  dyadicDiff (smoothIndModAvg a q) m (y - (ℓ + 1) * 2 ^ m + j * 2 ^ m) := by
        dsimp [G]
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      rw [h_swap]
      exact Finset.abs_sum_le_sum_abs _ _
    have h_tri :
        |∑ y ∈ Finset.Ico 1 Y, F y| ≤
          |∑ y ∈ Finset.Ico 1 ((ℓ + 1) * 2 ^ m + 1), F y| +
          |(∑ y ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y, F y) -
            (∑ y ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y, G y)| +
          |∑ y ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y, G y| := by
      rw [h_split]
      have h1 := abs_add_le (∑ y ∈ Finset.Ico 1 ((ℓ + 1) * 2 ^ m + 1), F y)
        (∑ y ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y, F y)
      have h2 := abs_sub_le (∑ y ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y, F y)
        (∑ y ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y, G y) 0
      simp only [sub_zero] at h2
      linarith
    linarith
  · have h_low :
        |∑ y ∈ Finset.Ico 1 Y, F y| ≤ ((ℓ + 1) * 2 ^ m : ℝ) := by
      calc
        |∑ y ∈ Finset.Ico 1 Y, F y| ≤ ∑ y ∈ Finset.Ico 1 Y, |F y| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _y ∈ Finset.Ico 1 Y, (1 : ℝ) :=
          Finset.sum_le_sum fun y _ => (hF_le y).trans (bandInd_le_one a b y)
        _ = ((Y - 1 : ℕ) : ℝ) := by simp
        _ ≤ ((ℓ + 1) * 2 ^ m : ℝ) := by
          have : Y - 1 ≤ (ℓ + 1) * 2 ^ m := by omega
          exact_mod_cast this
    have h_nonneg1 :
        0 ≤ ∑ j ∈ Finset.range (2 * ℓ + 1),
          |∑ y ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y,
            bandInd a b y *
              dyadicDiff (smoothIndModAvg a q) m (y - (ℓ + 1) * 2 ^ m + j * 2 ^ m)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h_nonneg2 : 0 ≤ (∑ y ∈ Finset.Ico 1 Y, bandInd a b y) / (2 ^ m : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun y _ => bandInd_nonneg a b y) (le_of_lt h2m_pos)
    linarith

/-- Multi-scale Haar wavelet Cauchy-Schwarz bound for shifted `dyadicDiff (smoothIndModAvg a q)`
against `bandInd a b`: for any `m₀ ≤ M`, `1 ≤ Y`, and `j < 2 * ℓ + 1`, the squared sum over
`m ∈ Ico m₀ M` of the spatial inner products is bounded by
`(M - m₀) * (∑ y ∈ Ico 1 Y, bandInd a b y) * (4 * (Y + ℓ * 2 ^ M) + 2 * 2 ^ M)`. -/
theorem sq_sum_Ico_abs_sum_bandInd_mul_dyadicDiff_smoothIndModAvg_shift_le (a b : ℝ) (q ℓ m₀ M : ℕ)
    {Y : ℕ} (hY : 1 ≤ Y) {j : ℕ} (hj : j ∈ Finset.range (2 * ℓ + 1)) :
    (∑ m ∈ Finset.Ico m₀ M,
      |∑ y ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y,
        bandInd a b y *
          dyadicDiff (smoothIndModAvg a q) m (y - (ℓ + 1) * 2 ^ m + j * 2 ^ m)|) ^ 2 ≤
      ((M - m₀ : ℕ) : ℝ) * (∑ y ∈ Finset.Ico 1 Y, bandInd a b y) *
        (4 * ((Y + ℓ * 2 ^ M : ℕ) : ℝ) + 2 * (2 ^ M : ℝ)) := by
  set I : ℕ → ℝ := fun m =>
    |∑ y ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y,
      bandInd a b y *
        dyadicDiff (smoothIndModAvg a q) m (y - (ℓ + 1) * 2 ^ m + j * 2 ^ m)|
  have h_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico m₀ M) (fun _ => (1 : ℝ)) I
  simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at h_cs
  have h_term : ∀ m ∈ Finset.Ico m₀ M,
      I m ^ 2 ≤
        (∑ y ∈ Finset.Ico 1 Y, bandInd a b y) *
          (∑ k' ∈ Finset.Ico 1 (Y + ℓ * 2 ^ M), (dyadicDiff (smoothIndModAvg a q) m k') ^ 2) := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    dsimp [I]
    rw [sq_abs]
    have h_band_cs := sq_sum_bandInd_mul_le a b (Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y)
      (fun y => dyadicDiff (smoothIndModAvg a q) m (y - (ℓ + 1) * 2 ^ m + j * 2 ^ m))
    have h_sub1 :
        ∑ y ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y, bandInd a b y ≤
          ∑ y ∈ Finset.Ico 1 Y, bandInd a b y := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => bandInd_nonneg a b y)
      intro y hy
      rw [Finset.mem_Ico] at hy ⊢
      exact ⟨le_trans (Nat.le_add_left 1 _) hy.1, hy.2⟩
    have h_sub2 :
        ∑ y ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y,
          (dyadicDiff (smoothIndModAvg a q) m (y - (ℓ + 1) * 2 ^ m + j * 2 ^ m)) ^ 2 ≤
          ∑ k' ∈ Finset.Ico 1 (Y + ℓ * 2 ^ M), (dyadicDiff (smoothIndModAvg a q) m k') ^ 2 := by
      refine (sum_Ico_sq_dyadicDiff_shift_le (smoothIndModAvg a q) ℓ m Y hj).trans ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k' _ _ => sq_nonneg _)
      intro k' hk'
      rw [Finset.mem_Ico] at hk' ⊢
      have h_pow : 2 ^ m ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (le_of_lt hm.2)
      have h_mul : ℓ * 2 ^ m ≤ ℓ * 2 ^ M := Nat.mul_le_mul_left ℓ h_pow
      exact ⟨hk'.1, lt_of_lt_of_le hk'.2 (Nat.add_le_add_left h_mul Y)⟩
    exact h_band_cs.trans (mul_le_mul h_sub1 h_sub2
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun y _ => bandInd_nonneg a b y))
  have h_sum_I :
      ∑ m ∈ Finset.Ico m₀ M, I m ^ 2 ≤
        (∑ y ∈ Finset.Ico 1 Y, bandInd a b y) *
          (4 * ((Y + ℓ * 2 ^ M : ℕ) : ℝ) + 2 * (2 ^ M : ℝ)) := by
    calc
      ∑ m ∈ Finset.Ico m₀ M, I m ^ 2 ≤
          ∑ m ∈ Finset.Ico m₀ M,
            (∑ y ∈ Finset.Ico 1 Y, bandInd a b y) *
              (∑ k' ∈ Finset.Ico 1 (Y + ℓ * 2 ^ M), (dyadicDiff (smoothIndModAvg a q) m k') ^ 2) :=
        Finset.sum_le_sum h_term
      _ = (∑ y ∈ Finset.Ico 1 Y, bandInd a b y) *
            ∑ m ∈ Finset.Ico m₀ M,
              ∑ k' ∈ Finset.Ico 1 (Y + ℓ * 2 ^ M), (dyadicDiff (smoothIndModAvg a q) m k') ^ 2 :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ (∑ y ∈ Finset.Ico 1 Y, bandInd a b y) *
            ∑ m ∈ Finset.range M,
              ∑ k' ∈ Finset.Ico 1 (Y + ℓ * 2 ^ M), (dyadicDiff (smoothIndModAvg a q) m k') ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun y _ => bandInd_nonneg a b y)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun m _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        intro m hm
        rw [Finset.mem_Ico] at hm
        exact Finset.mem_range.mpr hm.2
      _ ≤ (∑ y ∈ Finset.Ico 1 Y, bandInd a b y) *
            (4 * ((Y + ℓ * 2 ^ M : ℕ) : ℝ) + 2 * (2 ^ M : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun y _ => bandInd_nonneg a b y)
        have hY' : 1 ≤ Y + ℓ * 2 ^ M := le_trans hY (Nat.le_add_right Y _)
        exact sum_dyadicDiff_smoothIndModAvg_sq_le a q M hY'
  calc
    (∑ m ∈ Finset.Ico m₀ M, I m) ^ 2 ≤ ((M - m₀ : ℕ) : ℝ) * ∑ m ∈ Finset.Ico m₀ M, I m ^ 2 := h_cs
    _ ≤ ((M - m₀ : ℕ) : ℝ) *
          ((∑ y ∈ Finset.Ico 1 Y, bandInd a b y) *
            (4 * ((Y + ℓ * 2 ^ M : ℕ) : ℝ) + 2 * (2 ^ M : ℝ))) :=
      mul_le_mul_of_nonneg_left h_sum_I (Nat.cast_nonneg _)
    _ = ((M - m₀ : ℕ) : ℝ) * (∑ y ∈ Finset.Ico 1 Y, bandInd a b y) *
          (4 * ((Y + ℓ * 2 ^ M : ℕ) : ℝ) + 2 * (2 ^ M : ℝ)) := by ring

/-- Multi-scale bound for the scale-summed shift averages of `modSymmCorrTerm`:
for any `m₀ ≤ M` and `1 ≤ Y`, the sum over `m ∈ Ico m₀ M` of
`|∑_{y ∈ Ico 1 Y} 1 / 2 ^ m * ∑_{s ∈ Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m)} modSymmCorrTerm a b q s y|`
is at most
`(2 * ℓ + 1) * √((M - m₀) * (∑ y ∈ Ico 1 Y, bandInd a b y) * (4 * (Y + ℓ * 2 ^ M) + 2 * 2 ^ M)) + (ℓ + 1) * 2 ^ M + (M - m₀) * (∑ y ∈ Ico 1 Y, bandInd a b y) / 2 ^ m₀`. -/
theorem sum_Ico_abs_sum_Ico_avg_Ioc_modSymmCorrTerm_le (a b : ℝ) (q ℓ m₀ M : ℕ)
    {Y : ℕ} (hY : 1 ≤ Y) :
    ∑ m ∈ Finset.Ico m₀ M,
      |∑ y ∈ Finset.Ico 1 Y,
        1 / (2 ^ m : ℝ) * ∑ s ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), modSymmCorrTerm a b q s y| ≤
      ((2 * ℓ + 1 : ℕ) : ℝ) *
        Real.sqrt (((M - m₀ : ℕ) : ℝ) * (∑ y ∈ Finset.Ico 1 Y, bandInd a b y) *
          (4 * ((Y + ℓ * 2 ^ M : ℕ) : ℝ) + 2 * (2 ^ M : ℝ))) +
      ((ℓ + 1 : ℕ) : ℝ) * (2 ^ M : ℝ) +
      ((M - m₀ : ℕ) : ℝ) * (∑ y ∈ Finset.Ico 1 Y, bandInd a b y) / (2 ^ m₀ : ℝ) := by
  set B : ℝ := ∑ y ∈ Finset.Ico 1 Y, bandInd a b y
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun y _ => bandInd_nonneg a b y
  have h_step1 :
      ∑ m ∈ Finset.Ico m₀ M,
        |∑ y ∈ Finset.Ico 1 Y,
          1 / (2 ^ m : ℝ) * ∑ s ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), modSymmCorrTerm a b q s y| ≤
      (∑ j ∈ Finset.range (2 * ℓ + 1),
        ∑ m ∈ Finset.Ico m₀ M,
          |∑ y ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y,
            bandInd a b y *
              dyadicDiff (smoothIndModAvg a q) m (y - (ℓ + 1) * 2 ^ m + j * 2 ^ m)|) +
      (∑ m ∈ Finset.Ico m₀ M, ((ℓ + 1) * 2 ^ m : ℝ)) +
      (∑ m ∈ Finset.Ico m₀ M, B / (2 ^ m : ℝ)) := by
    calc
      ∑ m ∈ Finset.Ico m₀ M,
          |∑ y ∈ Finset.Ico 1 Y,
            1 / (2 ^ m : ℝ) * ∑ s ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), modSymmCorrTerm a b q s y| ≤
          ∑ m ∈ Finset.Ico m₀ M,
            ((∑ j ∈ Finset.range (2 * ℓ + 1),
              |∑ y ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y,
                bandInd a b y *
                  dyadicDiff (smoothIndModAvg a q) m (y - (ℓ + 1) * 2 ^ m + j * 2 ^ m)|) +
             ((ℓ + 1) * 2 ^ m : ℝ) +
             B / (2 ^ m : ℝ)) :=
        Finset.sum_le_sum fun m _ => abs_sum_Ico_avg_Ioc_modSymmCorrTerm_le a b q ℓ m Y
      _ = (∑ j ∈ Finset.range (2 * ℓ + 1),
            ∑ m ∈ Finset.Ico m₀ M,
              |∑ y ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y,
                bandInd a b y *
                  dyadicDiff (smoothIndModAvg a q) m (y - (ℓ + 1) * 2 ^ m + j * 2 ^ m)|) +
          (∑ m ∈ Finset.Ico m₀ M, ((ℓ + 1) * 2 ^ m : ℝ)) +
          (∑ m ∈ Finset.Ico m₀ M, B / (2 ^ m : ℝ)) := by
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm]
  have h_j : ∀ j ∈ Finset.range (2 * ℓ + 1),
      ∑ m ∈ Finset.Ico m₀ M,
        |∑ y ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y,
          bandInd a b y *
            dyadicDiff (smoothIndModAvg a q) m (y - (ℓ + 1) * 2 ^ m + j * 2 ^ m)| ≤
        Real.sqrt (((M - m₀ : ℕ) : ℝ) * B *
          (4 * ((Y + ℓ * 2 ^ M : ℕ) : ℝ) + 2 * (2 ^ M : ℝ))) := by
    intro j hj
    have h_sq := sq_sum_Ico_abs_sum_bandInd_mul_dyadicDiff_smoothIndModAvg_shift_le a b q ℓ m₀ M hY hj
    have h_nonneg : 0 ≤ ∑ m ∈ Finset.Ico m₀ M,
        |∑ y ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y,
          bandInd a b y *
            dyadicDiff (smoothIndModAvg a q) m (y - (ℓ + 1) * 2 ^ m + j * 2 ^ m)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [← Real.sqrt_sq h_nonneg]
    exact Real.sqrt_le_sqrt h_sq
  have h_term1 :
      ∑ j ∈ Finset.range (2 * ℓ + 1),
        ∑ m ∈ Finset.Ico m₀ M,
          |∑ y ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y,
            bandInd a b y *
              dyadicDiff (smoothIndModAvg a q) m (y - (ℓ + 1) * 2 ^ m + j * 2 ^ m)| ≤
      ((2 * ℓ + 1 : ℕ) : ℝ) *
        Real.sqrt (((M - m₀ : ℕ) : ℝ) * B *
          (4 * ((Y + ℓ * 2 ^ M : ℕ) : ℝ) + 2 * (2 ^ M : ℝ))) := by
    calc
      ∑ j ∈ Finset.range (2 * ℓ + 1),
          ∑ m ∈ Finset.Ico m₀ M,
            |∑ y ∈ Finset.Ico ((ℓ + 1) * 2 ^ m + 1) Y,
              bandInd a b y *
                dyadicDiff (smoothIndModAvg a q) m (y - (ℓ + 1) * 2 ^ m + j * 2 ^ m)| ≤
          ∑ _j ∈ Finset.range (2 * ℓ + 1),
            Real.sqrt (((M - m₀ : ℕ) : ℝ) * B *
              (4 * ((Y + ℓ * 2 ^ M : ℕ) : ℝ) + 2 * (2 ^ M : ℝ))) :=
        Finset.sum_le_sum h_j
      _ = ((2 * ℓ + 1 : ℕ) : ℝ) *
            Real.sqrt (((M - m₀ : ℕ) : ℝ) * B *
              (4 * ((Y + ℓ * 2 ^ M : ℕ) : ℝ) + 2 * (2 ^ M : ℝ))) := by
        simp
  have h_term2 :
      ∑ m ∈ Finset.Ico m₀ M, ((ℓ + 1) * 2 ^ m : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) * (2 ^ M : ℝ) := by
    have h_eq :
        ∑ m ∈ Finset.Ico m₀ M, ((ℓ + 1) * 2 ^ m : ℝ) =
          ((ℓ + 1 : ℕ) : ℝ) * ∑ m ∈ Finset.Ico m₀ M, (2 ^ m : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by push_cast; ring
    rw [h_eq]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)).trans
      (sum_pow_two_le M)
    intro m hm
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2
  have h_term3 :
      ∑ m ∈ Finset.Ico m₀ M, B / (2 ^ m : ℝ) ≤ ((M - m₀ : ℕ) : ℝ) * B / (2 ^ m₀ : ℝ) := by
    calc
      ∑ m ∈ Finset.Ico m₀ M, B / (2 ^ m : ℝ) ≤
          ∑ _m ∈ Finset.Ico m₀ M, B / (2 ^ m₀ : ℝ) := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [Finset.mem_Ico] at hm
        have h_pow : (2 ^ m₀ : ℝ) ≤ (2 ^ m : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) hm.1
        exact div_le_div_of_nonneg_left hB_nonneg (by positivity) h_pow
      _ = ((M - m₀ : ℕ) : ℝ) * B / (2 ^ m₀ : ℝ) := by
        simp [mul_div_assoc]
  linarith

/-- Combined Turán-Kubilius and scale-locked `s * q ± 1` divisor-sum approximation for
`primeSum A * ∑_{k ∈ Ico 1 X} symmCorrTerm a b 1 k`:
for any set of primes `A` and any shift `s ∈ Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m)` with
`∀ q ∈ A, ((s * q + 1 : ℕ) : ℝ) ≤ a`, the prime-weighted shift-1 correlation sum differs from
the sum over `q ∈ A` of the averaged `(s * q + 1)` and `(s * q - 1)` divisor-filtered correlation
sums on `Ico 1 (ℓ * 2 ^ m * X)` by at most
`√(X * (X + 2 * |A|) * primeSum A) + ∑ q ∈ A, ((2 * ((X - 1) / q + 1)) / ℓ + 1)`. -/
theorem abs_primeSum_mul_sum_symmCorrTerm_one_sub_avg_filter_le {a b : ℝ} (hab : a ≤ b)
    {ℓ m X s : ℕ} (hℓ : 1 ≤ ℓ) (hX : 1 ≤ X)
    (hs : s ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m))
    {A : Finset ℕ} (hA_prime : ∀ q ∈ A, q.Prime)
    (hA_le : ∀ q ∈ A, ((s * q + 1 : ℕ) : ℝ) ≤ a) :
    |primeSum A * (∑ k ∈ Finset.Ico 1 X, symmCorrTerm a b 1 k) -
      ∑ q ∈ A,
        ((∑ y ∈ (Finset.Ico 1 (ℓ * 2 ^ m * X)).filter (fun y => (s * q + 1) ∣ y),
            bandInd a b y * (smoothInd a (q * (y - s) - 1) - smoothInd a (q * (y + s) + 1))) +
         (∑ y ∈ (Finset.Ico 1 (ℓ * 2 ^ m * X)).filter (fun y => (s * q - 1) ∣ y),
            bandInd a b y * (smoothInd a (q * (y - s) + 1) - smoothInd a (q * (y + s) - 1)))) / 2| ≤
      Real.sqrt ((X : ℝ) * ((X : ℝ) + 2 * (A.card : ℝ)) * primeSum A) +
      ∑ q ∈ A, (((2 * ((X - 1) / q + 1)) / ℓ + 1 : ℕ) : ℝ) := by
  have hs1 : 1 ≤ s := by
    have : 1 ≤ ℓ * 2 ^ m := Nat.mul_pos hℓ (Nat.two_pow_pos m)
    have hs_mem := Finset.mem_Ioc.mp hs
    omega
  have hA_q_le : ∀ q ∈ A, (q : ℝ) ≤ a := by
    intro q hq
    refine le_trans ?_ (hA_le q hq)
    have hq_le : q ≤ s * q + 1 :=
      (Nat.le_mul_of_pos_left q hs1).trans (Nat.le_succ (s * q))
    exact_mod_cast hq_le
  have h_tk := abs_primeSum_mul_sum_symmCorrTerm_sub_le hX hab hA_prime hA_q_le 1
  set P_sum := primeSum A * (∑ k ∈ Finset.Ico 1 X, symmCorrTerm a b 1 k)
  set Q_sum := ∑ q ∈ A, ∑ m' ∈ Finset.Ico 1 ((X - 1) / q + 1),
    bandInd a b m' * (smoothInd a (q * m' - 1) - smoothInd a (q * m' + 1))
  set F_sum := ∑ q ∈ A,
    ((∑ y ∈ (Finset.Ico 1 (ℓ * 2 ^ m * X)).filter (fun y => (s * q + 1) ∣ y),
        bandInd a b y * (smoothInd a (q * (y - s) - 1) - smoothInd a (q * (y + s) + 1))) +
     (∑ y ∈ (Finset.Ico 1 (ℓ * 2 ^ m * X)).filter (fun y => (s * q - 1) ∣ y),
        bandInd a b y * (smoothInd a (q * (y - s) + 1) - smoothInd a (q * (y + s) - 1)))) / 2
  have h_diff : P_sum - F_sum = (P_sum - Q_sum) - (F_sum - Q_sum) := by ring
  have h_F_sub_Q :
      |F_sum - Q_sum| ≤ ∑ q ∈ A, (((2 * ((X - 1) / q + 1)) / ℓ + 1 : ℕ) : ℝ) := by
    dsimp [F_sum, Q_sum]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
    exact abs_avg_filter_dvd_add_sub_one_sub_le hab hℓ hX (hA_prime q hq).two_le hs (hA_le q hq)
  have h_tri := abs_sub_le P_sum Q_sum F_sum
  rw [abs_sub_comm Q_sum F_sum] at h_tri
  linarith

/-- Shift-averaged scale-locked divisor sum approximation:
for `((ℓ + 1) * 2 ^ m : ℝ) ≤ a` (`a ≤ b`), `1 ≤ ℓ`, and `1 ≤ X`, averaging the
`d`-divisor-restricted sum of `symmCorrTerm a b (d * r) k` over `d ∈ Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m)`
at `Y = ℓ * 2 ^ m * X` differs from `∑_{q ∈ Ico 1 X} symmCorrTerm a b r q` by at most `X / ℓ`. -/
theorem abs_avg_Ioc_sum_filter_dvd_symmCorrTerm_sub_le {a b : ℝ} (hab : a ≤ b)
    {ℓ m X : ℕ} (hℓ : 1 ≤ ℓ) (hX : 1 ≤ X)
    (ha : (((ℓ + 1) * 2 ^ m : ℕ) : ℝ) ≤ a) (r : ℕ) :
    |(1 / (2 ^ m : ℝ) *
        ∑ d ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m),
          ∑ k ∈ (Finset.Ico 1 (ℓ * 2 ^ m * X)).filter (fun k => d ∣ k),
            symmCorrTerm a b (d * r) k) -
      (∑ q ∈ Finset.Ico 1 X, symmCorrTerm a b r q)| ≤ ((X / ℓ : ℕ) : ℝ) := by
  have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have h_card : ((Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m)).card : ℝ) = (2 ^ m : ℝ) := by
    have h_sub : (ℓ + 1) * 2 ^ m - ℓ * 2 ^ m = 2 ^ m := by
      have h_add : (ℓ + 1) * 2 ^ m = ℓ * 2 ^ m + 2 ^ m := by ring
      rw [h_add, Nat.add_sub_cancel_left]
    simp [h_sub]
  set Q := ∑ q ∈ Finset.Ico 1 X, symmCorrTerm a b r q
  set S : ℕ → ℝ := fun d =>
    ∑ k ∈ (Finset.Ico 1 (ℓ * 2 ^ m * X)).filter (fun k => d ∣ k),
      symmCorrTerm a b (d * r) k
  have h_rewrite :
      1 / (2 ^ m : ℝ) * (∑ d ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), S d) - Q =
        1 / (2 ^ m : ℝ) * ∑ d ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), (S d - Q) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, h_card, mul_sub]
    have : 1 / (2 ^ m : ℝ) * ((2 ^ m : ℝ) * Q) = Q := by
      rw [← mul_assoc, one_div_mul_cancel (ne_of_gt h2m_pos), one_mul]
    rw [this]
  rw [h_rewrite, abs_mul, abs_of_pos (by positivity)]
  have h_sum :
      |∑ d ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), (S d - Q)| ≤
        (2 ^ m : ℝ) * ((X / ℓ : ℕ) : ℝ) := by
    calc
      |∑ d ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), (S d - Q)| ≤
          ∑ d ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), |S d - Q| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), ((X / ℓ : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd_le : d ≤ (ℓ + 1) * 2 ^ m := (Finset.mem_Ioc.mp hd).2
        have hPd : (P d : ℝ) ≤ a := by
          refine le_trans ?_ ha
          exact_mod_cast (P_le_self d).trans hd_le
        exact abs_sum_filter_dvd_symmCorrTerm_sub_le hab hℓ hX hd hPd r
      _ = (2 ^ m : ℝ) * ((X / ℓ : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, h_card]
  calc
    1 / (2 ^ m : ℝ) * |∑ d ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), (S d - Q)| ≤
        1 / (2 ^ m : ℝ) * ((2 ^ m : ℝ) * ((X / ℓ : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left h_sum (by positivity)
    _ = ((X / ℓ : ℕ) : ℝ) := by
      rw [← mul_assoc, one_div_mul_cancel (ne_of_gt h2m_pos), one_mul]

/-- Shift-averaged combined Turán-Kubilius and scale-locked `s * q ± 1` divisor-sum approximation:
for any set of primes `A` with `∀ q ∈ A, (((ℓ + 1) * 2 ^ m * q + 1 : ℕ) : ℝ) ≤ a`,
averaging the `(s * q ± 1)` divisor-filtered correlation sums over `s ∈ Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m)`
approximates `primeSum A * ∑_{k ∈ Ico 1 X} symmCorrTerm a b 1 k` within
`√(X * (X + 2 * |A|) * primeSum A) + ∑ q ∈ A, ((2 * ((X - 1) / q + 1)) / ℓ + 1)`. -/
theorem abs_primeSum_mul_sum_symmCorrTerm_one_sub_avg_Ioc_avg_filter_le {a b : ℝ} (hab : a ≤ b)
    {ℓ m X : ℕ} (hℓ : 1 ≤ ℓ) (hX : 1 ≤ X)
    {A : Finset ℕ} (hA_prime : ∀ q ∈ A, q.Prime)
    (hA_le : ∀ q ∈ A, (((ℓ + 1) * 2 ^ m * q + 1 : ℕ) : ℝ) ≤ a) :
    |primeSum A * (∑ k ∈ Finset.Ico 1 X, symmCorrTerm a b 1 k) -
      1 / (2 ^ m : ℝ) *
        ∑ s ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m),
          ∑ q ∈ A,
            ((∑ y ∈ (Finset.Ico 1 (ℓ * 2 ^ m * X)).filter (fun y => (s * q + 1) ∣ y),
                bandInd a b y * (smoothInd a (q * (y - s) - 1) - smoothInd a (q * (y + s) + 1))) +
             (∑ y ∈ (Finset.Ico 1 (ℓ * 2 ^ m * X)).filter (fun y => (s * q - 1) ∣ y),
                bandInd a b y * (smoothInd a (q * (y - s) + 1) - smoothInd a (q * (y + s) - 1)))) / 2| ≤
      Real.sqrt ((X : ℝ) * ((X : ℝ) + 2 * (A.card : ℝ)) * primeSum A) +
      ∑ q ∈ A, (((2 * ((X - 1) / q + 1)) / ℓ + 1 : ℕ) : ℝ) := by
  have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have h_card : ((Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m)).card : ℝ) = (2 ^ m : ℝ) := by
    have h_sub : (ℓ + 1) * 2 ^ m - ℓ * 2 ^ m = 2 ^ m := by
      have h_add : (ℓ + 1) * 2 ^ m = ℓ * 2 ^ m + 2 ^ m := by ring
      rw [h_add, Nat.add_sub_cancel_left]
    simp [h_sub]
  set P_sum := primeSum A * (∑ k ∈ Finset.Ico 1 X, symmCorrTerm a b 1 k)
  set F : ℕ → ℝ := fun s =>
    ∑ q ∈ A,
      ((∑ y ∈ (Finset.Ico 1 (ℓ * 2 ^ m * X)).filter (fun y => (s * q + 1) ∣ y),
          bandInd a b y * (smoothInd a (q * (y - s) - 1) - smoothInd a (q * (y + s) + 1))) +
       (∑ y ∈ (Finset.Ico 1 (ℓ * 2 ^ m * X)).filter (fun y => (s * q - 1) ∣ y),
          bandInd a b y * (smoothInd a (q * (y - s) + 1) - smoothInd a (q * (y + s) - 1)))) / 2
  set E := Real.sqrt ((X : ℝ) * ((X : ℝ) + 2 * (A.card : ℝ)) * primeSum A) +
    ∑ q ∈ A, (((2 * ((X - 1) / q + 1)) / ℓ + 1 : ℕ) : ℝ)
  have h_rewrite :
      P_sum - 1 / (2 ^ m : ℝ) * (∑ s ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), F s) =
        1 / (2 ^ m : ℝ) * ∑ s ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), (P_sum - F s) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, h_card, mul_sub]
    have : 1 / (2 ^ m : ℝ) * ((2 ^ m : ℝ) * P_sum) = P_sum := by
      rw [← mul_assoc, one_div_mul_cancel (ne_of_gt h2m_pos), one_mul]
    rw [this]
  rw [h_rewrite, abs_mul, abs_of_pos (by positivity)]
  have h_sum :
      |∑ s ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), (P_sum - F s)| ≤ (2 ^ m : ℝ) * E := by
    calc
      |∑ s ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), (P_sum - F s)| ≤
          ∑ s ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), |P_sum - F s| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), E := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hs_le : s ≤ (ℓ + 1) * 2 ^ m := (Finset.mem_Ioc.mp hs).2
        have hA_s_le : ∀ q ∈ A, ((s * q + 1 : ℕ) : ℝ) ≤ a := by
          intro q hq
          refine le_trans ?_ (hA_le q hq)
          have : s * q + 1 ≤ (ℓ + 1) * 2 ^ m * q + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_right q hs_le) 1
          exact_mod_cast this
        exact abs_primeSum_mul_sum_symmCorrTerm_one_sub_avg_filter_le hab hℓ hX hs hA_prime hA_s_le
      _ = (2 ^ m : ℝ) * E := by
        rw [Finset.sum_const, nsmul_eq_mul, h_card]
  calc
    1 / (2 ^ m : ℝ) * |∑ s ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m), (P_sum - F s)| ≤
        1 / (2 ^ m : ℝ) * ((2 ^ m : ℝ) * E) :=
      mul_le_mul_of_nonneg_left h_sum (by positivity)
    _ = E := by
      rw [← mul_assoc, one_div_mul_cancel (ne_of_gt h2m_pos), one_mul]

/-- Constant-upper-limit scale identity: for `m ≤ M`,
`ℓ * 2 ^ m * (2 ^ (M - m) * X) = ℓ * 2 ^ M * X`. -/
lemma mul_two_pow_mul_two_pow_sub (ℓ X : ℕ) {m M : ℕ} (hmM : m ≤ M) :
    ℓ * 2 ^ m * (2 ^ (M - m) * X) = ℓ * 2 ^ M * X := by
  have h_pow : 2 ^ m * 2 ^ (M - m) = 2 ^ M := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hmM]
  calc
    ℓ * 2 ^ m * (2 ^ (M - m) * X) = ℓ * (2 ^ m * 2 ^ (M - m)) * X := by ring
    _ = ℓ * 2 ^ M * X := by rw [h_pow]

/-- Constant-scale (`Y = ℓ * 2 ^ M * X`) shift-averaged divisor sum approximation:
for `m ≤ M`, `((ℓ + 1) * 2 ^ m : ℝ) ≤ a` (`a ≤ b`), `1 ≤ ℓ`, and `1 ≤ X`, averaging the
`d`-divisor-restricted sum of `symmCorrTerm a b (d * r) k` on the fixed interval `Ico 1 (ℓ * 2 ^ M * X)`
over `d ∈ Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m)` differs from
`∑_{q ∈ Ico 1 (2 ^ (M - m) * X)} symmCorrTerm a b r q` by at most `(2 ^ (M - m) * X) / ℓ`. -/
theorem abs_avg_Ioc_sum_filter_dvd_symmCorrTerm_const_Y_sub_le {a b : ℝ} (hab : a ≤ b)
    {ℓ m M X : ℕ} (hmM : m ≤ M) (hℓ : 1 ≤ ℓ) (hX : 1 ≤ X)
    (ha : (((ℓ + 1) * 2 ^ m : ℕ) : ℝ) ≤ a) (r : ℕ) :
    |(1 / (2 ^ m : ℝ) *
        ∑ d ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m),
          ∑ k ∈ (Finset.Ico 1 (ℓ * 2 ^ M * X)).filter (fun k => d ∣ k),
            symmCorrTerm a b (d * r) k) -
      (∑ q ∈ Finset.Ico 1 (2 ^ (M - m) * X), symmCorrTerm a b r q)| ≤
      (((2 ^ (M - m) * X) / ℓ : ℕ) : ℝ) := by
  have hXm : 1 ≤ 2 ^ (M - m) * X := Nat.mul_pos (Nat.two_pow_pos (M - m)) hX
  have h := abs_avg_Ioc_sum_filter_dvd_symmCorrTerm_sub_le hab hℓ hXm ha r
  rwa [mul_two_pow_mul_two_pow_sub ℓ X hmM] at h

/-- Constant-scale (`Y = ℓ * 2 ^ M * X`) shift-averaged Turán-Kubilius and `s * q ± 1` divisor-sum
approximation across scales `X_m = 2 ^ (M - m) * X`:
for `m ≤ M` and `∀ q ∈ A, (((ℓ + 1) * 2 ^ m * q + 1 : ℕ) : ℝ) ≤ a`, the `(s * q ± 1)` divisor-filtered
sums on the fixed interval `Ico 1 (ℓ * 2 ^ M * X)` approximate
`primeSum A * ∑_{k ∈ Ico 1 (2 ^ (M - m) * X)} symmCorrTerm a b 1 k`. -/
theorem abs_primeSum_mul_sum_symmCorrTerm_one_sub_avg_Ioc_avg_filter_const_Y_le {a b : ℝ} (hab : a ≤ b)
    {ℓ m M X : ℕ} (hmM : m ≤ M) (hℓ : 1 ≤ ℓ) (hX : 1 ≤ X)
    {A : Finset ℕ} (hA_prime : ∀ q ∈ A, q.Prime)
    (hA_le : ∀ q ∈ A, (((ℓ + 1) * 2 ^ m * q + 1 : ℕ) : ℝ) ≤ a) :
    |primeSum A * (∑ k ∈ Finset.Ico 1 (2 ^ (M - m) * X), symmCorrTerm a b 1 k) -
      1 / (2 ^ m : ℝ) *
        ∑ s ∈ Finset.Ioc (ℓ * 2 ^ m) ((ℓ + 1) * 2 ^ m),
          ∑ q ∈ A,
            ((∑ y ∈ (Finset.Ico 1 (ℓ * 2 ^ M * X)).filter (fun y => (s * q + 1) ∣ y),
                bandInd a b y * (smoothInd a (q * (y - s) - 1) - smoothInd a (q * (y + s) + 1))) +
             (∑ y ∈ (Finset.Ico 1 (ℓ * 2 ^ M * X)).filter (fun y => (s * q - 1) ∣ y),
                bandInd a b y * (smoothInd a (q * (y - s) + 1) - smoothInd a (q * (y + s) - 1)))) / 2| ≤
      Real.sqrt (((2 ^ (M - m) * X : ℕ) : ℝ) * (((2 ^ (M - m) * X : ℕ) : ℝ) + 2 * (A.card : ℝ)) * primeSum A) +
      ∑ q ∈ A, (((2 * ((2 ^ (M - m) * X - 1) / q + 1)) / ℓ + 1 : ℕ) : ℝ) := by
  have hXm : 1 ≤ 2 ^ (M - m) * X := Nat.mul_pos (Nat.two_pow_pos (M - m)) hX
  have h := abs_primeSum_mul_sum_symmCorrTerm_one_sub_avg_Ioc_avg_filter_le hab hℓ hXm hA_prime hA_le
  rwa [mul_two_pow_mul_two_pow_sub ℓ X hmM] at h

/-- At scale `m = 0`, `dyadicAvg f 0 k = f k`. -/
lemma dyadicAvg_zero (f : ℕ → ℝ) (k : ℕ) :
    dyadicAvg f 0 k = f k := by
  unfold dyadicAvg
  simp

/-- Exact Haar wavelet multiscale reconstruction:
`f k - dyadicAvg f M k = (1 / 2) * ∑ m ∈ range M, dyadicDiff f m k`. -/
theorem sub_dyadicAvg_eq_half_sum_dyadicDiff (f : ℕ → ℝ) (M k : ℕ) :
    f k - dyadicAvg f M k = (1 / 2 : ℝ) * ∑ m ∈ Finset.range M, dyadicDiff f m k := by
  induction M with
  | zero =>
    simp [dyadicAvg_zero]
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih]
    have h := dyadicAvg_sub_dyadicAvg_succ f M k
    linarith

/-- Exact Haar wavelet multiscale decomposition of `symmCorrTerm a b r k` for all `M, r, k : ℕ`:
`symmCorrTerm a b r k` decomposes into the scale-`2 ^ M` block-average difference plus
`(1 / 2)` times the sum over `m < M` of the `dyadicDiff` differences at `k - r` and `k + r`. -/
theorem symmCorrTerm_eq_dyadicAvg_add_half_sum_dyadicDiff (a b : ℝ) (M r k : ℕ) :
    symmCorrTerm a b r k =
      bandInd a b k *
        (dyadicAvg (smoothInd a) M (k - r) - dyadicAvg (smoothInd a) M (k + r)) +
      (1 / 2 : ℝ) *
        ∑ m ∈ Finset.range M,
          bandInd a b k *
            (dyadicDiff (smoothInd a) m (k - r) - dyadicDiff (smoothInd a) m (k + r)) := by
  unfold symmCorrTerm
  have h1 := sub_dyadicAvg_eq_half_sum_dyadicDiff (smoothInd a) M (k - r)
  have h2 := sub_dyadicAvg_eq_half_sum_dyadicDiff (smoothInd a) M (k + r)
  have h_diff :
      smoothInd a (k - r) - smoothInd a (k + r) =
        (dyadicAvg (smoothInd a) M (k - r) - dyadicAvg (smoothInd a) M (k + r)) +
        (1 / 2 : ℝ) *
          ∑ m ∈ Finset.range M,
            (dyadicDiff (smoothInd a) m (k - r) - dyadicDiff (smoothInd a) m (k + r)) := by
    rw [Finset.sum_sub_distrib]
    linarith
  rw [h_diff, mul_add, ← mul_left_comm, Finset.mul_sum]

/-- Pointwise bound on the coarse scale-`2 ^ M` remainder in the Haar wavelet decomposition of
`symmCorrTerm a b r k`: for `r ≤ k`, `symmCorrTerm a b r k` differs from the multiscale wavelet sum
by at most `bandInd a b k * (4 * r / 2 ^ M)`. -/
theorem abs_symmCorrTerm_sub_half_sum_dyadicDiff_le (a b : ℝ) (M : ℕ) {r k : ℕ} (hrk : r ≤ k) :
    |symmCorrTerm a b r k -
      (1 / 2 : ℝ) *
        ∑ m ∈ Finset.range M,
          bandInd a b k *
            (dyadicDiff (smoothInd a) m (k - r) - dyadicDiff (smoothInd a) m (k + r))| ≤
      bandInd a b k * (4 * (r : ℝ) / (2 ^ M : ℝ)) := by
  have h_eq :
      symmCorrTerm a b r k -
        (1 / 2 : ℝ) *
          ∑ m ∈ Finset.range M,
            bandInd a b k *
              (dyadicDiff (smoothInd a) m (k - r) - dyadicDiff (smoothInd a) m (k + r)) =
      bandInd a b k *
        (dyadicAvg (smoothInd a) M (k - r) - dyadicAvg (smoothInd a) M (k + r)) := by
    rw [symmCorrTerm_eq_dyadicAvg_add_half_sum_dyadicDiff a b M r k]
    ring
  rw [h_eq, abs_mul, abs_of_nonneg (bandInd_nonneg a b k), abs_sub_comm]
  refine mul_le_mul_of_nonneg_left ?_ (bandInd_nonneg a b k)
  have hk_eq : k + r = (k - r) + 2 * r := by omega
  rw [hk_eq]
  have hf : ∀ n, |smoothInd a n| ≤ 1 := fun n => by
    rw [abs_of_nonneg (smoothInd_nonneg a n)]
    exact smoothInd_le_one a n
  have h_shift := abs_dyadicAvg_add_sub_le hf M (k - r) (2 * r)
  calc
    |dyadicAvg (smoothInd a) M (k - r + 2 * r) - dyadicAvg (smoothInd a) M (k - r)| ≤
        2 * ((2 * r : ℕ) : ℝ) / (2 ^ M : ℝ) := h_shift
    _ = 4 * (r : ℝ) / (2 ^ M : ℝ) := by push_cast; ring

/-- Spatial sum of the Haar wavelet multiscale decomposition of `symmCorrTerm a b 1 k` over `Ico 1 X`:
`∑_{k ∈ Ico 1 X} symmCorrTerm a b 1 k` differs from `(1 / 2)` times the sum over `m < M` of the
spatial wavelet inner products at `k - 1` and `k + 1` by at most
`4 * (∑_{k ∈ Ico 1 X} bandInd a b k) / 2 ^ M`. -/
theorem abs_sum_Ico_symmCorrTerm_one_sub_half_sum_dyadicDiff_le (a b : ℝ) (M X : ℕ) :
    |(∑ k ∈ Finset.Ico 1 X, symmCorrTerm a b 1 k) -
      (1 / 2 : ℝ) *
        ∑ m ∈ Finset.range M,
          ∑ k ∈ Finset.Ico 1 X,
            bandInd a b k *
              (dyadicDiff (smoothInd a) m (k - 1) - dyadicDiff (smoothInd a) m (k + 1))| ≤
      4 * (∑ k ∈ Finset.Ico 1 X, bandInd a b k) / (2 ^ M : ℝ) := by
  have h_comm :
      (1 / 2 : ℝ) *
        ∑ m ∈ Finset.range M,
          ∑ k ∈ Finset.Ico 1 X,
            bandInd a b k *
              (dyadicDiff (smoothInd a) m (k - 1) - dyadicDiff (smoothInd a) m (k + 1)) =
      ∑ k ∈ Finset.Ico 1 X,
        (1 / 2 : ℝ) *
          ∑ m ∈ Finset.range M,
            bandInd a b k *
              (dyadicDiff (smoothInd a) m (k - 1) - dyadicDiff (smoothInd a) m (k + 1)) := by
    rw [Finset.sum_comm, Finset.mul_sum]
  rw [h_comm, ← Finset.sum_sub_distrib]
  calc
    |∑ k ∈ Finset.Ico 1 X,
        (symmCorrTerm a b 1 k -
          (1 / 2 : ℝ) *
            ∑ m ∈ Finset.range M,
              bandInd a b k *
                (dyadicDiff (smoothInd a) m (k - 1) - dyadicDiff (smoothInd a) m (k + 1)))| ≤
      ∑ k ∈ Finset.Ico 1 X,
        |symmCorrTerm a b 1 k -
          (1 / 2 : ℝ) *
            ∑ m ∈ Finset.range M,
              bandInd a b k *
                (dyadicDiff (smoothInd a) m (k - 1) - dyadicDiff (smoothInd a) m (k + 1))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Ico 1 X, bandInd a b k * (4 * (1 : ℝ) / (2 ^ M : ℝ)) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      simpa using abs_symmCorrTerm_sub_half_sum_dyadicDiff_le a b M hk1
    _ = 4 * (∑ k ∈ Finset.Ico 1 X, bandInd a b k) / (2 ^ M : ℝ) := by
      rw [← Finset.sum_mul]
      ring

/-- Fubini swap between spatial center `k ∈ Ico 1 Y` and shift divisor `d ∈ Ioc A B`:
`∑_{k ∈ Ico 1 Y} ∑_{d ∈ (Ioc A B).filter (· ∣ k)} symmCorrTerm a b (d * r) k` equals
`∑_{d ∈ Ioc A B} ∑_{k ∈ (Ico 1 Y).filter (d ∣ ·)} symmCorrTerm a b (d * r) k`. -/
theorem sum_Ico_sum_Ioc_filter_dvd_symmCorrTerm_eq (a b : ℝ) (Y A B r : ℕ) :
    ∑ k ∈ Finset.Ico 1 Y,
      ∑ d ∈ (Finset.Ioc A B).filter (fun d => d ∣ k),
        symmCorrTerm a b (d * r) k =
    ∑ d ∈ Finset.Ioc A B,
      ∑ k ∈ (Finset.Ico 1 Y).filter (fun k => d ∣ k),
        symmCorrTerm a b (d * r) k := by
  simp_rw [Finset.sum_filter]
  exact Finset.sum_comm

/-- Euclidean-division left-shift factorization: for `r ≤ d` and `1 ≤ k`,
`(d * k + r) - (r * k + d) = (d - r) * (k - 1)`. -/
lemma euclidean_sub_shift_eq {d r k : ℕ} (hrd : r ≤ d) (hk : 1 ≤ k) :
    (d * k + r) - (r * k + d) = (d - r) * (k - 1) := by
  have h1 : (d - r) * (k - 1) + (r * k + d) = d * k + r := by
    zify [hrd, hk]
    ring
  omega

/-- Euclidean-division right-shift factorization: for all `d, r, k : ℕ`,
`(d * k + r) + (r * k + d) = (d + r) * (k + 1)`. -/
lemma euclidean_add_shift_eq (d r k : ℕ) :
    (d * k + r) + (r * k + d) = (d + r) * (k + 1) := by
  ring

/-- Every integer `N = d * k + r` (`r < d`, `1 ≤ k`, `d + r ≤ a`) has exact `a$-smooth
shift-symmetry at shift `s = r * k + d`:
`smoothInd a ((d * k + r) - (r * k + d)) = smoothInd a (k - 1)` and
`smoothInd a ((d * k + r) + (r * k + d)) = smoothInd a (k + 1)`. -/
theorem symmCorrTerm_one_eq_euclidean {a b : ℝ} {d r k : ℕ}
    (hrd : r < d) (hk : 1 ≤ k) (ha : ((d + r : ℕ) : ℝ) ≤ a) :
    symmCorrTerm a b 1 k =
      bandInd a b k *
        (smoothInd a ((d * k + r) - (r * k + d)) -
         smoothInd a ((d * k + r) + (r * k + d))) := by
  have hrd_le : r ≤ d := le_of_lt hrd
  have h_sub_ne : d - r ≠ 0 := by omega
  have h_add_ne : d + r ≠ 0 := by omega
  have hP_sub : (P (d - r) : ℝ) ≤ a := by
    refine le_trans ?_ ha
    have : P (d - r) ≤ d + r := (P_le_self (d - r)).trans (by omega)
    exact_mod_cast this
  have hP_add : (P (d + r) : ℝ) ≤ a := by
    refine le_trans ?_ ha
    exact_mod_cast P_le_self (d + r)
  unfold symmCorrTerm
  rw [euclidean_sub_shift_eq hrd_le hk, euclidean_add_shift_eq d r k,
    smoothInd_mul_of_P_le h_sub_ne hP_sub (k - 1),
    smoothInd_mul_of_P_le h_add_ne hP_add (k + 1)]

/-- For any `k : ℕ` with `(k : ℝ) ≤ a`, `bandInd a b k = 0` since `P k ≤ k ≤ a`. -/
lemma bandInd_eq_zero_of_le {a b : ℝ} {k : ℕ} (hk : (k : ℝ) ≤ a) :
    bandInd a b k = 0 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · exact bandInd_zero a b
  · have hPk : (P k : ℝ) ≤ a := (Nat.cast_le.mpr (P_le_self k)).trans hk
    unfold bandInd
    rw [if_neg hk0, if_neg (fun h => by linarith [h.1])]

/-- For any `k : ℕ` with `(k : ℝ) ≤ a`, `symmCorrTerm a b r k = 0`. -/
lemma symmCorrTerm_eq_zero_of_le {a b : ℝ} (r : ℕ) {k : ℕ} (hk : (k : ℝ) ≤ a) :
    symmCorrTerm a b r k = 0 := by
  unfold symmCorrTerm
  rw [bandInd_eq_zero_of_le hk, zero_mul]

/-- Exact all-integer Euclidean-division representation of `d * ∑_{k ∈ Ico 1 X} symmCorrTerm a b 1 k`:
every integer `N ∈ Ico d (d * X)` (with no divisibility filter!) contributes at quotient `N / d`
and remainder `N % d` whenever `2 * d ≤ a + 1`. -/
theorem mul_sum_symmCorrTerm_one_eq_sum_Ico_euclidean {a b : ℝ} {d X : ℕ}
    (hd : 1 ≤ d) (ha : ((2 * d - 1 : ℕ) : ℝ) ≤ a) :
    (d : ℝ) * (∑ k ∈ Finset.Ico 1 X, symmCorrTerm a b 1 k) =
      ∑ N ∈ Finset.Ico d (d * X),
        bandInd a b (N / d) *
          (smoothInd a (N - ((N % d) * (N / d) + d)) -
           smoothInd a (N + ((N % d) * (N / d) + d))) := by
  have h_const :
      (d : ℝ) * (∑ k ∈ Finset.Ico 1 X, symmCorrTerm a b 1 k) =
        ∑ k ∈ Finset.Ico 1 X, ∑ _r ∈ Finset.range d, symmCorrTerm a b 1 k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  rw [h_const]
  have h_expand :
      ∑ k ∈ Finset.Ico 1 X, ∑ r ∈ Finset.range d, symmCorrTerm a b 1 k =
        ∑ k ∈ Finset.Ico 1 X, ∑ r ∈ Finset.range d,
          bandInd a b k *
            (smoothInd a ((d * k + r) - (r * k + d)) -
             smoothInd a ((d * k + r) + (r * k + d))) := by
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_Ico] at hk
    rw [Finset.mem_range] at hr
    have ha_dr : ((d + r : ℕ) : ℝ) ≤ a := by
      refine le_trans ?_ ha
      have : d + r ≤ 2 * d - 1 := by omega
      exact_mod_cast this
    exact symmCorrTerm_one_eq_euclidean hr hk.1 ha_dr
  rw [h_expand, ← Finset.sum_product']
  refine Finset.sum_bij (fun p _ => d * p.1 + p.2) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hp
    rw [Finset.mem_Ico]
    have h1 : d ≤ d * p.1 := Nat.le_mul_of_pos_right d (by omega)
    have h2 : d * p.1 + d ≤ d * X := by
      have : p.1 + 1 ≤ X := hp.1.2
      calc
        d * p.1 + d = d * (p.1 + 1) := by ring
        _ ≤ d * X := Nat.mul_le_mul_left d this
    omega
  · intro p₁ hp₁ p₂ hp₂ h_eq
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hp₁ hp₂
    have h_div1 : (d * p₁.1 + p₁.2) / d = p₁.1 := by
      rw [Nat.mul_add_div hd, Nat.div_eq_zero_iff.mpr (Or.inr hp₁.2), add_zero]
    have h_div2 : (d * p₂.1 + p₂.2) / d = p₂.1 := by
      rw [Nat.mul_add_div hd, Nat.div_eq_zero_iff.mpr (Or.inr hp₂.2), add_zero]
    have hk_eq : p₁.1 = p₂.1 := by rw [← h_div1, h_eq, h_div2]
    ext
    · exact hk_eq
    · rw [hk_eq] at h_eq
      omega
  · intro N hN
    rw [Finset.mem_Ico] at hN
    refine ⟨(N / d, N % d), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_range]
      refine ⟨⟨(Nat.le_div_iff_mul_le hd).mpr (by omega),
        (Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.mul_comm]; exact hN.2)⟩,
        Nat.mod_lt N hd⟩
    · exact Nat.div_add_mod N d
  · intro p hp
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hp
    have h_div : (d * p.1 + p.2) / d = p.1 := by
      rw [Nat.mul_add_div hd, Nat.div_eq_zero_iff.mpr (Or.inr hp.2), add_zero]
    have h_mod : (d * p.1 + p.2) % d = p.2 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp.2]
    rw [h_div, h_mod]

/-- Independent two-multiplier dilation identity for `symmCorrTerm a b 1 k`:
for any `d₁, d₂ ≠ 0` with `P d₁ ≤ a` and `P d₂ ≤ a`,
`symmCorrTerm a b 1 k = bandInd a b k * (smoothInd a (d₁ * (k - 1)) - smoothInd a (d₂ * (k + 1)))`. -/
theorem symmCorrTerm_one_eq_mul_pair {a b : ℝ} {d₁ d₂ : ℕ}
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hPd₁ : (P d₁ : ℝ) ≤ a) (hPd₂ : (P d₂ : ℝ) ≤ a) (k : ℕ) :
    symmCorrTerm a b 1 k =
      bandInd a b k * (smoothInd a (d₁ * (k - 1)) - smoothInd a (d₂ * (k + 1))) := by
  unfold symmCorrTerm
  rw [smoothInd_mul_of_P_le hd₁ hPd₁ (k - 1), smoothInd_mul_of_P_le hd₂ hPd₂ (k + 1)]

/-- Independent block-average dilation identity for `symmCorrTerm a b 1 k`:
for any `A₁ < B₁` and `A₂ < B₂` with `(B₁ : ℝ) ≤ a` and `(B₂ : ℝ) ≤ a`,
`smoothInd a (k - 1)` and `smoothInd a (k + 1)` equal their respective averages over
`d₁ ∈ Ioc A₁ B₁` and `d₂ ∈ Ioc A₂ B₂`. -/
theorem symmCorrTerm_one_eq_avg_Ioc_mul_pair {a b : ℝ} {A₁ B₁ A₂ B₂ : ℕ}
    (hAB₁ : A₁ < B₁) (hAB₂ : A₂ < B₂) (hB₁ : (B₁ : ℝ) ≤ a) (hB₂ : (B₂ : ℝ) ≤ a) (k : ℕ) :
    symmCorrTerm a b 1 k =
      bandInd a b k *
        ((1 / ((B₁ - A₁ : ℕ) : ℝ)) * (∑ d₁ ∈ Finset.Ioc A₁ B₁, smoothInd a (d₁ * (k - 1))) -
         (1 / ((B₂ - A₂ : ℕ) : ℝ)) * (∑ d₂ ∈ Finset.Ioc A₂ B₂, smoothInd a (d₂ * (k + 1)))) := by
  have h_pos₁ : (0 : ℝ) < ((B₁ - A₁ : ℕ) : ℝ) := by
    have : 0 < B₁ - A₁ := Nat.sub_pos_of_lt hAB₁
    exact_mod_cast this
  have h_pos₂ : (0 : ℝ) < ((B₂ - A₂ : ℕ) : ℝ) := by
    have : 0 < B₂ - A₂ := Nat.sub_pos_of_lt hAB₂
    exact_mod_cast this
  have h_sum₁ :
      ∑ d₁ ∈ Finset.Ioc A₁ B₁, smoothInd a (d₁ * (k - 1)) =
        ((B₁ - A₁ : ℕ) : ℝ) * smoothInd a (k - 1) := by
    calc
      ∑ d₁ ∈ Finset.Ioc A₁ B₁, smoothInd a (d₁ * (k - 1)) =
          ∑ _d₁ ∈ Finset.Ioc A₁ B₁, smoothInd a (k - 1) := by
        refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
        rw [Finset.mem_Ioc] at hd₁
        have hd₁_ne : d₁ ≠ 0 := by omega
        have hPd₁ : (P d₁ : ℝ) ≤ a := by
          refine le_trans ?_ hB₁
          exact_mod_cast (P_le_self d₁).trans hd₁.2
        exact smoothInd_mul_of_P_le hd₁_ne hPd₁ (k - 1)
      _ = ((B₁ - A₁ : ℕ) : ℝ) * smoothInd a (k - 1) := by simp
  have h_sum₂ :
      ∑ d₂ ∈ Finset.Ioc A₂ B₂, smoothInd a (d₂ * (k + 1)) =
        ((B₂ - A₂ : ℕ) : ℝ) * smoothInd a (k + 1) := by
    calc
      ∑ d₂ ∈ Finset.Ioc A₂ B₂, smoothInd a (d₂ * (k + 1)) =
          ∑ _d₂ ∈ Finset.Ioc A₂ B₂, smoothInd a (k + 1) := by
        refine Finset.sum_congr rfl fun d₂ hd₂ => ?_
        rw [Finset.mem_Ioc] at hd₂
        have hd₂_ne : d₂ ≠ 0 := by omega
        have hPd₂ : (P d₂ : ℝ) ≤ a := by
          refine le_trans ?_ hB₂
          exact_mod_cast (P_le_self d₂).trans hd₂.2
        exact smoothInd_mul_of_P_le hd₂_ne hPd₂ (k + 1)
      _ = ((B₂ - A₂ : ℕ) : ℝ) * smoothInd a (k + 1) := by simp
  rw [h_sum₁, h_sum₂, ← mul_assoc, one_div_mul_cancel (ne_of_gt h_pos₁), one_mul,
    ← mul_assoc, one_div_mul_cancel (ne_of_gt h_pos₂), one_mul]
  rfl

/-- Exact integer-division interval equivalence: for `1 ≤ u`,
`d ∈ Ioc (Y₀ / u) (Y₁ / u) ↔ d * u ∈ Ioc Y₀ Y₁`. -/
lemma mem_Ioc_div_iff_mul_mem_Ioc {Y₀ Y₁ u d : ℕ} (hu : 1 ≤ u) :
    d ∈ Finset.Ioc (Y₀ / u) (Y₁ / u) ↔ d * u ∈ Finset.Ioc Y₀ Y₁ := by
  rw [Finset.mem_Ioc, Finset.mem_Ioc, Nat.div_lt_iff_lt_mul hu, Nat.le_div_iff_mul_le hu]

/-- Bijection between `d ∈ Ioc (Y₀ / u) (Y₁ / u)` and `m ∈ (Ioc Y₀ Y₁).filter (u ∣ ·)`. -/
lemma sum_Ioc_div_eq_sum_filter_dvd (f : ℕ → ℝ) (Y₀ Y₁ : ℕ) {u : ℕ} (hu : 1 ≤ u) :
    ∑ d ∈ Finset.Ioc (Y₀ / u) (Y₁ / u), f (d * u) =
      ∑ m ∈ (Finset.Ioc Y₀ Y₁).filter (fun m => u ∣ m), f m := by
  refine Finset.sum_bij (fun d _ => d * u) ?_ ?_ ?_ ?_
  · intro d hd
    rw [Finset.mem_filter]
    exact ⟨(mem_Ioc_div_iff_mul_mem_Ioc hu).mp hd, dvd_mul_left u d⟩
  · intro d₁ _ d₂ _ h
    exact Nat.eq_of_mul_eq_mul_right hu h
  · intro m hm
    rw [Finset.mem_filter] at hm
    rcases hm.2 with ⟨d, rfl⟩
    refine ⟨d, ?_, Nat.mul_comm d u⟩
    rw [mem_Ioc_div_iff_mul_mem_Ioc hu, Nat.mul_comm]
    exact hm.1
  · intro _ _
    rfl

/-- Hyperbolic-interval (`d * (k ∓ 1) ∈ Ioc Y₀ Y₁`) representation of `symmCorrTerm a b 1 k`:
for `2 ≤ k`, `Y₀ / (k - 1) < Y₁ / (k - 1)`, `Y₀ / (k + 1) < Y₁ / (k + 1)`, and
`((Y₁ / (k - 1) : ℕ) : ℝ) ≤ a`, `symmCorrTerm a b 1 k` is given by averaging `smoothInd a`
over multiples of `k - 1` and `k + 1` in the same fixed interval `Ioc Y₀ Y₁`. -/
theorem symmCorrTerm_one_eq_avg_Ioc_div {a b : ℝ} {Y₀ Y₁ k : ℕ} (hk : 2 ≤ k)
    (h1 : Y₀ / (k - 1) < Y₁ / (k - 1))
    (h2 : Y₀ / (k + 1) < Y₁ / (k + 1))
    (ha : ((Y₁ / (k - 1) : ℕ) : ℝ) ≤ a) :
    symmCorrTerm a b 1 k =
      bandInd a b k *
        ((1 / ((Y₁ / (k - 1) - Y₀ / (k - 1) : ℕ) : ℝ)) *
            (∑ m ∈ (Finset.Ioc Y₀ Y₁).filter (fun m => (k - 1) ∣ m), smoothInd a m) -
         (1 / ((Y₁ / (k + 1) - Y₀ / (k + 1) : ℕ) : ℝ)) *
            (∑ m ∈ (Finset.Ioc Y₀ Y₁).filter (fun m => (k + 1) ∣ m), smoothInd a m)) := by
  have ha2 : ((Y₁ / (k + 1) : ℕ) : ℝ) ≤ a := by
    refine le_trans ?_ ha
    have h_le : Y₁ / (k + 1) ≤ Y₁ / (k - 1) :=
      Nat.div_le_div_left (by omega) (by omega)
    exact_mod_cast h_le
  rw [← sum_Ioc_div_eq_sum_filter_dvd (smoothInd a) Y₀ Y₁ (by omega : 1 ≤ k - 1),
    ← sum_Ioc_div_eq_sum_filter_dvd (smoothInd a) Y₀ Y₁ (by omega : 1 ≤ k + 1)]
  exact symmCorrTerm_one_eq_avg_Ioc_mul_pair h1 h2 ha ha2 k

/-- Fubini factorization of `smoothInd a m` across the hyperbolic divisor sums over `m ∈ Ioc Y₀ Y₁`:
for any weight functions `w₁, w₂ : ℕ → ℝ`, summing `w₁ k * ∑_{(k - 1) ∣ m} smoothInd a m - w₂ k * ∑_{(k + 1) ∣ m} smoothInd a m`
over `k ∈ S` factors `smoothInd a m` out of the inner divisor difference for each `m ∈ Ioc Y₀ Y₁`. -/
theorem sum_mul_sum_filter_dvd_smoothInd_sub_eq (a : ℝ) (S : Finset ℕ) (Y₀ Y₁ : ℕ)
    (w₁ w₂ : ℕ → ℝ) :
    ∑ k ∈ S,
      (w₁ k * (∑ m ∈ (Finset.Ioc Y₀ Y₁).filter (fun m => (k - 1) ∣ m), smoothInd a m) -
       w₂ k * (∑ m ∈ (Finset.Ioc Y₀ Y₁).filter (fun m => (k + 1) ∣ m), smoothInd a m)) =
    ∑ m ∈ Finset.Ioc Y₀ Y₁,
      smoothInd a m *
        ((∑ k ∈ S.filter (fun k => (k - 1) ∣ m), w₁ k) -
         (∑ k ∈ S.filter (fun k => (k + 1) ∣ m), w₂ k)) := by
  have h1 :
      ∑ k ∈ S, w₁ k * (∑ m ∈ (Finset.Ioc Y₀ Y₁).filter (fun m => (k - 1) ∣ m), smoothInd a m) =
        ∑ m ∈ Finset.Ioc Y₀ Y₁, smoothInd a m * (∑ k ∈ S.filter (fun k => (k - 1) ∣ m), w₁ k) := by
    calc
      ∑ k ∈ S, w₁ k * (∑ m ∈ (Finset.Ioc Y₀ Y₁).filter (fun m => (k - 1) ∣ m), smoothInd a m) =
          ∑ k ∈ S, ∑ m ∈ Finset.Ioc Y₀ Y₁, (if (k - 1) ∣ m then w₁ k * smoothInd a m else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs <;> ring
      _ = ∑ m ∈ Finset.Ioc Y₀ Y₁, ∑ k ∈ S, (if (k - 1) ∣ m then w₁ k * smoothInd a m else 0) :=
        Finset.sum_comm
      _ = ∑ m ∈ Finset.Ioc Y₀ Y₁, smoothInd a m * (∑ k ∈ S.filter (fun k => (k - 1) ∣ m), w₁ k) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> ring
  have h2 :
      ∑ k ∈ S, w₂ k * (∑ m ∈ (Finset.Ioc Y₀ Y₁).filter (fun m => (k + 1) ∣ m), smoothInd a m) =
        ∑ m ∈ Finset.Ioc Y₀ Y₁, smoothInd a m * (∑ k ∈ S.filter (fun k => (k + 1) ∣ m), w₂ k) := by
    calc
      ∑ k ∈ S, w₂ k * (∑ m ∈ (Finset.Ioc Y₀ Y₁).filter (fun m => (k + 1) ∣ m), smoothInd a m) =
          ∑ k ∈ S, ∑ m ∈ Finset.Ioc Y₀ Y₁, (if (k + 1) ∣ m then w₂ k * smoothInd a m else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs <;> ring
      _ = ∑ m ∈ Finset.Ioc Y₀ Y₁, ∑ k ∈ S, (if (k + 1) ∣ m then w₂ k * smoothInd a m else 0) :=
        Finset.sum_comm
      _ = ∑ m ∈ Finset.Ioc Y₀ Y₁, smoothInd a m * (∑ k ∈ S.filter (fun k => (k + 1) ∣ m), w₂ k) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> ring
  rw [Finset.sum_sub_distrib, h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => by ring

/-- Exact evaluation of `∑_{m ∈ (Ioc Y₀ Y₁).filter (u ∣ ·)} smoothInd a m` for any `u ≥ 1`
with `((Y₁ / u : ℕ) : ℝ) ≤ a` (requiring no non-emptiness hypothesis on `Ioc (Y₀ / u) (Y₁ / u)`):
every multiple `m = d * u ∈ Ioc Y₀ Y₁` has `d ≤ Y₁ / u ≤ a`, so `smoothInd a m = smoothInd a u`. -/
theorem sum_filter_dvd_smoothInd_eq {a : ℝ} (Y₀ Y₁ : ℕ) {u : ℕ} (hu : 1 ≤ u)
    (ha : ((Y₁ / u : ℕ) : ℝ) ≤ a) :
    ∑ m ∈ (Finset.Ioc Y₀ Y₁).filter (fun m => u ∣ m), smoothInd a m =
      ((Y₁ / u - Y₀ / u : ℕ) : ℝ) * smoothInd a u := by
  rw [← sum_Ioc_div_eq_sum_filter_dvd (smoothInd a) Y₀ Y₁ hu]
  calc
    ∑ d ∈ Finset.Ioc (Y₀ / u) (Y₁ / u), smoothInd a (d * u) =
        ∑ _d ∈ Finset.Ioc (Y₀ / u) (Y₁ / u), smoothInd a u := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mem_Ioc] at hd
      have hd_ne : d ≠ 0 := ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hd.1)
      have hPd : (P d : ℝ) ≤ a := by
        refine le_trans ?_ ha
        exact_mod_cast (P_le_self d).trans hd.2
      exact smoothInd_mul_of_P_le hd_ne hPd u
    _ = ((Y₁ / u - Y₀ / u : ℕ) : ℝ) * smoothInd a u := by simp

/-- Division-free hyperbolic approximation of `(Y₁ - Y₀) * smoothInd a u` by
`u * ∑_{m ∈ (Ioc Y₀ Y₁).filter (u ∣ ·)} smoothInd a m`:
for `Y₀ ≤ Y₁`, `1 ≤ u`, and `((Y₁ / u : ℕ) : ℝ) ≤ a`, the difference is at most `u`. -/
theorem abs_mul_sum_filter_dvd_smoothInd_sub_le {a : ℝ} {Y₀ Y₁ u : ℕ}
    (hY : Y₀ ≤ Y₁) (hu : 1 ≤ u) (ha : ((Y₁ / u : ℕ) : ℝ) ≤ a) :
    |(u : ℝ) * (∑ m ∈ (Finset.Ioc Y₀ Y₁).filter (fun m => u ∣ m), smoothInd a m) -
      ((Y₁ - Y₀ : ℕ) : ℝ) * smoothInd a u| ≤ (u : ℝ) := by
  rw [sum_filter_dvd_smoothInd_eq Y₀ Y₁ hu ha]
  have h_diff :
      (u : ℝ) * (((Y₁ / u - Y₀ / u : ℕ) : ℝ) * smoothInd a u) -
        ((Y₁ - Y₀ : ℕ) : ℝ) * smoothInd a u =
      ((u : ℝ) * ((Y₁ / u - Y₀ / u : ℕ) : ℝ) - ((Y₁ - Y₀ : ℕ) : ℝ)) * smoothInd a u := by ring
  rw [h_diff, abs_mul, abs_of_nonneg (smoothInd_nonneg a u)]
  have h_div_le : Y₀ / u ≤ Y₁ / u := Nat.div_le_div_right hY
  have h1 := Nat.mul_div_le Y₁ u
  have h2 := Nat.lt_mul_div_succ Y₁ hu
  have h3 := Nat.mul_div_le Y₀ u
  have h4 := Nat.lt_mul_div_succ Y₀ hu
  have h_abs : |(u : ℝ) * ((Y₁ / u - Y₀ / u : ℕ) : ℝ) - ((Y₁ - Y₀ : ℕ) : ℝ)| ≤ (u : ℝ) := by
    rw [abs_le]
    have h_low : Y₁ - Y₀ ≤ u * (Y₁ / u - Y₀ / u) + u := by
      have : u * (Y₁ / u - Y₀ / u) + u * (Y₀ / u) = u * (Y₁ / u) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel h_div_le]
      have : u * (Y₁ / u + 1) = u * (Y₁ / u) + u := by ring
      omega
    have h_high : u * (Y₁ / u - Y₀ / u) ≤ (Y₁ - Y₀) + u := by
      have : u * (Y₁ / u - Y₀ / u) + u * (Y₀ / u) = u * (Y₁ / u) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel h_div_le]
      have : u * (Y₀ / u + 1) = u * (Y₀ / u) + u := by ring
      omega
    constructor
    · have : ((Y₁ - Y₀ : ℕ) : ℝ) ≤ (u : ℝ) * ((Y₁ / u - Y₀ / u : ℕ) : ℝ) + (u : ℝ) := by
        exact_mod_cast h_low
      linarith
    · have : (u : ℝ) * ((Y₁ / u - Y₀ / u : ℕ) : ℝ) ≤ ((Y₁ - Y₀ : ℕ) : ℝ) + (u : ℝ) := by
        exact_mod_cast h_high
      linarith
  calc
    |(u : ℝ) * ((Y₁ / u - Y₀ / u : ℕ) : ℝ) - ((Y₁ - Y₀ : ℕ) : ℝ)| * smoothInd a u ≤
        (u : ℝ) * 1 :=
      mul_le_mul h_abs (smoothInd_le_one a u) (smoothInd_nonneg a u) (Nat.cast_nonneg u)
    _ = (u : ℝ) := mul_one _

/-- Pointwise division-free hyperbolic approximation of `((Y₁ - Y₀ : ℕ) : ℝ) * symmCorrTerm a b 1 k`:
for `Y₀ ≤ Y₁`, `2 ≤ k`, and `((Y₁ / (k - 1) : ℕ) : ℝ) ≤ a`, the difference from
`bandInd a b k * ((k - 1) * ∑_{(k - 1) ∣ m} smoothInd a m - (k + 1) * ∑_{(k + 1) ∣ m} smoothInd a m)`
is at most `2 * k * bandInd a b k`. -/
theorem abs_symmCorrTerm_one_mul_sub_filter_dvd_smoothInd_le {a b : ℝ} {Y₀ Y₁ k : ℕ}
    (hY : Y₀ ≤ Y₁) (hk : 2 ≤ k) (ha : ((Y₁ / (k - 1) : ℕ) : ℝ) ≤ a) :
    |(bandInd a b k * ((k - 1 : ℕ) : ℝ) *
        (∑ m ∈ (Finset.Ioc Y₀ Y₁).filter (fun m => (k - 1) ∣ m), smoothInd a m) -
      bandInd a b k * ((k + 1 : ℕ) : ℝ) *
        (∑ m ∈ (Finset.Ioc Y₀ Y₁).filter (fun m => (k + 1) ∣ m), smoothInd a m)) -
      ((Y₁ - Y₀ : ℕ) : ℝ) * symmCorrTerm a b 1 k| ≤
      2 * (k : ℝ) * bandInd a b k := by
  have ha2 : ((Y₁ / (k + 1) : ℕ) : ℝ) ≤ a := by
    refine le_trans ?_ ha
    have h_le : Y₁ / (k + 1) ≤ Y₁ / (k - 1) :=
      Nat.div_le_div_left (by omega) (by omega)
    exact_mod_cast h_le
  have h1 := abs_mul_sum_filter_dvd_smoothInd_sub_le hY (by omega : 1 ≤ k - 1) ha
  have h2 := abs_mul_sum_filter_dvd_smoothInd_sub_le hY (by omega : 1 ≤ k + 1) ha2
  set S₁ := ∑ m ∈ (Finset.Ioc Y₀ Y₁).filter (fun m => (k - 1) ∣ m), smoothInd a m
  set S₂ := ∑ m ∈ (Finset.Ioc Y₀ Y₁).filter (fun m => (k + 1) ∣ m), smoothInd a m
  set D := ((Y₁ - Y₀ : ℕ) : ℝ)
  have h_eq :
      (bandInd a b k * ((k - 1 : ℕ) : ℝ) * S₁ - bandInd a b k * ((k + 1 : ℕ) : ℝ) * S₂) -
        D * symmCorrTerm a b 1 k =
      bandInd a b k *
        ((((k - 1 : ℕ) : ℝ) * S₁ - D * smoothInd a (k - 1)) -
         (((k + 1 : ℕ) : ℝ) * S₂ - D * smoothInd a (k + 1))) := by
    unfold symmCorrTerm
    ring
  rw [h_eq, abs_mul, abs_of_nonneg (bandInd_nonneg a b k)]
  have h_tri := abs_sub (((k - 1 : ℕ) : ℝ) * S₁ - D * smoothInd a (k - 1))
    (((k + 1 : ℕ) : ℝ) * S₂ - D * smoothInd a (k + 1))
  have h_cast : ((k - 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) := by
    have : (k - 1) + (k + 1) = 2 * k := by omega
    exact_mod_cast this
  have h_sum :
      |(((k - 1 : ℕ) : ℝ) * S₁ - D * smoothInd a (k - 1)) -
        (((k + 1 : ℕ) : ℝ) * S₂ - D * smoothInd a (k + 1))| ≤ 2 * (k : ℝ) := by
    linarith
  calc
    bandInd a b k *
        |(((k - 1 : ℕ) : ℝ) * S₁ - D * smoothInd a (k - 1)) -
          (((k + 1 : ℕ) : ℝ) * S₂ - D * smoothInd a (k + 1))| ≤
        bandInd a b k * (2 * (k : ℝ)) :=
      mul_le_mul_of_nonneg_left h_sum (bandInd_nonneg a b k)
    _ = 2 * (k : ℝ) * bandInd a b k := by ring

/-- Unconditional pointwise bound for all `k : ℕ` when `1 ≤ a`:
since `bandInd a b k = 0` for `(k : ℝ) ≤ a`, the hypothesis `((Y₁ / (k - 1) : ℕ) : ℝ) ≤ a`
is only needed when `a < (k : ℝ)`. -/
theorem abs_symmCorrTerm_one_mul_sub_filter_dvd_smoothInd_le_of_one_le {a b : ℝ} (ha1 : 1 ≤ a)
    {Y₀ Y₁ : ℕ} (hY : Y₀ ≤ Y₁) (k : ℕ)
    (ha : a < (k : ℝ) → ((Y₁ / (k - 1) : ℕ) : ℝ) ≤ a) :
    |(bandInd a b k * ((k - 1 : ℕ) : ℝ) *
        (∑ m ∈ (Finset.Ioc Y₀ Y₁).filter (fun m => (k - 1) ∣ m), smoothInd a m) -
      bandInd a b k * ((k + 1 : ℕ) : ℝ) *
        (∑ m ∈ (Finset.Ioc Y₀ Y₁).filter (fun m => (k + 1) ∣ m), smoothInd a m)) -
      ((Y₁ - Y₀ : ℕ) : ℝ) * symmCorrTerm a b 1 k| ≤
      2 * (k : ℝ) * bandInd a b k := by
  by_cases hka : (k : ℝ) ≤ a
  · rw [bandInd_eq_zero_of_le hka, symmCorrTerm_eq_zero_of_le 1 hka]
    simp
  · have hka' : a < (k : ℝ) := lt_of_not_ge hka
    have hk2 : 2 ≤ k := by
      have : (1 : ℝ) < (k : ℝ) := lt_of_le_of_lt ha1 hka'
      exact_mod_cast this
    exact abs_symmCorrTerm_one_mul_sub_filter_dvd_smoothInd_le hY hk2 (ha hka')

/-- Spatial sum of the hyperbolic divisor factorization over `k ∈ Ico 1 X`:
for `1 ≤ a`, `Y₀ ≤ Y₁`, and `∀ k ∈ Ico 1 X, a < (k : ℝ) → ((Y₁ / (k - 1) : ℕ) : ℝ) ≤ a`,
`((Y₁ - Y₀ : ℕ) : ℝ) * ∑_{k ∈ Ico 1 X} symmCorrTerm a b 1 k` differs from
`∑_{m ∈ Ioc Y₀ Y₁} smoothInd a m * (∑_{(k - 1) ∣ m} bandInd a b k * (k - 1) - ∑_{(k + 1) ∣ m} bandInd a b k * (k + 1))`
by at most `2 * X * ∑_{k ∈ Ico 1 X} bandInd a b k`. -/
theorem abs_sum_Ico_symmCorrTerm_one_mul_sub_sum_smoothInd_le {a b : ℝ} (ha1 : 1 ≤ a)
    {Y₀ Y₁ X : ℕ} (hY : Y₀ ≤ Y₁)
    (ha : ∀ k ∈ Finset.Ico 1 X, a < (k : ℝ) → ((Y₁ / (k - 1) : ℕ) : ℝ) ≤ a) :
    |((Y₁ - Y₀ : ℕ) : ℝ) * (∑ k ∈ Finset.Ico 1 X, symmCorrTerm a b 1 k) -
      ∑ m ∈ Finset.Ioc Y₀ Y₁,
        smoothInd a m *
          ((∑ k ∈ (Finset.Ico 1 X).filter (fun k => (k - 1) ∣ m),
              bandInd a b k * ((k - 1 : ℕ) : ℝ)) -
           (∑ k ∈ (Finset.Ico 1 X).filter (fun k => (k + 1) ∣ m),
              bandInd a b k * ((k + 1 : ℕ) : ℝ)))| ≤
      2 * (X : ℝ) * (∑ k ∈ Finset.Ico 1 X, bandInd a b k) := by
  rw [← sum_mul_sum_filter_dvd_smoothInd_sub_eq a (Finset.Ico 1 X) Y₀ Y₁
    (fun k => bandInd a b k * ((k - 1 : ℕ) : ℝ))
    (fun k => bandInd a b k * ((k + 1 : ℕ) : ℝ)),
    abs_sub_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    |∑ k ∈ Finset.Ico 1 X,
        ((bandInd a b k * ((k - 1 : ℕ) : ℝ) *
            (∑ m ∈ (Finset.Ioc Y₀ Y₁).filter (fun m => (k - 1) ∣ m), smoothInd a m) -
          bandInd a b k * ((k + 1 : ℕ) : ℝ) *
            (∑ m ∈ (Finset.Ioc Y₀ Y₁).filter (fun m => (k + 1) ∣ m), smoothInd a m)) -
          ((Y₁ - Y₀ : ℕ) : ℝ) * symmCorrTerm a b 1 k)| ≤
      ∑ k ∈ Finset.Ico 1 X,
        |(bandInd a b k * ((k - 1 : ℕ) : ℝ) *
            (∑ m ∈ (Finset.Ioc Y₀ Y₁).filter (fun m => (k - 1) ∣ m), smoothInd a m) -
          bandInd a b k * ((k + 1 : ℕ) : ℝ) *
            (∑ m ∈ (Finset.Ioc Y₀ Y₁).filter (fun m => (k + 1) ∣ m), smoothInd a m)) -
          ((Y₁ - Y₀ : ℕ) : ℝ) * symmCorrTerm a b 1 k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Ico 1 X, 2 * (k : ℝ) * bandInd a b k := by
      refine Finset.sum_le_sum fun k hk => ?_
      exact abs_symmCorrTerm_one_mul_sub_filter_dvd_smoothInd_le_of_one_le ha1 hY k (ha k hk)
    _ ≤ ∑ k ∈ Finset.Ico 1 X, 2 * (X : ℝ) * bandInd a b k := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hkX : (k : ℝ) ≤ (X : ℝ) := by
        exact_mod_cast le_of_lt (Finset.mem_Ico.mp hk).2
      refine mul_le_mul_of_nonneg_right (by linarith) (bandInd_nonneg a b k)
    _ = 2 * (X : ℝ) * (∑ k ∈ Finset.Ico 1 X, bandInd a b k) := by
      rw [← Finset.mul_sum]

/-- Divisor-reindexing (`u = k - 1`) for the `(k - 1) ∣ m` sum:
`∑_{k ∈ Ico 2 (U + 1), (k - 1) ∣ m} bandInd a b k * (k - 1) = ∑_{u ∈ Ico 1 U, u ∣ m} u * bandInd a b (u + 1)`. -/
lemma sum_filter_sub_one_dvd_eq (a b : ℝ) (U m : ℕ) :
    ∑ k ∈ (Finset.Ico 2 (U + 1)).filter (fun k => (k - 1) ∣ m),
        bandInd a b k * ((k - 1 : ℕ) : ℝ) =
      ∑ u ∈ (Finset.Ico 1 U).filter (fun u => u ∣ m),
        (u : ℝ) * bandInd a b (u + 1) := by
  refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
    exact ⟨by omega, hk.2⟩
  · intro k₁ hk₁ k₂ hk₂ h
    rw [Finset.mem_filter, Finset.mem_Ico] at hk₁ hk₂
    omega
  · intro u hu
    rw [Finset.mem_filter, Finset.mem_Ico] at hu
    refine ⟨u + 1, ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨by omega, hu.2⟩
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Ico] at hk
    have : k - 1 + 1 = k := by omega
    rw [this, mul_comm]

/-- Divisor-reindexing (`u = k + 1`) for the `(k + 1) ∣ m` sum:
`∑_{k ∈ Ico 1 (U - 1), (k + 1) ∣ m} bandInd a b k * (k + 1) = ∑_{u ∈ Ico 2 U, u ∣ m} u * bandInd a b (u - 1)`. -/
lemma sum_filter_add_one_dvd_eq (a b : ℝ) (U m : ℕ) :
    ∑ k ∈ (Finset.Ico 1 (U - 1)).filter (fun k => (k + 1) ∣ m),
        bandInd a b k * ((k + 1 : ℕ) : ℝ) =
      ∑ u ∈ (Finset.Ico 2 U).filter (fun u => u ∣ m),
        (u : ℝ) * bandInd a b (u - 1) := by
  refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
    exact ⟨by omega, hk.2⟩
  · intro k₁ _ k₂ _ h
    omega
  · intro u hu
    rw [Finset.mem_filter, Finset.mem_Ico] at hu
    refine ⟨u - 1, ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_Ico]
    have : u - 1 + 1 = u := by omega
    rw [this]
    exact ⟨by omega, hu.2⟩
  · intro k _
    simp [mul_comm]

/-- Combined divisor-reindexing identity on `Ico 2 U`:
the difference between the `(k - 1) ∣ m` sum on `Ico 3 (U + 1)` and the `(k + 1) ∣ m` sum on `Ico 1 (U - 1)`
equals `∑_{u ∈ (Ico 2 U).filter (· ∣ m)} u * (bandInd a b (u + 1) - bandInd a b (u - 1))`. -/
theorem sum_filter_sub_one_dvd_sub_add_one_dvd_eq (a b : ℝ) (U m : ℕ) :
    (∑ k ∈ (Finset.Ico 3 (U + 1)).filter (fun k => (k - 1) ∣ m),
        bandInd a b k * ((k - 1 : ℕ) : ℝ)) -
    (∑ k ∈ (Finset.Ico 1 (U - 1)).filter (fun k => (k + 1) ∣ m),
        bandInd a b k * ((k + 1 : ℕ) : ℝ)) =
      ∑ u ∈ (Finset.Ico 2 U).filter (fun u => u ∣ m),
        (u : ℝ) * (bandInd a b (u + 1) - bandInd a b (u - 1)) := by
  have h_sub :
      ∑ k ∈ (Finset.Ico 3 (U + 1)).filter (fun k => (k - 1) ∣ m),
          bandInd a b k * ((k - 1 : ℕ) : ℝ) =
        ∑ u ∈ (Finset.Ico 2 U).filter (fun u => u ∣ m),
          (u : ℝ) * bandInd a b (u + 1) := by
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
      exact ⟨by omega, hk.2⟩
    · intro k₁ hk₁ k₂ hk₂ h
      rw [Finset.mem_filter, Finset.mem_Ico] at hk₁ hk₂
      omega
    · intro u hu
      rw [Finset.mem_filter, Finset.mem_Ico] at hu
      refine ⟨u + 1, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨by omega, hu.2⟩
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Ico] at hk
      have : k - 1 + 1 = k := by omega
      rw [this, mul_comm]
  rw [h_sub, sum_filter_add_one_dvd_eq a b U m, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => by ring

/-- When `2 ≤ a`, `bandInd a b 1 = 0` and `bandInd a b 2 = 0`, so the `(k - 1) ∣ m` sum over
`Ico 1 (U + 1)` equals the `(k - 1) ∣ m` sum over `Ico 3 (U + 1)`. -/
lemma sum_Ico_one_filter_sub_one_dvd_eq_Ico_three {a b : ℝ} (ha2 : 2 ≤ a)
    (U m : ℕ) :
    ∑ k ∈ (Finset.Ico 1 (U + 1)).filter (fun k => (k - 1) ∣ m),
        bandInd a b k * ((k - 1 : ℕ) : ℝ) =
      ∑ k ∈ (Finset.Ico 3 (U + 1)).filter (fun k => (k - 1) ∣ m),
        bandInd a b k * ((k - 1 : ℕ) : ℝ) := by
  symm
  refine Finset.sum_subset ?_ ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
    exact ⟨⟨by omega, hk.1.2⟩, hk.2⟩
  · intro k hk₁ hk₃
    rw [Finset.mem_filter, Finset.mem_Ico] at hk₁ hk₃
    have hk_le : k ≤ 2 := by omega
    have hka : (k : ℝ) ≤ a := le_trans (by exact_mod_cast hk_le) ha2
    rw [bandInd_eq_zero_of_le hka, zero_mul]

end Erdos371
