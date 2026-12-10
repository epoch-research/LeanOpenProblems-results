import Submission.Statements

/-! # Power estimates for the dense case

The per-cluster routing allowances are uniform over all clusters in the partition:
only their minimum order, maximum order, and the total exceptional order enter.
-/

namespace EG.DenseAux
open Filter

/-- Any fixed factor is eventually paid for by a strict gap in the exponent. -/
private theorem eventually_mul_pow_le (C : ℝ) {p q : ℝ} (h : p < q) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ p ≤ (n : ℝ) ^ q := by
  have gain := (tendsto_rpow_atTop (sub_pos.mpr h)).eventually_ge_atTop C
  filter_upwards [eventually_gt_atTop (0 : ℕ), gain.natCast_atTop] with n hn hg
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  calc
    _ ≤ (n : ℝ) ^ (q - p) * (n : ℝ) ^ p :=
      mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg hn'.le _)
    _ = _ := by rw [← Real.rpow_add hn', sub_add_cancel]

/-- Take `D = ⌊n^0.96⌋` and `B = ⌊n^0.97⌋`. The vertex budget has exponent at most
`0.99 < 0.994`, and the total routing volume has exponent `1.965 < 2 * 0.994`. -/
theorem eventually_budget : ∀ᶠ n : ℕ in atTop, ∀ A H : Vert,
    (n : ℝ) ^ (0.999 : ℝ) / 2 ≤ A.card → A.card ≤ n →
    (H.card : ℝ) ≤ 2 * (n : ℝ) ^ (0.99 : ℝ) →
    ClusterBudget A H ((n : ℝ) ^ (-0.005 : ℝ))
      ⌊(n : ℝ) ^ (0.96 : ℝ)⌋₊ ⌊(n : ℝ) ^ (0.97 : ℝ)⌋₊ := by
  have gain := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.994)).eventually_ge_atTop 4000
  filter_upwards [eventually_ge_atTop 1, gain.natCast_atTop,
    eventually_mul_pow_le 2 (by norm_num : (0.96 : ℝ) < 0.999),
    eventually_mul_pow_le 832 (by norm_num : (0.99 : ℝ) < 0.994),
    eventually_mul_pow_le 8400000 (by norm_num : (1.965 : ℝ) < 1.988)]
    with n hn hpower hsize hvertex hvolume A H hAlo hAhi hH
  let p (e : ℝ) := (n : ℝ) ^ e
  let D := ⌊p 0.96⌋₊
  let B := ⌊p 0.97⌋₊
  let a := p (-0.005)
  change ClusterBudget A H a D B
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn1
  have pos (x : ℝ) : 0 < p x := Real.rpow_pos_of_pos hn0 x
  have mono {x y : ℝ} (h : x ≤ y) : p x ≤ p y := Real.rpow_le_rpow_of_exponent_le hn1 h
  have mul (x y : ℝ) : p x * p y = p (x + y) := (Real.rpow_add hn0 x y).symm
  have ha : 0 < a := pos _
  have hD : (D : ℝ) ≤ p 0.96 := Nat.floor_le (pos _).le
  have hB : (B : ℝ) ≤ p 0.97 := Nat.floor_le (pos _).le
  change 4000 ≤ p 0.994 at hpower
  change 2 * p 0.96 ≤ p 0.999 at hsize
  change 832 * p 0.99 ≤ p 0.994 at hvertex
  change 8400000 * p 1.965 ≤ p 1.988 at hvolume
  change p 0.999 / 2 ≤ A.card at hAlo
  change (H.card : ℝ) ≤ 2 * p 0.99 at hH
  have hP : p 0.994 / 2 ≤ a * A.card := calc
    _ = a * (p 0.999 / 2) := by dsimp only [a]; rw [← mul_div_assoc, mul]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hAlo ha.le
  have len : (routingLength a : ℝ) ≤ 21 * p 0.005 := by
    have he : 20 / a = 20 * p 0.005 := by dsimp only [a, p]; rw [Real.rpow_neg hn0.le, div_inv_eq_mul]
    rw [routingLength, he]
    have h := Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0 : ℝ) ≤ 20) (pos 0.005).le)
    have hone : 1 ≤ p 0.005 := Real.one_le_rpow hn1 (by norm_num)
    linarith only [h, hone]
  refine ⟨ha, by linarith only [hP, hpower], Nat.floor_pos.mpr (Real.one_le_rpow hn1 (by norm_num)),
    Nat.floor_mono (mono (by norm_num : (0.96 : ℝ) ≤ 0.97)), ?_, ?_, ?_⟩
  · exact Nat.cast_le.mp (show (D : ℝ) ≤ A.card by linarith only [hD, hsize, hAlo])
  · have hBL : (B : ℝ) * routingLength a ≤ 21 * p 0.99 := calc
      _ ≤ p 0.97 * (21 * p 0.005) := mul_le_mul hB len (Nat.cast_nonneg _) (pos _).le
      _ = 21 * p (0.97 + 0.005) := by rw [mul_left_comm, mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mono (by norm_num)) (by norm_num)
    have hd' := hD.trans (mono (by norm_num : (0.96 : ℝ) ≤ 0.99))
    have hb' := hB.trans (mono (by norm_num : (0.97 : ℝ) ≤ 0.99))
    linarith only [hd', hH, hb', hBL, hvertex, hP]
  · have hmass : (A.card : ℝ) ≤ p 1 := by simpa only [p, Real.rpow_one] using Nat.cast_le.mpr hAhi
    have used : ((A.card : ℝ) * D) * routingLength a ≤ 21 * p 1.965 := calc
      _ ≤ (p 1 * p 0.96) * (21 * p 0.005) :=
        mul_le_mul (mul_le_mul hmass hD (Nat.cast_nonneg _) (pos 1).le) len
          (Nat.cast_nonneg _) (mul_nonneg (pos _).le (pos _).le)
      _ = _ := by rw [mul_left_comm (p 1 * p 0.96) 21, mul, mul]; norm_num
    have available : p 1.988 / 4 ≤ (a * A.card) ^ 2 := calc
      _ = (p 0.994 / 2) ^ 2 := by rw [div_pow, sq (p 0.994), mul]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (div_nonneg (pos _).le (by norm_num)) hP 2
    linarith only [used, hvolume, available]

/-- The coarse partition bound on the collapsed support is already linear in `n`. -/
theorem rough_scale {n w : ℕ} (hn : 1 ≤ n) (hw : (w : ℝ) ≤ 4 * (n : ℝ) ^ (0.99 : ℝ)) :
    (w : ℝ) ^ (1.005 : ℝ) ≤ (4 : ℝ) ^ (1.005 : ℝ) * n := calc
  _ ≤ (4 * (n : ℝ) ^ (0.99 : ℝ)) ^ (1.005 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) hw (by norm_num)
  _ = (4 : ℝ) ^ (1.005 : ℝ) * (n : ℝ) ^ (0.99 * 1.005 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _), ← Real.rpow_mul (Nat.cast_nonneg _)]
  _ ≤ (4 : ℝ) ^ (1.005 : ℝ) * (n : ℝ) ^ (1 : ℝ) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num))
      (by positivity)
  _ = _ := by rw [Real.rpow_one]

end EG.DenseAux
