import Mathlib

open Filter

namespace Erdos1057

private lemma scales_step {c n i : ℕ} (h : c ≤ n) : c * n ^ i ≤ n ^ (i + 1) := by
  rw [pow_succ']
  exact Nat.mul_le_mul_right _ h

private lemma scales_log (a L : ℕ) {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    (r : ℝ) * L * Real.log ↑(n ^ (n ^ (a + 4))) ≤ ↑(L * n ^ (a + 6)) := by
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow]
  calc
    _ ≤ (n : ℝ) * L * ((n : ℝ) ^ (a + 4) * n) := by
      have hl : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hr.trans hrn)
      gcongr
      exact Real.log_le_self (Nat.cast_nonneg _)
    _ = _ := by
      rw [pow_succ' (n : ℝ) (a + 5), pow_succ (n : ℝ) (a + 4), mul_assoc, mul_left_comm]

theorem aux_scales {a u r R : ℕ} (ha : 1 ≤ a) (hu : 10 * (a + 16) * (a + 3) ≤ u) (hr : 1 ≤ r) :
    ∀ᶠ n : ℕ in atTop, ∀ L s : ℕ, 1 ≤ L → L ≤ n ^ (2 * u * a * n ^ a) → s ≤ R →
    let J := 10 * (a + 16) * (a + 3) * n ^ (a + 1)
    let W := n ^ J
    let Z := n ^ (n ^ (a + 4))
    let V := n ^ (n ^ (a + 5))
    let e := 1 / (n : ℝ) ^ (a + 4)
    L ≤ n ^ (n ^ (a + 1)) ∧ L ^ 2 ≤ Z ∧ (L * W) ^ 2 ≤ Z ∧ W ^ 2 ≤ V ∧ Z ^ s ≤ V ∧
    n ^ u ≤ W ∧ s ≤ n ^ (a + 2) ∧ 4 * (96 * r * s) * J ≤ n ^ (a + 2) ∧
    16 * (96 * r * s) * (n * J) ≤ n ^ (a + 3) ∧ 16 * (96 * r * s) ≤ n ∧
    e ≤ 1 / 2 ∧ (J : ℝ) * e ≤ 1 / 2 ∧
    ∃ B : ℕ, 1 ≤ B ∧ (r : ℝ) * L * Real.log Z ≤ B ∧ 16 * B ^ s ≤ n ^ (n ^ (a + 1)) ∧
      (4 * s ^ 2 + 1) * B ≤ Z := by
  let H := 10 * (a + 16) * (a + 3)
  let C := 2 * u * a + 1
  filter_upwards [eventually_ge_atTop (16 : ℕ), eventually_ge_atTop (a + 6),
    eventually_ge_atTop (4 * u), eventually_ge_atTop r, eventually_ge_atTop R,
    eventually_ge_atTop C, eventually_ge_atTop (1 + C * R),
    eventually_ge_atTop (4 * R ^ 2 + 1), eventually_ge_atTop (16 * (96 * r * R) * H)]
    with n h16 han h4u hrn hRn hC hCR hR2 hRH
  intro L s hL hLmax hs J W Z V e
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 16) h16
  have hsn := hs.trans hRn
  have hH : 0 < H := by unfold H; positivity
  let K := n ^ (a + 1)
  have hnK : n ≤ K := Nat.le_self_pow (Nat.succ_ne_zero a) n
  have hKJ : K ≤ J := Nat.le_mul_of_pos_left K hH
  have hJ : 1 ≤ J := (hnK.trans hKJ).trans' hn
  have hKW : n ^ K ≤ W := Nat.pow_le_pow_right hn hKJ
  have hnW : n ≤ W := Nat.le_self_pow (Nat.ne_of_gt hJ) n

  -- The extra factor in B costs at most n^a in its exponent.
  let B := L * n ^ (a + 6)
  have hLB : L ≤ B := Nat.le_mul_of_pos_right _ (Nat.pow_pos hn)
  have hB : B ≤ n ^ (C * n ^ a) := by
    calc
      B ≤ n ^ (2 * u * a * n ^ a) * n ^ (n ^ a) :=
        Nat.mul_le_mul hLmax (Nat.pow_le_pow_right hn
          (han.trans (Nat.le_self_pow (Nat.ne_of_gt ha) n)))
      _ = n ^ (C * n ^ a) := by unfold C; rw [← pow_add, add_mul, one_mul]
  have hBK : B ≤ n ^ K := hB.trans (Nat.pow_le_pow_right hn (scales_step hC))
  have hLK := hLB.trans hBK
  have hLW := hLK.trans hKW
  have hBs : 16 * B ^ s ≤ n ^ K := by
    have hCs : 1 + C * s ≤ n :=
      (Nat.add_le_add_left (Nat.mul_le_mul_left C hs) 1).trans hCR
    calc
      16 * B ^ s ≤ n ^ (n ^ a) * (n ^ (C * n ^ a)) ^ s :=
        Nat.mul_le_mul (h16.trans (Nat.le_self_pow (Nat.pow_pos hn).ne' n))
          (Nat.pow_le_pow_left hB s)
      _ = n ^ ((1 + C * s) * n ^ a) := by
        rw [← pow_mul, ← pow_add, add_mul 1 (C * s), one_mul, Nat.mul_right_comm C (n ^ a) s]
      _ ≤ n ^ K := Nat.pow_le_pow_right hn (scales_step hCs)

  -- A common bound for the squares, using L ≤ W and W^4 ≤ Z.
  have h4H : 4 * H ≤ n := (Nat.mul_le_mul_left 4 hu).trans h4u
  have h4J : J * 4 ≤ n ^ (a + 4) := by
    calc
      J * 4 = 4 * H * n ^ (a + 1) := by rw [mul_comm J, mul_assoc 4 H]
      _ ≤ n ^ (a + 2) := scales_step h4H
      _ ≤ n ^ (a + 4) := Nat.pow_le_pow_right hn (Nat.le_add_right (a + 2) 2)
  have hW4 : (W * W) ^ 2 ≤ Z := by
    calc
      (W * W) ^ 2 = W ^ 4 := by rw [← sq W]; exact (pow_mul W 2 2).symm
      _ = n ^ (J * 4) := (pow_mul n J 4).symm
      _ ≤ Z := Nat.pow_le_pow_right hn h4J
  have hW2 : W ^ 2 ≤ Z :=
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right W (show 0 < W from Nat.pow_pos hn)) 2).trans hW4
  have hZV : Z ≤ V := Nat.pow_le_pow_right hn (Nat.pow_le_pow_right hn (Nat.le_succ (a + 4)))
  have hZs : Z ^ s ≤ V := by
    calc
      Z ^ s = n ^ (s * n ^ (a + 4)) := by rw [mul_comm s, pow_mul]
      _ ≤ V := Nat.pow_le_pow_right hn (scales_step hsn)
  have huJ : u ≤ J :=
    ((Nat.le_mul_of_pos_left u (by decide : 0 < 4)).trans h4u).trans (hnK.trans hKJ)

  -- Bound the coefficient of n^(a+1) uniformly for all s ≤ R.
  have hsH : 16 * (96 * r * s) * H ≤ n :=
    (Nat.mul_le_mul_right H (Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left _ hs))).trans hRH
  have hsJ : 16 * (96 * r * s) * J ≤ n ^ (a + 2) := by
    change 16 * (96 * r * s) * (H * n ^ (a + 1)) ≤ _
    rw [← mul_assoc]
    exact scales_step hsH
  have hJe : (J : ℝ) * e ≤ 1 / 2 := by
    unfold e
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    exact_mod_cast (Nat.mul_le_mul_left J (by decide : 2 ≤ 4)).trans h4J
  have he : e ≤ 1 / 2 :=
    (le_mul_of_one_le_left (by unfold e; positivity) (Nat.one_le_cast.mpr hJ)).trans hJe
  refine ⟨hLK, (Nat.pow_le_pow_left hLW 2).trans hW2,
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right W hLW) 2).trans hW4, hW2.trans hZV, hZs,
    Nat.pow_le_pow_right hn huJ, hsn.trans (Nat.le_self_pow (Nat.succ_ne_zero (a + 1)) n),
    ?_, ?_, (Nat.le_mul_of_pos_right _ hH).trans hsH, he, hJe,
    B, hL.trans hLB, scales_log a L hr hrn, hBs, ?_⟩
  · exact (Nat.mul_le_mul_right J
      (Nat.mul_le_mul_right (96 * r * s) (by decide : 4 ≤ 16))).trans hsJ
  · rw [mul_left_comm, pow_succ' n (a + 2)]
    exact Nat.mul_le_mul_left n hsJ
  · have hs2 : 4 * s ^ 2 + 1 ≤ n :=
      (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hs 2)) 1).trans hR2
    calc
      _ ≤ W * W := Nat.mul_le_mul (hs2.trans hnW) (hBK.trans hKW)
      _ = W ^ 2 := (sq W).symm
      _ ≤ Z := hW2

end Erdos1057
