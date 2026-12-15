import Submission.WaveData

/-! # Many large rows in a large slice -/

noncomputable section
open Filter Finset
namespace E773.LS

/-- Translate one active point to the origin. -/
private theorem narrow_card {A : Finset ℤ} {L : ℝ} (hL : 1 ≤ L)
    (hA : ∀ t ∈ A, ∀ u ∈ A, |(t:ℝ)-u| ≤ L) : (A.card:ℝ) ≤ 3 * L := by
  obtain h | ⟨u, hu⟩ := A.eq_empty_or_nonempty
  · rw [h, card_empty, Nat.cast_zero]; linarith
  have hc : A.card ≤ (bs ⌊L⌋₊).card := by
    apply card_le_card_of_injOn (fun t => t - u)
    · intro t ht
      apply mem_bs.mpr
      apply Nat.le_floor
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]
      exact hA t ht u hu
    · intro a _ b _ he
      exact sub_left_injective (b := u) he
  have hc' : (A.card:ℝ) ≤ ((bs ⌊L⌋₊).card:ℝ) := by exact_mod_cast hc
  rw [card_bs] at hc'
  push_cast at hc'
  linarith [Nat.floor_le (show 0 ≤ L by linarith)]

private theorem row_bound {s : Slice} {r n m : ℕ} {K : ℝ} (hs : s.Ok r n m K)
    (hm : 0 < m) (j : ℤ) : ‖s.row n j‖ ≤ 3 * K^2 * m := by
  let u : ℤ → ℂ := fun t => s.env ((j:ℝ)/n) ((t:ℝ)/n)
  let A := (bs (1000*n)).filter fun t => u t ≠ 0
  have hk : 0 ≤ K := zero_le_one.trans hs.1
  have hc : (A.card:ℝ) ≤ 3 * (K * m) :=
    narrow_card (one_le_mul_of_one_le_of_one_le hs.1 (by exact_mod_cast hm))
      fun t ht t' ht' => hs.2.2.2.2.2 _ _ _ (mem_filter.mp ht).2 (mem_filter.mp ht').2
  unfold Slice.row
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, norm_e, one_mul]
  calc
    _ = ∑ t ∈ A, ‖u t‖ := by
      unfold A; rw [sum_filter]
      apply sum_congr rfl
      intro t _
      change ‖u t‖ = _
      by_cases ht : u t = 0 <;> simp [ht]
    _ ≤ ∑ _t ∈ A, K := sum_le_sum fun t _ => hs.2.2.2.1 _ _
    _ = (A.card:ℝ) * K := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 3 * (K * m) * K := mul_le_mul_of_nonneg_right hc hk
    _ = _ := by ring

/-- Dilation samples each support point of `v` at most once. -/
private theorem sample_sq_le {n d : ℕ} {v : Fn} (hv : Supported n v) (hd : 0 < d) :
    ∑ j ∈ bs n, ‖v ((d:ℤ)*j)‖^2 ≤ ∑ j ∈ bs n, ‖v j‖^2 := by
  let I := (bs n).image fun j => (d:ℤ)*j
  let w : ℤ → ℝ := fun j => ‖v j‖^2
  have hi : Set.InjOn (fun j : ℤ => (d:ℤ)*j) (bs n) := fun _ _ _ _ h =>
    mul_left_cancel₀ (by positivity : (d:ℤ) ≠ 0) h
  have hsub : (I.filter fun j => w j ≠ 0) ⊆ bs n := by
    intro j hj
    by_contra h
    exact (mem_filter.mp hj).2 (by simp [w, hv j h])
  calc
    _ = ∑ j ∈ I, w j := (sum_image (f := w) hi).symm
    _ = ∑ j ∈ I with w j ≠ 0, w j := (sum_filter_ne_zero _).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _

private def rowEnergy (s : Slice) (n m : ℕ) : ℝ :=
  (∑ j ∈ bs n, ‖s.row n j‖^2) / ((n:ℝ) * (m:ℝ)^2)

private theorem trans_sq_le {s : Slice} {n m : ℕ} {v : Fn} (hd : 0 < s.d)
    (hn : 0 < n) (hm : 0 < m) (hv : Supported n v) :
    ‖s.trans n v‖^2 ≤ ((n:ℝ)*m)^2 * (Minimize.normSq (bs n) n v * rowEnergy s n m) := by
  unfold Slice.trans
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul, norm_e, mul_one]
  refine (sum_mul_sq_le_sq_mul_sq (bs n) (fun j => ‖v ((s.d:ℤ)*j)‖)
    (fun j => ‖s.row n j‖)).trans ?_
  refine (mul_le_mul_of_nonneg_right (sample_sq_le hv hd) (by positivity)).trans ?_
  rw [Minimize.sum_sq_eq _ (show (n:ℝ) ≠ 0 by positivity) v, rowEnergy]
  exact le_of_eq (by field_simp)

/-- Rows below the threshold account for at most half the energy. -/
private theorem count_rows {s : Slice} {n m : ℕ} {B : ℝ} (hn : 0 < n) (hm : 0 < m)
    (hu : ∀ j, ‖s.row n j‖ ≤ B * m) :
    (n:ℝ) * rowEnergy s n m ≤ 2 * B^2 *
      (((bs n).filter fun j => rowEnergy s n m * m ≤ 6 * B * ‖s.row n j‖).card:ℝ) := by
  let E := rowEnergy s n m
  let S := (bs n).filter fun j => E * m ≤ 6 * B * ‖s.row n j‖
  have he : 0 ≤ E := by unfold E rowEnergy; positivity
  have heq : ∑ j ∈ bs n, ‖s.row n j‖^2 = (n:ℝ) * (m:ℝ)^2 * E := by
    unfold E rowEnergy
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (by positivity)]
  have hsum : ∑ j ∈ bs n, ‖s.row n j‖^2 ≤
      3 * (n:ℝ) * (E * (m:ℝ)^2 / 6) + S.card * (B * m)^2 := by
    calc
      _ ≤ ∑ j ∈ bs n, (E * (m:ℝ)^2 / 6 +
          if E * m ≤ 6 * B * ‖s.row n j‖ then (B * m)^2 else 0) := by
        apply sum_le_sum
        intro j _
        split
        · exact (pow_le_pow_left₀ (norm_nonneg _) (hu j) 2).trans
            (le_add_of_nonneg_left (by positivity))
        · rename_i hl
          have ha := mul_le_mul_of_nonneg_right (le_of_not_ge hl) (Nat.cast_nonneg m : (0:ℝ) ≤ m)
          have hb := mul_le_mul_of_nonneg_right (hu j) (norm_nonneg (s.row n j))
          linear_combination hb + ha / 6
      _ = ((bs n).card:ℝ) * (E * (m:ℝ)^2 / 6) + S.card * (B * m)^2 := by
        rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      _ ≤ _ := by gcongr; exact_mod_cast card_bs_le hn
  rw [heq] at hsum
  change (n:ℝ) * E ≤ 2 * B^2 * S.card
  apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ)^2 by positivity)
  linear_combination 2 * hsum

theorem large_rows [Scale] {v : Fam} {s : ℕ → Slice} (hv : Ltwo v) (hs : Nice s)
    (hl : Large v s) : Rows s := by
  obtain ⟨k, hk, hok⟩ := hs
  let E i := rowEnergy (s i) (N i) (M i)
  -- Cauchy–Schwarz forces a non-tiny normalized second moment.
  have hcs : vc (fun i => (s i).trans (N i) (v i)) ^ 2 ≤
      (nH*mH)^2 * (sqH v * val E) := by
    to_ev
    filter_upwards [hok, hv.1, N_pos, M_pos] with i hi hvi hn hm
    exact trans_sq_le hi.2.1 hn hm hvi
  have ht := (SLe.pow hl 2).trans (SLe.of_le (sq_nonneg _) hcs)
  have hp := pow_ne_zero 2 (mul_pos nH_pos mH_pos).ne'
  have ht' := ht.div_right ((nH*mH)^2)
  rw [div_self hp, mul_div_cancel_left₀ _ hp] at ht'
  have hE : ¬Tiny (val E) := fun h => ht'.not_tiny not_tiny_one (hv.2.mul_tiny h)
  have hpos : 0 < val E := lt_of_le_of_ne
    (val_nonneg fun i => by unfold E rowEnergy; positivity)
    (fun h => hE (h ▸ tiny_zero))
  -- Apply the finite count with the uniform bound on each row.
  let B i := 3 * k i ^ 2
  have hB : Mild (val B) := (mild_num 3).mul (hk.pow 2)
  let S i := (bs (N i)).filter fun j => E i * M i ≤ 6 * B i * ‖(s i).row (N i) j‖
  have hc : nH * val E ≤ 2 * val B ^ 2 * sz S := by
    to_ev
    filter_upwards [hok, N_pos, M_pos] with i hi hn hm
    exact count_rows hn hm (row_bound hi hm)
  refine ⟨S, fun i => 6 * B i / E i, ?_, ((mild_num 6).mul hB).div hE, ?_⟩
  · apply SLe.intro (((mild_num 2).mul (hB.pow 2)).div hE) nH_pos.le
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    exact hc
  · filter_upwards [vlt.mp hpos] with i hi
    intro j hj
    obtain ⟨hj, h⟩ := mem_filter.mp hj
    refine ⟨hj, ?_⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ hi, mul_comm]
    exact h

end E773.LS
