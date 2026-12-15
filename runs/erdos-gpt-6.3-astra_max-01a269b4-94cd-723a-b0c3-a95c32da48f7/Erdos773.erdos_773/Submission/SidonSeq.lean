import Submission.SidonData

/-! # Choosing a scale with non-tiny density -/
noncomputable section
open Filter Topology
namespace E773

/-- Failure of a power saving gives arbitrarily large witnesses. Round each one
up to the least covering `k`th power, losing at most a fixed factor `2 ^ k`. -/
private theorem sidon_scale_point (h : ¬ Saving) {k : ℕ} (hk : k ≠ 0) (i : ℕ) :
    ∃ m r : ℕ, i < m ∧ i < r ∧ m ≤ r ^ k ∧ r ^ k ≤ 2 ^ k * m ∧
      (m : ℝ) ^ (1 - 1 / ((i : ℝ) + 1)) ≤ maxSquares m := by
  obtain ⟨m, hmi, hmax⟩ : ∃ m : ℕ, (i + 1) ^ k < m ∧
      (m : ℝ) ^ (1 - 1 / ((i : ℝ) + 1)) ≤ maxSquares m := by
    by_contra! hb
    exact h ⟨1 / ((i : ℝ) + 1), by positivity, (eventually_gt_atTop ((i + 1) ^ k)).mono hb⟩
  have hex : ∃ r : ℕ, m ≤ r ^ k := ⟨m, Nat.le_self_pow hk m⟩
  let r := Nat.find hex
  have hr : m ≤ r ^ k := Nat.find_spec hex
  have hir : i + 1 < r := (Nat.pow_lt_pow_iff_left hk).mp (hmi.trans_le hr)
  have hprev : (r - 1) ^ k < m := lt_of_not_ge <|
    Nat.find_min hex (show r - 1 < r by omega)
  refine ⟨m, r, (Nat.le_self_pow hk (i + 1)).trans hmi.le, by omega, hr, ?_, hmax⟩
  calc
    r ^ k ≤ (2 * (r - 1)) ^ k := Nat.pow_le_pow_left (by omega) _
    _ = 2 ^ k * (r - 1) ^ k := Nat.mul_pow _ _ _
    _ ≤ 2 ^ k * m := Nat.mul_le_mul_left _ hprev.le

/-- Since `D` is fixed, the loss from the varying exponent is bounded by
`R ^ s` eventually for every positive `s`. -/
private theorem sidon_loss_mild [Scale] (m : ℕ → ℕ) (hm : ∀ i, m i ≤ N i) :
    Mild (val fun i => (m i : ℝ) ^ (1 / ((i : ℝ) + 1))) := by
  refine mild_of_rpow' (val_nonneg fun _ => by positivity) ?_
  intro s hs
  have he : Tendsto (fun i : ℕ => ((2 * D : ℕ) : ℝ) * (1 / ((i : ℝ) + 1))) U (𝓝 0) := by
    apply Tendsto.mono_left _ Nat.hyperfilter_le_atTop
    simpa only [mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((2 * D : ℕ) : ℝ)
  to_ev
  filter_upwards [R_pos, he.eventually (gt_mem_nhds hs)] with i hr hi
  have hmi : (m i : ℝ) ≤ (R i : ℝ) ^ (2 * D) := by
    rw [← Nat.cast_pow, Nat.cast_le, pow_mul]
    exact hm i
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hmi (by positivity)).trans ?_
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ R i from hr)) hi.le

private theorem sidon_big_sequence_aux (h : ¬ Saving) (d : ℕ) (hd : 100000 ≤ d) :
    BigSequence := by
  have hk : 2 * d ≠ 0 := by omega
  choose m r hm hr hmr hrm hmax using sidon_scale_point h hk
  have hg : Tendsto r U atTop :=
    tendsto_atTop_mono (f := id) (fun i => (hr i).le)
      (tendsto_id.mono_left Nat.hyperfilter_le_atTop)
  let sc : Scale := ⟨r, hg, d, hd⟩
  have hN (i : ℕ) : N i = r i ^ (2 * d) := (pow_mul (r i) 2 d).symm
  have hmn (i : ℕ) : m i ≤ N i := (hmr i).trans_eq (hN i).symm
  refine ⟨sc, m, .of_forall hmn, ?_⟩
  -- Neither rounding nor the loss in the witness exponent costs a fixed power of R.
  have hnm : nH ≪ₛ vn m := by
    apply SLe.intro (mild_const ((2 ^ (2 * d) : ℕ) : ℝ)) nH_pos.le
    to_ev
    refine .of_forall fun i => ?_
    rw [hN i, ← Nat.cast_mul, Nat.cast_le]
    exact hrm i
  have hmx : vn m ≪ₛ vn (fun i => maxSquares (m i)) := by
    apply SLe.intro (sidon_loss_mild m hmn) (vn_nonneg m)
    to_ev
    refine .of_forall fun i => ?_
    have hp : 0 < (m i : ℝ) := Nat.cast_pos.mpr ((Nat.zero_le i).trans_lt (hm i))
    calc
      (m i : ℝ) = (m i : ℝ) ^ (1 / ((i : ℝ) + 1)) *
          (m i : ℝ) ^ (1 - 1 / ((i : ℝ) + 1)) := by
        rw [← Real.rpow_add hp, add_sub_cancel, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmax i) (by positivity)
  have hden := (hnm.trans hmx).div_right nH
  rw [div_self nH_pos.ne'] at hden
  exact hden.not_tiny not_tiny_one

theorem big_sequence (h : ¬ Saving) : BigSequence :=
  sidon_big_sequence_aux h 100000 le_rfl

end E773
