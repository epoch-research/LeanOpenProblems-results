import Submission.LiftDefs

/-!
# Powers of the padded triangular matrix

Each factor of `lpad C` increases the row index by at least one. On the boundary of
this support there is just one path from column zero: it takes only unit steps, with
weights given by the diagonal of `C`.
-/

namespace DSSCounter

variable {d : ℕ} (C : Matrix (Fin d) (Fin d) ℤ)
    (htri : ∀ i j, i < j → C i j = 0)

include htri

/-- Padding a lower triangular matrix makes it strictly lower triangular. -/
theorem lpad_apply_eq_zero_of_le (i j : Fin (d + 1)) (h : i ≤ j) : lpad C i j = 0 := by
  revert h
  refine Fin.cases (by simp [lpad]) (fun r => ?_) i
  refine Fin.lastCases (by simp [lpad]) (fun c => ?_) j
  intro h
  simpa only [lpad, Fin.cons_succ, Fin.snoc_castSucc] using htri r c (show r < c from h)

/-- In a `k`-fold product the row must exceed the column by at least `k`. -/
theorem lpad_pow_apply_eq_zero (k : ℕ) (i j : Fin (d + 1)) (h : i.val < j.val + k) :
    (lpad C ^ k) i j = 0 := by
  induction k generalizing i j with
  | zero =>
    have hij : i ≠ j := by rintro rfl; omega
    simp [hij]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro m _
    by_cases him : i ≤ m
    · rw [lpad_apply_eq_zero_of_le C htri i m him, zero_mul]
    · have hmi : m.val < i.val := lt_of_not_ge him
      rw [ih m j (by omega), mul_zero]

/-- The padded matrix in dimension `d + 1` is nilpotent of index at most `d + 1`. -/
theorem lpad_pow_succ_eq_zero : lpad C ^ (d + 1) = 0 := by
  ext i j
  exact lpad_pow_apply_eq_zero C htri _ i j (by have := i.isLt; omega)

/-- The geometric sum in `invLift` is a right inverse of `uLift`. -/
theorem uLift_mul_invLift (t : ℤ) : uLift C t * invLift C t = 1 := by
  let x := (-t) • lpad C
  have hx : x ^ (d + 1) = 0 := by
    simp only [x, smul_pow, lpad_pow_succ_eq_zero C htri, smul_zero]
  have hi : invLift C t = ∑ j ∈ Finset.range (d + 1), x ^ j := by simp only [invLift, x, smul_pow]
  have hu : uLift C t = 1 - x := by simp [uLift, x]
  rw [hu, hi, mul_neg_geom_sum, hx, sub_zero]

/-- The boundary entry in column zero is the product of the first `k` diagonal entries. -/
private theorem lpad_pow_col_zero (k : ℕ) (hk : k ≤ d) :
    (lpad C ^ k) ⟨k, Nat.lt_succ_of_le hk⟩ 0 = ∏ j : Fin k, C (j.castLE hk) (j.castLE hk) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let a : Fin d := ⟨k, hk⟩
    change (lpad C ^ (k + 1)) a.succ 0 = _
    rw [pow_succ', Matrix.mul_apply, Finset.sum_eq_single_of_mem a.castSucc (Finset.mem_univ _)]
    · have haa : lpad C a.succ a.castSucc = C a a := by simp [lpad]
      have hprev : (lpad C ^ k) a.castSucc 0 = _ := ih (Nat.le_of_lt a.isLt)
      rw [haa, hprev, Fin.prod_univ_castSucc, mul_comm]
      rfl
    · intro m _ hne
      by_cases hm : m.val < k
      · rw [lpad_pow_apply_eq_zero C htri k m 0 (by simpa using hm), mul_zero]
      · have hmk : m.val ≠ k := fun heq => hne (Fin.ext heq)
        have ham : a.succ ≤ m := by change k + 1 ≤ m.val; omega
        rw [lpad_apply_eq_zero_of_le C htri _ _ ham, zero_mul]

/-- The degree-`d` contribution in the first column of the final row. -/
theorem lpad_pow_last_zero : (lpad C ^ d) (Fin.last d) 0 = ∏ j, C j j :=
  lpad_pow_col_zero C htri d le_rfl

/-- All other columns in that row have vanishing degree-`d` contribution. -/
theorem lpad_pow_last_succ (j : Fin d) : (lpad C ^ d) (Fin.last d) j.succ = 0 :=
  lpad_pow_apply_eq_zero C htri d _ _ (by change d < (j.val + 1) + d; omega)

omit htri

open Filter
open scoped Topology

/-- Dividing a finite power sum by the largest power selects its last coefficient,
including when that coefficient vanishes. -/
private theorem tendsto_sum_range_div_pow (a : ℕ → ℝ) (d : ℕ) :
    Tendsto (fun t : ℕ => (∑ j ∈ Finset.range (d + 1), a j * (t : ℝ) ^ j) / (t : ℝ) ^ d)
      atTop (𝓝 (a d)) := by
  have hterm (j : ℕ) (hj : j ∈ Finset.range d) :
      Tendsto (fun t : ℕ => a j * (t : ℝ) ^ j / (t : ℝ) ^ d) atTop (𝓝 0) := by
    have h := (tendsto_pow_div_pow_atTop_zero (𝕜 := ℝ) (Finset.mem_range.mp hj)).comp
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_apply, mul_div_assoc, mul_zero] using h.const_mul (a j)
  have hsum := tendsto_finsetSum (Finset.range d) hterm
  have htop : Tendsto (fun t : ℕ => a d * (t : ℝ) ^ d / (t : ℝ) ^ d) atTop (𝓝 (a d)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with t ht
    exact (mul_div_cancel_right₀ _ (pow_ne_zero d (Nat.cast_ne_zero.mpr ht.ne'))).symm
  simpa only [Finset.sum_range_succ, add_div, Finset.sum_div, Finset.sum_const_zero, zero_add]
    using hsum.add htop

/-- Entrywise version of leading-coefficient extraction from the inverse's geometric sum. -/
private theorem tendsto_invLift_div_pow (r c : Fin (d + 1)) :
    Tendsto (fun t : ℕ => (invLift C (t : ℤ) r c : ℝ) / (t : ℝ) ^ d) atTop
      (𝓝 ((-1 : ℝ) ^ d * ((lpad C ^ d) r c : ℝ))) := by
  let a (j : ℕ) : ℝ := (-1 : ℝ) ^ j * ((lpad C ^ j) r c : ℝ)
  apply (tendsto_sum_range_div_pow a d).congr
  intro t
  apply congrArg (fun x : ℝ => x / (t : ℝ) ^ d)
  simp only [invLift, Matrix.sum_apply, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [a, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_natCast, neg_pow (t : ℝ)]
  exact mul_right_comm _ _ _

/-- In dimension zero the lift has a single, constant weight. -/
@[simp] theorem liftWeight_zero_dim (C : Matrix (Fin 0) (Fin 0) ℤ) (t : ℤ) (i : Fin (0 + 1)) :
    liftWeight C t i = 1 := by
  have hi : i = Fin.last 0 := Fin.ext (by have := i.isLt; change i.val = 0; omega)
  rw [hi]
  simp [liftWeight, invLift, Fin.snoc_zero]

include htri

/-- Each lift weight has the same normalized limit. No positivity or nonvanishing
hypothesis on the diagonal is needed, and `d = 0` is allowed. -/
theorem tendsto_liftWeight_div_pow (i : Fin (d + 1)) :
    Tendsto (fun t : ℕ => (liftWeight C (t : ℤ) i : ℝ) / (t : ℝ) ^ d) atTop
      (𝓝 ((-1 : ℝ) ^ d * ((∏ j, C j j : ℤ) : ℝ))) := by
  have h0 := tendsto_invLift_div_pow C (Fin.last d) 0
  rw [lpad_pow_last_zero C htri] at h0
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [liftWeight, Fin.snoc_last, add_zero] using h0
  · have hj := tendsto_invLift_div_pow C (Fin.last d) j.succ
    rw [lpad_pow_last_succ C htri j, Int.cast_zero, mul_zero] at hj
    simpa only [liftWeight, Fin.snoc_castSucc, Int.cast_add, add_div, add_zero] using h0.add hj

/-- With positive diagonal, one threshold works simultaneously for all coordinates. -/
theorem eventually_abs_liftWeight_le (hdiag : ∀ j, 0 < C j j) :
    ∀ᶠ t : ℕ in atTop, ∀ i, |liftWeight C (t : ℤ) i| ≤ 2 * (∏ j, C j j) * (t : ℤ) ^ d := by
  let P : ℤ := ∏ j, C j j
  have hpos : 0 < P := Finset.prod_pos (fun j _ => hdiag j)
  have hposR : (0 : ℝ) < P := by exact_mod_cast hpos
  apply eventually_all.mpr
  intro i
  have h := (tendsto_liftWeight_div_pow C htri i).abs
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hposR] at h
  filter_upwards [h.eventually_lt_const (show (P : ℝ) < 2 * (P : ℝ) by linarith),
    eventually_gt_atTop (0 : ℕ)] with t ht htpos
  have hp : 0 < (t : ℝ) ^ d := by positivity
  rw [abs_div, abs_of_pos hp] at ht
  apply (Int.cast_le (R := ℝ)).mp
  simpa only [Int.cast_abs, Int.cast_mul, Int.cast_ofNat, Int.cast_pow, Int.cast_natCast] using
    (div_le_iff₀ hp).mp ht.le

end DSSCounter
