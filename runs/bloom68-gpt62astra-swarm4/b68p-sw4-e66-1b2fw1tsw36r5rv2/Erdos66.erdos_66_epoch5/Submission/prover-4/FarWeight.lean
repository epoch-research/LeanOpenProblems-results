import Submission.StageData

/-! # Pointwise bounds on far selector weights

The stage `s` may be frozen: none of the bounds requires `A.stage x = s`.
-/

namespace Erdos66.Schedule.Ladder

variable {P : ℕ → ℕ → Prop} {a r F : ℕ → ℕ} {c : ℕ} {pad : Bool}
variable (S : Schedule.Ladder P a r F c pad) {lag : ℕ} {A : Geom.Layout}

/-- Before the first full period at `s`, the anchor is zero and the key is never selected. -/
theorem keyProb_keyAt_eq_zero_of_lt_B (H : S.Aligned lag A) {s x : ℕ} (hx : x < S.B s) :
    S.keyProb lag A (A.keyAt s x) = 0 := by
  rw [S.prob_keyAt H]
  apply Subtype.ext
  simp [probAt, anchor, Nat.div_eq_of_lt hx, S.B_pos lag]

/-- At scale `scale`, keep the raw-density boost outside the square root. -/
theorem keyProb_keyAt_le_factored (H : S.Aligned lag A) {s x n scale : ℕ}
    (hxn : x ≤ n) (hB : 2 * S.B s ≤ x) (hsx : scale ≤ 2 * x) (hs : 0 < scale) :
    (S.keyProb lag A (A.keyAt s x) : ℝ) ≤
      2 * (S.boost s : ℝ) * Real.sqrt (Real.log ((n : ℝ) + 1) / (scale : ℝ)) := by
  let z := S.anchor s x
  have hzn : (z : ℝ) ≤ n := by exact_mod_cast (S.anchor_le s x).trans hxn
  have hsz : (scale : ℝ) ≤ 4 * (z : ℝ) := by
    have hx := S.lt_anchor_add s x
    exact_mod_cast (show scale ≤ 4 * S.anchor s x by omega)
  have hs' : (0 : ℝ) < scale := Nat.cast_pos.mpr hs
  have hlog : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hrho : Kernel.ρ z ≤ 2 * Real.sqrt (Real.log ((n : ℝ) + 1) / scale) := by
    apply (Kernel.rho_le z).trans
    apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (div_nonneg hlog hs'.le)]
    calc
      Real.log ((z : ℝ) + 1) / (z + 1) ≤ Real.log ((n : ℝ) + 1) / ((scale : ℝ) / 4) :=
        div_le_div₀ hlog (Real.log_le_log (by positivity) (by linarith))
          (by positivity) (by linarith)
      _ = _ := by rw [div_div_eq_mul_div]; ring
  rw [S.prob_keyAt H]
  calc
    _ ≤ Kernel.ρ z * S.boost s := S.coe_probAt_le s z
    _ ≤ (2 * Real.sqrt (Real.log ((n : ℝ) + 1) / scale)) * S.boost s :=
      mul_le_mul_of_nonneg_right hrho (Nat.cast_nonneg _)
    _ = _ := by ring

/-- The same bound in terms of the stage period `B` and bottom period `D` only. -/
theorem keyProb_keyAt_le_sqrt (H : S.Aligned lag A) {s x n scale : ℕ}
    (hxn : x ≤ n) (hB : 2 * S.B s ≤ x) (hsx : scale ≤ 2 * x) (hs : 0 < scale) :
    (S.keyProb lag A (A.keyAt s x) : ℝ) ≤
      Real.sqrt (4 * (S.B s : ℝ) * Real.log ((n : ℝ) + 1) / ((S.D s : ℝ) * (scale : ℝ))) := by
  apply (S.keyProb_keyAt_le_factored H hxn hB hsx hs).trans
  have hD : (0 : ℝ) < S.D s := Nat.cast_pos.mpr (S.B_pos _)
  have hboost : (S.boost s : ℝ) ^ 2 ≤ (S.B s : ℝ) / S.D s := by
    rw [le_div_iff₀ hD, mul_comm]
    exact_mod_cast S.boost_sq_le s
  have hlog : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by simp)
  have hratio : 0 ≤ Real.log ((n : ℝ) + 1) / scale := div_nonneg hlog (Nat.cast_nonneg _)
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt hratio]
  calc
    _ = 4 * (S.boost s : ℝ) ^ 2 * (Real.log ((n : ℝ) + 1) / scale) := by ring
    _ ≤ 4 * ((S.B s : ℝ) / S.D s) * (Real.log ((n : ℝ) + 1) / scale) := by gcongr
    _ = _ := by ring

/-- Target-scale bound for the large summand, i.e. `y ≤ n` and `n ≤ 2*y`. -/
theorem keyProb_keyAt_le_target (H : S.Aligned lag A) {s y n : ℕ}
    (hyn : y ≤ n) (hB : 2 * S.B s ≤ y) (hny : n ≤ 2 * y) (hn : 0 < n) :
    (S.keyProb lag A (A.keyAt s y) : ℝ) ≤
      Real.sqrt (4 * (S.B s : ℝ) * Real.log ((n : ℝ) + 1) / ((S.D s : ℝ) * (n : ℝ))) :=
  S.keyProb_keyAt_le_sqrt H hyn hB hny hn

end Erdos66.Schedule.Ladder
