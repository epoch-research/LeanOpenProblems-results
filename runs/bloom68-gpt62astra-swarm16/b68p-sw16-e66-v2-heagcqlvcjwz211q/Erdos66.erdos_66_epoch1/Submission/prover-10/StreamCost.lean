import Submission.StreamCounts

/-! # Arithmetic bounds for the sparse key graph

The shell bounds here keep the *old shell* and *new shell* free portions
separate. An unspecified selector probability anywhere in the stage is bounded by `t`.
No distributional hypotheses are used in these estimates.
-/

namespace Erdos66.Stream.Cost

open Finset

variable {C : Configuration} {G : ℕ → ℕ}

/-- Real place value. -/
abbrev Q (C : Configuration) (i : ℕ) : ℝ := (place C.B i : ℕ)
/-- Uniform probability-square cap from selector calibration. -/
def admissible (C : Configuration) (i : ℕ) (t : ℝ) : Prop :=
  t ^ 2 ≤ Real.log (Q C (i+1)) * Q C (C.hi i) / (Q C (C.lo i) * Q C i)

private theorem qpos (P : CountsHyp C G) (i : ℕ) : 0 < Q C i :=
  Nat.cast_pos.mpr <| WindowCounts.place_pos P.base_pos _

private theorem qpos' (P : CountsHyp C G) (i : ℕ) : 0 < place C.B i := WindowCounts.place_pos P.base_pos _

private theorem logQ_nn (P : CountsHyp C G) (i : ℕ) : 0 ≤ Real.log (Q C i) :=
  Real.log_nonneg (by exact_mod_cast (show 1 ≤ place C.B i from qpos' P i))

private theorem qsucc (C : Configuration) (i : ℕ) : Q C (i+1) = Q C i * C.B i := by
  simp only [Q, place, prod_range_succ, Nat.cast_mul]

theorem far_sq (P : CountsHyp C G) {i j : ℕ} {a b : ℝ} (n : ℕ)
    (hlo : C.lo i ≤ C.lo j) (hu : C.hi i ≤ i+1) (hfar : i+1 ≤ C.hi j)
    (ha : admissible C i a) (hb : admissible C j b) :
    ((C.rawPairs i j n).card * a * b)^2 ≤
      (weightLoss G (C.lo i) (i+1) : ℝ)^2 * Real.log (Q C (i+1)) * Real.log (Q C (j+1)) *
      (C.B i : ℝ) * (Q C (C.hi j) / Q C j) := by
  have H : ((C.rawPairs i j n).card : ℝ)^2 ≤
      (weightLoss G (C.lo i) (i+1) : ℝ)^2 *
      (Q C (C.lo i) * ((place C.B (i+1) / place C.B (C.hi i) : ℕ) : ℝ)) * Q C (C.lo j) :=
    by exact_mod_cast P.far_raw_sq n hlo hu hfar
  rw [Nat.cast_div_charZero (place_dvd hu)] at H
  change ((C.rawPairs i j n).card : ℝ)^2 ≤ _ * (Q C (C.lo i) * (Q C (i+1) / Q C (C.hi i))) * _ at H
  rw [mul_pow, mul_pow]
  change a^2 ≤ _ / _ at ha
  change b^2 ≤ _ / _ at hb
  apply (mul_le_mul_of_nonneg (mul_le_mul_of_nonneg H ha (sq_nonneg _) ((sq_nonneg _).trans ha)) hb
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)) ((sq_nonneg _).trans hb)).trans_eq
  rw [qsucc C i]
  field_simp [ne_of_gt (qpos P _)]


theorem left_sq (P : CountsHyp C G) {i j : ℕ} {b : ℝ} (n : ℕ) (s : Key)
    (hlo : C.lo i ≤ C.lo j) (hu : C.hi i ≤ C.hi j) (hb : admissible C j b) :
    ((C.fiber i j n (some s) none).card * b)^2 ≤
      (weightLoss G (C.lo i) (i+1) : ℝ)^2 * Real.log (Q C (j+1)) * (Q C (C.hi j) / Q C j) := by
  have H : ((C.fiber i j n (some s) none).card : ℝ)^2 ≤
    (weightLoss G (C.lo i) (i+1) : ℝ)^2 * Q C (C.lo j) :=
    by exact_mod_cast P.left_fiber_sq n s hlo hu
  change b^2 ≤ _ / _ at hb
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg H hb (sq_nonneg _) ((sq_nonneg _).trans hb)).trans_eq
  field_simp [ne_of_gt (qpos P _)]

theorem right_sq (P : CountsHyp C G) {i j : ℕ} {a : ℝ} (n : ℕ) (s : Key)
    (hlo : C.lo i ≤ C.lo j) (hu : C.hi i ≤ i+1) (ha : admissible C i a) :
    ((C.fiber i j n none (some s)).card * a)^2 ≤
      (weightLoss G (C.lo i) (i+1) : ℝ)^2 * Real.log (Q C (i+1)) *
      ((C.B i : ℝ) / Q C (C.lo i)) := by
  have H : ((C.fiber i j n none (some s)).card : ℝ)^2 ≤
      (weightLoss G (C.lo i) (i+1) : ℝ)^2 * ((place C.B (i+1)/place C.B (C.hi i):ℕ):ℝ) :=
    by exact_mod_cast P.right_fiber_sq n s hlo hu
  rw [Nat.cast_div_charZero (place_dvd hu)] at H
  change ((C.fiber i j n none (some s)).card : ℝ)^2 ≤ _ * (Q C (i+1) / Q C (C.hi i)) at H
  change a^2 ≤ _ / _ at ha
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg H ha (sq_nonneg _) ((sq_nonneg _).trans ha)).trans_eq
  rw [qsucc C i]
  field_simp [ne_of_gt (qpos P _)]

/-- A deliberately loose set of scalar inequalities that the growth schedule must supply.
`Z` is the current bit-scale parameter (roughly log of the shell divided by its rank).
Affording a factor of `exp (4*Z)` in local losses is enough, as shown below. -/
structure Envelope (C : Configuration) (G : ℕ → ℕ) (i : ℕ) (Z : ℝ) : Prop where
  nonneg : 0 ≤ Z
  overhead : (weightLoss G (C.lo i) (i+1) : ℝ) ≤ Real.exp (4*Z)
  log_upper : Real.log (Q C (i+1)) ≤ Real.exp (4*Z)
  radix_upper : (C.B i : ℝ) ≤ Real.exp (64*Z)
  low_lower : Real.exp (192*Z) ≤ Q C (C.lo i)
  high_upper : Q C (C.hi i) / Q C i ≤ Real.exp (-(1024*Z))

private theorem extract {x z : ℝ} (hsq : x^2 ≤ Real.exp ((-20)*z)) : x ≤ Real.exp ((-10)*z) := by
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  simpa only [sq, ← Real.exp_add, show (-10)*z + (-10)*z = (-20)*z by ring] using hsq

/-- Expected raw FAR count in a single ordered shell pair, uniformly over target `n`. -/
theorem far_cost (P : CountsHyp C G) {i j : ℕ} {a b X Y : ℝ} (n : ℕ)
    (hlo : C.lo i ≤ C.lo j) (hu : C.hi i ≤ i+1) (hfar : i+1 ≤ C.hi j)
    (ha : admissible C i a) (hb : admissible C j b)
    (hX : Envelope C G i X) (hY : Envelope C G j Y) (hXY : X ≤ Y) :
    (C.rawPairs i j n).card * a * b ≤ Real.exp ((-10)*Y) := by
  apply extract
  apply (far_sq P n hlo hu hfar ha hb).trans
  have hscale : 0 ≤ Q C (C.hi j) / Q C j := div_nonneg (qpos P _).le (qpos P _).le
  calc
    _ ≤ Real.exp (4*X)^2 * Real.exp (4*X) * Real.exp (4*Y) * Real.exp (64*X) * Real.exp (-(1024*Y)) := by
      gcongr
      · exact hX.overhead
      · exact hX.log_upper
      · exact hY.log_upper
      · exact hX.radix_upper
      · exact hY.high_upper
    _ ≤ _ := by simp only [sq, ← Real.exp_add, Real.exp_le_exp]; linarith [hY.nonneg]

/-- Conditional activation cost at a fixed left key. -/
theorem left_cost (P : CountsHyp C G) {i j : ℕ} {b X Y : ℝ} (n : ℕ) (s : Key)
    (hlo : C.lo i ≤ C.lo j) (hu : C.hi i ≤ C.hi j) (hb : admissible C j b)
    (hX : Envelope C G i X) (hY : Envelope C G j Y) (hXY : X ≤ Y) :
    (C.fiber i j n (some s) none).card * b ≤ Real.exp ((-10)*Y) := by
  apply extract
  apply (left_sq P n s hlo hu hb).trans
  have hscale : 0 ≤ Q C (C.hi j) / Q C j := div_nonneg (qpos P _).le (qpos P _).le
  calc
    _ ≤ Real.exp (4*X)^2 * Real.exp (4*Y) * Real.exp (-(1024*Y)) := by
      gcongr
      · exact hX.overhead
      · exact hY.log_upper
      · exact hY.high_upper
    _ ≤ _ := by simp only [sq, ← Real.exp_add, Real.exp_le_exp]; linarith [hY.nonneg]

/-- Conditional activation cost at a fixed right key. For a very small old shell use
`CountsHyp.right_fiber_le_one` instead. -/
theorem right_cost (P : CountsHyp C G) {i j : ℕ} {a X : ℝ} (n : ℕ) (s : Key)
    (hlo : C.lo i ≤ C.lo j) (hu : C.hi i ≤ i+1) (ha : admissible C i a)
    (hX : Envelope C G i X) :
    (C.fiber i j n none (some s)).card * a ≤ Real.exp ((-10)*X) := by
  apply extract
  apply (right_sq P n s hlo hu ha).trans
  have hscale : 0 ≤ (C.B i : ℝ) / Q C (C.lo i) := div_nonneg (by positivity) (qpos P _).le
  calc
    _ ≤ Real.exp (4*X)^2 * Real.exp (4*X) * (Real.exp (64*X) / Real.exp (192*X)) := by
      gcongr
      · exact hX.overhead
      · exact hX.log_upper
      · exact hX.radix_upper
      · exact hX.low_lower
    _ ≤ _ := by simp only [sq, ← Real.exp_sub, ← Real.exp_add, Real.exp_le_exp]; linarith [hX.nonneg]

end Erdos66.Stream.Cost
