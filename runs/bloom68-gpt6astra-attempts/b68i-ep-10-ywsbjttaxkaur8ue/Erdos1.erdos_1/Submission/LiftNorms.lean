import Submission.LiftAlgebra
import Submission.LiftCounts

/-! Triangle estimates for the integer lift, with no sharp-width argument. -/
namespace Audit4c

/-- Recursive sum of the absolute coordinate values. -/
def liftNodeNorm : (t : ℕ) → Weights t → ℤ
  | 0, w => |w|
  | t+1, (a,l,r) => |a| + liftNodeNorm t l + liftNodeNorm t r

/-- The root is counted once more to allow for an external anchor. -/
def liftAncNorm (t : ℕ) (w : Weights t) : ℤ := |root t w| + liftNodeNorm t w

@[simp] theorem liftNodeNorm_wZero (t : ℕ) : liftNodeNorm t (wZero t) = 0 := by
  induction t with
  | zero => simp [liftNodeNorm, wZero]
  | succ t ih => simp [liftNodeNorm, wZero, ih]

@[simp] theorem liftNodeNorm_wScale (t : ℕ) (z : ℤ) (w : Weights t) :
    liftNodeNorm t (wScale t z w) = |z| * liftNodeNorm t w := by
  induction t with
  | zero => simp [liftNodeNorm, wScale, abs_mul]
  | succ t ih =>
    rcases w with ⟨a,l,r⟩
    simp only [wScale, liftNodeNorm, ih, abs_mul]
    ring

theorem liftNodeNorm_wAdd_le (t : ℕ) (x y : Weights t) :
    liftNodeNorm t (wAdd t x y) ≤ liftNodeNorm t x + liftNodeNorm t y := by
  induction t with
  | zero => exact abs_add_le x y
  | succ t ih =>
    rcases x with ⟨a,l,r⟩
    rcases y with ⟨b,m,n⟩
    change |a+b| + liftNodeNorm t (wAdd t l m) + liftNodeNorm t (wAdd t r n) ≤
      (|a| + liftNodeNorm t l + liftNodeNorm t r) +
        (|b| + liftNodeNorm t m + liftNodeNorm t n)
    linarith [abs_add_le a b, ih l m, ih r n]

@[simp] theorem liftAncNorm_wScale (t : ℕ) (z : ℤ) (w : Weights t) :
    liftAncNorm t (wScale t z w) = |z| * liftAncNorm t w := by
  simp only [liftAncNorm, root_wScale, liftNodeNorm_wScale, abs_mul]
  ring

theorem liftAncNorm_wAdd_le (t : ℕ) (x y : Weights t) :
    liftAncNorm t (wAdd t x y) ≤ liftAncNorm t x + liftAncNorm t y := by
  simp only [liftAncNorm, root_wAdd]
  linarith [abs_add_le (root t x) (root t y), liftNodeNorm_wAdd_le t x y]

/-- The sparse auxiliary vector has anchored norm q. -/
theorem liftK_ancNorm (u : ℕ) : liftAncNorm (u+1) (liftK u) = liftQ u := by
  induction u with
  | zero => norm_num [liftAncNorm, liftK, liftNodeNorm, root]
  | succ u ih =>
    change |(1 : ℤ)| + (|(1 : ℤ)| +
      liftNodeNorm (u+1) (wScale (u+1) 2 (liftK u)) +
      liftNodeNorm (u+1) (wZero (u+1))) = liftQ (u+1)
    simp only [liftNodeNorm_wScale, liftNodeNorm_wZero, abs_one,
      abs_of_pos (by norm_num : (0 : ℤ) < 2), liftQ_succ]
    simp only [liftAncNorm, root_liftK, abs_one] at ih
    linarith

/-- Raw anchored norms multiply by 2(A+C). -/
theorem raw_ancNorm_succ (t : ℕ) :
    liftAncNorm (t+1) (rawWeights (t+1)) =
      2*(aCount t+cCount t)*liftAncNorm t (rawWeights t) := by
  have hb := le_of_lt (bCount_pos (t+1))
  have hb0 := le_of_lt (bCount_pos t)
  have ha := le_of_lt (aCount_pos t)
  have hc := le_of_lt (cCount_pos t)
  change |bCount (t+1)| + (|bCount (t+1)| +
      liftNodeNorm t (wScale t (2*cCount t) (rawWeights t)) +
      liftNodeNorm t (wScale t (2*aCount t) (rawWeights t))) = _
  simp only [liftNodeNorm_wScale, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2),
    abs_of_nonneg hb, abs_of_nonneg ha, abs_of_nonneg hc, liftAncNorm, root_rawWeights,
    abs_of_nonneg hb0]
  rw [bCount_next_factor]
  ring

/-- Twice the raw anchored norm is qB at every depth, even depth zero. -/
theorem raw_ancNorm (t : ℕ) :
    2*liftAncNorm t (rawWeights t) = (2 : ℤ)^(t+2)*bCount t := by
  induction t with
  | zero => norm_num [liftAncNorm, liftNodeNorm, rawWeights, root, bCount]
  | succ t ih =>
    rw [raw_ancNorm_succ, bCount_next_factor]
    rw [show t+1+2 = (t+2)+1 by omega, pow_succ]
    calc
      2 * (2*(aCount t+cCount t)*liftAncNorm t (rawWeights t)) =
          2*(aCount t+cCount t)*(2*liftAncNorm t (rawWeights t)) := by ring
      _ = _ := by rw [ih]; ring

/-- Only the ordinary triangle inequality is needed for the lift. -/
theorem lift_ancNorm_bound (u : ℕ) :
    2*liftAncNorm (u+1) (liftL u) ≤ 2*aCount (u+1)+3*bCount (u+1) := by
  have hq := liftQ_pos u
  have hp := pCount_pos (u+1)
  have htriangle := liftAncNorm_wAdd_le (u+1)
    (wScale (u+1) (pCount (u+1)) (liftK u))
    (wScale (u+1) (-1) (rawWeights (u+1)))
  rw [← lift_weights_identity] at htriangle
  simp only [liftAncNorm_wScale, abs_of_pos hq, abs_of_pos hp, abs_neg, abs_one,
    one_mul, liftK_ancNorm] at htriangle
  have hr : 2*liftAncNorm (u+1) (rawWeights (u+1)) = liftQ u*bCount (u+1) := by
    simpa only [liftQ, Nat.add_assoc] using raw_ancNorm (u+1)
  have hh : liftQ u * (2*liftAncNorm (u+1) (liftL u)) ≤
      liftQ u * (2*pCount (u+1)+bCount (u+1)) := by nlinarith
  have hc := (Int.mul_le_mul_left hq).mp hh
  rw [pCount_eq_add] at hc
  linarith

/-- The extra padding pays for the final strict integer margin. -/
theorem lift_ancNorm_padded (u : ℕ) :
    liftAncNorm (u+1) (liftL u) ≤ (paddedRadix (u+1) : ℤ)-1 := by
  have hb := bCount_pos (u+1)
  have hn := lift_ancNorm_bound u
  rw [paddedRadix_cast]
  omega

/-- The anchor is positive, though the final bound only needs its absolute value. -/
theorem liftC_pos (u : ℕ) : 0 < liftC u := by
  have hq := liftQ_pos u
  have ha := aCount_pos (u+1)
  have h := liftQ_mul_liftC u
  nlinarith

end Audit4c
