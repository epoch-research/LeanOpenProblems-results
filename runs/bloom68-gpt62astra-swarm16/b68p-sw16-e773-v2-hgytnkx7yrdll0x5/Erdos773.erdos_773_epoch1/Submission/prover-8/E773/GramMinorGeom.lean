import Submission.E773.GramMajor

/-! Cancellation on a single integer row.  Translating a partial sum by the
period of its rational weight leaves only two boundary intervals.  The estimate
is division-free, so integral and almost integral frequencies need no exceptions. -/
noncomputable section
namespace E773.Gram.Minor
open Finset Complex Major

/-- Distance to the nearest integer, in the `e(t)=exp(2πit)` normalization. -/
def intDist (t : ℝ) : ℝ := |t - (round t : ℝ)|

theorem intDist_le_chord (t : ℝ) : intDist t ≤ ‖1 - e t‖ := by
  let u := t - (round t : ℝ)
  have hu : |u| ≤ 1/2 := abs_sub_round t
  have he : e t = e u := by
    calc e t = e (u + (round t : ℝ)) := by dsimp [u]; simp
         _ = e u := by rw [Major.e_add, Major.e_int, mul_one]
  have hpi : |Real.pi * u| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]; linarith only [mul_le_mul_of_nonneg_left hu Real.pi_pos.le]
  have hs := Real.mul_abs_le_abs_sin hpi
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at hs
  rw [he, norm_sub_rev]
  have hc : ‖e u - 1‖ = 2 * |Real.sin (Real.pi*u)| := by
    rw [e, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
      abs_mul, abs_of_pos (by norm_num : 0 < (2:ℝ)), show 2*Real.pi*u/2=Real.pi*u by ring]
  rw [hc]; change |u| ≤ _; linarith only [hs, abs_nonneg u]

/-- Geometric cancellation with *any* unit-bounded twisted periodic weight.
There is no exact-period or divisibility requirement on the summation length. -/
theorem twisted_prefix (q : ℕ) (b : ℕ → ℂ) (z : ℂ) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hp : ∀ i, b (q+i) = z*b i) (n : ℕ) : ‖∑ i ∈ range n, (1-z)*b i‖ ≤ 2*(q:ℝ) := by
  have hshift : (∑ i ∈ range n, (1-z)*b i) =
      (∑ i ∈ range q, b i) - ∑ i ∈ range q, b (n+i) := by
    have h := congrArg (fun k => ∑ i ∈ range k, b i) (Nat.add_comm q n)
    simp only [sum_range_add, hp, ← mul_sum] at h
    rw [← mul_sum]; linear_combination -h
  rw [hshift]
  have hl (a : ℕ) : ‖∑ i ∈ range q, b (a+i)‖ ≤ (q:ℝ) := by
    apply (norm_sum_le _ _).trans; simpa using (range q).sum_le_card_nsmul _ (1:ℝ) (fun i _ => hb (a+i))
  exact (norm_sub_le _ _).trans (by linarith only [hl n, show ‖∑ i ∈ range q, b i‖ ≤ (q:ℝ) by simpa using hl 0])

/-- An explicit one-row estimate, retaining the true endpoint norm and total
variation.  The frequency here is the frozen coefficient `Γ*x`. -/
theorem box_cancel (V q : ℕ) (θ : ℝ) (w s : ℤ → ℂ) (hs : ∀ y, ‖s y‖ ≤ 1)
    (hp : ∀ y z : ℤ, y ≡ z [ZMOD (q:ℤ)] → s y = s z) :
    ‖∑ y ∈ intBox V, w y * s y * e (θ*(y:ℝ))‖ * intDist ((q:ℝ)*θ) ≤
      2*(q:ℝ)*(‖w (V:ℤ)‖ + tv (fun i => w (boxPoint V i)) (2*V)) := by
  let b (i : ℕ) := s (boxPoint V i) * e (θ*(boxPoint V i:ℝ))
  let z := e ((q:ℝ)*θ)
  have hb (i : ℕ) : ‖b i‖ ≤ 1 := by simpa only [b,norm_mul,Major.e_norm,mul_one] using hs (boxPoint V i)
  have hshift (i : ℕ) : boxPoint V (q+i) = (q:ℤ) + boxPoint V i := by unfold boxPoint; omega
  have hp' (i : ℕ) : b (q+i) = z*b i := by
    simp only [b,z,hshift,hp _ _ Int.add_modEq_left,Int.cast_add, Int.cast_natCast,mul_add, Major.e_add];
    rw [mul_comm θ (q:ℝ)]; ring
  have hh := MixedGram.bv_sum (fun i => w (boxPoint V i)) (fun i => (1-z)*b i) (2*(q:ℝ))
    (twisted_prefix q b z hb hp') (n:=2*V+1)
  have hid (i : ℕ) : w (boxPoint V i) * ((1-z)*b i) =
      (1-z)*(w (boxPoint V i)*s (boxPoint V i)*e (θ*(boxPoint V i:ℝ))) := by dsimp [b]; ring
  simp only [hid, ← mul_sum, norm_mul,Nat.add_one_sub_one,boxPoint_last] at hh
  rw [sum_intBox, mul_comm _ (intDist _)]
  exact (mul_le_mul_of_nonneg_right (intDist_le_chord _) (norm_nonneg _)).trans hh

end E773.Gram.Minor
