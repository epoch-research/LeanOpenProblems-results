import Submission.E773.WigCore

/-! Exact finite Wigner self-duality on the signed root interval.  Averaging
on an alias-free grid selects one *integer* difference; there is no periodic
extension of the wave and the missing origin is never filled in. -/

noncomputable section
namespace E773.Wig
open Finset

private def rect (Y : ℕ) (v : Wave) (k x y : ℤ) : ℂ :=
  (v (x + k) * star (v x) * star (v (y + k)) * v y) / (rootN Y : ℂ) ^ 2

private lemma expand_sq (Y : ℕ) (v : Wave) (k : ℤ) (t : ℝ) :
    ((‖W Y v k t‖ ^ 2 : ℝ) : ℂ) =
      ∑ y ∈ rootBox Y, ∑ x ∈ rootBox Y, rect Y v k x y * e (t * ((x - y : ℤ) : ℝ)) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [W, mean, map_div₀, map_natCast, map_sum, div_mul_div_comm,
    Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp only [map_mul, Complex.star_def, Complex.conj_conj]
  have he : (starRingEnd ℂ) (e (t * (y : ℝ))) = e (-(t * (y : ℝ))) :=
    (phase_neg _).symm
  rw [he, Int.cast_sub, mul_sub, sub_eq_add_neg, phase_add]
  simp only [rect, Complex.star_def]
  ring

private lemma root_bounds {Y : ℕ} {x : ℤ} (hx : x ∈ rootBox Y) :
    -(rootN Y : ℤ) ≤ x ∧ x ≤ (rootN Y : ℤ) :=
  Finset.mem_Icc.mp (Finset.mem_of_mem_erase hx)

private lemma diff_mem {Y : ℕ} {x y : ℤ} (hx : x ∈ rootBox Y) (hy : y ∈ rootBox Y) :
    x - y ∈ intBox (2 * rootN Y) := by
  have := root_bounds hx
  have := root_bounds hy
  simp only [intBox, mem_Icc, Nat.cast_mul, Nat.cast_ofNat]
  omega

private lemma no_alias {Y D : ℕ} {k x y : ℤ} (hx : x ∈ rootBox Y) (hy : y ∈ rootBox Y)
    (hD : 2 * (rootN Y : ℤ) + |k| < (D : ℤ)) : |x - y - k| < (D : ℤ) := by
  have := root_bounds hx
  have := root_bounds hy
  have := le_abs_self k
  have := neg_le_abs k
  rw [abs_lt]
  omega

/-- Translate an integer sum; only the nonzero terms have to be in the image. -/
private lemma translate_sum {S H : Finset ℤ} (b : ℤ) (F : ℤ → ℂ)
    (hH : ∀ a ∈ S, a - b ∈ H) (hF : ∀ a ∉ S, F a = 0) :
    (∑ h ∈ H, F (b + h)) = ∑ a ∈ S, F a := by
  classical
  calc
    _ = ∑ h ∈ S.image (· - b), F (b + h) := by
      symm
      apply sum_subset
      · intro h hh
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hh
        exact hH a ha
      · intro h _ hh
        apply hF
        exact fun hb => hh (mem_image.mpr ⟨b+h, hb, by omega⟩)
    _ = ∑ a ∈ S, F (b + (a - b)) := sum_image (fun _ _ _ _ h => by omega)
    _ = _ := by simp [add_comm b]

private lemma select_diff {S : Finset ℤ} (b k : ℤ) (F : ℤ → ℂ) (hF : ∀ a ∉ S, F a = 0) :
    (∑ a ∈ S, F a * (if a - b - k = 0 then 1 else 0)) = F (b + k) := by
  classical
  have hp (a : ℤ) : a - b - k = 0 ↔ a = b + k := by omega
  simp_rw [hp, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq']
  split_ifs with hb
  · rfl
  · exact (hF _ hb).symm

private lemma symplectic_phase (a b h k : ℤ) (s t : ℝ) :
    e (s * ((a - b : ℤ) : ℝ)) * e ((h : ℝ) * t - (k : ℝ) * s) =
      e ((h : ℝ) * t) * e (s * ((a - b - k : ℤ) : ℝ)) := by
  rw [← phase_add, ← phase_add]
  congr 1
  push_cast
  ring

/-- After the grid average, the two base points must be `b+k` and `b`. -/
private lemma eval_row {Y D : ℕ} {v : Wave} (hv : Supported Y v) (h k : ℤ) (t : ℝ)
    (hD : 2 * (rootN Y : ℤ) + |k| < (D : ℤ)) :
    (∑ j ∈ range D,
      ((‖W Y v h ((j : ℝ) / (D : ℝ))‖ ^ 2 : ℝ) : ℂ) / (D : ℂ) *
        e ((h : ℝ) * t - (k : ℝ) * (j : ℝ) / (D : ℝ))) =
      ∑ b ∈ rootBox Y, rect Y v k (b + h) b * e ((h : ℝ) * t) := by
  classical
  have hD₀ : D ≠ 0 := by have := abs_nonneg k; omega
  let G (b a : ℤ) (j : ℕ) := rect Y v h a b * e ((h : ℝ) * t) *
    (e (((j : ℝ) / (D : ℝ)) * ((a - b - k : ℤ) : ℝ)) / (D : ℂ))
  calc
    _ = ∑ j ∈ range D, ∑ b ∈ rootBox Y, ∑ a ∈ rootBox Y, G b a j := by
      refine sum_congr rfl fun j _ => ?_
      rw [expand_sq]
      simp only [Finset.sum_div, Finset.sum_mul]
      refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
      dsimp [G]
      rw [mul_div_assoc (k : ℝ)]
      linear_combination (norm := ring) (rect Y v h a b / (D : ℂ)) *
        symplectic_phase a b h k ((j : ℝ) / (D : ℝ)) t
    _ = ∑ b ∈ rootBox Y, ∑ a ∈ rootBox Y, ∑ j ∈ range D, G b a j := by
      rw [sum_comm]
      exact sum_congr rfl fun b _ => sum_comm
    _ = ∑ b ∈ rootBox Y, ∑ a ∈ rootBox Y, rect Y v h a b * e ((h : ℝ) * t) *
        (if a - b - k = 0 then 1 else 0) := by
      refine sum_congr rfl fun b hb => sum_congr rfl fun a ha => ?_
      dsimp [G]
      rw [← Finset.mul_sum, ← Finset.sum_div, grid_orth hD₀ _ (no_alias ha hb hD)]
    _ = _ := by
      refine sum_congr rfl fun b _ => ?_
      rw [select_diff b k _ (by intro a ha; simp [rect, hv a ha])]
      simp only [rect, add_right_comm b k h]
      ring

/-- Bochner self-duality, with exact finite quadrature. The grid bound is
strict so no nonzero difference `x - y - k` in this expansion can alias to zero. -/
theorem self_dual {Y D : ℕ} {v : Wave} (hv : Supported Y v) (k : ℤ) (t : ℝ)
    (hD : 2 * (rootN Y : ℤ) + |k| < (D : ℤ)) :
    ((‖W Y v k t‖ ^ 2 : ℝ) : ℂ) =
      ∑ h ∈ intBox (2 * rootN Y), ∑ j ∈ range D,
        ((‖W Y v h ((j : ℝ) / (D : ℝ))‖ ^ 2 / (D : ℝ) : ℝ) : ℂ) *
          e ((h : ℝ) * t - (k : ℝ) * (j : ℝ) / (D : ℝ)) := by
  simp only [Complex.ofReal_div, Complex.ofReal_natCast]
  simp_rw [eval_row hv _ k t hD]
  rw [expand_sq, Finset.sum_comm (s := intBox (2 * rootN Y))]
  refine sum_congr rfl fun b hb => ?_
  let F (a : ℤ) := rect Y v k a b * e (t * ((a - b : ℤ) : ℝ))
  have tr := translate_sum b F (H := intBox (2 * rootN Y)) (S := rootBox Y)
    (fun _ ha => diff_mem ha hb) (fun a ha => by simp [F, rect, hv a ha])
  simpa only [F, add_sub_cancel_left, mul_comm t] using tr.symm

private lemma W_zero_zero_mass (Y : ℕ) (v : Wave) :
    W Y v 0 0 = (massSq Y v : ℂ) := by
  simp only [W, mean, massSq, add_zero, zero_mul, e, mul_zero, Complex.ofReal_zero,
    Complex.exp_zero, mul_one, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]

/-- The grid weights are nonnegative and their total is exactly the square
of the normalized mass. Neither a pointwise wave bound nor `Y ≠ 0` is needed. -/
theorem grid_mass {Y D : ℕ} {v : Wave} (hv : Supported Y v)
    (hD : 2 * (rootN Y : ℤ) < (D : ℤ)) :
    (∑ h ∈ intBox (2 * rootN Y), ∑ j ∈ range D,
      ‖W Y v h ((j : ℝ) / (D : ℝ))‖ ^ 2 / (D : ℝ)) = massSq Y v ^ 2 := by
  have H := self_dual hv (0 : ℤ) (0 : ℝ) (D := D) (by simpa using hD)
  have he : e 0 = 1 := by simp [e]
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Int.cast_zero, mul_zero, zero_mul, zero_div,
    sub_zero, he, mul_one, W_zero_zero_mass, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    using H.symm

/-- Nonnegative quadrature and unit-modulus phases bound each squared Wigner
coefficient by the total grid mass. -/
theorem norm_W_sq_le_massSq_sq {Y : ℕ} {v : Wave} (hv : Supported Y v) (k : ℤ) (t : ℝ) :
    ‖W Y v k t‖ ^ 2 ≤ massSq Y v ^ 2 := by
  let D := 2 * rootN Y + k.natAbs + 1
  have hD : 2 * (rootN Y : ℤ) + |k| < (D : ℤ) := by
    dsimp [D]
    push_cast
    omega
  have H := self_dual hv k t hD
  have hmass := grid_mass hv (D := D) (by have := abs_nonneg k; omega)
  let w (h : ℤ) (j : ℕ) : ℝ := ‖W Y v h ((j : ℝ) / (D : ℝ))‖ ^ 2 / (D : ℝ)
  let f (h : ℤ) (j : ℕ) := (w h j : ℂ) * e ((h : ℝ) * t - (k : ℝ) * (j : ℝ) / (D : ℝ))
  calc
    ‖W Y v k t‖ ^ 2 = ‖((‖W Y v k t‖ ^ 2 : ℝ) : ℂ)‖ := by simp
    _ = ‖∑ h ∈ intBox (2 * rootN Y), ∑ j ∈ range D, f h j‖ := congrArg norm H
    _ ≤ ∑ h ∈ intBox (2 * rootN Y), ‖∑ j ∈ range D, f h j‖ := norm_sum_le _ _
    _ ≤ ∑ h ∈ intBox (2 * rootN Y), ∑ j ∈ range D, ‖f h j‖ :=
      sum_le_sum fun h _ => norm_sum_le _ _
    _ = ∑ h ∈ intBox (2 * rootN Y), ∑ j ∈ range D, w h j := by
      refine sum_congr rfl fun h _ => sum_congr rfl fun j _ => ?_
      have hw : 0 ≤ w h j := by dsimp [w]; positivity
      simp [f, phase_norm, abs_of_nonneg hw]
    _ = _ := hmass

end E773.Wig
