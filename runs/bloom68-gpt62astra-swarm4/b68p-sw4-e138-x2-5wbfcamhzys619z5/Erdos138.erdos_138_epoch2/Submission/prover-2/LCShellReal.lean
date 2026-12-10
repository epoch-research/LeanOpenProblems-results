import Submission.LCShellGeometry

/-! # Rounded real-radius shell for general toral clocks

This alternative to exact integer energies needs a quantitative minimum return,
but places no restriction on the real affine clocks. Only one coordinate of each
two-point difference needs to realize the return bound.
-/

namespace LogCut

open Finset

/-- Original shell tag with real coordinates and a rounded squared energy. -/
noncomputable def shellRealTag {D : ℕ} (k R : ℕ) (z : Fin D → ℝ) : (Fin D → ℤ) × ℤ :=
  (fun j => bin (4*k) (z j), ⌊(R : ℝ)^2 * ∑ j, (fr (z j))^2⌋)

/-- Torus distance is no larger than the Euclidean distance of the canonical lifts. -/
theorem shell_normT_le_lift (u v : ℝ) : normT (u-v) ≤ |fr u-fr v| := by
  calc normT (u-v) = |u-v-↑(round (u-v))| := (abs_sub_round_eq_min _).symm
       _ ≤ |u-v-↑(⌊u⌋-⌊v⌋)| := round_le _ _
       _ = _ := by congr 1; simp only [fr,Int.fract,Int.cast_sub]; ring

/-- Read-two for the rounded real shell. Raw clocks need only be affine modulo one;
the minimum return is stated directly on the supplied clocks at each pair of slots.
The requirement is `1 ≤ R*normT(...)` (i.e. a return of `1/R` suffices). -/
theorem shellRealTag_read {k D R : ℕ} (z : Fin k → Fin D → ℝ)
    (haff : ∃ x y : Fin D → ℝ, ∀ t j, fr (z t j) = fr (x j+(t.val : ℝ)*y j))
    (hret : ∀ s t : Fin k, s ≠ t → ∃ c : Fin D, 1 ≤ (R : ℝ)*normT (z s c-z t c))
    (q : (Fin D → ℤ) × ℤ) :
    (univ.filter (fun i : Fin k => shellRealTag k R (z i) = q)).card ≤ 2 := by
  classical
  obtain ⟨x,y,hxy⟩ := haff
  let w (t : Fin k) (j : Fin D) := (R : ℝ)*fr (z t j)
  have hE (t : Fin k) : (shellRealTag k R (z t)).2 = ⌊shellScore (w t)⌋ := by
    simp only [shellRealTag, shellScore, w, mul_pow, ←mul_sum]
  have hgap (s t : Fin k) (hst : s ≠ t) : 1 ≤ shellScore (fun j => w s j-w t j) := by
    obtain ⟨c,hc⟩ := hret s t hst
    have h : 1 ≤ |w s c-w t c| := by
      simp only [w, ←mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) R)]
      exact hc.trans (mul_le_mul_of_nonneg_left (shell_normT_le_lift _ _) (Nat.cast_nonneg _))
    exact ((one_le_sq_iff_one_le_abs _).mpr h).trans (single_le_sum (f := fun j => (w s j-w t j)^2)
      (fun j _ => sq_nonneg _) (mem_univ c))
  have hf (s t : Fin k) (h : shellRealTag k R (z s) = shellRealTag k R (z t)) (j : Fin D) :
      bin (4*k) (x j+(s.val : ℝ)*y j) = bin (4*k) (x j+(t.val : ℝ)*y j) := by
    unfold bin; rw [← hxy, ← hxy]
    exact congrArg (fun p : (Fin D → ℤ) × ℤ => p.1 j) h
  have hscore (s : Fin k) (hs : shellRealTag k R (z s) = q) :
      (q.2 : ℝ) ≤ shellScore (w s) ∧ shellScore (w s) < (q.2 : ℝ)+1 := by
    rw [← hs, hE]
    exact ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
  apply shellCard_le_two
  intro i hi j hj t ht hij hjt
  have hi' : shellRealTag k R (z i) = q := (mem_filter.mp hi).2
  have hj' : shellRealTag k R (z j) = q := (mem_filter.mp hj).2
  have ht' : shellRealTag k R (z t) = q := (mem_filter.mp ht).2
  let A := (t.val : ℝ)-j.val
  let B := (j.val : ℝ)-i.val
  have hA : 0 < A := sub_pos.mpr (by exact_mod_cast (show j.val < t.val from hjt))
  have hB : 0 < B := sub_pos.mpr (by exact_mod_cast (show i.val < j.val from hij))
  have hcol (c : Fin D) : A*(w j c-w i c) = B*(w t c-w j c) := by
    have he := shell_fine_interpolate (x c) (y c) hij hjt
      (hf i j (hi'.trans hj'.symm) c) (hf t j (ht'.trans hj'.symm) c)
    simp only [← hxy] at he
    dsimp only [A,B,w]; linear_combination (R : ℝ)*he
  have he := shellScore_chord hcol
  nlinarith only [he,mul_le_mul_of_nonneg_left (hgap i j hij.ne) hA.le,
    mul_le_mul_of_nonneg_left (hgap t j hjt.ne') hB.le,
    mul_lt_mul_of_pos_left (hscore i hi').2 hA, mul_lt_mul_of_pos_left (hscore t ht').2 hB,
    mul_le_mul_of_nonneg_left (hscore j hj').1 (add_nonneg hA.le hB.le)]

/-- Specialization with raw clocks exactly `x+t*y`. -/
theorem shellRealTag_read_affine {k D R : ℕ} (x y : Fin D → ℝ)
    (hret : ∀ s t : Fin k, s ≠ t → ∃ c : Fin D, 1 ≤ (R : ℝ)*normT (((s.val : ℝ)-t.val)*y c))
    (q : (Fin D → ℤ) × ℤ) :
    (univ.filter (fun i : Fin k => shellRealTag k R (fun j => x j+(i.val : ℝ)*y j) = q)).card ≤ 2 := by
  apply shellRealTag_read _ ⟨x,y,fun _ _ => rfl⟩ _ q
  intro s t hst
  obtain ⟨c,hc⟩ := hret s t hst
  exact ⟨c,by convert hc using 3; ring⟩

end LogCut
