import Submission.Pencil
import Submission.PencilBounds
import Submission.PortScaleInt
import Submission.PortLift

/-! # From admissible rational rectangular matrices to dyadically separated integer rows -/

namespace Erdos1.Port
open Matrix
open Pencil PencilBounds

/-- Primitive signed minors converted to positive base weights. -/
theorem separated_weights {d : ℕ} (M : Matrix (Fin (d+1)) (Fin d) ℚ) (m : ℚ)
    (hs : ∀ j, ∑ i, M i j = 0)
    (hshort : ∀ z : Fin d → ℤ, (∀ i, |(M *ᵥ fun j => (z j : ℚ)) i| < 1) → z = 0)
    (hd : (M.submatrix (Fin.last d).succAbove id).det ≠ 0)
    (hbound : ∀ i : Fin (d+1), |(M.submatrix i.succAbove id).det| < m) :
    ∃ (h : ℕ) (w : Fin (d+1) → ℕ), 0 < h ∧
      (∀ i, 0 < w i ∧ (w i : ℚ) < m * (2 : ℚ)^(h*d)) ∧
      ∀ x : Fin (d+1) → ℤ, (∀ i, |x i| < (2 : ℤ)^h) → ∑ i, x i * (w i : ℤ) = 0 → x = 0 := by
  classical
  obtain ⟨l,A,hl,hA,hsA,hdA⟩ := rectangular_integral_lift M hs hd
  obtain ⟨v,E,hunit⟩ := exists_unit_border A hsA hdA
  obtain ⟨h,t,hh,hsep,hmin⟩ := rectangular_choose_integer_scale M A E l hl hA m hbound hd hshort
  let B := t • A + E
  have hU : IsUnit (borderX v B).det := by
    change IsUnit (border v B).det
    simpa [B] using hunit (t : ℤ)
  have hsep' (x : Fin (d+1) → ℤ) (hx : ∀ i, |x i| < (2:ℤ)^h) (hdot : normal B ⬝ᵥ x = 0) :
      x = 0 := by
    obtain ⟨z,rfl⟩ := exists_mulVec_of_normal_dotProduct_zero hU hdot
    rw [hsep z hx, Matrix.mulVec_zero]
  have hq : (1:ℤ) < 2^h := one_lt_pow₀ (by norm_num) hh.ne'
  have hne (i : Fin (d+1)) : normal B i ≠ 0 := by
    intro hi
    have hsingle := hsep' (Pi.single i 1) (by
      intro j
      by_cases hji : j = i <;> simp [hji, hq, hq.le.trans_lt' zero_lt_one]) (by
      simpa only [dotProduct_single_one] using hi)
    simpa using congrFun hsingle i
  let w (i : Fin (d+1)) := (normal B i).natAbs
  refine ⟨h,w,hh,fun i => ⟨Int.natAbs_pos.mpr (hne i), ?_⟩, ?_⟩
  · have hwi : (w i : ℤ) = |(B.submatrix i.succAbove id).det| := by
      simp [w, normal_eq_signed_minor, abs_mul, abs_pow]
    rw [show (w i : ℚ) = ((w i : ℤ) : ℚ) by simp, hwi]
    exact hmin i
  · intro x hx hxw
    let y (i : Fin (d+1)) := if 0 ≤ normal B i then x i else -x i
    have hy' (i : Fin (d+1)) : |y i| < (2:ℤ)^h := by
      dsimp [y]
      split_ifs <;> simpa using hx i
    have hyd : normal B ⬝ᵥ y = 0 := by
      convert hxw using 1
      apply Finset.sum_congr rfl
      intro i _
      rw [show (w i : ℤ) = |normal B i| by simp [w]]
      dsimp [y]
      split_ifs with hi
      · rw [abs_of_nonneg hi, mul_comm]
      · rw [abs_of_neg (lt_of_not_ge hi)]; ring
    have hy := hsep' y hy' hyd
    ext i
    have hi := congrFun hy i
    by_cases hn : 0 ≤ normal B i <;> simpa [y, hn] using hi

end Erdos1.Port
