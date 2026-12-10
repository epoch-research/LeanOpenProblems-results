import Submission.Core
import Submission.NumData
import Submission.XY
import Submission.Index
import Submission.PositionTables

/-! # Dyadic coordinate error at all 4096 sites

The certified prefix boxes use units of `2⁻⁶⁰⁰`. The bilinear row/column
pairing therefore produces an exact integer ball in units of `2⁻¹²⁰⁰`.
The following checks compare it with the supplied `2⁻⁴⁰⁰` box after
multiplying the center and radius of the latter by `2⁸⁰⁰`. -/

namespace E97
namespace Pos

private def pointBox (i : Fin 4096) : CB := around 1 (XYx i,XYy i)

private def verify (i j k l : Fin 8) : Bool :=
  (dot (table true l k) (table false i j)).fits ((pointBox (idx ![i,j,k,l])).up (2^800))

-- Check 64 points per reduction to keep the kernel's working set bounded.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem all_fit (i j : Fin 8) : ∀ k l : Fin 8, verify i j k l = true := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private lemma scale_eq : (M : ℝ)*M = (2:ℝ)^400 * ((2^800 : ℤ) : ℝ) := by
  simp only [M, Int.cast_pow, Int.cast_ofNat, ← pow_add]

theorem point_sound (U : Fin 4 → Fin 8 → ℂ)
    (hr : ∀ f j, |(U f j).re * (2:ℝ)^600 - (urNum f j : ℝ)| ≤ 1)
    (hi : ∀ f j, |(U f j).im * (2:ℝ)^600 - (uiNum f j : ℝ)| ≤ 1) (s : State) :
    (pointBox (idx s)).Holds ((2:ℝ)^400) (site U s) := by
  have hU (f : Fin 4) (j : Fin 8) : (symBox f j).Holds M (U f j) := by
    simpa only [symBox, around, CB.Holds, B.Holds, M, Int.cast_pow, Int.cast_ofNat, Int.cast_one]
      using And.intro (hr f j) (hi f j)
  have hd := dot_sound (table_sound U hU true (s 3) (s 2)) (table_sound U hU false (s 0) (s 1))
  rw [← site_eq_form, scale_eq] at hd
  have chk := all_fit (s 0) (s 1) (s 2) (s 3)
  have he : ![s 0,s 1,s 2,s 3] = s := by funext f; fin_cases f <;> rfl
  unfold verify at chk
  rw [he] at chk
  exact (CB.holds_up (by positivity)).1 (hd.fits chk)

end Pos

/-- Every real coordinate lies in the indicated dyadic box of radius `2⁻⁴⁰⁰`. -/
theorem positionX (U : Fin 4 → Fin 8 → ℂ)
    (hr : ∀ f j, |(U f j).re * (2:ℝ)^600 - (urNum f j : ℝ)| ≤ 1)
    (hi : ∀ f j, |(U f j).im * (2:ℝ)^600 - (uiNum f j : ℝ)| ≤ 1) (s : State) :
    |(site U s).re * (2:ℝ)^400 - (XYx (idx s) : ℝ)| ≤ 1 := by
  simpa only [Pos.pointBox, Pos.around, Pos.B.Holds, Int.cast_one] using (Pos.point_sound U hr hi s).1

/-- Every imaginary coordinate lies in the indicated dyadic box of radius `2⁻⁴⁰⁰`. -/
theorem positionY (U : Fin 4 → Fin 8 → ℂ)
    (hr : ∀ f j, |(U f j).re * (2:ℝ)^600 - (urNum f j : ℝ)| ≤ 1)
    (hi : ∀ f j, |(U f j).im * (2:ℝ)^600 - (uiNum f j : ℝ)| ≤ 1) (s : State) :
    |(site U s).im * (2:ℝ)^400 - (XYy (idx s) : ℝ)| ≤ 1 := by
  simpa only [Pos.pointBox, Pos.around, Pos.B.Holds, Int.cast_one] using (Pos.point_sound U hr hi s).2

end E97
