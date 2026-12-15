import Submission.Partial.FivePointGeometry
import Submission.Partial.FivePointScaling

/-! The explicit fifth-root scale produces a common integer auxiliary curve.
This does not bound its height or count its integer points. -/

namespace Independent208FivePointCells
open Independent208FivePointGeometry Independent208FivePointScaling

/-- The 1/5-scale cell has a nonzero common integer relation of the precise
form used in the determinant method. This applies to an arbitrary index type. -/
theorem common_integer_curve_at_fifth_root_scales {ι : Type*}
    (D L X H T : ℝ) (d k : ι → ℤ)
    (hD : 0 < D) (hL : 0 ≤ L) (hX : 0 ≤ X) (hH : 0 ≤ H) (hT : 0 < T)
    (hXT : X ≤ T^5) (hXHT : X*H ≤ T^6) (hHT : H ≤ T^2)
    (hcell : 10*T*L ≤ D)
    (hroot : ∀ x, D ≤ (d x : ℝ) ∧ (d x : ℝ) ≤ 2*D)
    (hspan : ∀ x y, |(d x : ℝ)-(d y : ℝ)| ≤ L)
    (herr : ∀ x, |(d x : ℝ)^2*(k x : ℝ)-X| ≤ H) :
    ∃ A₀ A₁ A₂ B₀ B₁ : ℤ,
      (A₀ ≠ 0 ∨ A₁ ≠ 0 ∨ A₂ ≠ 0 ∨ B₀ ≠ 0 ∨ B₁ ≠ 0) ∧
      ∀ x, A₀+A₁*d x+A₂*(d x)^2+(B₀+B₁*d x)*k x = 0 :=
  common_integer_auxiliary_curve_of_small D L X H d k hD hL hX hH hroot hspan herr
    (cell_small_of_fifth_root_scales D L X H T hD hL hX hH hT hXT hXHT hHT hcell)

/-- Natural square-divisor witnesses in an interval have the same integer
auxiliary curve. All inequalities are non-strict at the interval endpoints,
so the statement applies in particular to `X < d²k ≤ X+H`. -/
theorem natural_witnesses_have_common_curve {ι : Type*}
    (D L X H T : ℝ) (d k : ι → ℕ)
    (hD : 0 < D) (hL : 0 ≤ L) (hX : 0 ≤ X) (hH : 0 ≤ H) (hT : 0 < T)
    (hXT : X ≤ T^5) (hXHT : X*H ≤ T^6) (hHT : H ≤ T^2)
    (hcell : 10*T*L ≤ D)
    (hroot : ∀ x, D ≤ (d x : ℝ) ∧ (d x : ℝ) ≤ 2*D)
    (hspan : ∀ x y, |(d x : ℝ)-(d y : ℝ)| ≤ L)
    (hwit : ∀ x, X ≤ (d x : ℝ)^2*(k x : ℝ) ∧
      (d x : ℝ)^2*(k x : ℝ) ≤ X+H) :
    ∃ A₀ A₁ A₂ B₀ B₁ : ℤ,
      (A₀ ≠ 0 ∨ A₁ ≠ 0 ∨ A₂ ≠ 0 ∨ B₀ ≠ 0 ∨ B₁ ≠ 0) ∧
      ∀ x, A₀+A₁*(d x : ℤ)+A₂*(d x : ℤ)^2+
        (B₀+B₁*(d x : ℤ))*(k x : ℤ) = 0 := by
  have hr : ∀ x, |((d x : ℤ) : ℝ)^2*((k x : ℤ) : ℝ)-X| ≤ H := by
    intro x
    push_cast
    rw [abs_of_nonneg (sub_nonneg.mpr (hwit x).1)]
    linarith [(hwit x).2]
  exact common_integer_curve_at_fifth_root_scales D L X H T
    (fun x => (d x : ℤ)) (fun x => (k x : ℤ))
    hD hL hX hH hT hXT hXHT hHT hcell
    (by simpa only [Int.cast_natCast] using hroot)
    (by simpa only [Int.cast_natCast] using hspan) hr

/-- Once `d² > H`, a fixed root has at most one cofactor witnessing the
integer interval `[X, X+H]`. -/
theorem cofactor_unique {X H d k₁ k₂ : ℕ}
    (hd : H < d^2)
    (h₁ : X ≤ d^2*k₁ ∧ d^2*k₁ ≤ X+H)
    (h₂ : X ≤ d^2*k₂ ∧ d^2*k₂ ≤ X+H) : k₁ = k₂ := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt | hlt
  · have hm := Nat.mul_le_mul_left (d^2) (Nat.succ_le_of_lt hlt)
    have he : d^2*(k₁+1) = d^2*k₁+d^2 := by ring
    rw [he] at hm
    omega
  · have hm := Nat.mul_le_mul_left (d^2) (Nat.succ_le_of_lt hlt)
    have he : d^2*(k₂+1) = d^2*k₂+d^2 := by ring
    rw [he] at hm
    omega

end Independent208FivePointCells
