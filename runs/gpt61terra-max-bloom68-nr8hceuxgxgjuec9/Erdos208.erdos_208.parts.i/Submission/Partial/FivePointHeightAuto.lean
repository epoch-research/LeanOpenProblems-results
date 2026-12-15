import Submission.Partial.FivePointHeight
import Submission.Partial.FivePointScaling
namespace Independent208FivePointHeight
/-- The cofactor bound required above is automatic for positive integer roots. -/
theorem cofactor_bound_from_cell {ι : Type*} (D X H : ℝ) (d k : ι → ℤ)
    (hD : 0 < D) (hX : 0 ≤ X) (hroot : ∀ x, D ≤ (d x : ℝ))
    (herr : ∀ x, |(d x : ℝ)^2*(k x : ℝ)-X| ≤ H) :
    ∀ x, |(k x : ℝ)| ≤ X+H := by
  intro x
  have hp : (0 : ℤ) < d x := by
    exact_mod_cast (show (0 : ℝ) < (d x : ℝ) by linarith [hroot x])
  have h1 : (1 : ℝ) ≤ (d x : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ d x by omega)
  have hd2 : (1 : ℝ) ≤ (d x : ℝ)^2 := by nlinarith
  have ha := abs_le.mp (herr x)
  have hab : |(d x : ℝ)^2*(k x : ℝ)| ≤ X+H := by
    apply abs_le.mpr
    constructor <;> linarith [ha.1, ha.2]
  have hk : |(k x : ℝ)| ≤ (d x : ℝ)^2 * |(k x : ℝ)| := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd2) (abs_nonneg (k x : ℝ))]
  simp only [abs_mul, abs_pow, sq_abs] at hab
  exact hk.trans hab
/-- Quantitative fifth-root-scale auxiliary curve: the common integer
relation has coefficients bounded polynomially in the interval parameters. -/
theorem bounded_curve_at_fifth_root_scales {ι : Type*}
    (D L X H T : ℝ) (d k : ι → ℤ)
    (hD : 0 < D) (hL : 0 ≤ L) (hX : 0 ≤ X) (hH : 0 ≤ H) (hT : 0 < T)
    (hXT : X ≤ T^5) (hXHT : X*H ≤ T^6) (hHT : H ≤ T^2)
    (hcell : 10*T*L ≤ D)
    (hroot : ∀ x, D ≤ (d x : ℝ) ∧ (d x : ℝ) ≤ 2*D)
    (hspan : ∀ x y, |(d x : ℝ) - (d y : ℝ)| ≤ L)
    (herr : ∀ x, |(d x : ℝ)^2*(k x : ℝ)-X| ≤ H) :
    ∃ A₀ A₁ A₂ B₀ B₁ : ℤ,
      (A₀ ≠ 0 ∨ A₁ ≠ 0 ∨ A₂ ≠ 0 ∨ B₀ ≠ 0 ∨ B₁ ≠ 0) ∧
      (|(A₀ : ℝ)| ≤ (5*(1+2*D+(X+H))^2)^4 ∧
       |(A₁ : ℝ)| ≤ (5*(1+2*D+(X+H))^2)^4 ∧
       |(A₂ : ℝ)| ≤ (5*(1+2*D+(X+H))^2)^4 ∧
       |(B₀ : ℝ)| ≤ (5*(1+2*D+(X+H))^2)^4 ∧
       |(B₁ : ℝ)| ≤ (5*(1+2*D+(X+H))^2)^4) ∧
      ∀ x, A₀+A₁*d x+A₂*(d x)^2+(B₀+B₁*d x)*k x = 0 := by
  apply bounded_curve_of_small D L X H (X+H) d k hD hL hX hH (add_nonneg hX hH)
    hroot hspan herr
  · exact cofactor_bound_from_cell D X H d k hD hX (fun x => (hroot x).1) herr
  · exact Independent208FivePointScaling.cell_small_of_fifth_root_scales
      D L X H T hD hL hX hH hT hXT hXHT hHT hcell

end Independent208FivePointHeight
