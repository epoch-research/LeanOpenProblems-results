import Mathlib

/-! # Four straight-web analytic rigidity: shared definitions -/
namespace FW16
abbrev E := ℝ × ℝ
def dx : E := (1,0)
def dy : E := (0,1)
def dir (m : ℝ) : E := (1,m)
noncomputable def D (a : E) (P : E → ℝ) (x : E) : ℝ := (fderiv ℝ P x) a

def PCoeff := Fin 8 → ℝ
def px (c : PCoeff) (p : E) := c 0 + c 1 * p.1 + c 2 * p.2 + (c 6 * p.1 + c 7 * p.2) * p.1
def py (c : PCoeff) (p : E) := c 3 + c 4 * p.1 + c 5 * p.2 + (c 6 * p.1 + c 7 * p.2) * p.2
end FW16
