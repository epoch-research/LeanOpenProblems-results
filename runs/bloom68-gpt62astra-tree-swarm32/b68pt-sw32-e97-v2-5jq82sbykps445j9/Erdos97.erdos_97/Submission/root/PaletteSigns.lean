import Submission.TorusData
import Submission.PaletteCayley
/-! Interval sign certificates for the 32 points of the circle palettes. -/
namespace Torus97
open Erdos97Palette Complex
open scoped BigOperators

def epsQ : ℚ := 1/10^55
def vsQ : Fin 4 → ℚ := ![1, 2, 4, 8]
def deltaQ : Fin 4 → ℚ := ![0, 100, 500, 1000]
def xApproxQ (l j : Fin 4) : ℚ := (xp l j : ℚ)/10^200
def hQ : ℚ := 1/10^195
def x8Q (l : Fin 4) (j : Fin 8) : ℚ :=
  if j.val < 4 then xApproxQ l ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩ else
    -xApproxQ l ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩
def Qfac (x v : ℚ) := (x^2-v^2)/((1+(epsQ*x/2)^2)*(1+(epsQ*v/2)^2))
def Qnorm (x : ℚ) (k : Fin 3) : ℚ :=
  let t := epsQ*x/2
  ((1-t^2)/(1+t^2)- (apre k : ℚ)/10^250)^2 +
    (2*t/(1+t^2) - (apim k : ℚ)/10^250)^2
def Qtest (l : Fin 4) (x : ℚ) :=
  (∏ j : Fin 4, Qfac x (vsQ j)) + (deltaQ l) * ∏ j : Fin 3, Qnorm x j

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Strict, conservative margin, much smaller than any of the 64 endpoint values. -/
def goodBrackets (l : Fin 4) (j : Fin 8) : Prop :=
  let ym := Qtest l (x8Q l j - hQ)
  let yp := Qtest l (x8Q l j + hQ)
  let m : ℚ := 1/10^200
  (ym < -m ∧ m < yp) ∨ (yp < -m ∧ m < ym)

instance (l : Fin 4) (j : Fin 8) : Decidable (goodBrackets l j) := by
  unfold goodBrackets
  infer_instance

theorem pal_brackets : ∀ l : Fin 4, ∀ j : Fin 8, goodBrackets l j := by
  decide +kernel

theorem pal_sep : ∀ l : Fin 4, ∀ j k : Fin 8, j ≠ k → 2 < 10 * |x8Q l j - x8Q l k| := by
  decide +kernel

end Torus97
