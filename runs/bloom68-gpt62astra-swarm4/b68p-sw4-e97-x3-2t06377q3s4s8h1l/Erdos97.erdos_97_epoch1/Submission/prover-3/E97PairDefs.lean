import Submission.E97Expansion

/-! # Parameters of the paired circle construction -/

namespace E97

noncomputable section

def pairM (Y : ℝ) : ℝ := Y^2 + 1/4
def pairLam (Y : ℝ) : ℝ := (2 * pairM Y + 1)⁻¹
def pairMu (Y : ℝ) : ℝ := 1 - 2 * pairLam Y
def pairU (Y : ℝ) : ℂ := -1/2 + Complex.I * (Y : ℂ)
def pairN (Y : ℝ) : ℂ := 1 + Complex.I * ((Y / (pairM Y + 1/2) : ℝ) : ℂ)
def pairG (Y : ℝ) : ℂ := Complex.I * pairN Y
def pairK (Y : ℝ) : ℂ := -(1 - (pairLam Y : ℂ)) * pairN Y / 2
def pairW (Y : ℝ) : ℂ := (pairU Y * pairU Y)⁻¹

def pairX (Y s : ℝ) : ℝ :=
  s/2 + Real.sqrt ((1 - (1 - 3 * pairLam Y / 2) * s^2) / (2 * pairLam Y))

def pairTLim (Y s : ℝ) (b : Bool) : ℝ := if b then pairX Y s else s - pairX Y s

end

end E97
