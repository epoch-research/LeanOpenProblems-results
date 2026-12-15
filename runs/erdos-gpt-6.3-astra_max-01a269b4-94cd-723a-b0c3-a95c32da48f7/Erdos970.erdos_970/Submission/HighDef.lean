import Submission.SelDef

/-! Selberg upper test at a level slightly larger than the square root. -/

set_option autoImplicit false
noncomputable section
namespace E970
open Real Finset Filter

/-- The high part of the expansion has many large prime factors. -/
def high (T y : ℝ) (a k : ℕ) : Finset ℕ :=
  (seg (y * T^(2*a))).filter fun m ↦ Squarefree m ∧ y ≤ (m:ℝ)*T^4 ∧
    k ≤ (m.primeFactors.filter (fun q : ℕ ↦ T^(3*a+5) < (q:ℝ))).card

def HighWeights : Prop := ∀ a k : ℕ, 1 ≤ a → ∀ᶠ b : ℕ in atTop,
  ∀ c : ℕ, b ≤ c → ∀ᶠ T : ℝ in atTop, ∀ y : ℝ, T^b ≤ y → y ≤ T^c →
    ∃ w : ℕ → ℝ, (∀ m : ℕ, |w m| ≤ T) ∧
      ∀ (x : ℝ) (u : ℤ) (p : ℕ), p.Prime → y = x/p → Real.sqrt y * T^(a+1) ≤ p →
      y/(log y/2 + a*log T/4) < col x u p p →
      y/T < ∑ m ∈ high T y a k, w m * (countMod x u (p*m) - y/m)

end E970
