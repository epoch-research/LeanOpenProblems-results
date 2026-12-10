import FormalConjecturesUtil

/-! Finite high-chord input to the low-gain terminal. No function field, divisor,
valuation, or snapshot infrastructure is needed to read a row. -/
namespace Erdos104

structure GaugeRow {F I : Type*} [Field F] [Fintype I]
    (z w : I → F) (h : F → ℤ) (d m R : ℕ) (H : ℤ) where
  pairs : Finset (I × I)
  dense : (Fintype.card I)^2 ≤ d*pairs.card
  gamma : I → Fˣ
  ratio : pairs → Fˣ
  law : ∀ p : pairs, (z p.1.1 - z p.1.2)*(w p.1.1 - w p.1.2) =
    2 - (ratio p : F) - (ratio p : F)⁻¹
  low : ∀ p : pairs, (m:ℤ)*h ((ratio p : F) / ((gamma p.1.1 : F)/(gamma p.1.2 : F))) ≤ H
  high : ∀ p : pairs, H < (R:ℤ)*h ((z p.1.1 - z p.1.2)*(w p.1.1 - w p.1.2))

end Erdos104
