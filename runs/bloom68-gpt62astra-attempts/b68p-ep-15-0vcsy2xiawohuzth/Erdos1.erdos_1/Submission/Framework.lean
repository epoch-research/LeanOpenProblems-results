import Mathlib

/-! Parameters of the two-stage integer rounding construction. -/
namespace RootReset

/-- The base of a digit block of `b+2` bits. -/
def q (b : ℕ) : ℤ := 4 * (2 : ℤ)^b

def k₁ (b : ℕ) : ℤ := 2 * (2 : ℤ)^b - 1
def k₂ (b : ℕ) : ℤ := 2 * (2 : ℤ)^b + 1

/-- The number of noise digits of a gadget of depth `h`. -/
def r : ℕ → ℕ
  | 0 => 0
  | h+1 => (1 + r h) + (1 + r h)

/-- Denominator of the linear output equation. -/
def d (b h : ℕ) : ℤ := q b ^ r h

/-- Coefficient of the reference input in the linear output equation. -/
def m (b : ℕ) : ℕ → ℤ
  | 0 => 1
  | h+1 => q b * (q b * d b h) * m b h - k₁ b * k₂ b * (m b h)^2

/-- The exact integer rounding invariant. `t` and `s` are the two inputs,
`x` the output, and `e` the digits contributed by the individual gates. -/
def Correct {ι : Type} [Fintype ι] (Q D M : ℤ) (w : ι → ℤ) : Prop :=
  ∀ (t s x : ℤ) (e : ι → ℤ), (∀ i, |e i| < Q) →
    D*x = (D-M)*t + M*s + ∑ i, w i * e i →
    (min t s ≤ x ∧ x ≤ max t s) ∧
    (x = t → ∑ i, e i = Q * (t-s)) ∧
    (t = s → ∀ i, e i = 0)

end RootReset
