import Mathlib

/-!
# Transfer identity for signed binary digits

A fragment describes one part of a stopped walk, with all probabilities
scaled to integers. The modulus for a fragment with `n` sites is `2^n`.
If `h` tokens enter and the signed digit word has the appropriate residue,
`z` tokens reach the continuation. When all tokens reach it, the total
signed digit count records their common displacement `s`.
-/
namespace SumWalk

def Ternary {n : ℕ} (e : Fin n → ℤ) : Prop := ∀ i, |e i| ≤ 1

def dot {n : ℕ} (e d : Fin n → ℤ) : ℤ := ∑ i, e i * d i

structure Fragment (s : ℤ) where
  n : ℕ
  hn : 0 < n
  b : ℤ
  bpos : 0 < b
  bound : b ≤ 2^n
  bodd : Odd b
  d : Fin n → ℤ
  dbound : ∀ i, |d i| ≤ 2^n
  transfer : ∀ (h z : ℤ) (e : Fin n → ℤ), 0 ≤ h → Ternary e →
    h*b + dot e d = z*2^n →
    (0 ≤ z ∧ z ≤ h) ∧ (z = h → (∑ i, e i) = s*h) ∧ (h = 0 → ∀ i, e i = 0)

/-- Specification used by the graft: a zero residue either arises from the
zero word or carries a large nonzero integer. -/
structure PackingBlock (B : ℕ) where
  n : ℕ
  q : ℕ
  pos : 0 < q
  saving : 4*q ≤ 3*2^n
  w : Fin n → ℤ
  bounds : ∀ i, 0 < w i ∧ w i ≤ 5*(q:ℤ)
  carry : ∀ (e : Fin n → ℤ) (t : ℤ), Ternary e → dot e w = t*(q:ℤ) →
    (∀ i, e i = 0) ∨ (B:ℤ) < |t|

end SumWalk
