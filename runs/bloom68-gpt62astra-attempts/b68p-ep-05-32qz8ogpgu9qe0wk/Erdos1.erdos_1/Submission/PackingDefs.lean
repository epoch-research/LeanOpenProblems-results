import FormalConjecturesUtil

/-! Common definitions for the construction of separated subset sums. -/

namespace E1

/-- No nonzero integer input maps into the open unit cube. -/
def Packed {ι : Type*} [Fintype ι] (D : Matrix ι ι ℚ) : Prop :=
  ∀ z : ι → ℤ, (∀ i, |(D.mulVec (fun j => (z j : ℚ))) i| < 1) → z = 0

/-- When the marked input is released, the sum of the input stays in the unit interval. -/
def Marked {ι : Type*} [Fintype ι] (D : Matrix ι ι ℚ) (m : ι) : Prop :=
  ∀ x : ι → ℚ, (∀ i, i ≠ m → ∃ z : ℤ, x i = (z : ℚ)) →
    (∀ i, |(D.mulVec x) i| < 1) → |∑ i, x i| < 1

def ColSum {ι : Type*} [Fintype ι] (D : Matrix ι ι ℚ) (s : ℚ) : Prop :=
  ∀ j, ∑ i, D i j = s

/-- A packing with prescribed column sum and determinant less than `1+e`. -/
def HasPacking (s e : ℚ) : Prop :=
  ∃ (n : ℕ) (D : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) (m : Fin (n+1)),
    Packed D ∧ Marked D m ∧ ColSum D s ∧ 0 < D.det ∧ D.det < 1 + e

/-- A bounded perturbation of any multiple of `V` whose first `n` columns
span the entire integral kernel of the last row of its adjugate. -/
def PrimitiveAt {n : ℕ} (V E : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) : Prop :=
  ∀ (t : ℤ), let A := t • V + E
    A.det ≠ 0 → ∀ y : Fin (n+1) → ℤ, (A.adjugate.mulVec y) (Fin.last n) = 0 →
      ∃ z : Fin (n+1) → ℤ, A.mulVec z = y

/-- No small integral relation between the coefficients of `a`. -/
def DigitFree {ι : Type*} [Fintype ι] (k : ℕ) (a : ι → ℤ) : Prop :=
  ∀ y : ι → ℤ, (∀ i, |y i| < (2 : ℤ)^k) → (∑ i, a i * y i) = 0 → y = 0

/-- A finite counterexample at a given positive rational scale. -/
def Witness (c : ℚ) : Prop :=
  ∃ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N ∧
    (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective ∧ N ≠ 0 ∧
    (N : ℚ) ≤ c * 2 ^ A.card

end E1
