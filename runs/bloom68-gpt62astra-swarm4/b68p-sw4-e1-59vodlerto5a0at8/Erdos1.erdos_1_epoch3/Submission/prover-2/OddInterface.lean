import FormalConjecturesUtil

namespace OddAmp
open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Free (C : Matrix ι ι ℚ) (b : ι) : Prop :=
  ∀ z : ι → ℤ, z b = 0 → (∀ i, |(C *ᵥ (fun j => (z j : ℚ))) i| < 1) → z = 0

def Cols (C : Matrix ι ι ℚ) (b : ι) (W : ℚ) : Prop :=
  ∀ j, ∑ i, C i j = if j = b then W else 0

def Decoder (D : Matrix ι ι ℚ) (e : ι) : Prop :=
  ∀ (z : ι → ℤ) (t : ℚ),
    (∀ i, |(D *ᵥ (fun j => if j = e then t else (z j : ℚ))) i| < 1) →
      |t| < 1 ∧ (t = 0 → ∀ j, j ≠ e → z j = 0)

end OddAmp
