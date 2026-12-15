import Submission.Erdos68Carry

/-!
# Kernel-checkable fixed-point arithmetic for Erdős 68

For a target `n`, `roundedResidue n` is computed by traversing factorials
from `2!` to `n!` once.  At each step it adds the corresponding floored
fixed-point summand and reduces modulo `n * gridScale`.  The mathematical
connection with the actual finite ceiling is proved in the companion file;
this file only defines the executable natural-number calculation and checks
one moderate certificate.

No floating-point arithmetic or native evaluation is used in the proofs.
-/

namespace Erdos68FixedPoint

/-- Fixed-point denominator, chosen large compared to the certified indices. -/
def gridScale : ℕ := 2 ^ 64

/--
The first component is `(k+2)!`; the second accumulates the floored terms
modulo `M`.  The initial summand is `W / (2! - 1) = W`.
-/
def roundedLoop (W M : ℕ) : ℕ → ℕ × ℕ
  | 0 => (2, W % M)
  | k + 1 =>
    let (f, z) := roundedLoop W M k
    let f' := (k + 3) * f
    (f', (z + W / (f' - 1)) % M)

/-- The residue of the scaled floor sum for the target index. -/
def roundedResidue (n : ℕ) : ℕ :=
  (roundedLoop (gridScale * n.factorial) (gridScale * n) (n - 2)).2

/--
A sufficient computational test.  The first two checks say the rounded
interval does not cross an integer; the last says the resulting ceiling is
not divisible by the index.  Its soundness is established separately.
-/
def HasCertificate (n : ℕ) : Prop :=
  let r := roundedResidue n
  0 < r % gridScale ∧ r % gridScale + n < gridScale ∧
    (r / gridScale + 1) % n ≠ 0

instance (n : ℕ) : Decidable (HasCertificate n) := by
  unfold HasCertificate
  infer_instance

set_option maxRecDepth 400000
set_option maxHeartbeats 0

/-- Moderate reference calculation, checked by Lean's kernel. -/
theorem certificate_5000 : HasCertificate 5000 := by
  decide +kernel

#print axioms certificate_5000

end Erdos68FixedPoint
