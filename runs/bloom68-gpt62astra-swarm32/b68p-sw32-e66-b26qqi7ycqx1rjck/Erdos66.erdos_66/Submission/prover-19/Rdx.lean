import FormalConjecturesUtil

/-! # Finite radix evaluation for the ABBA construction -/

namespace Erdos66.ABBA

/-- Evaluate a little-endian tuple of base-`B` digits. -/
def evalNat {B L : ℕ} (x : Fin L → Fin B) : ℕ :=
  ∑ j : Fin L, B ^ (j : ℕ) * (x j : ℕ)

set_option linter.unusedVariables false in
/-- Base-`B` radix encoding. Mathlib's equivalence in fact works for every base. -/
def rdxEquiv (B L : ℕ) (hB : 2 ≤ B) : (Fin L → Fin B) ≃ Fin (B ^ L) :=
  finFunctionFinEquiv

@[simp] theorem rdxEquiv_val (B L : ℕ) (hB : 2 ≤ B) (x : Fin L → Fin B) :
    (rdxEquiv B L hB x).val = evalNat x := by
  simpa only [rdxEquiv, evalNat, Nat.mul_comm] using finFunctionFinEquiv_apply x

theorem evalNat_lt {B L : ℕ} (hB : 2 ≤ B) (x : Fin L → Fin B) :
    evalNat x < B ^ L := by
  simpa only [rdxEquiv_val] using (rdxEquiv B L hB x).isLt

theorem evalNat_injective {B L : ℕ} (hB : 2 ≤ B) :
    Function.Injective (evalNat (B := B) (L := L)) := by
  intro x y h
  apply (rdxEquiv B L hB).injective
  exact Fin.ext (by simpa only [rdxEquiv_val] using h)

@[simp] theorem evalNat_rdxEquiv_symm {B L : ℕ} (hB : 2 ≤ B) (n : Fin (B ^ L)) :
    evalNat ((rdxEquiv B L hB).symm n) = n.val := by
  rw [← rdxEquiv_val B L hB, Equiv.apply_symm_apply]

/-- Evaluation commutes with casting, in particular into `ℤ` or `ℝ`. -/
theorem cast_evalNat {R : Type*} [Semiring R] {B L : ℕ} (x : Fin L → Fin B) :
    (evalNat x : R) = ∑ j : Fin L, (B : R) ^ (j : ℕ) * ((x j : ℕ) : R) := by
  simp only [evalNat, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]

/-- A signed difference of evaluations is the weighted sum of digit differences. -/
theorem cast_evalNat_sub {R : Type*} [Ring R] {B L : ℕ} (x y : Fin L → Fin B) :
    (evalNat x : R) - (evalNat y : R) =
      ∑ j : Fin L, (B : R) ^ (j : ℕ) * (((x j : ℕ) : R) - ((y j : ℕ) : R)) := by
  simp only [cast_evalNat, mul_sub, Finset.sum_sub_distrib]

end Erdos66.ABBA
