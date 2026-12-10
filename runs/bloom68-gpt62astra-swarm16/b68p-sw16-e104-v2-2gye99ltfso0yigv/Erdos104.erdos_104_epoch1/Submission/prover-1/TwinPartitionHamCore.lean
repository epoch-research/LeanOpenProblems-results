import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Defs

/-! TwinPartitionHamCore. -/

namespace Erdos104.Polar
open scoped BigOperators
attribute [local instance low] Classical.propDecidable

noncomputable def hamWord {ι : Type*} (P : ι → MvPolynomial (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    ι → SignType := fun i => SignType.sign (MvPolynomial.eval x (P i))

structure RawCut (A : Finset (Fin 2 → ℝ)) (K r : ℕ) where
  len : ℕ
  P : Fin len → MvPolynomial (Fin 2) ℝ
  ne : ∀ i, P i ≠ 0
  weight : (∑ i, (1 + (P i).totalDegree)) ≤ 32 * r
  width : ∀ w : Fin len → SignType, (∀ i, w i ≠ 0) →
    (A.filter (fun x => hamWord P x = w)).card ≤ K

def hamScale (n K : ℕ) : ℕ := Nat.sqrt ((n - 1) / K) + 1

theorem hamScale_pos (n K : ℕ) : 0 < hamScale n K := Nat.succ_pos _

theorem hamScale_le_iff {n K t : ℕ} (hn : 0 < n) (hK : 0 < K) :
    hamScale n K ≤ t ↔ n ≤ K * t^2 := by
  change Nat.sqrt ((n - 1) / K) < t ↔ _
  rw [Nat.sqrt_lt', Nat.div_lt_iff_lt_mul hK, Nat.mul_comm (t^2) K]
  omega

theorem hamScale_sq_le {n K : ℕ} (hK : 0 < K) (hKn : K ≤ n) :
    hamScale n K ^ 2 ≤ 4 * (n / K) := by
  let s := Nat.sqrt (n / K)
  have hs : 0 < s := Nat.sqrt_pos.mpr (Nat.div_pos hKn hK)
  have h : Nat.sqrt ((n - 1) / K) ≤ s := Nat.sqrt_le_sqrt (Nat.div_le_div_right (Nat.sub_le n 1))
  calc
    hamScale n K ^ 2 ≤ (2 * s)^2 := Nat.pow_le_pow_left (by unfold hamScale; omega) 2
    _ = 4 * s^2 := by rw [mul_pow]; rfl
    _ ≤ 4 * (n / K) := Nat.mul_le_mul_left 4 (Nat.sqrt_le' _)

end Erdos104.Polar
