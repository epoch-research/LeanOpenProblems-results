import Submission.Proof.VelocityReflectBase

/-! # A denominator-cleared Möbius substitution

The explicit polynomial `clearBase` works both at a numerical position and
over the function field. Its degree does not exceed its padding degree `D`.
-/
namespace Audit104.VelocityReflect
noncomputable section
open Polynomial Finset
open scoped ComplexConjugate

def T (s : ℂ) : ℂ[X] := X - C s
def Z (s : ℂ) : ℂ[X] := C (conj s) * T s + 1

def clearBase (D : ℕ) (s : ℂ) (p : ℂ[X]) : ℂ[X] :=
  ∑ j ∈ range (D+1), C (conj (p.coeff j)) * Z s ^ j * T s ^ (D-j)

@[simp] theorem degT (s : ℂ) : (T s).natDegree = 1 := natDegree_X_sub_C s

theorem degZ (s : ℂ) : (Z s).natDegree ≤ 1 := by
  apply natDegree_add_le_of_degree_le _ (by simp)
  exact (natDegree_C_mul_le ..).trans (degT s).le

theorem deg_clearBase (D : ℕ) (s : ℂ) (p : ℂ[X]) : (clearBase D s p).natDegree ≤ D := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hj' := mem_range.mp hj
  have h1 : (Z s ^ j).natDegree ≤ j := (natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left j (degZ s))
  have h2 : (T s ^ (D-j)).natDegree ≤ D-j := natDegree_pow_le.trans (by simp)
  exact natDegree_mul_le.trans ((Nat.add_le_add ((natDegree_C_mul_le ..).trans h1) h2).trans (by omega))

/-- Clearing a single homogeneous power: no expression at a pole is evaluated. -/
theorem clear_term {L : Type*} [Field L] (x t : L) {i D : ℕ} (hi : i ≤ D) :
    (x*t)^i * t^(D-i) = t^D * x^i := by
  rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hi, mul_comm]

theorem eval_clearBase {L : Type*} [Field L] (f : ℂ →+* L) (x : L) {s : ℂ}
    (ht : x-f s ≠ 0) {p : ℂ[X]} {D : ℕ} (hp : p.natDegree ≤ D) :
    (clearBase D s p).eval₂ f x = (x-f s)^D *
      p.eval₂ (f.comp cj) (f (conj s) + (x-f s)⁻¹) := by
  rw [clearBase, eval₂_finsetSum, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hp), mul_sum]
  apply sum_congr rfl; intro j hj
  simp only [eval₂_mul, eval₂_pow, eval₂_C, Z, T, eval₂_add, eval₂_sub, eval₂_X, eval₂_one, RingHom.comp_apply]
  rw [show f (conj s)*(x-f s)+1 = (f (conj s)+(x-f s)⁻¹)*(x-f s) by field_simp, mul_assoc,
    clear_term _ _ (Nat.le_of_lt_succ (mem_range.mp hj))]; ring

@[simp] theorem inc_T (s : ℂ) : inc (T s) = gap s := by simp [T, gap, inc, c]

theorem inc_clearBase {D : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ D) (s : ℂ) :
    inc (clearBase D s p) = gap s ^ D * reflectedBase s p := by
  have h := eval_clearBase c RatFunc.X (gap_ne s) hp
  rw [← RatFunc.aeval_X_left_eq_algebraMap, aeval_def]
  change _ = _ * aeval (mob s) (p.map cj)
  rw [aeval_def, eval₂_map]; exact h

end
end Audit104.VelocityReflect
