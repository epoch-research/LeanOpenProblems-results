import FormalConjecturesUtil

/-!
# The formal Taylor map of a derivation

For a `k`-derivation `δ` of a characteristic-zero field `L`, the series with
coefficients `δ^[n] f / n!` defines a `k`-algebra map in `f`. Multiplicativity
is the iterated Leibniz rule, divided by `n!`.
-/

namespace Erdos104.MixedTaylor

open PowerSeries
open Finset.HasAntidiagonal (antidiagonal mem_antidiagonal)

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

private theorem iterate_mul (δ : Derivation k L L) (n : ℕ) (f g : L) :
    δ^[n] (f * g) = ∑ ij ∈ antidiagonal n,
      n.choose ij.1 • (δ^[ij.1] f * δ^[ij.2] g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_antidiagonal_choose_succ_nsmul (fun i j => δ^[i] f * δ^[j] g) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, Derivation.leibniz,
      smul_eq_mul, smul_add, Finset.sum_add_distrib, add_right_inj]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ hij => ?_
    rw [Nat.choose_symm_of_eq_add (mem_antidiagonal.mp hij).symm, mul_comm (δ^[j] g)]

private theorem mk_eq_C_of_deriv_eq_zero (δ : Derivation k L L) {u : L} (hu : δ u = 0) :
    (PowerSeries.mk fun n => δ^[n] u / (n.factorial : L)) = C u := by
  apply PowerSeries.ext
  intro n
  rw [coeff_mk, coeff_C]
  cases n <;> simp [Function.iterate_succ_apply, hu]

variable [CharZero L] (δ : Derivation k L L)

/-- The formal Taylor `k`-algebra homomorphism associated to `δ`. -/
def taylorHom : L →ₐ[k] PowerSeries L where
  toFun f := PowerSeries.mk fun n => δ^[n] f / (n.factorial : L)
  map_zero' := by
    apply PowerSeries.ext
    intro n
    simp
  map_one' := (mk_eq_C_of_deriv_eq_zero δ δ.map_one_eq_zero).trans (map_one C)
  map_add' f g := by
    apply PowerSeries.ext
    intro n
    simp [add_div]
  map_mul' f g := by
    apply PowerSeries.ext
    intro n
    rw [coeff_mk, coeff_mul, iterate_mul, Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    rintro ⟨i, j⟩ hij
    obtain rfl : i + j = n := mem_antidiagonal.mp hij
    simp only [coeff_mk, nsmul_eq_mul, Nat.cast_add_choose L]
    field_simp [Nat.factorial_ne_zero]
  commutes' a := (mk_eq_C_of_deriv_eq_zero δ (δ.map_algebraMap a)).trans
    PowerSeries.algebraMap_apply.symm

/-- The coefficient of degree `n` is the `n`-fold iterate of `δ` divided by `n!`. -/
@[simp] theorem coeff_taylorHom (n : ℕ) (f : L) :
    coeff n (taylorHom δ f) = δ^[n] f / (n.factorial : L) :=
  coeff_mk n (fun i => δ^[i] f / (i.factorial : L))

@[simp] theorem constantCoeff_taylorHom (f : L) : constantCoeff (taylorHom δ f) = f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_taylorHom]
  simp

@[simp] theorem coeff_one_taylorHom (f : L) : coeff 1 (taylorHom δ f) = δ f := by
  simp

/-- An element killed by `δ` maps to its constant series. -/
@[simp] theorem taylorHom_of_deriv_eq_zero {u : L} (hu : δ u = 0) :
    taylorHom δ u = C u :=
  mk_eq_C_of_deriv_eq_zero δ hu

/-- A parameter with derivative one maps to its translate by the formal variable. -/
@[simp] theorem taylorHom_of_deriv_eq_one {p : L} (hp : δ p = 1) :
    taylorHom δ p = C p + X := by
  apply PowerSeries.ext
  intro n
  rw [coeff_taylorHom, map_add, coeff_C, coeff_X]
  rcases n with _ | _ | n <;> simp [Function.iterate_succ_apply, hp]

end Erdos104.MixedTaylor
