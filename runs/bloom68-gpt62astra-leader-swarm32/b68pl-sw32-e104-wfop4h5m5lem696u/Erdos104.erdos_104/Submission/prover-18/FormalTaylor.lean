import FormalConjecturesUtil

/-!
# Taylor embedding of a differential field

Taylor-expand only the second factor of a product of fields, after arbitrary
specializations of the two factors into a common field. This is useful when
the specializations have matching or otherwise algebraically related values.
-/

open Finset PowerSeries Function
open scoped PowerSeries TensorProduct

namespace Erdos104.FormalTaylor

variable {k B L : Type*} [Field k] [Field B] [Field L] [Algebra k B] [Algebra k L] [CharZero L]

variable (D : Derivation k B B) (σ : B →ₐ[k] L)

/-- The formal flow of `D`, with the constant term embedded by `σ`. -/
noncomputable def series (b : B) : L⟦X⟧ := PowerSeries.mk fun n ↦ σ (D^[n] b) / n.factorial

omit [CharZero L] in
lemma coeff_series (b : B) (n : ℕ) : coeff n (series D σ b) = σ (D^[n] b) / n.factorial :=
  coeff_mk ..

omit [CharZero L] in
@[simp] lemma coeff0 (b : B) : coeff 0 (series D σ b) = σ b := by simp [coeff_series]

omit [CharZero L] in
@[simp] lemma constantCoeff_series (b : B) : constantCoeff (series D σ b) = σ b := by simpa only [coeff_zero_eq_constantCoeff] using coeff0 D σ b

lemma deriv_series (b : B) : (derivative L) (series D σ b) = series D σ (D b) := by
  ext n
  simp only [coeff_derivative, coeff_series, iterate_succ_apply, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

omit [CharZero L] in
lemma add (b c : B) : series D σ (b+c) = series D σ b + series D σ c := by
  ext n
  simp [coeff_series,add_div]

omit [CharZero L] in
lemma const (c : k) : series D σ (algebraMap k B c) = C (algebraMap k L c) := by
  ext n
  rcases n with _|n
  · simp
  · simp [coeff_series, iterate_succ_apply, D.map_algebraMap]

lemma mul (b c : B) : series D σ (b*c) = series D σ b * series D σ c := by
  ext n
  induction n generalizing b c with
  | zero => simp
  | succ n ih =>
    apply mul_right_cancel₀ (show (n:L)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)
    rw [← coeff_derivative, ← coeff_derivative, deriv_series, (derivative L).leibniz,
      deriv_series, deriv_series, D.leibniz, smul_eq_mul, smul_eq_mul, add, map_add,
      ih,ih, smul_eq_mul, smul_eq_mul, map_add]

/-- The Taylor ring/field embedding, bundled over `k`. -/
noncomputable def hom : B →ₐ[k] L⟦X⟧ where
  toFun := series D σ
  map_add' := add D σ
  map_mul' := mul D σ
  map_one' := by simpa using const D σ (1:k)
  map_zero' := by simpa using const D σ (0:k)
  commutes' r := by rw [PowerSeries.algebraMap_apply]; exact const D σ r

@[simp] lemma hom_apply (b : B) : hom D σ b = series D σ b := rfl

end Erdos104.FormalTaylor
