import Submission.RegularLaurent

/-! # Local derivative in a meromorphic coordinate

For an embedding `φ : K →ₐ[k] LaurentSeries k`, let `m = ord(φ(t-c)) ≠ 0`.
If `K/k(t)` is algebraic in characteristic zero and `D t = 1`, the multiplier
of `D` is the reciprocal of the *ordinary* Laurent derivative of `φ t`, of
order `1-m`.  Take `c = 0` at a pole of `t`.  All orders below are the
integer-valued `HahnSeries.order`, in particular `order 0 = 0`.
-/

open HahnSeries

namespace Erdos104.LocalCoordinateLoss

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

-- Match the algebra-induced actions in `LocalDeriv.scalar_laurent` (rather
-- than coefficientwise Laurent module instances for the same base field).
attribute [local instance 2000] Algebra.toModule Algebra.toSMul

/-- A scalar Laurent description at signed parameter order `m`. -/
structure IsScalar (φ : K →ₐ[k] LaurentSeries k) (D : Derivation k K K)
    (m : ℤ) (γ : LaurentSeries k) : Prop where
  ne_zero : γ ≠ 0
  order_eq : γ.order = 1 - m
  map_deriv : ∀ y : K, φ (D y) = γ * LaurentSeries.derivative k (φ y)

private theorem order_inv_of_ne_zero {f : LaurentSeries k} (hf : f ≠ 0) :
    f⁻¹.order = -f.order := by
  have h := order_mul (inv_ne_zero hf) hf
  rw [inv_mul_cancel₀ hf, order_one] at h
  omega

/-- Translation of the parameter by a constant leaves its Laurent derivative unchanged. -/
theorem derivative_shift (φ : K →ₐ[k] LaurentSeries k) (t : K) (c : k) :
    LaurentSeries.derivative k (φ (t - algebraMap k K c)) = LaurentSeries.derivative k (φ t) := by
  rw [map_sub φ, φ.commutes, map_sub]
  have h : LaurentSeries.derivative k (algebraMap k (LaurentSeries k) c) = 0 :=
    by simp [LaurentSeries.algebraMap_apply, C_apply]
  rw [h, sub_zero]

section Coordinate

variable [CharZero k] (φ : K →ₐ[k] LaurentSeries k) (D : Derivation k K K)
    (t : K) (hDt : D t = 1)
    (hdim : ∀ y : K, IsAlgebraic (IntermediateField.adjoin k ({t} : Set K)) y)

include hDt hdim

/-- With the normalization `D t = 1`, there is no choice of multiplier:
it is the inverse of the derivative of the image of `t`. -/
theorem map_deriv_of_derivative_ne (ht : LaurentSeries.derivative k (φ t) ≠ 0) :
    ∀ y : K, φ (D y) = (LaurentSeries.derivative k (φ t))⁻¹ * LaurentSeries.derivative k (φ y) := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let : Algebra K (LaurentSeries k) := φ.toRingHom.toAlgebra
  let : IsScalarTower k K (LaurentSeries k) := IsScalarTower.of_algHom φ
  let δ := (Algebra.linearMap K (LaurentSeries k)).compDer D
  obtain ⟨γ, hγ⟩ := LocalDeriv.scalar_laurent δ t ht hdim
  change ∀ y : K, φ (D y) = γ * LaurentSeries.derivative k (φ y) at hγ
  have h : γ * LaurentSeries.derivative k (φ t) = 1 := by rw [← hγ, hDt, map_one]
  rwa [eq_inv_of_mul_eq_one_left h] at hγ

/-- Signed local-coordinate identity. At a pole take `c = 0`; at a finite
place `φ t` may have order zero, but its translate has nonzero order. -/
theorem scalar_shift (c : k) (hm : (φ (t - algebraMap k K c)).order ≠ 0) :
    IsScalar φ D (φ (t - algebraMap k K c)).order (LaurentSeries.derivative k (φ t))⁻¹ := by
  have hn := ne_zero_of_coeff_ne_zero (LocalDeriv.diff_coeff_ne hm)
  have ho := LocalDeriv.order_diff hm
  rw [derivative_shift φ t c] at hn ho
  exact ⟨inv_ne_zero hn, by rw [order_inv_of_ne_zero hn, ho]; omega,
    map_deriv_of_derivative_ne φ D t hDt hdim hn⟩

/-- Untranslated form, in particular for the coordinate at infinity. -/
theorem scalar (hm : (φ t).order ≠ 0) :
    IsScalar φ D (φ t).order (LaurentSeries.derivative k (φ t))⁻¹ := by
  simpa only [map_zero, sub_zero] using
    scalar_shift φ D t hDt hdim 0 (by simpa only [map_zero, sub_zero] using hm)

/-- Existential version when only the orders and a scalar identity are needed. -/
theorem exists_scalar (c : k) (hm : (φ (t - algebraMap k K c)).order ≠ 0) :
    ∃ γ : LaurentSeries k, IsScalar φ D (φ (t - algebraMap k K c)).order γ :=
  ⟨_, scalar_shift φ D t hDt hdim c hm⟩

end Coordinate

/-- A regular Laurent germ has regular ordinary derivative, including when its
order is zero. This uses the vanishing multiplier at exponent zero. -/
theorem derivative_order_nonneg {f : LaurentSeries k} (hf : 0 ≤ f.order) :
    0 ≤ (LaurentSeries.derivative k f).order := by
  rcases eq_or_ne (LaurentSeries.derivative k f) 0 with hd | hd
  · rw [hd, order_zero]
  apply (le_order_iff_forall hd).mpr
  intro j hj
  rw [LocalDeriv.coeff_diff]
  by_cases h : j + 1 = 0
  · simp [h]
  · rw [coeff_eq_zero_of_lt_order (show j + 1 < f.order by omega), mul_zero]

/-- The factor converting the normalized derivation to `X d/dX`. -/
noncomputable def eulerFactor (γ : LaurentSeries k) : LaurentSeries k :=
  γ⁻¹ * single (1 : ℤ) (1 : k)

namespace IsScalar

variable {φ : K →ₐ[k] LaurentSeries k} {D : Derivation k K K} {m : ℤ} {γ : LaurentSeries k}
    (h : IsScalar φ D m γ)

include h

/-- Regular germs, including units with vanishing derivative, lose at most
`max 0 (m-1)` in their order bound. -/
theorem order_regular {f : K} (hf : 0 ≤ (φ f).order) :
    -max 0 (m - 1) ≤ (φ (D f)).order := by
  rw [h.map_deriv f]
  rcases eq_or_ne (LaurentSeries.derivative k (φ f)) 0 with hd | hd
  · rw [hd, mul_zero, order_zero]; omega
  · rw [order_mul h.ne_zero hd, h.order_eq]
    have := derivative_order_nonneg hf
    omega

variable [CharZero k]

/-- Exact relative jet at every germ of nonzero order (pole or zero). -/
theorem relative_jet {f : K} (hf : (φ f).order ≠ 0) :
    φ (D f) ≠ 0 ∧ (φ (D f)).order = (φ f).order - m := by
  have hd := ne_zero_of_coeff_ne_zero (LocalDeriv.diff_coeff_ne hf)
  rw [h.map_deriv f]
  refine ⟨mul_ne_zero h.ne_zero hd, ?_⟩
  rw [order_mul h.ne_zero hd, LocalDeriv.order_diff hf, h.order_eq]
  omega

/-- Uniform lower bound for all germs. Use `order_regular` for the sharp
bound on order-zero units. -/
theorem order_lower (f : K) :
    min 0 ((φ f).order - 1) - max 0 (m - 1) ≤ (φ (D f)).order := by
  by_cases hf : 0 ≤ (φ f).order
  · have := h.order_regular hf; omega
  · have := (h.relative_jet (f := f) (by omega)).2; omega

/-- A pointwise pole budget depending on the *signed* parameter order.
In particular the additive cost at any pole of the parameter is zero. -/
theorem pole_order_le (f : K) :
    max (-(φ (D f)).order) 0 ≤ 2 * max (-(φ f).order) 0 + max 0 (m - 1) := by
  by_cases hf : 0 ≤ (φ f).order
  · have := h.order_regular hf; omega
  · have := (h.relative_jet (f := f) (by omega)).2; omega

/-- Local contribution to the global height bound, for either sign `m = ±e`
of the ramification index. No nonvanishing condition is imposed on `f` or `D f`. -/
theorem pole_loss {e : ℕ} (he : 0 < e) (hm : m = (e : ℤ) ∨ m = -(e : ℤ)) (f : K) :
    max (-(φ (D f)).order) 0 ≤ 2 * max (-(φ f).order) 0 + ((e : ℤ) - 1) := by
  have := h.pole_order_le f
  omega

/-- Euler-normalized identity for the *same* coordinate and derivation. -/
theorem eulerFactor_spec :
    eulerFactor γ ≠ 0 ∧ (eulerFactor γ).order = m ∧
      ∀ y : K, eulerFactor γ * φ (D y) = LocalDeriv.euler (φ y) := by
  have hX : single (1 : ℤ) (1 : k) ≠ 0 := single_ne_zero one_ne_zero
  refine ⟨mul_ne_zero (inv_ne_zero h.ne_zero) hX, ?_, ?_⟩
  · rw [eulerFactor, order_mul (inv_ne_zero h.ne_zero) hX, order_single one_ne_zero,
      order_inv_of_ne_zero h.ne_zero, h.order_eq]
    omega
  · intro y
    rw [h.map_deriv y, eulerFactor, LocalDeriv.euler]
    calc
      _ = (γ⁻¹ * γ) * (single (1 : ℤ) (1 : k) * LaurentSeries.derivative k (φ y)) := by ac_rfl
      _ = _ := by rw [inv_mul_cancel₀ h.ne_zero, one_mul]

/-- The Euler-scaled secant has residue the contact order, as an actual
Laurent `orderTop` assertion (including exact equality). -/
theorem secant_residue {f g : K} (hfg : f ≠ g) :
    0 < (eulerFactor γ * φ ((D f - D g) / (f - g)) -
      single (0 : ℤ) ((φ (f - g)).order : k)).orderTop := by
  have hEuler := h.eulerFactor_spec.2.2
  rw [map_div₀, map_sub φ f g, map_sub φ (D f) (D g), ← mul_div_assoc, mul_sub, hEuler f, hEuler g]
  exact LocalDeriv.euler_secant (φ f) (φ g) (φ.injective.ne hfg)

end IsScalar

end Erdos104.LocalCoordinateLoss
