import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler

/-!
# Constants in an algebraic extension of a differential field

A `k`-derivation on `F` extends uniquely to every algebraic `Ω/F` in characteristic
zero. If its constants are `k`, then the constants upstairs are algebraic over `k`:
for a constant `x`, differentiating its monic minimal polynomial gives a polynomial
of strictly smaller degree still vanishing at `x`. Thus all its coefficients are
constants. In particular, when `k` is algebraically closed the constants do not grow.

Conversely, a derivation in characteristic zero killing `s` kills every element algebraic
over the field `k(s)`. For a fixed parameter `z`, this makes all positive Taylor derivatives
of any `w` algebraic over `k(z)` vanish.
-/

namespace Erdos104.Differential

open Polynomial

section Tower

variable {k F Ω : Type*} [Field k] [Field F] [Field Ω]
  [Algebra k F] [Algebra k Ω] [Algebra F Ω]

/-- Apply `δ` to the coefficients, keeping the indeterminate fixed. -/
private noncomputable def coeffDeriv (δ : Derivation k F F) (p : F[X]) : F[X] :=
  PolynomialModule.equivPolynomial (δ.mapCoeffs p)

private lemma coeff_coeffDeriv (δ : Derivation k F F) (p : F[X]) (n : ℕ) :
    (coeffDeriv δ p).coeff n = δ (p.coeff n) := rfl

/-- The relation obtained by differentiating `p(x) = 0` for `p = minpoly F x`. -/
private lemma minpoly_relation (δ : Derivation k F F) {D : Derivation k Ω Ω}
    (hD : ∀ a, D (algebraMap F Ω a) = algebraMap F Ω (δ a)) (x : Ω) :
    aeval x (coeffDeriv δ (minpoly F x)) + aeval x (minpoly F x).derivative * D x = 0 := by
  have h := δ.apply_aeval_eq' D (Algebra.linearMap F Ω) (fun a ↦ (hD a).symm) x (minpoly F x)
  simpa only [minpoly.aeval, map_zero, coeffDeriv, PolynomialModule.aeval_equivPolynomial,
    smul_eq_mul] using h.symm

/-- The differentiated relation determines the derivative of a separable element. -/
private lemma eq_on_separable (δ : Derivation k F F) {D D' : Derivation k Ω Ω}
    (hD : ∀ a, D (algebraMap F Ω a) = algebraMap F Ω (δ a))
    (hD' : ∀ a, D' (algebraMap F Ω a) = algebraMap F Ω (δ a)) {x : Ω}
    (hx : IsSeparable F x) : D x = D' x := by
  apply mul_left_cancel₀ (hx.aeval_derivative_ne_zero (minpoly.aeval F x))
  apply add_left_cancel (a := aeval x (coeffDeriv δ (minpoly F x)))
  exact (minpoly_relation δ hD x).trans (minpoly_relation δ hD' x).symm

/-- Every coefficient of the minimal polynomial of an algebraic differential constant
is a differential constant in the base. This direction needs no characteristic assumption. -/
theorem deriv_minpoly_coeff_eq_zero (δ : Derivation k F F) {D : Derivation k Ω Ω}
    (hD : ∀ a, D (algebraMap F Ω a) = algebraMap F Ω (δ a)) {x : Ω}
    (hx : IsAlgebraic F x) (h₀ : D x = 0) (n : ℕ) : δ ((minpoly F x).coeff n) = 0 := by
  let p := minpoly F x
  have hm : p.Monic := minpoly.monic hx.isIntegral
  have hroot : aeval x (coeffDeriv δ p) = 0 := by simpa [h₀, p] using minpoly_relation δ hD x
  have hdeg : (coeffDeriv δ p).degree < p.degree := by
    rw [degree_eq_natDegree hm.ne_zero, degree_lt_iff_coeff_zero]
    intro i hi
    rcases hi.eq_or_lt with rfl | hi
    · rw [coeff_coeffDeriv, hm.coeff_natDegree, δ.map_one_eq_zero]
    · rw [coeff_coeffDeriv, coeff_eq_zero_of_natDegree_lt hi, map_zero]
  have hzero := eq_zero_of_dvd_of_degree_lt (minpoly.dvd F x hroot) hdeg
  simpa only [coeff_coeffDeriv, coeff_zero] using congrArg (fun q : F[X] ↦ q.coeff n) hzero

variable [IsScalarTower k F Ω]

/-- If the constants in `F` come from `k`, every algebraic differential constant over `F`
is already algebraic over `k`. Neither algebraic closedness nor separability is needed here. -/
theorem isAlgebraic_of_deriv_eq_zero (δ : Derivation k F F) {D : Derivation k Ω Ω}
    (hD : ∀ a, D (algebraMap F Ω a) = algebraMap F Ω (δ a))
    (hδ : ∀ a, δ a = 0 → a ∈ Set.range (algebraMap k F)) {x : Ω}
    (hx : IsAlgebraic F x) (h₀ : D x = 0) : IsAlgebraic k x := by
  have hlift : minpoly F x ∈ lifts (algebraMap k F) :=
    (lifts_iff_coeff_lifts _).mpr fun n ↦ hδ _ (deriv_minpoly_coeff_eq_zero δ hD hx h₀ n)
  obtain ⟨q, hq⟩ := (mem_lifts _).mp hlift
  refine ⟨q, ?_, ?_⟩
  · rintro rfl
    exact (minpoly.ne_zero hx.isIntegral) (by simpa using hq.symm)
  · rw [← aeval_map_algebraMap F, hq, minpoly.aeval]

section Extension

variable [CharZero F] [Algebra.IsAlgebraic F Ω]

variable (Ω) in
/-- Extend `δ` along `F → Ω`. A separable field extension is formally étale, so its
module of `k`-differentials is the base change of the one for `F`. -/
noncomputable def extend (δ : Derivation k F F) : Derivation k Ω Ω :=
  letI : Algebra.FormallyEtale F Ω := Algebra.FormallyEtale.of_isSeparable F Ω
  let l := (Algebra.linearMap F Ω).comp δ.liftKaehlerDifferential
  ((l.liftBaseChange Ω).comp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k F Ω).symm.toLinearMap).compDer
      (KaehlerDifferential.D k Ω)

variable (Ω) in
@[simp] theorem extend_algebraMap (δ : Derivation k F F) (a : F) :
    extend Ω δ (algebraMap F Ω a) = algebraMap F Ω (δ a) := by
  simp only [extend, Derivation.coe_comp, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
    Derivation.coeFn_coe, LinearEquiv.coe_coe,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D,
    Algebra.linearMap_apply]

/-- An extension commuting with `algebraMap F Ω` must be `extend Ω δ`. -/
theorem extend_unique (δ : Derivation k F F) {D : Derivation k Ω Ω}
    (hD : ∀ a, D (algebraMap F Ω a) = algebraMap F Ω (δ a)) : D = extend Ω δ :=
  Derivation.ext fun x ↦ eq_on_separable δ hD (extend_algebraMap Ω δ)
    (Algebra.IsSeparable.isSeparable F x)

variable (Ω) in
/-- Existence and uniqueness do not require the extension to be finite. -/
theorem existsUnique_extension (δ : Derivation k F F) :
    ∃! D : Derivation k Ω Ω, ∀ a, D (algebraMap F Ω a) = algebraMap F Ω (δ a) :=
  ⟨extend Ω δ, extend_algebraMap Ω δ, fun _ hD ↦ extend_unique δ hD⟩

/-- No new differential constants in an algebraic extension when `k` is algebraically closed. -/
theorem extend_eq_zero_iff [IsAlgClosed k] (δ : Derivation k F F)
    (hδ : ∀ a, δ a = 0 → a ∈ Set.range (algebraMap k F)) (x : Ω) :
    extend Ω δ x = 0 ↔ x ∈ Set.range (algebraMap k Ω) := by
  constructor
  · intro h₀
    have hx := isAlgebraic_of_deriv_eq_zero δ (extend_algebraMap Ω δ) hδ
      (Algebra.IsAlgebraic.isAlgebraic x) h₀
    exact hx.isIntegral.mem_range_algebraMap_of_minpoly_splits (K := k) (IsAlgClosed.splits _)
  · rintro ⟨c, rfl⟩
    exact (extend Ω δ).map_algebraMap c

variable (Ω) in
/-- The zero set of the extended derivation is exactly the image of `k`. -/
theorem extend_constants [IsAlgClosed k] (δ : Derivation k F F)
    (hδ : ∀ a, δ a = 0 → a ∈ Set.range (algebraMap k F)) :
    {x : Ω | extend Ω δ x = 0} = Set.range (algebraMap k Ω) :=
  Set.ext (extend_eq_zero_iff δ hδ)

end Extension
end Tower

section GeneratedConstants

open scoped IntermediateField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [CharZero K]

/-- A derivation killing `s` kills every element algebraic over the *field* `k(s)`.
Only the individual element need be algebraic; the ambient extension may be transcendental. -/
theorem deriv_eq_zero_of_isAlgebraic_adjoin (δ : Derivation k K K) {s : Set K}
    (hs : ∀ a ∈ s, δ a = 0) {x : K} (hx : IsAlgebraic (IntermediateField.adjoin k s) x) :
    δ x = 0 := by
  let L := IntermediateField.adjoin k s
  have hL (a : L) : δ (a : K) = 0 :=
    IntermediateField.adjoin_induction k (p := fun y _ ↦ δ y = 0) hs δ.map_algebraMap
      (fun _ _ _ _ hy hz ↦ by simp [hy, hz])
      (fun _ _ hy ↦ by simp [δ.leibniz_inv, hy])
      (fun _ _ _ _ hy hz ↦ by simp [hy, hz]) a.2
  -- On `L`, both `δ` and the zero derivation extend zero. Hence they agree at `x`.
  exact eq_on_separable (0 : Derivation k L L) (D := δ) (D' := 0)
    (fun a ↦ by simpa using hL a) (fun _ ↦ by simp) (minpoly.irreducible hx.isIntegral).separable

/-- Indexed-generator form of `deriv_eq_zero_of_isAlgebraic_adjoin`. -/
theorem deriv_eq_zero_of_isAlgebraic_adjoin_range (δ : Derivation k K K) {ι : Type*}
    {a : ι → K} (ha : ∀ i, δ (a i) = 0) {x : K}
    (hx : IsAlgebraic (IntermediateField.adjoin k (Set.range a)) x) : δ x = 0 := by
  apply deriv_eq_zero_of_isAlgebraic_adjoin δ _ hx
  rintro _ ⟨i, rfl⟩
  exact ha i

/-- Fixed-parameter form: if `z` does not move, neither does any `w` algebraic over `k(z)`. -/
theorem deriv_eq_zero_of_isAlgebraic_adjoin_singleton (δ : Derivation k K K) {z w : K}
    (hz : δ z = 0) (hw : IsAlgebraic k⟮z⟯ w) : δ w = 0 :=
  deriv_eq_zero_of_isAlgebraic_adjoin δ (by simpa using hz) hw

/-- All positive-order Taylor derivatives of such a unary element vanish. -/
theorem iterate_deriv_eq_zero_of_isAlgebraic_adjoin_singleton (δ : Derivation k K K) {z w : K}
    (hz : δ z = 0) (hw : IsAlgebraic k⟮z⟯ w) (n : ℕ) : δ^[n + 1] w = 0 := by
  rw [Function.iterate_succ_apply, deriv_eq_zero_of_isAlgebraic_adjoin_singleton δ hz hw,
    iterate_map_zero]

end GeneratedConstants

end Erdos104.Differential
