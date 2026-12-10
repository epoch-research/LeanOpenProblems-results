import Mathlib

/-!
# Primary scalar projection for three supports

Choose one rational `τ` separating a finite real point set by `ell τ (x,y) = x+τ*y`.
For *any* real `τ`, `equationLZ`, `equationLW`, and `equationZW` express a real bivariate
polynomial in pairs of the coordinates `ell`, `z = x+i*y`, `w = x-i*y`. They preserve both
pointwise values (after `ℝ → ℂ`) and total degree. `exists_primaryProjection` bundles the
vanishing certificates with separation. No irreducibility or genericity of the input is needed.
-/

set_option autoImplicit false
noncomputable section

namespace Erdos104.ScalarProjection8
open MvPolynomial
open scoped ComplexConjugate

local notation "RP" => MvPolynomial (Fin 2) ℝ
local notation "CP" => MvPolynomial (Fin 2) ℂ

/-! ## Coordinates and a single separating scalar -/

/-- The real scalar coordinate, before the embedding `ℝ → ℂ`. -/
def ell (τ : ℝ) (p : ℝ × ℝ) : ℝ := p.1 + τ * p.2

/-- The complex encoding `x + i y` of a real point. -/
def z (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) + Complex.I * (p.2 : ℂ)

/-- The conjugate coordinate `x - i y`. -/
def w (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) - Complex.I * (p.2 : ℂ)

theorem coe_ell (τ : ℝ) (p : ℝ × ℝ) :
    (ell τ p : ℂ) = (p.1 : ℂ) + (τ : ℂ) * (p.2 : ℂ) := by simp [ell]

@[simp] theorem z_re (p : ℝ × ℝ) : (z p).re = p.1 := by simp [z]
@[simp] theorem z_im (p : ℝ × ℝ) : (z p).im = p.2 := by simp [z]

theorem w_eq_conj_z (p : ℝ × ℝ) : w p = conj (z p) := by simp [w, z, sub_eq_add_neg]

theorem z_injective : Function.Injective z := by
  intro p q h
  exact Prod.ext (by simpa using congrArg Complex.re h) (by simpa using congrArg Complex.im h)

theorem w_injective : Function.Injective w := by
  intro p q h
  simp only [w_eq_conj_z] at h
  exact z_injective ((starRingEnd ℂ).injective h)

/-- Embedding the scalar in `ℂ` neither loses nor gains injectivity. -/
theorem injOn_coe_ell_iff (τ : ℝ) (S : Set (ℝ × ℝ)) :
    Set.InjOn (fun p ↦ (ell τ p : ℂ)) S ↔ Set.InjOn (ell τ) S :=
  ⟨fun h _ hp _ hq e ↦ h hp hq (congrArg Complex.ofReal e),
   fun h _ hp _ hq e ↦ h hp hq (Complex.ofReal_injective e)⟩

/-- The same real coordinate when points have already been encoded in `ℂ`. -/
def ellOnComplex (τ : ℝ) (u : ℂ) : ℝ := u.re + τ * u.im

@[simp] theorem ellOnComplex_z (τ : ℝ) (p : ℝ × ℝ) : ellOnComplex τ (z p) = ell τ p := by
  simp [ellOnComplex, ell]

theorem injOn_ellOnComplex_image_iff (τ : ℝ) (S : Set (ℝ × ℝ)) :
    Set.InjOn (ellOnComplex τ) (z '' S) ↔ Set.InjOn (ell τ) S := by
  constructor
  · intro h p hp q hq e
    exact z_injective (h ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ (by simpa using e))
  · rintro h _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ e
    exact congrArg z (h hp hq (by simpa using e))

/-- Choose the scalar from `ℚ`, once for the entire point set, independently of any equation. -/
theorem exists_rat_injOn_ell (P : Finset (ℝ × ℝ)) : ∃ τ : ℚ, Set.InjOn (ell τ) (↑P) := by
  classical
  let bad := (P ×ˢ P).image fun r ↦ (r.2.1 - r.1.1) / (r.1.2 - r.2.2)
  obtain ⟨_, ⟨τ, rfl⟩, hτ⟩ :=
    (Set.infinite_range_of_injective (Rat.cast_injective (α := ℝ))).exists_notMem_finset bad
  refine ⟨τ, ?_⟩
  intro p hp q hq e
  change p.1 + (τ : ℝ) * p.2 = q.1 + (τ : ℝ) * q.2 at e
  by_cases hy : p.2 = q.2
  · exact Prod.ext (add_right_cancel (hy ▸ e)) hy
  · exfalso
    apply hτ
    refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr hy)).mpr
    dsimp
    rw [mul_sub]
    linarith

/-! ## Inverse linear substitution for `(u,v) = (x+a*y, x+b*y)` -/

private def forwardVars (a b : ℂ) : Fin 2 → CP :=
  ![X 0 + C a * X 1, X 0 + C b * X 1]

/-- Linear polynomials recovering `(x,y)` from the two indeterminates `(u,v)` when `a ≠ b`. -/
def inverseVars (a b : ℂ) : Fin 2 → CP :=
  let Y : CP := C (b - a)⁻¹ * (X 1 - X 0)
  ![X 0 - C a * Y, Y]

private abbrev inverseY (a b : ℂ) : CP := inverseVars a b 1

/-- Write `F` in the chart `(x+a*y, x+b*y)`: extend coefficients and substitute
`y = (v-u)/(b-a)` and `x = u-a*y`. Its specifications assume `a ≠ b`. -/
def chartEquation (a b : ℂ) (F : RP) : CP :=
  bind₁ (inverseVars a b) (MvPolynomial.map Complex.ofRealHom F)

private lemma recover_y {a b : ℂ} (h : a ≠ b) :
    bind₁ (forwardVars a b) (inverseY a b) = X 1 := by
  change bind₁ _ (C (b - a)⁻¹ * (X 1 - X 0)) = _
  simp only [map_mul, map_sub, bind₁_C_right, bind₁_X_right]
  change C (b - a)⁻¹ * ((X 0 + C b * X 1) - (X 0 + C a * X 1)) = _
  rw [show (X 0 + C b * X 1 : CP) - (X 0 + C a * X 1) = C (b - a) * X 1 by rw [map_sub]; ring,
    ← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr h.symm), map_one, one_mul]

private lemma recover_chart {a b : ℂ} (h : a ≠ b) (F : RP) :
    bind₁ (forwardVars a b) (chartEquation a b F) = MvPolynomial.map Complex.ofRealHom F := by
  have e : (fun i ↦ bind₁ (forwardVars a b) (inverseVars a b i)) = X := by
    funext i
    fin_cases i
    · change bind₁ _ (X 0 - C a * inverseY a b) = X 0
      simp only [map_sub, map_mul, bind₁_C_right, bind₁_X_right, recover_y h]
      exact add_sub_cancel_right _ _
    · exact recover_y h
  rw [chartEquation, bind₁_bind₁, e, bind₁_X_left, AlgHom.id_apply]

private lemma eval_forward (a b x y : ℂ) (G : CP) :
    eval ![x + a * y, x + b * y] G = eval ![x, y] (bind₁ (forwardVars a b) G) := by
  have e : (eval ![x, y] ∘ forwardVars a b) = ![x + a * y, x + b * y] := by
    funext i
    fin_cases i <;> simp [forwardVars]
  rw [← e]
  exact eval_assoc _ _ _

/-- At every real point this substitution evaluates to exactly the embedded value of `F`. -/
theorem eval_chartEquation {a b : ℂ} (h : a ≠ b) (F : RP) (p : ℝ × ℝ) :
    eval ![(p.1 : ℂ) + a * (p.2 : ℂ), (p.1 : ℂ) + b * (p.2 : ℂ)] (chartEquation a b F) =
      ((eval ![p.1, p.2] F : ℝ) : ℂ) := by
  rw [eval_forward, recover_chart h]
  have e : (Complex.ofRealHom ∘ ![p.1, p.2]) = ![(p.1 : ℂ), (p.2 : ℂ)] := by
    funext i; fin_cases i <;> rfl
  rw [← e]
  exact (MvPolynomial.map_eval Complex.ofRealHom _ F).symm

/-- A genuine equation cannot become the zero polynomial in a nonsingular chart. -/
theorem chartEquation_ne_zero {a b : ℂ} (h : a ≠ b) {F : RP} (hF : F ≠ 0) :
    chartEquation a b F ≠ 0 := by
  intro hz
  have e := recover_chart h F
  rw [hz, map_zero] at e
  apply hF
  exact MvPolynomial.map_injective Complex.ofRealHom Complex.ofRealHom.injective
    (by simpa using e.symm)

/-! ## Degree control in both directions -/

private lemma degree_C_mul_le (c : ℂ) (G : CP) : (C c * G).totalDegree ≤ G.totalDegree := by
  simpa only [totalDegree_C, zero_add] using totalDegree_mul (C c) G

/-- Substituting polynomials of degree at most one does not increase total degree. -/
private lemma degree_bind_le (v : Fin 2 → CP) (hv : ∀ i, (v i).totalDegree ≤ 1) (G : CP) :
    (bind₁ v G).totalDegree ≤ G.totalDegree := by
  classical
  conv_lhs => rw [G.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [bind₁_monomial]
  apply (degree_C_mul_le ..).trans
  apply (totalDegree_finsetProd ..).trans
  refine le_trans (b := ∑ i ∈ m.support, m i) (Finset.sum_le_sum fun i _ ↦ ?_) (le_totalDegree hm)
  exact (totalDegree_pow ..).trans <| by simpa only [mul_one] using Nat.mul_le_mul_left (m i) (hv i)

private lemma degree_forwardVars (a b : ℂ) (i : Fin 2) :
    (forwardVars a b i).totalDegree ≤ 1 := by
  have e (c : ℂ) : (X 0 + C c * X 1 : CP).totalDegree ≤ 1 :=
    (totalDegree_add ..).trans (max_le (by simp) ((degree_C_mul_le ..).trans (by simp)))
  fin_cases i <;> apply e

private lemma degree_inverseVars (a b : ℂ) (i : Fin 2) :
    (inverseVars a b i).totalDegree ≤ 1 := by
  have hy : (inverseY a b).totalDegree ≤ 1 :=
    (degree_C_mul_le ..).trans ((totalDegree_sub ..).trans (max_le (by simp) (by simp)))
  fin_cases i
  · exact (totalDegree_sub ..).trans (max_le (by simp) ((degree_C_mul_le ..).trans hy))
  · exact hy

/-- The inverse chart and the forward chart are both linear, so no total degree is lost. -/
theorem totalDegree_chartEquation {a b : ℂ} (h : a ≠ b) (F : RP) :
    (chartEquation a b F).totalDegree = F.totalDegree := by
  have e : (MvPolynomial.map Complex.ofRealHom F).totalDegree = F.totalDegree := by
    simp only [totalDegree, support_map_of_injective F Complex.ofRealHom.injective]
  apply le_antisymm
  · exact (degree_bind_le _ (degree_inverseVars a b) _).trans_eq e
  · rw [← e, ← recover_chart h F]
    exact degree_bind_le _ (degree_forwardVars a b) _

/-! ## The three primary equations -/

private lemma real_ne_I (τ : ℝ) : (τ : ℂ) ≠ Complex.I := by
  intro h
  have e := congrArg Complex.im h
  norm_num at e

private lemma real_ne_negI (τ : ℝ) : (τ : ℂ) ≠ -Complex.I := by
  intro h
  have e := congrArg Complex.im h
  norm_num at e

private lemma I_ne_negI : Complex.I ≠ -Complex.I := by
  intro h
  have e := congrArg Complex.im h
  norm_num at e

/-- Equation in the variables `(ℓ,z)`, in that order. -/
def equationLZ (τ : ℝ) (F : RP) : CP := chartEquation (τ : ℂ) Complex.I F

/-- Equation in the variables `(ℓ,w)`, in that order. -/
def equationLW (τ : ℝ) (F : RP) : CP := chartEquation (τ : ℂ) (-Complex.I) F

/-- Equation in the variables `(z,w)`, independent of `τ`. -/
def equationZW (F : RP) : CP := chartEquation Complex.I (-Complex.I) F

@[simp] theorem eval_equationLZ (τ : ℝ) (F : RP) (p : ℝ × ℝ) :
    eval ![(ell τ p : ℂ), z p] (equationLZ τ F) = ((eval ![p.1, p.2] F : ℝ) : ℂ) := by
  rw [coe_ell]
  exact eval_chartEquation (real_ne_I τ) F p

@[simp] theorem eval_equationLW (τ : ℝ) (F : RP) (p : ℝ × ℝ) :
    eval ![(ell τ p : ℂ), w p] (equationLW τ F) = ((eval ![p.1, p.2] F : ℝ) : ℂ) := by
  rw [coe_ell, w, sub_eq_add_neg, ← neg_mul]
  exact eval_chartEquation (real_ne_negI τ) F p

@[simp] theorem eval_equationZW (F : RP) (p : ℝ × ℝ) :
    eval ![z p, w p] (equationZW F) = ((eval ![p.1, p.2] F : ℝ) : ℂ) := by
  rw [w, sub_eq_add_neg, ← neg_mul]
  exact eval_chartEquation I_ne_negI F p

theorem equationLZ_ne_zero (τ : ℝ) {F : RP} (hF : F ≠ 0) : equationLZ τ F ≠ 0 :=
  chartEquation_ne_zero (real_ne_I τ) hF

theorem equationLW_ne_zero (τ : ℝ) {F : RP} (hF : F ≠ 0) : equationLW τ F ≠ 0 :=
  chartEquation_ne_zero (real_ne_negI τ) hF

theorem equationZW_ne_zero {F : RP} (hF : F ≠ 0) : equationZW F ≠ 0 :=
  chartEquation_ne_zero I_ne_negI hF

@[simp] theorem totalDegree_equationLZ (τ : ℝ) (F : RP) :
    (equationLZ τ F).totalDegree = F.totalDegree := totalDegree_chartEquation (real_ne_I τ) F

@[simp] theorem totalDegree_equationLW (τ : ℝ) (F : RP) :
    (equationLW τ F).totalDegree = F.totalDegree := totalDegree_chartEquation (real_ne_negI τ) F

@[simp] theorem totalDegree_equationZW (F : RP) :
    (equationZW F).totalDegree = F.totalDegree := totalDegree_chartEquation I_ne_negI F

/-! ## Application to selected points -/

/-- `G` is a nonzero equation of degree at most `D`, vanishing in the coordinates `(u,v)` on `S`. -/
structure EquationOn (G : CP) (D : ℕ) (S : Set (ℝ × ℝ)) (u v : ℝ × ℝ → ℂ) : Prop where
  ne_zero : G ≠ 0
  degree_le : G.totalDegree ≤ D
  eval_zero : ∀ p ∈ S, eval ![u p, v p] G = 0

/-- All three certificates for the *same* polynomial and scalar. -/
structure PrimaryEquationsOn (τ : ℝ) (F : RP) (D : ℕ) (S : Set (ℝ × ℝ)) : Prop where
  lz : EquationOn (equationLZ τ F) D S (fun p ↦ (ell τ p : ℂ)) z
  lw : EquationOn (equationLW τ F) D S (fun p ↦ (ell τ p : ℂ)) w
  zw : EquationOn (equationZW F) D S z w

/-- Any real scalar works for transporting the equation; separation is a distinct requirement. -/
theorem primaryEquationsOn (τ : ℝ) {F : RP} {D : ℕ} {S : Set (ℝ × ℝ)}
    (hF : F ≠ 0) (hD : F.totalDegree ≤ D) (hS : ∀ p ∈ S, eval ![p.1, p.2] F = 0) :
    PrimaryEquationsOn τ F D S := by
  exact ⟨⟨equationLZ_ne_zero τ hF, (totalDegree_equationLZ τ F).le.trans hD,
      fun p hp ↦ by simp [hS p hp]⟩,
    ⟨equationLW_ne_zero τ hF, (totalDegree_equationLW τ F).le.trans hD,
      fun p hp ↦ by simp [hS p hp]⟩,
    ⟨equationZW_ne_zero hF, (totalDegree_equationZW F).le.trans hD,
      fun p hp ↦ by simp [hS p hp]⟩⟩

/-- Separate all of `P` with one rational scalar, while transporting the vanishing on `S`.
Use `S := ↑P` for an equation on the entire finset; `S ⊆ ↑P` is not required. -/
theorem exists_primaryProjection (P : Finset (ℝ × ℝ)) {F : RP} {D : ℕ} {S : Set (ℝ × ℝ)}
    (hF : F ≠ 0) (hD : F.totalDegree ≤ D) (hS : ∀ p ∈ S, eval ![p.1, p.2] F = 0) :
    ∃ τ : ℚ, Set.InjOn (ell τ) (↑P) ∧ PrimaryEquationsOn τ F D S := by
  obtain ⟨τ, hi⟩ := exists_rat_injOn_ell P
  exact ⟨τ, hi, primaryEquationsOn τ hF hD hS⟩

end Erdos104.ScalarProjection8
