import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Birelations for two generators of a function field

In `K[X][Y]`, `X` is the coefficient (inner) variable and `Y` is the outer
variable. The homomorphism `Polynomial.aevalAeval f g` sends `C X` to `f`
and `Y` to `g`.

* `exists_birelation` gives a nonzero relation with degree bounds stated
  coefficientwise for the inner variable.
* `exists_irreducible_birelation` gives an irreducible relation and exact
  degrees, using `Bivariate.swap` to express the inner degree.
-/

namespace Erdos1083.PencilDegree

open Polynomial IntermediateField
open scoped Polynomial.Bivariate nonZeroDivisors

noncomputable section

variable {R : Type*} [CommSemiring R]

private theorem coeff_coeff_swap (H : R[X][Y]) (i j : ℕ) :
    ((Bivariate.swap H).coeff j).coeff i = (H.coeff i).coeff j := by
  induction H using Polynomial.induction_on' with
  | add P Q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
    | monomial m a =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hi : n = i <;> by_cases hj : m = j <;> simp [coeff_monomial, hi, hj]

/-- Each coefficient polynomial has inner degree at most the outer degree of
the swapped polynomial (also valid for coefficients outside the support). -/
theorem natDegree_coeff_le_natDegree_swap (H : R[X][Y]) (i : ℕ) :
    (H.coeff i).natDegree ≤ (Bivariate.swap H).natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
  rw [← coeff_coeff_swap, coeff_eq_zero_of_natDegree_lt hj, coeff_zero]

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Coefficient specialization from `K[X]` to `K⟮f⟯` sends `X` to `f`. -/
@[instance_reducible, local instance] private def genAlgebra (f : E) : Algebra K[X] K⟮f⟯ :=
  (aeval (R := K) (AdjoinSimple.gen K f)).toRingHom.toAlgebra

open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem isFractionRing_gen {f : E} (hf : Transcendental K f) :
    IsFractionRing K[X] K⟮f⟯ := by
  refine IsFractionRing.of_ringEquiv_left
    (Polynomial.algEquivOfTranscendental K f hf).toRingEquiv ?_
  intro p
  apply Subtype.ext
  change (aeval (AdjoinSimple.gen K f) p : E) = (Polynomial.algEquivOfTranscendental K f hf p : E)
  simp

/-- Evaluating the inner variable in the coefficient field and then the outer
variable in `E` agrees with bivariate evaluation in `E`. -/
private theorem aeval_map_gen (f g : E) (P : K[X][Y]) :
    aeval g (P.map (algebraMap K[X] K⟮f⟯)) = P.aevalAeval f g := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [Polynomial.map_add, map_add, map_add, hp, hq]
  | monomial i p =>
    rw [Polynomial.map_monomial, aeval_monomial, ← C_mul_X_pow_eq_monomial,
      map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    exact congrArg (· * g ^ i) (AdjoinSimple.coe_aeval_gen_apply K f p)

/-- Take an irreducible factor which still vanishes. -/
private theorem irreducible_factor_vanishing {f g : E} {P : K[X][Y]} (h0 : P ≠ 0)
    (hv : P.aevalAeval f g = 0) : ∃ H : K[X][Y], Irreducible H ∧ H.aevalAeval f g = 0 := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (h0 rfl).elim
  | unit u hu => exact ((hu.map (aevalAeval f g)).ne_zero hv).elim
  | mul p i hp hi ih =>
    rcases mul_eq_zero.mp ((map_mul (aevalAeval f g) i p).symm.trans hv) with h | h
    · exact ⟨i, hi, h⟩
    · exact ih hp h

/-- Clear denominators in the minimal polynomial of `g` over `K⟮f⟯`. -/
private theorem irreducible_relation {f g : E} (hf : Transcendental K f)
    (hgi : IsIntegral K⟮f⟯ g) : ∃ H : K[X][Y], Irreducible H ∧ H.aevalAeval f g = 0 := by
  let := isFractionRing_gen hf
  let p := minpoly K⟮f⟯ g
  let q := IsLocalization.integerNormalization K[X]⁰ p
  apply irreducible_factor_vanishing (P := q)
  · exact fun h => minpoly.ne_zero hgi (IsFractionRing.integerNormalization_eq_zero_iff.mp h)
  · rw [← aeval_map_gen, aeval_def, eval₂_map]
    exact IsLocalization.integerNormalization_eval₂_eq_zero K[X]⁰ (algebraMap K⟮f⟯ E) p
      (minpoly.aeval _ _)

/-- An irreducible relation remains irreducible after coefficient specialization
into `K⟮f⟯`: it cannot be constant in `Y` since `f` is transcendental. -/
private theorem natDegree_relation {f g : E} (hf : Transcendental K f)
    (hgi : IsIntegral K⟮f⟯ g) {H : K[X][Y]} (hi : Irreducible H) (hv : H.aevalAeval f g = 0) :
    H.natDegree = Module.finrank K⟮f⟯ K⟮f⟯⟮g⟯ := by
  let := isFractionRing_gen hf
  have hdeg : H.natDegree ≠ 0 := by
    intro h
    have hc := eq_C_of_natDegree_eq_zero h
    have he := (congrArg (aevalAeval f g) hc).symm.trans hv
    rw [aevalAeval_C] at he
    exact hi.ne_zero (hc.trans (by rw [transcendental_iff.mp hf _ he, C_0]))
  let Q := H.map (algebraMap K[X] K⟮f⟯)
  have hiQ : Irreducible Q :=
    (hi.isPrimitive hdeg).irreducible_iff_irreducible_map_fraction_map.mp hi
  have hQ : aeval g Q = 0 := (aeval_map_gen f g H).trans hv
  calc
    H.natDegree = Q.natDegree :=
      (natDegree_map_eq_of_injective (IsFractionRing.injective _ _) H).symm
    _ = (minpoly K⟮f⟯ g).natDegree := by
      rw [← minpoly.eq_of_irreducible hiQ hQ,
        natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hiQ.ne_zero))]
    _ = _ := (adjoin.finrank hgi).symm

/-- There is an irreducible relation. Both partial degrees are *equal* to the
relative degrees of the corresponding simple extensions. -/
theorem exists_irreducible_birelation {f g : E} [FiniteDimensional K⟮f⟯ E]
    [FiniteDimensional K⟮g⟯ E] (hf : Transcendental K f) (hg : Transcendental K g) :
    ∃ H : K[X][Y], Irreducible H ∧ H.aevalAeval f g = 0 ∧
      H.natDegree = Module.finrank K⟮f⟯ K⟮f⟯⟮g⟯ ∧
      (Bivariate.swap H).natDegree = Module.finrank K⟮g⟯ K⟮g⟯⟮f⟯ := by
  have hgi : IsIntegral K⟮f⟯ g := Algebra.IsIntegral.isIntegral g
  obtain ⟨H, hi, hv⟩ := irreducible_relation hf hgi
  exact ⟨H, hi, hv, natDegree_relation hf hgi hi hv,
    natDegree_relation hg (Algebra.IsIntegral.isIntegral f) (hi.map Bivariate.swap)
      ((Bivariate.aevalAeval_swap g f H).trans hv)⟩

/-- A nonzero relation `H(f,g) = 0`, with outer degree bounded by the degree
of `g` over `K⟮f⟯` and the degree of every coefficient polynomial bounded by
the degree of `f` over `K⟮g⟯`. Neither bound uses the degree of `E` itself. -/
theorem exists_birelation {f g : E} [FiniteDimensional K⟮f⟯ E]
    [FiniteDimensional K⟮g⟯ E] (hf : Transcendental K f) (hg : Transcendental K g) :
    ∃ H : K[X][Y], H ≠ 0 ∧ H.aevalAeval f g = 0 ∧
      H.natDegree ≤ Module.finrank K⟮f⟯ K⟮f⟯⟮g⟯ ∧
      ∀ i : ℕ, (H.coeff i).natDegree ≤ Module.finrank K⟮g⟯ K⟮g⟯⟮f⟯ := by
  obtain ⟨H, hi, hv, hY, hX⟩ := exists_irreducible_birelation hf hg
  exact ⟨H, hi.ne_zero, hv, hY.le, fun i => (natDegree_coeff_le_natDegree_swap H i).trans hX.le⟩

end

end Erdos1083.PencilDegree
