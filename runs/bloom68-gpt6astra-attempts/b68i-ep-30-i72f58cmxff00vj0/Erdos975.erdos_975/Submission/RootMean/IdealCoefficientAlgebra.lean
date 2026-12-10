import Submission.RootMean.CanonicalFactor
import Submission.Vendor.TauCeti.NumberTheory.ArithmeticDirichletSeries.Moebius
import Submission.Vendor.TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct

/-!
The ideal-count coefficients are multiplicative, and their canonical Dirichlet
inverse is the norm-grouped ideal Möbius function.  We use the complex-valued
norm-grouping library only through the injective scalar-extension homomorphism.
-/

open NumberField
open scoped nonZeroDivisors

namespace RootMean975

/-- Coefficientwise extension of scalars, for Dirichlet convolution. -/
noncomputable def complexifyArithmetic : ArithmeticFunction ℝ →+* ArithmeticFunction ℂ where
  toFun a := ⟨fun n => (a n : ℂ), by simp⟩
  map_one' := by ext n; simp [ArithmeticFunction.one_apply]; split_ifs <;> simp
  map_zero' := by ext n; simp
  map_add' a b := by
    ext n
    change ((a + b) n : ℂ) = (a n : ℂ) + (b n : ℂ)
    simp
  map_mul' a b := by
    ext n
    change ((a * b) n : ℂ) =
      ∑ x ∈ n.divisorsAntidiagonal, (a x.1 : ℂ) * (b x.2 : ℂ)
    simp only [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

@[simp] theorem complexifyArithmetic_apply (a : ArithmeticFunction ℝ) (n : ℕ) :
    complexifyArithmetic a n = (a n : ℂ) := rfl

theorem complexifyArithmetic_injective : Function.Injective complexifyArithmetic := by
  intro a b hab
  ext n
  exact Complex.ofReal_injective (congrArg (fun c : ArithmeticFunction ℂ => c n) hab)

theorem complexifyArithmetic_isMultiplicative (a : ArithmeticFunction ℝ) :
    (complexifyArithmetic a).IsMultiplicative ↔ a.IsMultiplicative := by
  constructor
  · rintro ⟨h1, hmul⟩
    refine ⟨Complex.ofReal_injective (by simpa using h1), fun {m n} hmn => ?_⟩
    apply Complex.ofReal_injective
    simpa using hmul hmn
  · rintro ⟨h1, hmul⟩
    exact ⟨by simp [h1], fun hmn => by simp [hmul hmn]⟩

variable (K : Type*) [Field K] [NumberField K]

lemma normFiber_card_eq_idealNormCount {n : ℕ} (hn : n ≠ 0) :
    (TauCeti.normFiber K n).card = NumberField.Odlyzko.idealNormCount K n := by
  classical
  have hc : (TauCeti.normFiber K n).card = Nat.card ↥(TauCeti.normFiber K n) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hc, NumberField.Odlyzko.idealNormCount]
  apply Nat.card_congr
  refine
    { toFun := fun I => ⟨I.1.1, (TauCeti.mem_normFiber K).mp I.2⟩
      invFun := fun I => ⟨⟨I.1, mem_nonZeroDivisors_of_ne_zero ?_⟩,
        (TauCeti.mem_normFiber K).mpr I.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  intro hI
  exact hn (I.2.symm.trans (by simp [hI]))

lemma complexifyArithmetic_idealCoeff :
    complexifyArithmetic (idealCoeff K) = TauCeti.normCoeff K 1 := by
  ext n
  by_cases hn : n = 0
  · simp [hn]
  · change ((idealCoeff K n : ℝ) : ℂ) = _
    simp [idealCoeff, hn, TauCeti.normCoeff_eq_sum_normFiber,
      normFiber_card_eq_idealNormCount K hn]

/-- Norm grouping preserves multiplicativity of ideal arithmetic functions. -/
theorem isMultiplicative_normCoeff {a : TauCeti.IdealArithmeticFunction K}
    (ha : a.IsMultiplicative) : (TauCeti.normCoeff K a).IsMultiplicative := by
  rw [TauCeti.IdealArithmeticFunction.normCoeff_eq_eulerProduct ha]
  exact TauCeti.IdealArithmeticFunction.isMultiplicative_eulerProduct ha.map_one

/-- The ideal-count coefficients are multiplicative for every number field. -/
theorem idealCoeff_isMultiplicative : (idealCoeff K).IsMultiplicative := by
  apply (complexifyArithmetic_isMultiplicative _).mp
  rw [complexifyArithmetic_idealCoeff]
  exact isMultiplicative_normCoeff K TauCeti.IdealArithmeticFunction.isMultiplicative_one

/-- The canonical inverse, with a convenient arithmetic-function type. -/
noncomputable abbrev idealCoeffInv : ArithmeticFunction ℝ :=
  ((idealCoeffUnit K)⁻¹ : (ArithmeticFunction ℝ)ˣ)

@[simp] theorem idealCoeffInv_mul_idealCoeff : idealCoeffInv K * idealCoeff K = 1 := by
  rw [idealCoeffInv, ← idealCoeffUnit_coe K]
  exact Units.inv_mul (idealCoeffUnit K)

@[simp] theorem idealCoeffInv_one : idealCoeffInv K 1 = 1 := by
  have h := congrArg (fun a : ArithmeticFunction ℝ => a 1) (idealCoeffInv_mul_idealCoeff K)
  rw [ArithmeticFunction.mul_apply_one] at h
  simpa only [idealCoeff_one, mul_one, ArithmeticFunction.one_one] using h

/-- Exact identification with the norm-grouped ideal Möbius function. -/
theorem complexifyArithmetic_idealCoeffInv :
    complexifyArithmetic (idealCoeffInv K) =
      TauCeti.normCoeff K TauCeti.IdealArithmeticFunction.moebius := by
  have hμ := TauCeti.IdealArithmeticFunction.normCoeff_moebius_mul_normCoeff_one (K := K)
  rw [← complexifyArithmetic_idealCoeff K] at hμ
  calc
    complexifyArithmetic (idealCoeffInv K) =
        complexifyArithmetic (idealCoeffInv K) *
          (TauCeti.normCoeff K TauCeti.IdealArithmeticFunction.moebius *
            complexifyArithmetic (idealCoeff K)) := by rw [hμ, mul_one]
    _ = TauCeti.normCoeff K TauCeti.IdealArithmeticFunction.moebius *
        complexifyArithmetic (idealCoeffInv K * idealCoeff K) := by
      rw [map_mul]; ring
    _ = TauCeti.normCoeff K TauCeti.IdealArithmeticFunction.moebius := by simp

/-- In particular the Dirichlet inverse is multiplicative. -/
theorem idealCoeffInv_isMultiplicative : (idealCoeffInv K).IsMultiplicative := by
  apply (complexifyArithmetic_isMultiplicative _).mp
  rw [complexifyArithmetic_idealCoeffInv]
  exact isMultiplicative_normCoeff K TauCeti.IdealArithmeticFunction.isMultiplicative_moebius

/-- The canonical correction is multiplicative without any hypothesis on the polynomial. -/
theorem correction_isMultiplicative (f : Polynomial ℤ) :
    (correction K f).IsMultiplicative := by
  exact ((rhoArithmetic_isMultiplicative f).natCast (R := ℝ)).mul (idealCoeffInv_isMultiplicative K)

end RootMean975
