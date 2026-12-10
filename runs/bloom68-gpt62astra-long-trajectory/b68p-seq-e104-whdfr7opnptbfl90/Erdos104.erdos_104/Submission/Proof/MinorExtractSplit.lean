import Submission.Proof.MinorExtractGeneric
import Submission.Proof.MinorExtractCartesian

/-! # Cartesian genericity suffices for split open tests
Adjoin a **formal** square root of -1 over the rational coordinate polynomial
ring. On the ordinary real plane its norm detects nonvanishing, while in the
upstairs field only the implication `zero ⇒ norm zero` is required. Thus
either upstairs choice of the imaginary unit is allowed. -/
namespace MinorExtract
noncomputable section
open MvPolynomial MixedMinor
open scoped Classical ComplexConjugate
variable {σ H : Type*} [Field H] [CharZero H]

/-- Cartesian to split entries with a nominated imaginary unit. -/
def isotropic {R : Type*} [CommRing R] (j : R) (x : σ × Fin 2 → R) (a : σ × Fin 2) : R :=
  ![x (a.1,0)+j*x (a.1,1),x (a.1,0)-j*x (a.1,1)] a.2

private abbrev Poly (σ : Type*) := MvPolynomial (σ × Fin 2) ℚ
private def encode (σ : Type*) : Poly σ →+* Quad (-1 : Poly σ) :=
  eval₂Hom ((algebraMap (Poly σ) _).comp C) fun a =>
    ![(⟨X (a.1,0),X (a.1,1)⟩ : Quad (-1 : Poly σ)),⟨X (a.1,0),-X (a.1,1)⟩] a.2

private theorem read_encode (x : σ × Fin 2 → H) (j : H) (jj : j^2 = -1) (p : Poly σ) :
    testAt (isotropic j x) p = testAt x (encode σ p).re + j*testAt x (encode σ p).im := by
  let ev := rootEval (testAt x) j (show j^2 = testAt x (-1) by simpa using jj)
  have eq : testAt (isotropic j x) = ev.comp (encode σ) := by
    apply ringHom_ext' (RingHom.ext_rat ..); rintro ⟨a,l⟩; fin_cases l <;> simp [testAt,isotropic,ev,encode,rootEval,sub_eq_add_neg]
  exact RingHom.congr_fun eq p

private theorem ofReal_test (x : σ → ℝ) (p : MvPolynomial σ ℚ) :
    testAt (Complex.ofReal ∘ x) p = ((testAt x p : ℝ) : ℂ) := by
  change _ = Complex.ofRealHom (testAt x p)
  rw [map_eval₂Hom,RingHom.ext_rat (Complex.ofRealHom.comp _) (Rat.castHom ℂ)]; rfl

/-- One may assume the generic requirement in real Cartesian coordinates
rather than in split coordinates. There is no map `ℂ → H` here. -/
theorem generic_isotropic (x : σ × Fin 2 → ℝ) (y : σ × Fin 2 → H) (gen : Generic x y) (j : H) (jj : j^2 = -1) :
    Generic (isotropic Complex.I (Complex.ofReal ∘ x)) (isotropic j y) := by
  intro p good zero; let q := encode σ p
  have nlo : testAt x q.norm ≠ 0 := by
    intro hz; apply good; rw [read_encode _ _ Complex.I_sq,ofReal_test,ofReal_test]
    change (testAt x q.re : ℂ)+Complex.I*(testAt x q.im : ℂ) = 0
    simp only [QuadraticAlgebra.norm_def,zero_mul,add_zero,map_sub,map_mul,map_neg,map_one] at hz
    have a : testAt x q.re = 0 := by nlinarith [sq_nonneg (testAt x q.im),sq_nonneg (testAt x q.re)]
    have b : testAt x q.im = 0 := by nlinarith [sq_nonneg (testAt x q.im),sq_nonneg (testAt x q.re)]
    simp [a,b]
  apply gen q.norm nlo
  rw [read_encode _ _ jj] at zero; change testAt y q.re+j*testAt y q.im = 0 at zero
  simp only [QuadraticAlgebra.norm_def,zero_mul,add_zero,map_sub,map_mul,map_neg,map_one]
  linear_combination (testAt y q.re-j*testAt y q.im)*zero + (testAt y q.im)^2*jj

/-- At the bottom, these truly are `(z,conj z)` on the ordinary plane. -/
theorem isotropic_ordinary (p : σ → ℂ) (a : σ × Fin 2) :
    isotropic Complex.I (Complex.ofReal ∘ (fun v : σ × Fin 2 => ![(p v.1).re,(p v.1).im] v.2)) a =
    ![p a.1,conj (p a.1)] a.2 := by
  rcases a with ⟨a,l⟩; fin_cases l
  · change (p a).re + Complex.I*(p a).im = p a; rw [mul_comm,Complex.re_add_im]
  · apply Complex.ext <;> simp [isotropic]

end
end MinorExtract
