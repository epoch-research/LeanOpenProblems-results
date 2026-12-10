import Submission.PinFiber104

/-! # Field descent from infinitely many constant square pins

A finitely generated field extension may have arbitrary transcendence degree. We cut it
down *as a field presentation*, by placing all but one transcendence parameter into the
coefficient field. Interpolation is needed afterwards: we have not specialized the constants.
-/
namespace Erdos104.PinField
open Polynomial Filter IntermediateField
open Erdos104.PinFiber

variable {k K E : Type*} [Field k] [Field K] [Field E]

/-- Remove the chosen parameter from a transcendence basis. -/
theorem exists_parameter_field [Algebra k E] [Algebra.EssFiniteType k E] (z : E)
    (hz : Transcendental k z) : ∃ K : IntermediateField k E,
      Transcendental K z ∧ FiniteDimensional K⟮z⟯ E := by
  classical
  have hsingle : AlgebraicIndepOn k id ({z} : Set E) :=
    (algebraicIndependent_singleton_iff (⟨z, rfl⟩ : ({z} : Set E))).mpr hz
  obtain ⟨t, hzt, ht⟩ := exists_isTranscendenceBasis_superset hsingle
  let S : Set E := t \ {z}
  have ht' : insert z S = t := Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem (hzt rfl))
  have hzs : z ∉ S := fun h ↦ h.2 rfl
  have hI : AlgebraicIndepOn k id (insert z S) := ht' ▸ ht.1
  let K := IntermediateField.adjoin k S
  refine ⟨K, IntermediateField.transcendental_adjoin_iff.mpr ?_, ?_⟩
  · have hh := ((AlgebraicIndepOn.insert_iff hzs).mp hI).2
    rwa [Set.image_id] at hh
  · have H : (K⟮z⟯.restrictScalars k) = IntermediateField.adjoin k t := by
      rw [restrictScalars_adjoin_eq_sup, ← adjoin_union, Set.sdiff_union_of_subset hzt]
    have h : Algebra.IsAlgebraic (IntermediateField.adjoin k t) E := by
      have hh := ht.isAlgebraic_field
      rwa [Subtype.range_coe] at hh
    have : Algebra.IsAlgebraic K⟮z⟯ E := (H.symm ▸ h : Algebra.IsAlgebraic (K⟮z⟯.restrictScalars k) E)
    have : Algebra.EssFiniteType K E := .of_comp k K E
    have : Algebra.EssFiniteType K⟮z⟯ E := .of_comp K K⟮z⟯ E
    exact Algebra.finite_of_essFiniteType_of_isAlgebraic

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- Present `K(z)` as the fraction field of `K[X]`, with both polynomial maps compatible
with evaluation. The continuation keeps these noncanonical algebra instances local. -/
lemma with_parameter [Algebra K E] (z : E) (hz : Transcendental K z) {P : Prop}
    (h : ∀ [Algebra K[X] K⟮z⟯] [Algebra K[X] E] [IsFractionRing K[X] K⟮z⟯]
      [IsScalarTower K[X] K⟮z⟯ E], (∀ p : K[X], algebraMap K[X] E p = aeval z p) → P) : P := by
  let e := Polynomial.algEquivOfTranscendental K z hz
  let _ : Algebra K[X] K⟮z⟯ := ((algebraMap (Algebra.adjoin K {z}) K⟮z⟯).comp e.toRingHom).toAlgebra
  let _ : Algebra K[X] E := (aeval (R := K) z).toRingHom.toAlgebra
  have : IsFractionRing K[X] K⟮z⟯ := IsFractionRing.of_ringEquiv_left e.toRingEquiv fun _ ↦ rfl
  have : IsScalarTower K[X] K⟮z⟯ E := .of_algebraMap_eq fun p ↦ by
    change aeval z p = ((e p : Algebra.adjoin K {z}) : E)
    simp [e]
  exact h fun _ ↦ rfl

section Descent
variable [Algebra k K]

/-- Apply a linear functional to each of the finitely many coefficients. -/
noncomputable def projectCoeffs (ℓ : K →ₗ[k] k) (p : K[X]) : k[X] :=
  p.sum fun n c ↦ monomial n (ℓ c)

@[simp] theorem coeff_projectCoeffs (ℓ : K →ₗ[k] k) (p : K[X]) (n : ℕ) :
    (projectCoeffs ℓ p).coeff n = ℓ (p.coeff n) := by
  classical
  simp [projectCoeffs, Polynomial.sum_def, coeff_monomial, Finset.sum_ite_eq']
  intro h; simp [h]

lemma eval_projectCoeffs (ℓ : K →ₗ[k] k) (p : K[X]) (a : k) :
    (projectCoeffs ℓ p).eval a = ℓ (p.eval (algebraMap k K a)) := by
  rw [projectCoeffs, Polynomial.sum_def, eval_finsetSum, eval_eq_sum]
  simp only [eval_monomial, Polynomial.sum_def, map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [← map_pow, mul_comm (p.coeff n), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- A rational function over `K` with infinitely many `k`-valued pins is defined over `k`.
No algebraic closedness, degree bound or choice of `2*degree+1` good rows is needed. -/
theorem descend_interpolation [Algebra K E] [Algebra k E] [IsScalarTower k K E]
    {I : Type*} [Infinite I] (a b : I → k) (ha : Function.Injective a) (z w : E)
    (hz : Transcendental K z) (p q : K[X]) (hq : q ≠ 0)
    (he : aeval z p = aeval z q * w)
    (hi : ∀ᶠ i in cofinite, p.eval (algebraMap k K (a i)) =
      algebraMap k K (b i) * q.eval (algebraMap k K (a i))) :
    ∃ p' q' : k[X], q' ≠ 0 ∧ aeval z p' = aeval z q' * w ∧
      ∀ᶠ i in cofinite, p'.eval (a i) = b i * q'.eval (a i) := by
  classical
  have hn : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  obtain ⟨ℓ, hℓ, _⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p := (⊥ : Submodule k K)) (x := q.leadingCoeff) (by simpa using hn) inferInstance
  let P := projectCoeffs ℓ p
  let Q := projectCoeffs ℓ q
  have hQ : Q ≠ 0 := by
    intro h
    have := congrArg (fun g : k[X] ↦ g.coeff q.natDegree) h
    exact hℓ (by simpa [Q] using this)
  have H : ∀ᶠ i in cofinite, P.eval (a i) = b i * Q.eval (a i) := by
    filter_upwards [hi] with i hi
    simp only [P, Q, eval_projectCoeffs, hi, ← Algebra.smul_def, map_smul, smul_eq_mul]
  refine ⟨P, Q, hQ, ?_, H⟩
  let f := algebraMap k K
  have H' : P.map f * q = Q.map f * p := by
    apply eq_of_eventually_eval_eq (a := fun i ↦ f (a i)) (f.injective.comp ha)
    filter_upwards [H, hi] with i h h'
    simp only [eval_mul, eval_map_apply, h, h', map_mul, f]; ring
  have e := congrArg (fun t : K[X] ↦ aeval z t) H'
  simp only [map_mul, f, aeval_map_algebraMap, he] at e
  have hq0 : aeval z q ≠ 0 := (map_ne_zero_iff _ (transcendental_iff_injective.mp hz)).mpr hq
  apply mul_right_cancel₀ hq0
  linear_combination e

end Descent

section Pins
variable [Algebra k E] [CharZero k] [Algebra.EssFiniteType k E] {I : Type*} [Infinite I]

/-- Arbitrary-dimensional field key lemma, in interpolation-certificate form. Only the
first pin coordinate must be injective; only the first moving coordinate must transcend. -/
theorem certificate (z w : E) (hz : Transcendental k z) (a b : I → k) (ha : Function.Injective a)
    (hs : ∀ i, let D := (z - algebraMap k E (a i))*(w - algebraMap k E (b i))
               IsSquare (D*(D-4))) :
    ∃ p q : k[X], q ≠ 0 ∧ aeval z p = aeval z q * w ∧
      ∀ᶠ i in cofinite, p.eval (a i) = b i * q.eval (a i) := by
  obtain ⟨K, hK, hfin⟩ := exists_parameter_field z hz
  let f := algebraMap k K
  let A : I → K := fun i ↦ f (a i)
  let B : I → K := fun i ↦ f (b i)
  apply with_parameter z hK
  intro _ _ _ _ hF
  obtain ⟨p, q, hq, he, hi⟩ := certificate_of_finite K⟮z⟯ E w A B (f.injective.comp ha) (fun i ↦
    by simpa only [hF, map_sub, aeval_X, aeval_C, A, B, f, ← IsScalarTower.algebraMap_apply] using hs i)
  exact descend_interpolation a b ha z w hK p q hq (by simpa [hF] using he) hi

/-- Infinite square pins force `w ∈ k(z)` in the original field, not just after extending
constants. -/
theorem mem_adjoin_of_pins (z w : E) (hz : Transcendental k z) (a b : I → k)
    (ha : Function.Injective a)
    (hs : ∀ i, let D := (z - algebraMap k E (a i))*(w - algebraMap k E (b i))
               IsSquare (D*(D-4))) : w ∈ k⟮z⟯ := by
  obtain ⟨p, q, hq, he, _⟩ := certificate z w hz a b ha hs
  have hqz : aeval z q ≠ 0 := (map_ne_zero_iff _ (transcendental_iff_injective.mp hz)).mpr hq
  rw [show w = aeval z p / aeval z q by rw [he]; field_simp]
  exact div_mem (algebra_adjoin_le_adjoin k {z} (aeval_mem_adjoin_singleton k z))
    (algebra_adjoin_le_adjoin k {z} (aeval_mem_adjoin_singleton k z))

/-- Every rational presentation found afterwards satisfies the pin relation cofinally,
not only the particular numerator and denominator returned by `certificate`. -/
theorem eventually_pin_relation (z w : E) (hz : Transcendental k z) (a b : I → k)
    (ha : Function.Injective a)
    (hs : ∀ i, let D := (z - algebraMap k E (a i))*(w - algebraMap k E (b i))
               IsSquare (D*(D-4)))
    (p q : k[X]) (he : aeval z p = aeval z q * w) :
    ∀ᶠ i in cofinite, p.eval (a i) = b i * q.eval (a i) := by
  obtain ⟨P, Q, hQ, hE, hI⟩ := certificate z w hz a b ha hs
  have hpoly : p*Q = q*P := (transcendental_iff_injective.mp hz) (by simp [he, hE]; ring)
  filter_upwards [hI, ha.tendsto_cofinite.eventually (eventually_eval_ne_zero hQ)] with i hi hq
  apply mul_right_cancel₀ hq
  have hv := congrArg (eval (a i)) hpoly
  rw [eval_mul, eval_mul, hi] at hv
  linear_combination hv

/-- Symmetric field descent. No algebraic-closedness hypothesis on `k` is required. -/
theorem mutual_mem_adjoin (z w : E) (hz : Transcendental k z) (hw : Transcendental k w)
    (a b : I → k) (ha : Function.Injective a) (hb : Function.Injective b)
    (hs : ∀ i, let D := (z - algebraMap k E (a i))*(w - algebraMap k E (b i))
               IsSquare (D*(D-4))) : w ∈ k⟮z⟯ ∧ z ∈ k⟮w⟯ := by
  refine ⟨mem_adjoin_of_pins z w hz a b ha hs, mem_adjoin_of_pins w z hw b a hb fun i ↦ ?_⟩
  simpa only [mul_comm (w - algebraMap k E (b i)) (z - algebraMap k E (a i))] using hs i

end Pins
end Erdos104.PinField
