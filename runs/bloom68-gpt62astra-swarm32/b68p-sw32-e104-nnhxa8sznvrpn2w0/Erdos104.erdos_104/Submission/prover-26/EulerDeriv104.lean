import FormalConjecturesUtil

/-!
# A derivation with prescribed field of constants

On a polynomial ring the diagonal Euler derivation acts on a monomial by its
weight. With rationally independent weights, a reduced rational function of
weight zero is a scalar. Differentiating a minimal polynomial then descends
constants of algebraic extensions to elements algebraic over the base constants.
-/

namespace Erdos104.EulerDeriv

noncomputable section

open MvPolynomial

variable {k J : Type*} [Field k]

/-- The diagonal Euler derivation with `D(X j) = C (w j) * X j`. -/
def euler (w : J → k) : Derivation k (MvPolynomial J k) (MvPolynomial J k) :=
  mkDerivation k fun j ↦ C (w j) * X j

@[simp] theorem euler_X (w : J → k) (j : J) : euler w (X j) = C (w j) * X j :=
  mkDerivation_X k (fun i ↦ C (w i) * X i) j

/-- The Euler derivation is diagonal in the monomial basis. -/
theorem euler_monomial (w : J → k) (m : J →₀ ℕ) (a : k) :
    euler w (monomial m a) = monomial m (Finsupp.weight w m * a) := by
  classical
  rw [euler, mkDerivation_monomial, Finsupp.sum]
  have h : (∑ j ∈ m.support, monomial (m - Finsupp.single j 1) (m j : k) •
      (C (w j) * X j : MvPolynomial J k)) = monomial m (Finsupp.weight w m) := by
    rw [Finsupp.weight_apply, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [smul_eq_mul, C_mul_X_eq_monomial, monomial_mul, tsub_add_cancel_of_le, nsmul_eq_mul]
    rwa [Finsupp.single_le_iff, Nat.succ_le_iff, Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff]
  rw [h, smul_monomial, smul_eq_mul, mul_comm]

@[simp] theorem coeff_euler (w : J → k) (p : MvPolynomial J k) (m : J →₀ ℕ) :
    coeff m (euler w p) = Finsupp.weight w m * coeff m p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial n a =>
    by_cases hn : n = m
    · subst n; simp [euler_monomial]
    · simp [euler_monomial, hn]
  | add p q hp hq => simp [hp, hq, mul_add]

/-- If `p` divides its Euler derivative, the quotient can be taken scalar. -/
theorem euler_eq_C_mul_of_dvd (w : J → k) {p : MvPolynomial J k}
    (h : p ∣ euler w p) : ∃ a : k, euler w p = C a * p := by
  obtain ⟨q, hq⟩ := h
  by_cases hp : p = 0
  · subst p; exact ⟨0, by simp⟩
  by_cases hq₀ : q = 0
  · exact ⟨0, by simp [hq, hq₀]⟩
  have hd : (euler w p).totalDegree ≤ p.totalDegree := by
    apply totalDegree_le_of_support_subset
    intro m hm
    rw [mem_support_iff, coeff_euler, mul_ne_zero_iff] at hm
    exact mem_support_iff.mpr hm.2
  rw [hq, totalDegree_mul_of_isDomain hp hq₀] at hd
  have hC := totalDegree_eq_zero_iff_eq_C.mp (show q.totalDegree = 0 by omega)
  exact ⟨coeff 0 q, hq.trans (by conv_lhs => rw [hC]; rw [mul_comm])⟩

/-- All exponents of a nonzero Euler eigenpolynomial have the same weight. -/
private theorem weight_of_eigen {w : J → k} {p : MvPolynomial J k} {a : k}
    (hp : euler w p = C a * p) {m : J →₀ ℕ} (hm : m ∈ p.support) :
    Finsupp.weight w m = a := by
  apply mul_right_cancel₀ (mem_support_iff.mp hm)
  rw [← coeff_euler, hp, coeff_C_mul]

/-- In lowest terms the polynomial identity for a constant quotient forces the
numerator to be a scalar multiple of the denominator. -/
theorem proportional_of_cross_mul [CharZero k] {w : J → k} (hw : LinearIndependent ℚ w)
    {f g : MvPolynomial J k} (hrel : IsRelPrime f g) (hg : g ≠ 0)
    (hcross : euler w f * g = f * euler w g) : ∃ c : k, f = C c * g := by
  classical
  by_cases hf : f = 0
  · exact ⟨0, by simp [hf]⟩
  have hdvd : f ∣ euler w f := hrel.dvd_of_dvd_mul_right (hcross ▸ dvd_mul_right ..)
  obtain ⟨a, ha⟩ := euler_eq_C_mul_of_dvd w hdvd
  have hb : euler w g = C a * g := by
    apply mul_left_cancel₀ hf
    rw [← hcross, ha]
    ring
  have hinj : Function.Injective (Finsupp.weight (R := ℕ) w) := hw.restrict_scalars' ℕ
  obtain ⟨m, hm⟩ := support_nonempty.mpr hg
  have heq (p : MvPolynomial J k) (hp : euler w p = C a * p) : p = monomial m (coeff m p) :=
    eq_monomial_of_support_subset_singleton fun n hn ↦
      hinj ((weight_of_eigen hp hn).trans (weight_of_eigen hb hm).symm)
  refine ⟨coeff m f / coeff m g, ?_⟩
  conv_lhs => rw [heq f ha]
  conv_rhs => arg 2; rw [heq g hb]
  rw [C_mul_monomial, div_mul_cancel₀ _ (mem_support_iff.mp hm)]

variable {F : Type*} [Field F] [Algebra k F] {t : J → F} {w : J → k}

/-- Evaluation at Euler parameters intertwines the two derivations. -/
theorem deriv_aeval (δ : Derivation k F F) (hδ : ∀ j, δ (t j) = algebraMap k F (w j) * t j)
    (p : MvPolynomial J k) : δ (aeval t p) = aeval t (euler w p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [Derivation.leibniz, smul_eq_mul, hδ, hp]

private theorem exists_reduced (ht : AlgebraicIndependent k t) {x : F}
    (hx : x ∈ IntermediateField.adjoin k (Set.range t)) :
    ∃ f g : MvPolynomial J k, IsRelPrime f g ∧ aeval t g ≠ 0 ∧ x = aeval t f / aeval t g := by
  let P := MvPolynomial J k
  let z := ht.reprField ⟨x, hx⟩
  let g := IsFractionRing.den P z
  refine ⟨IsFractionRing.num P z, g, IsFractionRing.num_den_reduced P z, ?_, ?_⟩
  · exact fun h ↦ mem_nonZeroDivisors_iff_ne_zero.mp g.2 (ht.eq_zero_of_aeval_eq_zero _ h)
  · have h := congrArg (IsFractionRing.lift (algebraicIndependent_iff_injective_aeval.mp ht))
        (IsFractionRing.mk'_num_den' P z)
    refine (ht.lift_reprField ⟨x, hx⟩).symm.trans ?_
    simpa only [P, g, z, map_div₀, IsFractionRing.lift_algebraMap, AlgHom.coe_toRingHom] using! h.symm

/-- No new constants in the rational function field on the Euler parameters. -/
theorem mem_range_of_mem_rational [CharZero k] (ht : AlgebraicIndependent k t)
    (hw : LinearIndependent ℚ w) (δ : Derivation k F F)
    (hδ : ∀ j, δ (t j) = algebraMap k F (w j) * t j) {x : F}
    (hx : x ∈ IntermediateField.adjoin k (Set.range t)) (h0 : δ x = 0) :
    x ∈ Set.range (algebraMap k F) := by
  obtain ⟨f, g, hrel, hg, rfl⟩ := exists_reduced ht hx
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero hg)), sub_eq_zero,
    deriv_aeval δ hδ, deriv_aeval δ hδ] at h0
  have hcross : euler w f * g = f * euler w g := by
    apply (algebraicIndependent_iff_injective_aeval.mp ht)
    simpa only [map_mul, mul_comm (aeval t (euler w f))] using h0
  obtain ⟨c, hc⟩ := proportional_of_cross_mul hw hrel (fun h ↦ hg (by simp [h])) hcross
  exact ⟨c, by rw [hc, map_mul, aeval_C, mul_div_cancel_right₀ _ hg]⟩

/-- The rational function field generated by Euler parameters is stable under `δ`. -/
private theorem deriv_mem_rational (δ : Derivation k F F)
    (hδ : ∀ j, δ (t j) = algebraMap k F (w j) * t j) {x : F}
    (hx : x ∈ IntermediateField.adjoin k (Set.range t)) :
    δ x ∈ IntermediateField.adjoin k (Set.range t) := by
  let B := IntermediateField.adjoin k (Set.range t)
  have he (p : MvPolynomial J k) : aeval t p ∈ B :=
    (IntermediateField.mem_adjoin_range_iff k t _).2 ⟨p, 1, by simp⟩
  obtain ⟨f, g, rfl⟩ := (IntermediateField.mem_adjoin_range_iff k t x).1 hx
  simp only [Derivation.leibniz_div, smul_eq_mul, deriv_aeval δ hδ]
  exact B.mul_mem (pow_mem (B.inv_mem (he g)) 2) (B.sub_mem
    (B.mul_mem (he g) (he _)) (B.mul_mem (he f) (he _)))

/-- Restrict a derivation to a stable intermediate field, including its codomain. -/
private def restrictTo (δ : Derivation k F F) (B : IntermediateField k F)
    (h : ∀ x ∈ B, δ x ∈ B) : Derivation k B B where
  toFun a := ⟨δ a, h a a.2⟩
  map_add' a b := Subtype.ext (map_add δ (a : F) b)
  map_smul' a b := Subtype.ext (δ.map_smul a (b : F))
  map_one_eq_zero' := Subtype.ext δ.map_one_eq_zero
  leibniz' a b := Subtype.ext (δ.leibniz (a : F) b)

section Algebraic

open Polynomial
open scoped Differential

variable {B L : Type*} [Field B] [Field L] [Algebra B L]
    [Differential B] [Differential L] [DifferentialAlgebra B L]

/-- The minimal polynomial of an algebraic constant has constant coefficients.
Its coefficientwise derivative vanishes at the same root and has strictly lower degree. -/
theorem deriv_coeff_minpoly_eq_zero {x : L} (hx : IsAlgebraic B x) (h0 : x′ = 0) (n : ℕ) :
    ((minpoly B x).coeff n)′ = 0 := by
  let p := minpoly B x
  have hm : p.Monic := minpoly.monic hx.isIntegral
  have he : Polynomial.aeval x (Differential.mapCoeffs p) = 0 := by
    simpa only [p, minpoly.aeval, map_zero, h0, mul_zero, add_zero] using
      (Differential.deriv_aeval_eq x p).symm
  have hd : (Differential.mapCoeffs p).degree < p.degree := by
    rw [degree_eq_natDegree hm.ne_zero, degree_lt_iff_coeff_zero]
    intro i hi
    rw [Differential.coeff_mapCoeffs]
    rcases hi.eq_or_lt with rfl | hlt
    · rw [hm.coeff_natDegree, Derivation.map_one_eq_zero]
    · rw [coeff_eq_zero_of_natDegree_lt hlt, map_zero]
  have hz := eq_zero_of_dvd_of_degree_lt (minpoly.dvd B x he) hd
  simpa only [Differential.coeff_mapCoeffs, Polynomial.coeff_zero] using
    congrArg (fun q : B[X] ↦ q.coeff n) hz

/-- If all constants of `B` come from `k`, then every constant algebraic over `B`
is already algebraic over `k`. No algebraic closedness or separability is needed here. -/
theorem isAlgebraic_of_constant [Algebra k B] [Algebra k L] [IsScalarTower k B L]
    (hB : ∀ b : B, b′ = 0 → b ∈ Set.range (algebraMap k B))
    {x : L} (hx : IsAlgebraic B x) (h0 : x′ = 0) : IsAlgebraic k x := by
  obtain ⟨q, hq⟩ := (Polynomial.mem_map_range (algebraMap k B)).2
    (fun n ↦ hB _ (deriv_coeff_minpoly_eq_zero hx h0 n))
  change q.map (algebraMap k B) = minpoly B x at hq
  refine ⟨q, fun h ↦ minpoly.ne_zero hx.isIntegral (by simpa [h] using hq.symm), ?_⟩
  rw [← Polynomial.aeval_map_algebraMap B, hq, minpoly.aeval]

end Algebraic

/-- Over an arbitrary characteristic-zero base, an Euler constant on the whole
extension is algebraic over the base. The transcendence basis may even be infinite. -/
theorem isAlgebraic_of_euler_eq_zero [CharZero k] (ht : IsTranscendenceBasis k t)
    (hw : LinearIndependent ℚ w) (δ : Derivation k F F)
    (hδ : ∀ j, δ (t j) = algebraMap k F (w j) * t j) {x : F} (h0 : δ x = 0) :
    IsAlgebraic k x := by
  let B := IntermediateField.adjoin k (Set.range t)
  let d := restrictTo δ B (fun _ h ↦ deriv_mem_rational δ hδ h)
  let : Differential B := ⟨d.restrictScalars ℤ⟩
  let : Differential F := ⟨δ.restrictScalars ℤ⟩
  let : DifferentialAlgebra B F := ⟨fun _ ↦ rfl⟩
  apply isAlgebraic_of_constant (B := B) _ (ht.isAlgebraic_field.isAlgebraic x) h0
  intro b hb
  have hb' : δ (b : F) = 0 := congrArg Subtype.val hb
  obtain ⟨c, hc⟩ := mem_range_of_mem_rational ht.1 hw δ hδ b.2 hb'
  exact ⟨c, Subtype.ext hc⟩

/-- **Euler constants theorem.** On an extension of an algebraically closed field of
characteristic zero, rationally independent Euler weights on a transcendence basis
force every constant to belong to the base field. -/
theorem mem_range_of_euler_eq_zero [CharZero k] [IsAlgClosed k]
    (ht : IsTranscendenceBasis k t) (hw : LinearIndependent ℚ w) (δ : Derivation k F F)
    (hδ : ∀ j, δ (t j) = algebraMap k F (w j) * t j) {x : F} (h0 : δ x = 0) :
    x ∈ Set.range (algebraMap k F) := by
  have h := mem_algebraicClosure_iff.mpr (isAlgebraic_of_euler_eq_zero ht hw δ hδ h0)
  rwa [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k F),
    IntermediateField.mem_bot] at h

/-- Exact description of the kernel, as a pointwise equivalence. -/
theorem euler_eq_zero_iff [CharZero k] [IsAlgClosed k]
    (ht : IsTranscendenceBasis k t) (hw : LinearIndependent ℚ w) (δ : Derivation k F F)
    (hδ : ∀ j, δ (t j) = algebraMap k F (w j) * t j) (x : F) :
    δ x = 0 ↔ x ∈ Set.range (algebraMap k F) :=
  ⟨mem_range_of_euler_eq_zero ht hw δ hδ, fun ⟨c, hc⟩ ↦ hc ▸ δ.map_algebraMap c⟩

section Existence

open KaehlerDifferential

/-- Extend a derivation by base change of Kähler differentials along a formally étale map.
This argument and the polynomial/localization tower below are adapted from `IndepDeriv.lean`. -/
private theorem extend_formallyEtale {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T] [Algebra.FormallyEtale S T]
    (d : Derivation R S T) : ∃ D : Derivation R T T, ∀ s : S, D (algebraMap S T s) = d s := by
  let e := tensorKaehlerEquivOfFormallyEtale R S T
  let f := d.liftKaehlerDifferential.liftBaseChange T
  refine ⟨(f.comp e.symm.toLinearMap).compDer (KaehlerDifferential.D R T), fun s ↦ ?_⟩
  change f ((tensorKaehlerEquivOfFormallyEtale R S T).symm
    (KaehlerDifferential.D R T (algebraMap S T s))) = d s
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  simp [f]

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- Prescribe a derivation arbitrarily on a transcendence basis in characteristic zero. -/
theorem exists_derivation_with_values [CharZero k] (ht : IsTranscendenceBasis k t) (v : J → F) :
    ∃ δ : Derivation k F F, ∀ j, δ (t j) = v j := by
  let : CharZero F := Algebra.charZero_of_charZero k F
  let P := MvPolynomial J k
  let A := Algebra.adjoin k (Set.range t)
  let B := IntermediateField.adjoin k (Set.range t)
  let : Algebra P F := (aeval (R := k) t).toRingHom.toAlgebra
  let : Algebra P B := ((algebraMap A B).comp ht.1.aevalEquiv.toRingEquiv.toRingHom).toAlgebra
  have : IsScalarTower k P F := IsScalarTower.of_algebraMap_eq fun c ↦
    ((aeval (R := k) t).commutes c).symm
  have : IsScalarTower P B F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsFractionRing P B := IsFractionRing.of_ringEquiv_left ht.1.aevalEquiv.toRingEquiv
    (fun _ ↦ rfl)
  have : Algebra.IsAlgebraic B F := ht.isAlgebraic_field
  have : Algebra.FormallyEtale P B := .of_isLocalization (nonZeroDivisors P)
  have : Algebra.FormallyEtale B F := .of_isSeparable B F
  have : Algebra.FormallyEtale P F := .comp P B F
  let d : Derivation k P F := mkDerivation k v
  obtain ⟨δ, hδ⟩ := extend_formallyEtale d
  refine ⟨δ, fun j ↦ ?_⟩
  have h := hδ (X j)
  change δ (aeval t (X j : P)) = d (X j) at h
  rw [aeval_X] at h
  exact h.trans (mkDerivation_X k v j)

/-- There is a derivation with the specified Euler weights and no new constants. -/
theorem exists_euler [CharZero k] [IsAlgClosed k] (ht : IsTranscendenceBasis k t)
    (hw : LinearIndependent ℚ w) : ∃ δ : Derivation k F F,
    (∀ j, δ (t j) = algebraMap k F (w j) * t j) ∧
    ∀ x : F, δ x = 0 ↔ x ∈ Set.range (algebraMap k F) := by
  obtain ⟨δ, hδ⟩ := exists_derivation_with_values ht fun j ↦ algebraMap k F (w j) * t j
  exact ⟨δ, hδ, euler_eq_zero_iff ht hw δ hδ⟩

/-- An algebraically closed characteristic-zero field has arbitrarily large finite
rationally independent families: take the first powers of a primitive prime root of unity. -/
theorem exists_independent_weights (k J : Type*) [Field k] [CharZero k] [IsAlgClosed k] [Finite J] :
    ∃ w : J → k, LinearIndependent ℚ w := by
  classical
  let := Fintype.ofFinite J
  obtain ⟨p, hbound, hp⟩ := Nat.exists_infinite_primes (Fintype.card J + 1)
  have : NeZero (p : k) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  obtain ⟨u, hu⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k p
  have hle : Fintype.card J ≤ (minpoly ℚ u).natDegree := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hu hp.pos, Polynomial.natDegree_cyclotomic,
      Nat.totient_prime hp]
    omega
  let i := (Fintype.equivFin J).toEmbedding.trans (Fin.castLEEmb hle)
  exact ⟨_, (linearIndependent_pow (K := ℚ) u).comp i i.injective⟩

/-- **Existence for finite transcendence degree.** No finite-generation assumption on
the algebraic part of `F/k` is required. -/
theorem exists_derivation_constants_eq (k F : Type*) [Field k] [Field F] [Algebra k F]
    [CharZero k] [IsAlgClosed k] [FinTrdeg k F] :
    ∃ δ : Derivation k F F, ∀ x : F, δ x = 0 ↔ x ∈ Set.range (algebraMap k F) := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis k F
  obtain ⟨w, hw⟩ := exists_independent_weights k s
  obtain ⟨δ, _, hδ⟩ := exists_euler hs hw
  exact ⟨δ, hδ⟩

end Existence

end

end Erdos104.EulerDeriv
