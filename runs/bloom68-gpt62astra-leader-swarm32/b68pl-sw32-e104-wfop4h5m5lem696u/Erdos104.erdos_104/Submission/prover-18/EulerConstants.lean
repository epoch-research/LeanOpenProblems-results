import FormalConjecturesUtil

/-!
# Constant-field derivations for finitely generated extensions

We deform rational monomials by the dual-number character `X^m ↦ X^m·(1+ω(m)ε)`.
Distinct weights imply the only constants are the ground field, by linear independence
of the eigenspaces (no polynomial factorization argument is needed).
-/

namespace Erdos104.EulerConstants
noncomputable section
open scoped nonZeroDivisors
open MvPolynomial TrivSqZeroExt
variable {k ι : Type*} [Field k]

abbrev Poly (ι k : Type*) [Field k] := MvPolynomial ι k
abbrev Func (ι k : Type*) [Field k] := FractionRing (Poly ι k)

/-- The constants of `D` are exactly the scalars. -/
def HasConstants {L : Type*} [Field L] [Algebra k L] (D : Derivation k L L) : Prop :=
  ∀ b : L, D b = 0 → ∃ c : k, algebraMap k L c = b

variable (ω : (ι →₀ ℕ) →+ k)

private abbrev mon (m : ι →₀ ℕ) : Func ι k := (algebraMap (Poly ι k) _) (monomial m 1)

private lemma mon_add (m n : ι →₀ ℕ) : mon (k:=k) (m+n) = mon m * mon n := by
  unfold mon
  rw [← map_mul, monomial_mul, one_mul]

private def character : Multiplicative (ι →₀ ℕ) →* TrivSqZeroExt (Func ι k) (Func ι k) where
  toFun m := ⟨mon m.toAdd, algebraMap k _ (ω m.toAdd) * mon m.toAdd⟩
  map_one' := by ext <;> simp [mon, MvPolynomial.monomial_zero']
  map_mul' m n := by
    ext
    · exact mon_add ..
    · change algebraMap k _ (ω (m.toAdd + n.toAdd)) * mon (m.toAdd+n.toAdd) =
        mon m.toAdd * (algebraMap k _ (ω n.toAdd) * mon n.toAdd) +
        (algebraMap k _ (ω m.toAdd) * mon m.toAdd) * mon n.toAdd
      rw [map_add, map_add, mon_add]
      ring

private def polyJet : Poly ι k →ₐ[k] TrivSqZeroExt (Func ι k) (Func ι k) :=
  AddMonoidAlgebra.lift k _ _ (character ω)

private lemma jet_monomial (m : ι →₀ ℕ) (b : k) :
    polyJet ω (monomial m b) = b • ⟨mon m, algebraMap k _ (ω m) * mon m⟩ :=
  AddMonoidAlgebra.lift_single ..

private lemma coe_monomial (m : ι →₀ ℕ) (b : k) :
    algebraMap (Poly ι k) (Func ι k) (monomial m b) = b • mon m := by
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply k (Poly ι k) (Func ι k),
    mon, ← map_mul, algebraMap_eq, C_mul_monomial, mul_one]

private lemma fst_polyJet (p : Poly ι k) : (polyJet ω p).fst = algebraMap (Poly ι k) _ p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m b => rw [jet_monomial, coe_monomial]; rfl
  | add p q hp hq => simp [map_add, hp, hq]

private theorem unit_polyJet (y : (Poly ι k)⁰) : IsUnit (polyJet ω y) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, fst_polyJet, isUnit_iff_ne_zero]
  exact (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr (nonZeroDivisors.coe_ne_zero y)

private def jet : Func ι k →ₐ[k] TrivSqZeroExt (Func ι k) (Func ι k) :=
  IsLocalization.liftAlgHom (unit_polyJet ω)

private lemma jet_poly (p : Poly ι k) : jet ω (algebraMap (Poly ι k) (Func ι k) p) = polyJet ω p :=
  IsLocalization.lift_eq ..

private lemma fst_jet (z : Func ι k) : (jet ω z).fst = z := by
  have h : (fstHom k (Func ι k) (Func ι k)).comp (jet ω) = AlgHom.id _ _ := by
    apply IsLocalization.algHom_ext (Poly ι k)⁰
    apply AlgHom.ext
    intro p
    exact (congrArg TrivSqZeroExt.fst (jet_poly ω p)).trans (fst_polyJet ω p)
  exact congrArg (fun (f : Func ι k →ₐ[k] Func ι k) => f z) h

/-- The weight derivation on the rational function field. -/
def deriv : Derivation k (Func ι k) (Func ι k) :=
  Derivation.mk' (((sndHom _ _).restrictScalars k).comp (jet ω).toLinearMap) <| by
    intro x y
    change (jet ω (x*y)).snd = x • (jet ω y).snd + y • (jet ω x).snd
    rw [map_mul, snd_mul, fst_jet, fst_jet, op_smul_eq_smul]

private lemma deriv_monomial (m : ι →₀ ℕ) (b : k) :
    deriv ω (algebraMap (Poly ι k) (Func ι k) (monomial m b)) =
      ω m • algebraMap (Poly ι k) (Func ι k) (monomial m b) := by
  change (jet ω _).snd = _
  rw [jet_poly, jet_monomial, coe_monomial]
  change b • (algebraMap k _ (ω m) * mon m) = _
  simp [Algebra.smul_def, mul_left_comm]

private lemma expand (p : Poly ι k) {s : Finset (ι →₀ ℕ)} (hs : p.support ⊆ s) :
    (∑ m ∈ s, algebraMap (Poly ι k) (Func ι k) (monomial m (coeff m p))) = algebraMap _ _ p := by
  classical
  rw [← map_sum]
  congr 1
  refine Eq.trans ?_ p.support_sum_monomial_coeff
  symm
  apply Finset.sum_subset hs
  intro i hi hn
  simp [notMem_support_iff.mp hn]

/-- Injective weights imply that the rational-function constants are precisely the scalars. -/
theorem constants (hω : Function.Injective ω) : HasConstants (deriv ω) := by
  classical
  intro z hz
  let S := Poly ι k
  let K := Func ι k
  let f := algebraMap S K
  obtain ⟨p, q, hq, h⟩ := IsFractionRing.div_surjective S z
  have hq' : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have hq'' : f q ≠ 0 := (map_ne_zero_iff f (IsFractionRing.injective S K)).mpr hq'
  have eq : f p = z * f q := (div_eq_iff hq'').mp h
  let s := p.support ∪ q.support
  let t (m : ι →₀ ℕ) := f (monomial m (coeff m p)) - z * f (monomial m (coeff m q))
  have hv : ∀ m ∈ s, t m ∈ (Module.End.eigenspace (deriv ω).toLinearMap) (ω m) := by
    intro m hm
    apply Module.End.mem_eigenspace_iff.mpr
    change deriv ω (t m) = ω m • t m
    dsimp only [t,f,S,K]
    simp only [map_sub, Derivation.leibniz, hz, smul_eq_mul, mul_zero, add_zero,
      deriv_monomial, Algebra.smul_def]
    ring
  have ht : ∑ m ∈ s, t m = 0 := by
    simp only [t, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [expand p Finset.subset_union_left, expand q Finset.subset_union_right]
    exact sub_eq_zero.mpr eq
  have hsep := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
    ((Module.End.eigenspaces_iSupIndep (deriv ω).toLinearMap).comp hω) s t hv ht
  obtain ⟨m, hm⟩ := support_nonempty.mpr hq'
  have he := sub_eq_zero.mp (hsep m (Finset.mem_union_right _ hm))
  change algebraMap _ _ (monomial m (coeff m p)) = z * algebraMap _ _ (monomial m (coeff m q)) at he
  rw [coe_monomial, coe_monomial, Algebra.smul_def, Algebra.smul_def, ← mul_assoc] at he
  have hmon : mon (k := k) m ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr (monomial_eq_zero.not.mpr one_ne_zero)
  refine ⟨coeff m p / coeff m q, ?_⟩
  rw [map_div₀, div_eq_iff ((map_ne_zero_iff _ (algebraMap k K).injective).mpr (mem_support_iff.mp hm))]
  exact mul_right_cancel₀ hmon he

/-- Convert any rationally independent weight family to an injective additive
weight map on the exponent vectors. -/
theorem weights_of_linearIndependent [CharZero k] {e : ι → k} (he : LinearIndependent ℚ e) :
    ∃ ω : (ι →₀ ℕ) →+ k, Function.Injective ω := by
  let c : (ι →₀ ℕ) →+ (ι →₀ ℚ) := Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℚ)
  refine ⟨((Finsupp.linearCombination ℚ e).toAddMonoidHom).comp c,
    (linearIndependent_iff_injective_finsuppLinearCombination.mp he).comp ?_⟩
  intro m n h
  ext i
  have hi := DFunLike.congr_fun h i
  change (m i : ℚ) = n i at hi
  exact_mod_cast hi

/-- In any algebraically closed field of characteristic zero there are as many
rationally independent scalars as a given finite index set requires. -/
theorem exists_weights [CharZero k] [IsAlgClosed k] [Finite ι] :
    ∃ ω : (ι →₀ ℕ) →+ k, Function.Injective ω := by
  classical
  let := Fintype.ofFinite ι
  let n := Fintype.card ι + 2
  let p : Polynomial ℚ := .X^n - .X - 1
  have h : Irreducible p := Polynomial.X_pow_sub_X_sub_one_irreducible_rat (by dsimp [n]; omega)
  have : Fact (Irreducible p) := ⟨h⟩
  let b := (AdjoinRoot.powerBasis h.ne_zero).basis
  have hn : p.natDegree = n := by
    have h' : ((Polynomial.X : Polynomial ℚ)^n - .X).natDegree = n := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
      simp [n]
    rw [show p = _ from rfl, Polynomial.natDegree_sub_eq_left_of_natDegree_lt, h']
    rw [h']; simp [n]
  let f : AdjoinRoot p →ₐ[ℚ] k := IsAlgClosed.lift
  let inj (i : ι) : Fin (AdjoinRoot.powerBasis h.ne_zero).dim :=
    ⟨Fintype.equivFin ι i, by
      rw [AdjoinRoot.powerBasis_dim, hn]
      grw [(Fintype.equivFin ι i).isLt]
      omega⟩
  have hi : Function.Injective inj := by
    intro i j hij
    apply (Fintype.equivFin ι).injective
    exact Fin.ext (congrArg (Fin.val (n := (AdjoinRoot.powerBasis h.ne_zero).dim)) hij)
  apply weights_of_linearIndependent (e := (f ∘ b) ∘ inj)
  exact (b.linearIndependent.map' f.toLinearMap (LinearMap.ker_eq_bot.mpr f.injective)).comp inj hi

variable {F L : Type*} [Field F] [Field L] [Algebra k F] [Algebra k L]

private theorem equiv_transfer (D : Derivation k F F) (hD : HasConstants D)
    (e : F ≃ₐ[k] L) : ∃ d : Derivation k L L, HasConstants d := by
  let d : Derivation k L L := Derivation.mk'
    ((e.toLinearMap.comp D.toLinearMap).comp e.symm.toLinearMap) <| by
      intro x y
      change e (D (e.symm (x*y))) = x * e (D (e.symm y)) + y * e (D (e.symm x))
      simp [map_mul, Derivation.leibniz]
  refine ⟨d, fun x hx => ?_⟩
  change e (D (e.symm x)) = 0 at hx
  obtain ⟨c,hc⟩ := hD _ ((map_eq_zero_iff _ e.injective).mp hx)
  exact ⟨c, by simpa using congrArg e hc⟩

open Polynomial Differential
open scoped Differential

/-- A constant of an algebraic differential extension is algebraic over the old constants. -/
private theorem alg_of_diff_zero [Differential F] [Differential L] [Algebra F L]
    [IsScalarTower k F L] [DifferentialAlgebra F L] [Algebra.IsAlgebraic F L]
    (hF : ∀ a : F, a′ = 0 → ∃ c : k, algebraMap k F c = a) (b : L) (hb : b′ = 0) :
    IsAlgebraic k b := by
  let p := minpoly F b
  have hp : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
  have he : Polynomial.aeval b p = 0 := minpoly.aeval _ _
  have hder := Differential.deriv_aeval_eq b p
  rw [he, map_zero, hb, mul_zero, add_zero] at hder
  have hdvd : p ∣ Differential.mapCoeffs p := minpoly.dvd _ _ hder.symm
  have hz : Differential.mapCoeffs p = 0 := by
    by_contra hn
    have hl := Polynomial.natDegree_le_of_dvd hdvd hn
    have hh : (Differential.mapCoeffs p).degree < p.natDegree := by
      apply (Polynomial.degree_lt_iff_coeff_zero _ _).mpr
      intro m hm
      rw [Differential.coeff_mapCoeffs]
      rcases hm.eq_or_lt with rfl | hm
      · simp [Polynomial.coeff_natDegree, hp.leadingCoeff]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hm, map_zero]
    exact (not_lt_of_ge hl) ((Polynomial.natDegree_lt_iff_degree_lt hn).mpr hh)
  have hlift : p ∈ Polynomial.lifts (algebraMap k F) := by
    apply (p.lifts_iff_coeff_lifts).mpr
    intro n
    apply hF
    rw [← Differential.coeff_mapCoeffs, hz, Polynomial.coeff_zero]
  obtain ⟨q,hq⟩ := (Polynomial.mem_lifts p).mp hlift
  refine ⟨q, ?_, ?_⟩
  · rintro rfl
    simp at hq
    exact hp.ne_zero hq.symm
  · rw [← Polynomial.aeval_map_algebraMap F, hq, he]

/-- Finite extensions preserve exact constant fields if the latter are algebraically closed. -/
theorem extend_finite [CharZero F] [IsAlgClosed k] [Algebra F L] [IsScalarTower k F L]
    [FiniteDimensional F L] (D : Derivation k F F) (hc : HasConstants D) :
    ∃ d : Derivation k L L, HasConstants d := by
  let : Differential F := ⟨D.restrictScalars ℤ⟩
  let := Differential.differentialFiniteDimensional F L
  let : DifferentialAlgebra F L := Differential.differentialAlgebraFiniteDimensional
  have hbase (x : k) : (algebraMap k L x)′ = 0 := by
    rw [IsScalarTower.algebraMap_apply k F L, deriv_algebraMap]
    change algebraMap F L (D (algebraMap k F x)) = 0
    simp
  let d : Derivation k L L :=
    { toFun := Differential.deriv
      map_add' := map_add _
      map_smul' := by
        intro r a
        simp [Algebra.smul_def, Derivation.leibniz, hbase]
      map_one_eq_zero' := Derivation.map_one_eq_zero _
      leibniz' := Derivation.leibniz _ }
  refine ⟨d, fun x hx => ?_⟩
  have hAlg : IsAlgebraic k x := alg_of_diff_zero (F := F) hc x hx
  have hm := mem_algebraicClosure_iff.mpr hAlg
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k L)] at hm
  exact IntermediateField.mem_bot.mp hm

/-- Every finitely generated field extension of an algebraically closed characteristic-zero
field admits a derivation with precisely the given ground field as its field of constants. -/
theorem exists_deriv [CharZero k] [IsAlgClosed k] [Algebra.EssFiniteType k L] :
    ∃ D : Derivation k L L, HasConstants D := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis k L
  let t : s → L := (↑)
  let F := IntermediateField.adjoin k (Set.range t)
  have ht : IsTranscendenceBasis k t := hs
  let : Algebra.IsAlgebraic F L := ht.isAlgebraic_field
  let : Algebra.EssFiniteType F L := Algebra.EssFiniteType.of_comp k F L
  let : FiniteDimensional F L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  obtain ⟨ω, hω⟩ := exists_weights (k := k) (ι := s)
  obtain ⟨D, hc⟩ := equiv_transfer (deriv ω) (constants ω hω) ht.1.aevalEquivField
  exact extend_finite D hc

end
end Erdos104.EulerConstants
