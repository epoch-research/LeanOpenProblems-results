import Submission.GenericFiberPrimes

/-!
# Polynomial charts on a geometric generic fiber

Extend the rows of a normalization projection to a basis, make the resulting linear change
of variables and send the visible coordinates to their generic values.  This gives a
degree-contracting map to a polynomial ring on the transverse coordinates. Distinct ambient
points of the fiber stay distinct, and the transverse point ideal of a generic sheet is a
minimal prime over the charted equations.
-/

noncomputable section

namespace Erdos1083.GenericFiber

open Module MvPolynomial

section Basis

variable {K E ι τ : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- Coordinates pull back linear functionals given by choosing polynomial variables
at a basis of the coefficient space. -/
def basisForm (b : Basis ι K E) : E →ₗ[K] MvPolynomial ι K := b.constr K X

@[simp] theorem basisForm_apply_basis (b : Basis ι K E) (j : ι) :
    basisForm b (b j) = X j := b.constr_basis ..

theorem basisForm_eq_sum [Fintype ι] (b : Basis ι K E) (x : E) :
    basisForm b x = ∑ j, b.repr x j • X j := by
  conv_lhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smul, basisForm_apply_basis]

/-- Write a polynomial expressed in the `b` coordinate system in the `c` coordinate system. -/
def basisChange (b : Basis ι K E) (c : Basis τ K E) :
    MvPolynomial ι K →ₐ[K] MvPolynomial τ K := aeval (basisForm c ∘ b)

@[simp] theorem basisChange_X (b : Basis ι K E) (c : Basis τ K E) (i : ι) :
    basisChange b c (X i) = basisForm c (b i) := aeval_X ..

@[simp] theorem basisChange_form (b : Basis ι K E) (c : Basis τ K E) (v : E) :
    basisChange b c (basisForm b v) = basisForm c v := by
  have H : (basisChange b c).toLinearMap.comp (basisForm b) = basisForm c := by
    apply b.ext
    intro j
    simp
  exact LinearMap.congr_fun H v

private theorem basisChange_comp (b : Basis ι K E) (c : Basis τ K E) :
    (basisChange b c).comp (basisChange c b) = AlgHom.id K _ := by
  ext j
  simp

/-- A basis change is a linear polynomial automorphism between coordinate rings. -/
def basisEquiv (b : Basis ι K E) (c : Basis τ K E) : MvPolynomial ι K ≃ₐ[K] MvPolynomial τ K :=
  AlgEquiv.ofAlgHom (basisChange b c) (basisChange c b) (basisChange_comp b c) (basisChange_comp c b)

@[simp] theorem basisEquiv_form (b : Basis ι K E) (c : Basis τ K E) (v : E) :
    basisEquiv b c (basisForm b v) = basisForm c v := basisChange_form b c v

end Basis

section Rows

variable {K A σ ι : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Linearly independent projected values force independence of the projecting rows. -/
theorem independent_rows [Fintype σ] (c : ι → σ → K) (x : σ → A)
    (hx : AlgebraicIndependent K (fun j ↦ ∑ i, c j i • x i)) : LinearIndependent K c :=
  LinearIndependent.of_comp (Fintype.linearCombination K x) hx.linearIndependent

@[simp] theorem sumExtend_inl (c : ι → σ → K) (hc : LinearIndependent K c) (i : ι) :
    Basis.sumExtend hc (.inl i) = c i := by
  simp [Basis.sumExtend]
  rfl

theorem finite_hidden_index [Finite σ] (c : ι → σ → K) (hc : LinearIndependent K c) :
    Finite (Basis.sumExtendIndex hc) := by
  have := Module.Finite.finite_basis (Basis.sumExtend hc)
  exact Finite.of_injective (Sum.inr : _ → ι ⊕ _) Sum.inr_injective

theorem card_complement [Fintype σ] [Fintype ι] {τ : Type*} [Fintype τ]
    (b : Basis (ι ⊕ τ) K (σ → K)) : Fintype.card σ = Fintype.card ι + Fintype.card τ := by
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum] using Module.finrank_eq_card_basis b

abbrev rowForm [Finite σ] : (σ → K) →ₗ[K] MvPolynomial σ K := basisForm (Pi.basisFun K σ)

theorem rowForm_eq_sum [Fintype σ] (u : σ → K) : rowForm u = ∑ i, u i • X i := by
  simp [rowForm, basisForm_eq_sum]

theorem rowForm_degree [Fintype σ] (u : σ → K) : (rowForm u).totalDegree ≤ 1 := by
  rw [rowForm_eq_sum]
  apply (totalDegree_finsetSum _ _).trans
  exact Finset.sup_le fun i _ ↦ (totalDegree_smul_le _ _).trans_eq (totalDegree_X _)

end Rows

section Slice

variable {K Ω σ ι τ : Type*} [Field K] [Field Ω] [Algebra K Ω] [Finite σ]
variable (b : Basis (ι ⊕ τ) K (σ → K))
variable (β : MvPolynomial ι K →ₐ[K] Ω)

/-- Change coordinates so that the `inl` rows form the polynomial coefficient ring. -/
def iterEquiv : MvPolynomial σ K ≃ₐ[K] MvPolynomial τ (MvPolynomial ι K) :=
  ((basisEquiv (Pi.basisFun K σ) b).trans (renameEquiv K (Equiv.sumComm ι τ))).trans
    (sumAlgEquiv K τ ι)

theorem iterEquiv_inl (j : ι) : iterEquiv b (rowForm (b (.inl j))) = C (X j) := by
  simp [iterEquiv, rowForm]

theorem iterEquiv_inr (j : τ) : iterEquiv b (rowForm (b (.inr j))) = X j := by
  simp [iterEquiv, rowForm]

/-- The chart restricting to the fiber over the homomorphism `β`. -/
def chart : MvPolynomial σ K →ₐ[K] MvPolynomial τ Ω :=
  (mapAlgHom β).comp (iterEquiv b).toAlgHom

@[simp] theorem chart_visible (j : ι) : chart b β (rowForm (b (.inl j))) = C (β (X j)) := by
  simp [chart, iterEquiv_inl, mapAlgHom_apply]

@[simp] theorem chart_hidden (j : τ) : chart b β (rowForm (b (.inr j))) = X j := by
  simp [chart, iterEquiv_inr, mapAlgHom_apply]

/-- Any row becomes at most a linear affine form under the chart, including nonbasis rows. -/
theorem chart_rowForm_degree [Fintype ι] [Fintype τ] (v : σ → K) :
    (chart b β (rowForm v)).totalDegree ≤ 1 := by
  rw [← b.sum_repr v]
  simp only [map_sum, map_smul]
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro i _
  apply (totalDegree_smul_le _ _).trans
  cases i <;> simp

theorem chart_X_degree [Fintype ι] [Fintype τ] (i : σ) :
    (chart b β (X i)).totalDegree ≤ 1 := by
  have h := chart_rowForm_degree b β (Pi.basisFun K σ i)
  simpa only [rowForm, basisForm_apply_basis] using h

/-- Degree preservation for an affine-linear substitution, allowing extension of scalars. -/
theorem totalDegree_algHom_le {K Ω σ τ : Type*} [Field K] [Field Ω] [Algebra K Ω]
    (H : MvPolynomial σ K →ₐ[K] MvPolynomial τ Ω) (hh : ∀ i, (H (X i)).totalDegree ≤ 1)
    (p : MvPolynomial σ K) : (H p).totalDegree ≤ p.totalDegree := by
  classical
  have hm (a : σ →₀ ℕ) (k : K) : (H (monomial a k)).totalDegree ≤ a.sum (fun _ n ↦ n) := by
    rw [monomial_eq, map_mul, ← algebraMap_eq, H.commutes, MvPolynomial.algebraMap_apply]
    apply (totalDegree_mul _ _).trans
    simp only [totalDegree_C, zero_add, Finsupp.prod, map_prod, map_pow]
    apply (totalDegree_finsetProd _ _).trans
    exact Finset.sum_le_sum fun i _ ↦ (totalDegree_pow _ _).trans <| by simpa [Nat.mul_comm] using Nat.mul_le_mul_left (a i) (hh i)
  conv_lhs => rw [as_sum p, map_sum]
  exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm' ↦ (hm m _).trans (le_totalDegree hm'))

theorem chart_degree [Fintype ι] [Fintype τ] (p : MvPolynomial σ K) :
    (chart b β p).totalDegree ≤ p.totalDegree := totalDegree_algHom_le _ (chart_X_degree b β) p

/-- Value of a row at a given ambient tuple. -/
def rowValue (x : σ → Ω) (v : σ → K) := aeval x (rowForm v)

theorem rowValue_eq_sum [Fintype σ] (x : σ → Ω) (v : σ → K) :
    rowValue x v = ∑ i, v i • x i := by simp [rowValue, rowForm_eq_sum]

/-- The tuple of transverse coordinates of an ambient point. -/
def fiberPoint (x : σ → Ω) : τ → Ω := fun j ↦ rowValue x (b (.inr j))

/-- Commutativity of evaluation on the fiber with evaluation at the original ambient tuple.
Only the values of the base rows are prescribed; no assumptions on the remaining rows. -/
theorem eval_chart_eq (x : σ → Ω) (hx : ∀ j, rowValue x (b (.inl j)) = β (X j)) :
    ((aeval (fiberPoint b x) : MvPolynomial τ Ω →ₐ[Ω] Ω).restrictScalars K).comp (chart b β) =
      aeval x := by
  let g := ((aeval (fiberPoint b x) : MvPolynomial τ Ω →ₐ[Ω] Ω).restrictScalars K).comp (chart b β)
  have H : g.toLinearMap.comp rowForm = (aeval x).toLinearMap.comp rowForm := by
    apply b.ext
    rintro (j|j)
    · simpa [g, rowValue] using (hx j).symm
    · simp [g, fiberPoint, rowValue]
  ext i
  simpa [rowForm, g] using LinearMap.congr_fun H (Pi.basisFun K σ i)

/-- Full ambient tuples with common visible base are distinguished by the transverse rows. -/
theorem fiberPoint_injectiveOn : Set.InjOn (fiberPoint (Ω := Ω) b)
    {x | ∀ j, rowValue x (b (.inl j)) = β (X j)} := by
  intro x hx y hy he
  have H : aeval (R := K) x = aeval y := by rw [← eval_chart_eq b β x hx, ← eval_chart_eq b β y hy, he]
  funext i
  simpa using DFunLike.congr_fun H (X i)

/-- Exact pullback of a point ideal in the fiber. -/
theorem comap_chart_point (x : σ → Ω) (hx : ∀ j, rowValue x (b (.inl j)) = β (X j)) :
    (vanishingIdeal Ω {fiberPoint b x}).comap (chart b β).toRingHom =
      RingHom.ker (aeval x : MvPolynomial σ K →ₐ[K] Ω).toRingHom := by
  have h := eval_chart_eq b β x hx
  ext q
  rw [Ideal.mem_comap, mem_vanishingIdeal_singleton_iff, RingHom.mem_ker]
  exact iff_of_eq (congrArg (· = 0) (DFunLike.congr_fun h q))

theorem strictOnPrimes_of_surjective {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Surjective f) : StrictOnPrimes f := by
  intro p q _ _ hlt
  exact lt_of_le_of_ne (Ideal.comap_mono hlt.le)
    (fun h ↦ hlt.ne (Ideal.comap_injective_of_surjective f hf h))

theorem chart_strictOnPrimes (h : StrictOnPrimes (map (σ := τ) β.toRingHom)) :
    StrictOnPrimes (chart b β).toRingHom :=
  StrictOnPrimes.comp h (strictOnPrimes_of_surjective _ (iterEquiv b).surjective)

/-- Over an integral extension of the generic parameter field, each generic tuple of a
minimal component gives an isolated point in the *same* specialized polynomial system,
now in the hidden dimension (the ambient dimension minus the projection dimension).
Applied to the conjugate tuples of `NormField`, this requires no smoothness. -/
theorem genericChart_point_minimalPrime (F : Type*) [Field F] [Algebra (MvPolynomial ι K) F]
    [IsFractionRing (MvPolynomial ι K) F] [Algebra F Ω] [Algebra.IsIntegral F Ω]
    (hβ : β.toRingHom = (algebraMap F Ω).comp (algebraMap (MvPolynomial ι K) F))
    (x : σ → Ω) (hx : ∀ j, rowValue x (b (.inl j)) = β (X j))
    {I : Ideal (MvPolynomial σ K)}
    (hI : RingHom.ker (aeval x : MvPolynomial σ K →ₐ[K] Ω).toRingHom ∈ I.minimalPrimes) :
    vanishingIdeal Ω {fiberPoint b x} ∈ (I.map (chart b β).toRingHom).minimalPrimes := by
  apply StrictOnPrimes.mem_minimalPrimes_map (chart_strictOnPrimes b β ?_) inferInstance
  · rwa [comap_chart_point b β x hx]
  · rw [hβ]
    exact strictOnPrimes_polynomial_generic (nonZeroDivisors (MvPolynomial ι K))

/-- The canonical specialization of the base variables into a field over the rational base. -/
def rationalBaseMap {F G ι K : Type*} [Field K] [Field F] [Field G] [Algebra K F]
    [Algebra (MvPolynomial ι K) F] [IsScalarTower K (MvPolynomial ι K) F]
    [Algebra K G] [Algebra F G] [IsScalarTower K F G] : MvPolynomial ι K →ₐ[K] G :=
  (IsScalarTower.toAlgHom K F G).comp (IsScalarTower.toAlgHom K (MvPolynomial ι K) F)

@[simp] theorem rationalBaseMap_toRingHom {F G ι K : Type*} [Field K] [Field F] [Field G]
    [Algebra K F] [Algebra (MvPolynomial ι K) F] [IsScalarTower K (MvPolynomial ι K) F]
    [Algebra K G] [Algebra F G] [IsScalarTower K F G] :
    (rationalBaseMap (K := K) (F := F) (G := G) (ι := ι)).toRingHom =
      (algebraMap F G).comp (algebraMap (MvPolynomial ι K) F) := rfl

end Slice

end Erdos1083.GenericFiber
