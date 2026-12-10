import FormalConjecturesUtil

/-! Two independent endpoint fields for a generic one-dimensional slice. -/

noncomputable section
namespace Erdos101.GenericCurve
open Function Set MvPolynomial
variable {F E σ : Type*} [Field F] [Field E] [Algebra F E]

/-- The relative algebraic closures of two independently specialized parameter blocks
can have in common only elements algebraic over the original ground field. -/
theorem independent_endpoints {τ : Type*} {a : σ → E} {b : τ → E}
    (hab : AlgebraicIndependent F (Sum.elim b a)) {x : E}
    (ha : IsAlgebraic (IntermediateField.adjoin F (range a)) x)
    (hb : IsAlgebraic (IntermediateField.adjoin F (range b)) x) : IsAlgebraic F x := by
  by_contra h
  let A := IntermediateField.adjoin F (range a)
  let KA := (algebraicClosure A E).restrictScalars F
  have hbb : AlgebraicIndependent A b :=
    IntermediateField.algebraicIndependent_adjoin_iff.mpr (AlgebraicIndependent.sumElim_iff.mp hab).2
  have hxb : x ∈ KA := mem_algebraicClosure_iff.mpr ha
  have h0 : AlgebraicIndependent F (fun _ : Unit ↦ x) := algebraicIndependent_unique_type_iff.mpr h
  have hsum : AlgebraicIndependent F (Sum.elim b fun _ : Unit ↦ x) :=
    h0.sumElim_of_tower (S := KA) (by rintro _ ⟨i, rfl⟩; exact ⟨⟨x, hxb⟩, rfl⟩) hbb.algebraicClosure
  have hsum' : AlgebraicIndependent F (Sum.elim (fun _ : Unit ↦ x) b) :=
    (algebraicIndependent_equiv' (Equiv.sumComm _ _) (f := Sum.elim b fun _ : Unit ↦ x)
      (g := Sum.elim (fun _ : Unit ↦ x) b) (by funext i; cases i <;> rfl)).mpr hsum
  exact (algebraicIndependent_unique_type_iff.mp (AlgebraicIndependent.sumElim_iff.mp hsum').2)
    (IntermediateField.isAlgebraic_adjoin_iff.mp hb)

theorem specialization_root {p : Polynomial (MvPolynomial σ F)} (hp : p ≠ 0)
    {a : σ → E} (ha : AlgebraicIndependent F a) {c : E}
    (hh : p.eval₂ (MvPolynomial.aeval a).toRingHom c = 0) :
    IsAlgebraic (IntermediateField.adjoin F (range a)) c := by
  apply IntermediateField.isAlgebraic_adjoin_iff.mpr
  refine ⟨p.map ha.aevalEquiv.toRingHom, ?_, ?_⟩
  · simpa using (Polynomial.map_injective ha.aevalEquiv.toRingHom ha.aevalEquiv.injective).ne hp
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hh

/-- The affine parameter line joining `a` and `b`. -/
def interp (a b : σ → E) (i : σ) : Polynomial E :=
  Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i - a i)

@[simp] theorem eval_interp_zero (a b : σ → E) (i : σ) :
    (interp a b i).eval 0 = a i := by simp [interp]
@[simp] theorem eval_interp_one (a b : σ → E) (i : σ) :
    (interp a b i).eval 1 = b i := by simp [interp]


private theorem eval_same_relation (params : σ → Polynomial E)
    (p : Polynomial (MvPolynomial σ F)) {c : E}
    (h : p.eval₂ (MvPolynomial.aeval params).toRingHom (Polynomial.C c) = 0) (s : E) :
    p.eval₂ (MvPolynomial.aeval fun i ↦ (params i).eval s).toRingHom c = 0 := by
  let ψ := Polynomial.evalRingHom s
  have t := congrArg ψ h
  rw [Polynomial.hom_eval₂, map_zero] at t
  have eqc : ψ (Polynomial.C c) = c := by simp [ψ]
  rw [eqc] at t
  convert t using 2
  ext x <;> simp [ψ]

/-- A constant root of a nonzero parameter polynomial after generic interpolation of its
parameter coefficients must be algebraic over the ground field. -/
theorem interp_only_algebraic_constants {p : Polynomial (MvPolynomial σ F)} (hp : p ≠ 0)
    {a b : σ → E} (hab : AlgebraicIndependent F (Sum.elim b a)) {c : E}
    (h : p.eval₂ (MvPolynomial.aeval (interp a b)).toRingHom (Polynomial.C c) = 0) :
    IsAlgebraic F c := by
  have h₁ : AlgebraicIndependent F a := hab.comp Sum.inr Sum.inr_injective
  have h₂ : AlgebraicIndependent F b := hab.comp Sum.inl Sum.inl_injective
  exact independent_endpoints hab
    (specialization_root hp h₁ (by simpa only [eval_interp_zero] using eval_same_relation _ p h 0))
    (specialization_root hp h₂ (by simpa only [eval_interp_one] using eval_same_relation _ p h 1))

variable {L : Type*} [Field L]
/-- The same argument in any function field admitting the polynomial parameter line. -/
theorem functionField_constant {p : Polynomial (MvPolynomial σ F)} (hp : p ≠ 0)
    {a b : σ → E} (hab : AlgebraicIndependent F (Sum.elim b a)) {c : E}
    (μ : Polynomial E →+* L) (hinj : Injective μ)
    (h : p.eval₂ (μ.comp (MvPolynomial.aeval (interp a b)).toRingHom)
        (μ (Polynomial.C c)) = 0) : IsAlgebraic F c := by
  apply interp_only_algebraic_constants hp hab
  apply hinj
  rwa [Polynomial.hom_eval₂, map_zero]


private lemma independent_interp {a b : σ → E} (ha : AlgebraicIndependent F a) :
    AlgebraicIndependent F (interp a b) := by
  let ψ : Polynomial E →ₐ[F] E := (Polynomial.aeval (R := E) (0:E)).restrictScalars F
  apply AlgebraicIndependent.of_comp ψ
  convert ha using 1
  funext i
  change Polynomial.aeval (0:E) _ = _
  simp [interp]

/-- Embed any algebraic extension of a purely transcendental presentation into an
algebraically closed overfield of the generic line, with no newly constant transcendental
elements. The base parameters are presented by `MvPolynomial σ F`; algebraicity over its
fraction field is equivalent to algebraicity over that ring (by clearing denominators). -/
theorem exists_embedding {K : Type*} [Field K] [Algebra F K] [Algebra (MvPolynomial σ F) K]
    [IsScalarTower F (MvPolynomial σ F) K] [Module.IsTorsionFree (MvPolynomial σ F) K]
    [Algebra.IsAlgebraic (MvPolynomial σ F) K] [Algebra F L] [IsAlgClosed L]
    {a b : σ → E} (hab : AlgebraicIndependent F (Sum.elim b a))
    (μ : Polynomial E →ₐ[F] L) (hμ : Injective μ) :
    ∃ φ : K →ₐ[F] L, (∀ q : MvPolynomial σ F, φ (algebraMap _ K q) = μ (aeval (interp a b) q)) ∧
      ∀ (x : K) (c : E), φ x = μ (Polynomial.C c) → IsAlgebraic F x := by
  let ψ := μ.comp (MvPolynomial.aeval (R := F) (interp a b))
  let : Algebra (MvPolynomial σ F) L := ψ.toRingHom.toAlgebra
  let : IsScalarTower F (MvPolynomial σ F) L := IsScalarTower.of_algebraMap_eq fun x ↦
    (ψ.commutes x).symm
  have hI : AlgebraicIndependent F a := hab.comp Sum.inr Sum.inr_injective
  have hψ : Injective ψ := hμ.comp (algebraicIndependent_iff_injective_aeval.mp (independent_interp hI))
  let : Module.IsTorsionFree (MvPolynomial σ F) L :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hψ
  let φ0 : K →ₐ[MvPolynomial σ F] L := IsAlgClosed.lift
  let φ := φ0.restrictScalars F
  refine ⟨φ, fun q ↦ φ0.commutes q, ?_⟩
  intro x c heq
  obtain ⟨p, hp, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := MvPolynomial σ F) x
  have hrel : p.eval₂ (algebraMap (MvPolynomial σ F) L) (φ0 x) = 0 := by
    rw [← Polynomial.aeval_def, Polynomial.aeval_algHom_apply φ0 x, hpx, map_zero]
  change p.eval₂ (μ.toRingHom.comp (aeval (interp a b)).toRingHom) (φ x) = 0 at hrel
  rw [heq] at hrel
  have hc := functionField_constant hp hab μ.toRingHom hμ hrel
  apply (isAlgebraic_algHom_iff φ φ.injective).mp
  rw [heq]
  exact hc.algHom (μ.comp (IsScalarTower.toAlgHom F E (Polynomial E)))


/-- If the source is finitely generated, the generic embedding actually lands in a
*single finite extension* of the rational-function field rather than requiring all of its
algebraic closure. Here `T` can be chosen to be `RatFunc E`. -/
theorem finite_capture {K T : Type*} [Field K] [Field T] [Algebra F K]
    [Algebra F T] [Algebra T L] [Algebra F L] [IsScalarTower F T L]
    [Algebra.IsAlgebraic T L] [Algebra.EssFiniteType F K] (φ : K →ₐ[F] L) :
    ∃ S : IntermediateField T L, FiniteDimensional T S ∧ ∀ x : K, φ x ∈ S := by
  classical
  obtain ⟨u, hu⟩ := IntermediateField.fg_top F K
  let S := IntermediateField.adjoin T (φ '' (u : Set K))
  have hfin : Finite (φ '' (u : Set K)) := (u.finite_toSet.image φ).to_subtype
  refine ⟨S, IntermediateField.finiteDimensional_adjoin fun x hx ↦
    (Algebra.IsAlgebraic.isAlgebraic (R := T) x).isIntegral, ?_⟩
  have hle : IntermediateField.adjoin F (u : Set K) ≤ (S.restrictScalars F).comap φ :=
    IntermediateField.adjoin_le_iff.mpr fun x hx ↦
      IntermediateField.subset_adjoin T _ ⟨x, hx, rfl⟩
  rw [hu] at hle
  intro x
  exact hle (IntermediateField.mem_top : x ∈ (⊤ : IntermediateField F K))

private theorem exists_countable_independent (ι : Type*) [Countable ι] :
    ∃ p : ι → ℂ, AlgebraicIndependent ℚ p := by
  classical
  obtain ⟨S, hS⟩ := exists_isTranscendenceBasis ℚ ℂ
  have hInf : Infinite S := by
    by_contra! hfin
    let _ : Finite S := hfin
    let A := Algebra.adjoin ℚ (range ((↑) : S → ℂ))
    let _ : Algebra.IsAlgebraic A ℂ := hS.isAlgebraic
    let _ : Countable (MvPolynomial S ℚ) := Cardinal.mk_le_aleph0_iff.mp
      (MvPolynomial.cardinalMk_le_max.trans (sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
    let _ : Countable A := Countable.of_equiv _ hS.1.aevalEquiv.toEquiv
    let _ : Uncountable ℂ := Complex.ofReal_injective.uncountable
    exact (not_countable (α := ℂ)) (Cardinal.mk_le_aleph0_iff.mp
      ((Algebra.IsAlgebraic.cardinalMk_le_max A ℂ).trans (sup_le Cardinal.mk_le_aleph0 le_rfl)))
  obtain ⟨i, hi⟩ := Countable.exists_injective_nat ι
  exact ⟨_, hS.1.comp ((Infinite.natEmbedding S) ∘ i) ((Infinite.natEmbedding S).injective.comp hi)⟩

/-- A finitely generated characteristic-zero field embeds into a finite extension of
`ℂ(t)` so that *every* transcendental element of the source remains nonconstant.
The one finite extension may be used simultaneously for any list of gain functions. -/
theorem embeds_in_complex_curve (K : Type) [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K] :
    ∃ (S : IntermediateField (RatFunc ℂ) (AlgebraicClosure (RatFunc ℂ)))
      (φ : K →ₐ[ℚ] AlgebraicClosure (RatFunc ℂ)), FiniteDimensional (RatFunc ℂ) S ∧
        (∀ x : K, φ x ∈ S) ∧ ∀ (x : K) (c : ℂ), φ x = algebraMap ℂ _ c → IsAlgebraic ℚ x := by
  classical
  obtain ⟨u, hu⟩ := IntermediateField.fg_top ℚ K
  have hcard := IntermediateField.cardinalMk_adjoin_le ℚ (u : Set K)
  rw [hu] at hcard
  let _ : Countable (⊤ : IntermediateField ℚ K) := Cardinal.mk_le_aleph0_iff.mp
    (hcard.trans (sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  let _ : Countable K := Countable.of_equiv (⊤ : IntermediateField ℚ K) (IntermediateField.topEquiv (F := ℚ) (E := K)).toEquiv
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ K
  obtain ⟨p, hp⟩ := exists_countable_independent (s ⊕ s)
  let a := p ∘ Sum.inr
  let b := p ∘ Sum.inl
  have hab : AlgebraicIndependent ℚ (Sum.elim b a) := by
    convert hp using 1; funext i; cases i <;> rfl
  let τ : MvPolynomial s ℚ →ₐ[ℚ] K := MvPolynomial.aeval ((↑) : s → K)
  let _ : Algebra (MvPolynomial s ℚ) K := τ.toRingHom.toAlgebra
  let _ : IsScalarTower ℚ (MvPolynomial s ℚ) K := IsScalarTower.of_algebraMap_eq fun q ↦ (τ.commutes q).symm
  let _ : Module.IsTorsionFree (MvPolynomial s ℚ) K := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (algebraicIndependent_iff_injective_aeval.mp hs.1)
  let _ : Algebra.IsAlgebraic (Algebra.adjoin ℚ (range ((↑) : s → K))) K := hs.isAlgebraic
  let _ : Algebra.IsAlgebraic (MvPolynomial s ℚ) K :=
    Algebra.IsAlgebraic.of_ringHom_of_comp_eq hs.1.aevalEquiv (RingHom.id K)
      hs.1.aevalEquiv.surjective injective_id rfl
  let _ : Algebra ℚ (RatFunc ℂ) := DivisionRing.toRatAlgebra
  let _ : Algebra ℚ (AlgebraicClosure (RatFunc ℂ)) := DivisionRing.toRatAlgebra
  let μ := ((algebraMap (RatFunc ℂ) (AlgebraicClosure (RatFunc ℂ))).comp
    (algebraMap (Polynomial ℂ) (RatFunc ℂ))).toRatAlgHom

  have hμ : Injective μ := (algebraMap (RatFunc ℂ) (AlgebraicClosure (RatFunc ℂ))).injective.comp (RatFunc.algebraMap_injective ℂ)
  obtain ⟨φ, -, hφ⟩ := exists_embedding (K := K) hab μ hμ
  obtain ⟨S, hS, hm⟩ := @finite_capture ℚ _ (AlgebraicClosure (RatFunc ℂ)) _ K (RatFunc ℂ)
    _ _ _ _ _ _ (@IsScalarTower.of_algebraMap_eq' ℚ (RatFunc ℂ) (AlgebraicClosure (RatFunc ℂ))
      _ _ _ _ _ _ <| Subsingleton.elim _ _) _ _ φ
  exact ⟨S, φ, hS, hm, fun x c h ↦ hφ x c (by
    rw [h, IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) (AlgebraicClosure (RatFunc ℂ)),
      IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (RatFunc ℂ)]; rfl)⟩

end Erdos101.GenericCurve
#print axioms Erdos101.GenericCurve.embeds_in_complex_curve
