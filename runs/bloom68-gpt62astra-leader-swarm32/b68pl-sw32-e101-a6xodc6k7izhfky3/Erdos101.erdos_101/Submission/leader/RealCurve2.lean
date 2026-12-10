import Submission.GenericCurve2

/-! A fixed real field inside a real one-variable function field, with no new constants. -/
noncomputable section
namespace Erdos101.RealCurve
open Function Set MvPolynomial
open Erdos101.GenericCurve

section Skew
variable {ι F E : Type*} [Field F] [Field E] [Algebra F E]
variable {A : Type*}
private abbrev J (ι : Type*) := (Unit ⊕ ι) ⊕ ι
private def skew [CommRing A] (z : J ι → A) : J ι → A
  | .inl (.inl u) => z (.inl (.inl u))
  | .inl (.inr i) => z (.inr i) - z (.inl (.inl ())) * z (.inl (.inr i)) + z (.inl (.inr i))
  | .inr i => z (.inr i) - z (.inl (.inl ())) * z (.inl (.inr i))
private def unskew [CommRing A] (w : J ι → A) : J ι → A
  | .inl (.inl u) => w (.inl (.inl u))
  | .inl (.inr i) => w (.inl (.inr i)) - w (.inr i)
  | .inr i => w (.inr i) + w (.inl (.inl ())) * (w (.inl (.inr i)) - w (.inr i))
private theorem independent_skew (z : J ι → E) (hz : AlgebraicIndependent F z) :
    AlgebraicIndependent F (skew z) := by
  let f := MvPolynomial.aeval (R := F) (skew (X : J ι → MvPolynomial (J ι) F))
  let g := MvPolynomial.aeval (R := F) (unskew (X : J ι → MvPolynomial (J ι) F))
  have hf : Injective f := by
    have hg : g.comp f = AlgHom.id F _ := by
      ext i : 1
      rcases i with (u|i)|i <;> simp [f, g, skew, unskew]
    apply LeftInverse.injective (g := g)
    intro p
    exact AlgHom.congr_fun hg p
  have hcomp : (MvPolynomial.aeval z).comp f = MvPolynomial.aeval (skew z) := by
    ext i : 1
    rcases i with (u|i)|i <;> simp [f, skew]
  rw [algebraicIndependent_iff_injective_aeval, ← hcomp]
  exact (algebraicIndependent_iff_injective_aeval.mp hz).comp hf

private theorem exists_endpoints {K : Type} [Field K] [Algebra ℚ K] [Algebra K ℝ]
    [IsScalarTower ℚ K ℝ] {ι : Type} {x : ι → K} (hx : AlgebraicIndependent ℚ x)
    {v : Unit ⊕ ι → ℝ} (hv : AlgebraicIndependent K v) :
    ∃ (A B : ι → ℝ) (t : ℝ),
      AlgebraicIndependent ℚ (Sum.elim (fun _:Unit ↦ t) (Sum.elim B A)) ∧
        ∀ i, algebraMap K ℝ (x i) = A i + t * (B i - A i) := by
  let x' := algebraMap K ℝ ∘ x
  let z := Sum.elim v x'
  have hz : AlgebraicIndependent ℚ z := hx.sumElim_comp hv
  let w := skew z
  let a := w ∘ Sum.inr
  let b := fun i ↦ w (.inl (.inr i))
  let t := w (.inl (.inl ()))
  refine ⟨a, b, t, ?_, ?_⟩
  · apply (algebraicIndependent_equiv' (Equiv.sumAssoc Unit ι ι).symm (f := w)
      (g := Sum.elim (fun _ : Unit ↦ t) (Sum.elim b a)) ?_).mpr (independent_skew z hz)
    funext i; rcases i with (⟨⟩ | (i|i)) <;> rfl
  · intro i
    dsimp [a, b, t, w, skew, z, x']
    ring
end Skew

private theorem countable_finiteType (K : Type) [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K] : Countable K := by
  obtain ⟨u, hu⟩ := IntermediateField.fg_top ℚ K
  have hcard := IntermediateField.cardinalMk_adjoin_le ℚ (u : Set K)
  rw [hu] at hcard
  let _ : Countable (⊤ : IntermediateField ℚ K) := Cardinal.mk_le_aleph0_iff.mp
    (hcard.trans (sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  exact Countable.of_equiv _ (IntermediateField.topEquiv (F := ℚ) (E := K)).toEquiv

private theorem exists_fresh (K : Type) [Field K] [Algebra K ℝ] [Countable K]
    (ι : Type) [Countable ι] : ∃ y : ι → ℝ, AlgebraicIndependent K y := by
  classical
  obtain ⟨S, hS⟩ := exists_isTranscendenceBasis K ℝ
  have hInf : Infinite S := by
    by_contra! hfin
    let _ : Finite S := hfin
    let A := Algebra.adjoin K (range ((↑) : S → ℝ))
    let _ : Algebra.IsAlgebraic A ℝ := hS.isAlgebraic
    let _ : Countable (MvPolynomial S K) := Cardinal.mk_le_aleph0_iff.mp
      (MvPolynomial.cardinalMk_le_max.trans (sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
    let _ : Countable A := Countable.of_equiv _ hS.1.aevalEquiv.toEquiv
    exact (not_countable (α := ℝ)) (Cardinal.mk_le_aleph0_iff.mp
      ((Algebra.IsAlgebraic.cardinalMk_le_max A ℝ).trans (sup_le Cardinal.mk_le_aleph0 le_rfl)))
  obtain ⟨i, hi⟩ := Countable.exists_injective_nat ι
  exact ⟨_, hS.1.comp ((Infinite.natEmbedding S) ∘ i) ((Infinite.natEmbedding S).injective.comp hi)⟩

private theorem relation {K ι : Type} [Field K] [CharZero K]
    {x : ι → K} (hx : IsTranscendenceBasis ℚ x) (φ : K →ₐ[ℚ] ℝ) (z : K) :
    ∃ p : Polynomial (MvPolynomial ι ℚ), p ≠ 0 ∧
      p.eval₂ (MvPolynomial.aeval (φ ∘ x)).toRingHom (φ z) = 0 := by
  let τ : MvPolynomial ι ℚ →ₐ[ℚ] K := MvPolynomial.aeval x
  let _ : Algebra (MvPolynomial ι ℚ) K := τ.toRingHom.toAlgebra
  let _ : Algebra.IsAlgebraic (Algebra.adjoin ℚ (range x)) K := hx.isAlgebraic
  let _ : Algebra.IsAlgebraic (MvPolynomial ι ℚ) K :=
    Algebra.IsAlgebraic.of_ringHom_of_comp_eq hx.1.aevalEquiv (RingHom.id K)
      hx.1.aevalEquiv.surjective injective_id rfl
  obtain ⟨p, hp, hz⟩ := Algebra.IsAlgebraic.isAlgebraic (R := MvPolynomial ι ℚ) z
  refine ⟨p, hp, ?_⟩
  have h := congrArg φ.toRingHom hz
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero] at h
  change p.eval₂ (φ.toRingHom.comp τ.toRingHom) (φ z) = 0 at h
  have hc : φ.comp τ = aeval (φ ∘ x) := MvPolynomial.comp_aeval _ _
  exact (congrArg (fun χ : MvPolynomial ι ℚ →ₐ[ℚ] ℝ => p.eval₂ χ.toRingHom (φ z)) hc).symm.trans h

private theorem no_new_constants {σ : Type} (k : IntermediateField ℚ ℝ)
    (a b : σ → k) (hab : AlgebraicIndependent ℚ (Sum.elim b a)) (t : ℝ) (ht : Transcendental k t)
    (x : σ → ℝ) (hx : ∀ i, x i = (a i : ℝ) + t * ((b i : ℝ) - (a i : ℝ)))
    {p : Polynomial (MvPolynomial σ ℚ)} (hp : p ≠ 0) {z : k}
    (h : p.eval₂ (MvPolynomial.aeval x).toRingHom (z : ℝ) = 0) : IsAlgebraic ℚ (z : ℝ) := by
  let μ := (Polynomial.aeval (R := k) t).toRingHom
  have hm : Injective μ := transcendental_iff_injective.mp ht
  have heq : MvPolynomial.aeval x = ((Polynomial.aeval (R := k) t).restrictScalars ℚ).comp (aeval (interp a b)) := by
    ext i : 1
    simp [hx i, interp]
  have hz : μ (Polynomial.C z) = (z : ℝ) := by simp [μ]
  have hz' := functionField_constant hp hab μ hm (c := z) (by
    rw [hz]
    rw [heq] at h
    exact h)
  exact IntermediateField.isAlgebraic_iff.mp hz'

private theorem algebraic_in_slice {σ : Type} {t : IntermediateField ℚ ℝ}
    {x : σ → ℝ} (hx : AlgebraicIndependent ℚ x) (hmem : ∀ i, x i ∈ t)
    {p : Polynomial (MvPolynomial σ ℚ)} (hp : p ≠ 0) {z : ℝ}
    (h : p.eval₂ (MvPolynomial.aeval x).toRingHom z = 0) : IsAlgebraic t z := by
  let y := fun i ↦ (⟨x i, hmem i⟩ : t)
  let ψ := MvPolynomial.aeval (R := ℚ) y
  have hI : AlgebraicIndependent ℚ y := AlgebraicIndependent.of_comp t.val hx
  have hψ : Injective ψ := algebraicIndependent_iff_injective_aeval.mp hI
  refine ⟨p.map ψ.toRingHom, (by simpa using (Polynomial.map_injective _ hψ).ne hp), ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hc : t.val.comp ψ = MvPolynomial.aeval x := comp_aeval _ _
  exact (congrArg (fun m : MvPolynomial σ ℚ →ₐ[ℚ] ℝ => p.eval₂ m.toRingHom z) hc).trans h

/-- Any finitely generated field **already embedded in `ℝ`** is contained in a finite
extension `S` of a rational-function subfield `k(t)` **all within `ℝ`**. The constants `k`
are relatively algebraically closed in `ℝ`, and contain no new transcendental elements
of `K`. Thus any matrix, projection or form with coefficients in `S` is itself real.
The rational function identification is `RatFunc.algEquivOfTranscendental t ht`. -/
theorem real_subfield_slice (K : IntermediateField ℚ ℝ) [Algebra.EssFiniteType ℚ K] :
    ∃ (k : IntermediateField ℚ ℝ) (t : ℝ) (S : IntermediateField (IntermediateField.adjoin k {t}) ℝ),
      Transcendental k t ∧ Countable k ∧ FiniteDimensional (IntermediateField.adjoin k {t}) S ∧
        (∀ z ∈ K, z ∈ S) ∧ (∀ z : ℝ, IsAlgebraic k z → z ∈ k) ∧
          (∀ z ∈ K, z ∈ k → IsAlgebraic ℚ z) := by
  classical
  let _ : Countable K := countable_finiteType K
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' ℚ K
  let _ : Finite ι := finite_of_isTranscendenceBasis hx
  obtain ⟨v, hv⟩ := exists_fresh K (Unit ⊕ ι)
  obtain ⟨a,b,t,hjoint,hm⟩ := exists_endpoints hx.1 hv
  let v' := Sum.elim b a
  have hab : AlgebraicIndependent ℚ v' := (AlgebraicIndependent.sumElim_iff.mp hjoint).1
  let A := IntermediateField.adjoin ℚ (range v')
  let k := (algebraicClosure A ℝ).restrictScalars ℚ
  have hcountA : Countable A := Cardinal.mk_le_aleph0_iff.mp ((IntermediateField.cardinalMk_adjoin_le _ _).trans (sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  have hcountk : Countable k := Cardinal.mk_le_aleph0_iff.mp
    ((Algebra.IsAlgebraic.cardinalMk_le_max A (algebraicClosure A ℝ)).trans (sup_le Cardinal.mk_le_aleph0 le_rfl))
  have hti : AlgebraicIndependent A (fun _ : Unit ↦ t) :=
    IntermediateField.algebraicIndependent_adjoin_iff.mpr (AlgebraicIndependent.sumElim_iff.mp hjoint).2
  have ht : Transcendental k t := algebraicIndependent_unique_type_iff.mp hti.algebraicClosure
  have hcl (z : ℝ) (hz : IsAlgebraic k z) : z ∈ k := by
    have h' : z ∈ algebraicClosure (algebraicClosure A ℝ) ℝ := mem_algebraicClosure_iff.mpr hz
    rw [algebraicClosure.algebraicClosure_eq_bot] at h'
    obtain ⟨w, rfl⟩ := IntermediateField.mem_bot.mp h'
    exact w.2
  have hv' (i) : v' i ∈ k := by
    have hi : v' i ∈ A := IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩
    exact (algebraicClosure A ℝ).algebraMap_mem (⟨_, hi⟩ : A)
  let a' := fun i ↦ (⟨a i, hv' (.inr i)⟩ : k)
  let b' := fun i ↦ (⟨b i, hv' (.inl i)⟩ : k)
  have hab' : AlgebraicIndependent ℚ (Sum.elim b' a') := by
    apply AlgebraicIndependent.of_comp k.val
    convert hab using 1; funext i; cases i <;> rfl
  let T := IntermediateField.adjoin k {t}
  have hmT (i) : (K.val (x i)) ∈ T := by
    rw [show K.val (x i) = a i + t * (b i - a i) from hm i]
    exact T.add_mem (T.algebraMap_mem (a' i)) (T.mul_mem (IntermediateField.mem_adjoin_simple_self k t)
      (T.sub_mem (T.algebraMap_mem (b' i)) (T.algebraMap_mem (a' i))))
  have haK (z : K) : IsAlgebraic T (z : ℝ) := by
    obtain ⟨p, hp, hr⟩ := relation hx K.val z
    exact algebraic_in_slice (t := T.restrictScalars ℚ) (hx.1.map' K.val.injective) hmT hp hr
  obtain ⟨u, hu⟩ := IntermediateField.fg_top ℚ K
  let S := IntermediateField.adjoin T (K.val '' (u : Set K))
  let _ : Finite (K.val '' (u : Set K)) := (u.finite_toSet.image _).to_subtype
  have hfinite : FiniteDimensional T S := IntermediateField.finiteDimensional_adjoin <| by
    rintro _ ⟨w, _, rfl⟩; exact (haK w).isIntegral
  refine ⟨k,t,S,ht,hcountk,hfinite, ?_, hcl, ?_⟩
  · have hle : IntermediateField.adjoin ℚ (u : Set K) ≤ (S.restrictScalars ℚ).comap K.val :=
      IntermediateField.adjoin_le_iff.mpr fun _ hw ↦ IntermediateField.subset_adjoin T _ ⟨_, hw, rfl⟩
    rw [hu] at hle
    intro z hz
    exact hle (IntermediateField.mem_top (x := (⟨z,hz⟩ : K)))
  · intro z hzK hzk
    obtain ⟨p, hp, hr⟩ := relation hx K.val (⟨z,hzK⟩ : K)
    exact no_new_constants k a' b' hab' t ht (K.val ∘ x) hm hp (z := ⟨z,hzk⟩) hr


private theorem odd_real_root {p : Polynomial ℝ} (hp : Odd p.natDegree) : ∃ r, p.IsRoot r := by
  by_contra! h
  have H0 (x : ℝ) (hx : p.IsRoot x) : x < 0 := False.elim (h x hx)
  have H1 (x : ℝ) (hx : p.IsRoot x) : 0 < x := False.elim (h x hx)
  have hpow : Int.negOnePow (p.natDegree : ℤ) = -1 := Int.negOnePow_odd _ (by exact_mod_cast hp)
  rcases le_total 0 p.leadingCoeff with hpos|hneg
  · have h0 := p.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg H0 hpos
    have h1 := p.zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg H1 hpos
    simp [hpow] at h1; linarith
  · have h0 := p.eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos H0 hneg
    have h1 := p.negOnePow_mul_eval_lt_zero_of_lt_roots_of_leadingCoeff_nonpos H1 hneg
    simp [hpow] at h1; linarith

private theorem realClosed_of_relative (k : IntermediateField ℚ ℝ)
    (hc : ∀ z : ℝ, IsAlgebraic k z → z ∈ k) : IsRealClosed k := by
  apply IsRealClosed.of_linearOrderedField
  · intro x hx
    have hy : (Real.sqrt (x : ℝ)) ^ 2 = x := Real.sq_sqrt (show 0 ≤ (x : ℝ) from hx)
    have ha : IsAlgebraic k (Real.sqrt (x : ℝ)) := IsAlgebraic.of_pow (n := 2) (by decide)
      (hy.symm ▸ isAlgebraic_algebraMap x)
    exact ⟨⟨_, hc _ ha⟩, Subtype.ext (by simpa [pow_two] using hy.symm)⟩
  · intro p hp
    obtain ⟨z, hz⟩ := odd_real_root (p := p.map (algebraMap k ℝ)) (by simpa using hp)
    have ha : IsAlgebraic k z := ⟨p, by rintro rfl; simp at hp, by simpa [Polynomial.aeval_def, Polynomial.IsRoot.def, Polynomial.eval_map] using hz⟩
    refine ⟨⟨z, hc _ ha⟩, ?_⟩
    apply (algebraMap k ℝ).injective
    rw [map_zero, ← Polynomial.eval₂_at_apply, Polynomial.eval₂_eq_eval_map]
    exact hz

open IntermediateField in
/-- Intrinsic one-parameter version: the penultimate assertion is exactly the
Tau Ceti predicate `IsFunctionField`. Thus no change of scalars or point-specialization
is required to use a one-parameter height theory in this model. -/
theorem real_function_field (K : IntermediateField ℚ ℝ) [Algebra.EssFiniteType ℚ K] :
    ∃ (k : IntermediateField ℚ ℝ) (F : IntermediateField k ℝ),
      Countable k ∧ IsRealClosed k ∧ IsIntegrallyClosedIn k F ∧ (∀ z ∈ K, z ∈ F) ∧
        (∃ t : F, Transcendental k t ∧ FiniteDimensional k⟮t⟯ F) ∧
          ∀ z ∈ K, z ∈ k → IsAlgebraic ℚ z := by
  obtain ⟨k,t,S,ht,hc,hfin,hm,hcl,hn⟩ := real_subfield_slice K
  let T := k⟮t⟯
  let F := S.restrictScalars k
  let tt : T := ⟨t, mem_adjoin_simple_self k t⟩
  let x : F := ⟨t, S.algebraMap_mem tt⟩
  have hxt : Transcendental k x := fun h ↦ ht (h.algHom F.val)
  let U := k⟮x⟯
  let _ : Algebra U F := U.toAlgebra
  have hu : U.map F.val = T := by simp only [U, T, adjoin_map, Set.image_singleton]; rfl
  let e := (U.equivMap F.val).trans (equivOfEq hu)
  have hf' : FiniteDimensional U F := by
    let _ : FiniteDimensional T S := hfin
    exact @Module.Finite.of_equiv_equiv T S U F _ _ _ _ _ U.toAlgebra
      e.symm.toRingEquiv (RingEquiv.refl _) (by
        ext u
        exact congrArg ((↑) : T → ℝ) (e.apply_symm_apply u)) hfin
  have hi : IsIntegrallyClosedIn k ℝ := isIntegrallyClosedIn_iff.mpr
    ⟨(algebraMap k ℝ).injective, fun {r} hr ↦ ⟨⟨r,hcl _ hr.isAlgebraic⟩,rfl⟩⟩
  exact ⟨k,F,hc,realClosed_of_relative k hcl,F.val.isIntegrallyClosedIn F.val.injective hi,hm,
    ⟨x,hxt,hf'⟩,hn⟩

end Erdos101.RealCurve
#print axioms Erdos101.RealCurve.real_function_field
