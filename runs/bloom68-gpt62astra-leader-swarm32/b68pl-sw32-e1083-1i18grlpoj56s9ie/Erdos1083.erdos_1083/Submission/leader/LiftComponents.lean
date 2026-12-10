import Submission.AffineDegree

/-!
# Affine components under faithful integral maps with going down

The coordinate power maps used for weighted degree computations are a special case.
We do not require Galois theory, reduced fibers or smoothness to transfer the
hypersurface-cut estimate across such a morphism.
-/

namespace Erdos1083.Affine
open MvPolynomial Algebra Ideal

section IntegralComponents
variable {R T : Type*} [CommRing R] [CommRing T] [Algebra R T]

/-- Going down means that minimal components over an extended prime contract to the
prime one started with (even if its extension has nontrivial factorization). -/
theorem under_eq_of_mem_components [HasGoingDown R T] {p : Ideal R} [p.IsPrime]
    {Q : Ideal T} (hmin : Q ∈ (p.map (algebraMap R T)).minimalPrimes) : Q.under R = p := by
  have h : Q.IsPrime := hmin.isPrime
  have hle : p ≤ Q.under R := map_le_iff_le_comap.mp hmin.le
  obtain ⟨P,hPQ,hP,hPp⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := p) (q := Q.under R) Q hle
  have hQle : Q ≤ P := hmin.2 ⟨hP, map_le_iff_le_comap.mpr (P.over_def p).le⟩ hPQ
  rw [show Q = P from le_antisymm hQle hPQ]
  exact (P.over_def p).symm

/-- Minimal primes over the extension of a prime are precisely the primes lying over it. -/
theorem mem_components_map_iff [HasGoingDown R T] [Algebra.IsIntegral R T]
    {p : Ideal R} [p.IsPrime] (Q : Ideal T) :
    Q ∈ (p.map (algebraMap R T)).minimalPrimes ↔ Q.IsPrime ∧ Q.under R = p := by
  constructor
  · exact fun h => ⟨h.isPrime, under_eq_of_mem_components h⟩
  · rintro ⟨hQ,rfl⟩
    exact Ideal.IsIntegral.mem_minimalPrimes_map_under Q

/-- Every component above a child of `P` is a component of an ordinary hypersurface
cut on at least one component above `P`.  No multiplicities are asserted or needed. -/
theorem exists_component_above_parent [HasGoingDown R T] [Algebra.IsIntegral R T]
    {P Q : Ideal R} [P.IsPrime] {f : R} (hq : Q ∈ (P ⊔ Ideal.span {f}).minimalPrimes)
    (q' : Ideal T) (hq' : q' ∈ (Q.map (algebraMap R T)).minimalPrimes) :
    ∃ p' ∈ (P.map (algebraMap R T)).minimalPrimes,
      q' ∈ (p' ⊔ Ideal.span {algebraMap R T f}).minimalPrimes := by
  have hQ : Q.IsPrime := hq.isPrime
  have : q'.IsPrime := hq'.isPrime
  have hu := under_eq_of_mem_components hq'
  have hle : P ≤ Q := le_sup_left.trans hq.le
  have hft : f ∈ Q := (le_sup_right.trans hq.le : Ideal.span {f} ≤ Q)
    (Ideal.subset_span (Set.mem_singleton f))
  obtain ⟨p',hp',hpq⟩ := Ideal.exists_minimalPrimes_le ((Ideal.map_mono hle).trans hq'.le)
  refine ⟨p',hp',⟨⟨hq'.isPrime, sup_le hpq ((q'.span_singleton_le_iff_mem).2
    (show f ∈ q'.under R from hu.symm ▸ hft))⟩,?_⟩⟩
  intro j hj hjq
  have hJP : p' ≤ j := le_sup_left.trans hj.2
  have hfj : f ∈ j.under R := (le_sup_right.trans hj.2 : Ideal.span {algebraMap R T f} ≤ j)
    (Ideal.subset_span (Set.mem_singleton _))
  have hpJ : P ≤ j.under R := by
    rw [← under_eq_of_mem_components hp']; exact Ideal.comap_mono hJP
  have hqJ : Q ≤ j.under R := hq.2 ⟨hj.1.under R, sup_le hpJ ((j.under R).span_singleton_le_iff_mem.2 hfj)⟩
    ((Ideal.comap_mono hjq).trans hu.le)
  have := hj.1
  by_contra h
  exact ((Ideal.IsIntegral.comap_lt_comap (R := R) (hjq.lt_of_not_ge h)).not_ge) (hu.trans_le hqJ)

/-- Over corresponding primes an integral extension has the same transcendence dimension,
including when noether normalization would need different coordinates on each side. -/
theorem dim_under (k : Type*) [Field k] [Algebra k R] [Algebra k T] [IsScalarTower k R T]
    [Algebra.IsIntegral R T] (q : Ideal T) [q.IsPrime] : dim k (q.under R) = dim k q := by
  let p := q.under R
  have hi : Algebra.IsIntegral (R ⧸ p) (T ⧸ q) := Ideal.Quotient.algebra_isIntegral_of_liesOver q p
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis k (R ⧸ p)
  have hu := ht.algebraMap_comp (A := T ⧸ q)
  have h₁ := congrArg Cardinal.toNat ht.lift_cardinalMk_eq_trdeg
  have h₂ := congrArg Cardinal.toNat hu.lift_cardinalMk_eq_trdeg
  simp only [Cardinal.toNat_lift] at h₁ h₂
  exact h₁.symm.trans h₂

/-- Extension and primary decomposition commute at the level of minimal prime supports. -/
theorem mem_components_extended_iff [HasGoingDown R T] [Algebra.IsIntegral R T]
    (H : Ideal R) (Q : Ideal T) :
    Q ∈ (H.map (algebraMap R T)).minimalPrimes ↔ Q.IsPrime ∧ Q.under R ∈ H.minimalPrimes := by
  constructor
  · intro h
    have := h.isPrime
    refine ⟨h.isPrime, ⟨⟨inferInstance, map_le_iff_le_comap.mp h.le⟩,?_⟩⟩
    intro p hp hpq
    have := hp.1
    obtain ⟨P,hPQ,hP,hPp⟩ := Ideal.exists_ideal_le_liesOver_of_le (q := Q.under R) Q hpq
    have heq : Q = P := le_antisymm (h.2 ⟨hP, map_le_iff_le_comap.mpr (hp.2.trans_eq (P.over_def p))⟩ hPQ) hPQ
    exact heq ▸ (P.over_def p).ge
  · rintro ⟨hQ,hmin⟩
    refine ⟨⟨hQ, map_le_iff_le_comap.mpr hmin.le⟩,?_⟩
    intro P hP hPQ
    have := hP.1
    have hu := hmin.2 ⟨hP.1.under R, map_le_iff_le_comap.mp hP.2⟩ (Ideal.comap_mono hPQ)
    by_contra hh
    exact (Ideal.IsIntegral.comap_lt_comap (R := R) (hPQ.lt_of_not_ge hh)).not_ge hu

section Weight
variable [IsNoetherianRing T]
/-- Aggregate a component weight on the domain of a finite map to a weight of a
locus downstairs, counting each of its inverse-image components once. -/
noncomputable def liftWeight (φ : R →+* T) (weight : Ideal T → ℕ) (P : Ideal R) : ℕ :=
  ∑ p ∈ components (P.map φ), weight p

private theorem sum_union_image_le {ι τ : Type*} [DecidableEq τ] (s : Finset ι)
    (u : ι → Finset τ) (w : τ → ℕ) :
    ∑ x ∈ s.biUnion u, w x ≤ ∑ i ∈ s, ∑ x ∈ u i, w x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have h := Finset.sum_union_inter (s₁ := u i) (s₂ := s.biUnion u) (f := w)
    omega

/-- A one-step cut bound on the component weights upstairs implies the corresponding
one-step bound on the accumulated weights downstairs. -/
theorem liftWeight_section [HasGoingDown R T] [Algebra.IsIntegral R T] (w : Ideal T → ℕ)
    (P : Ideal R) [P.IsPrime] (f : R) (J : Finset (Ideal R)) (c : ℕ)
    (hJ : ∀ Q ∈ J, Q ∈ (P ⊔ Ideal.span {f}).minimalPrimes)
    (hcut : ∀ p ∈ components (P.map (algebraMap R T)),
      ∑ q ∈ components (p ⊔ Ideal.span {algebraMap R T f}), w q ≤ c * w p) :
    ∑ Q ∈ J, liftWeight (algebraMap R T) w Q ≤ c * liftWeight (algebraMap R T) w P := by
  classical
  let M (p : Ideal R) := components (p.map (algebraMap R T))
  let E (p : Ideal T) := components (p ⊔ Ideal.span {algebraMap R T f})
  have hd : (↑J : Set (Ideal R)).PairwiseDisjoint M := by
    intro Q hQ V hV hne
    have := (hJ _ hQ).isPrime
    have := (hJ _ hV).isPrime
    refine Finset.disjoint_left.mpr fun q hq hv => ?_
    exact hne ((under_eq_of_mem_components (mem_components.mp hq)).symm.trans
      (under_eq_of_mem_components (mem_components.mp hv)))
  have hsub : J.biUnion M ⊆ (M P).biUnion E := by
    intro q hq
    obtain ⟨Q,hQ,hq⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨p,hp,hpq⟩ := exists_component_above_parent (hJ Q hQ) q (mem_components.mp hq)
    exact Finset.mem_biUnion.mpr ⟨p,mem_components.mpr hp,mem_components.mpr hpq⟩
  calc
    ∑ Q ∈ J, liftWeight (algebraMap R T) w Q = ∑ q ∈ J.biUnion M, w q := (Finset.sum_biUnion hd).symm
    _ ≤ ∑ q ∈ (M P).biUnion E, w q := Finset.sum_le_sum_of_subset hsub
    _ ≤ ∑ p ∈ M P, ∑ q ∈ E p, w q := sum_union_image_le _ _ _
    _ ≤ ∑ p ∈ M P, c*w p := Finset.sum_le_sum hcut
    _ = _ := (Finset.mul_sum ..).symm

end Weight
end IntegralComponents

/-- Total embedding degree in a coordinate-power (or any other integral, faithful)
cover is submultiplicative under hypersurface cuts of the appropriate lifted degree. -/
theorem lifted_degree_section {k σ τ : Type*} [Field k] [Fintype τ]
    (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k) (hi : Function.Injective φ) (hint : φ.IsIntegral)
    (P : Ideal (MvPolynomial σ k)) [P.IsPrime] (f : MvPolynomial σ k) (hf : f ∉ P)
    (J : Finset (Ideal (MvPolynomial σ k)))
    (hJ : ∀ Q ∈ J, Q ∈ (P ⊔ Ideal.span {f}).minimalPrimes)
    (hw : ∀ (p : Ideal (MvPolynomial τ k)), p.IsPrime → ∃ b, HasDegree p b) :
    ∑ Q ∈ J, liftWeight φ.toRingHom degree Q ≤ (φ f).totalDegree * liftWeight φ.toRingHom degree P := by
  let R := MvPolynomial σ k
  let T := MvPolynomial τ k
  let : Algebra R T := φ.toRingHom.toAlgebra
  have hint' : Algebra.IsIntegral R T := ⟨hint⟩
  have hfaith : FaithfulSMul R T := (faithfulSMul_iff_algebraMap_injective R T).mpr hi
  apply liftWeight_section (R := R) (T := T) degree P f J _ hJ
  intro p hp
  have hmin := mem_components.mp hp
  have := hmin.isPrime
  have hu := under_eq_of_mem_components hmin
  have hf' : algebraMap R T f ∉ p := fun h => hf (hu ▸ (show f ∈ p.under R from h))
  exact sum_degree_components p _ hf' _ (fun Q hQ => mem_components.mp hQ)
    (hw p hmin.isPrime) (fun Q hQ => hw Q (mem_components.mp hQ).isPrime)

/-- Polynomial pullback along arbitrary coordinatewise positive powers followed by
translations is injective and integral. This statement does not choose a nonstandard
self-algebra instance globally. -/
theorem kummer_properties {k σ : Type*} [Field k] [IsAlgClosed k]
    (φ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k) (w : σ → ℕ) (c : σ → k) (hw : ∀ i, 0 < w i)
    (hφ : ∀ i, φ (X i) = (X i)^(w i) + C (c i)) : Function.Injective φ ∧ φ.IsIntegral := by
  constructor
  · intro f g h
    apply MvPolynomial.funext
    intro x
    choose z hz using fun i => IsAlgClosed.exists_pow_nat_eq (x i-c i) (hw i)
    have he : (aeval z).comp φ = aeval x := by ext i; simp [hφ, hz]
    exact (DFunLike.congr_fun he f).symm.trans ((congrArg (aeval z) h).trans (DFunLike.congr_fun he g))
  · let R := MvPolynomial σ k
    let : Algebra R R := φ.toRingHom.toAlgebra
    have hC (z : k) : IsIntegral R (C (σ:=σ) z) := by
      rw [← show φ (C z) = (C z : R) from φ.commutes z]
      exact isIntegral_algebraMap (x := (C z : R))
    have hx (i : σ) : IsIntegral R (X (R:=k) i) := by
      apply IsIntegral.of_pow (hw i)
      rw [show (X i : R) ^ w i = φ (X i) - C (c i) by rw [hφ]; ring]
      exact (isIntegral_algebraMap (R := R) (A := R) (x := X i)).sub (hC _)
    apply (@algebraMap_isIntegral_iff R R _ _ _).mpr
    refine ⟨fun p => ?_⟩
    induction p using MvPolynomial.induction_on with
    | C a => exact hC a
    | add p q hp hq => exact hp.add hq
    | mul_X p i hp => exact hp.mul (hx i)

end Erdos1083.Affine

#print axioms Erdos1083.Affine.lifted_degree_section
#print axioms Erdos1083.Affine.kummer_properties
