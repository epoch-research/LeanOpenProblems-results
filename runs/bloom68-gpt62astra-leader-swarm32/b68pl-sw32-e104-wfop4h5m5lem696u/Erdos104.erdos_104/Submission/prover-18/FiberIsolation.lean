import Submission.FiberSeparator

/-! # Isolation at a generic fiber after specializing transcendence-basis coordinates

Freezing some coordinates in a coefficient field can leave a nonreduced local scheme, but
an isolated component at the given algebraic point suffices. No smoothness of the original
system or of a hyperplane section is needed here.
-/

namespace Erdos104.FiberIsolation
open MvPolynomial Finset

variable {s R L : Type*} [CommRing R] [Field L]

private theorem eval_subst (φ : R →+* L) (y : s → L) (j : s) (p : Polynomial R) :
    eval₂Hom φ y ((Polynomial.aeval (X j : MvPolynomial s R)) p) =
      Polynomial.eval₂ φ (y j) p := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
  congr 1
  · ext; simp [algebraMap_eq]
  · simp

private theorem map_subst (φ : R →+* L) (j : s) (p : Polynomial R) :
    MvPolynomial.map φ ((Polynomial.aeval (X j : MvPolynomial s R)) p) =
      (Polynomial.aeval (X j : MvPolynomial s L)) (p.map φ) := by
  have hh : (algebraMap L (MvPolynomial s L)).comp φ =
      (MvPolynomial.map φ).comp (algebraMap R (MvPolynomial s R)) := (map_comp_C φ).symm
  simpa using Polynomial.map_aeval_eq_aeval_map hh p (X j : MvPolynomial s R)

variable [Fintype s]

/-- Algebraic-coordinate specialization. If the chosen prime component is minimal over the
input equations, and each coordinate has a nontrivial algebraic relation over the coefficient
image, the point stays isolated in the new fiber. Multiple roots are expressly allowed. -/
theorem minimalPrime_specialize (φ : R →+* L) (y : s → L) (I : Ideal (MvPolynomial s R))
    (hmin : I.IsMinimalPrime (RingHom.ker (eval₂Hom φ y)))
    (halg : ∀ j, ∃ p : Polynomial R, p.map φ ≠ 0 ∧ Polynomial.eval₂ φ (y j) p = 0) :
    (I.map (MvPolynomial.map φ)).IsMinimalPrime (RingHom.ker (eval y)) := by
  classical
  have hker : (RingHom.ker (eval y)).comap (MvPolynomial.map φ) =
      RingHom.ker (eval₂Hom φ y) := by
    ext p
    change (eval y) (MvPolynomial.map φ p) = 0 ↔ eval₂ φ y p = 0
    rw [eval₂_eq_eval_map]
  refine ⟨⟨RingHom.ker_isPrime _, Ideal.map_le_iff_le_comap.mpr (hker.symm ▸ hmin.le)⟩, ?_⟩
  intro q hq hqle
  have := hq.1
  have heq : RingHom.ker (eval₂Hom φ y) ≤ q.comap (MvPolynomial.map φ) := by
    apply hmin.2 ⟨Ideal.IsPrime.comap _, Ideal.map_le_iff_le_comap.mp hq.2⟩
    rw [← hker]
    exact Ideal.comap_mono hqle
  have hvar (j) : X j - C (y j) ∈ q := by
    obtain ⟨p,hp,hpy⟩ := halg j
    have hz : (Polynomial.aeval (X j : MvPolynomial s L)) (p.map φ) ∈ q := by
      rw [← map_subst]
      exact heq (RingHom.mem_ker.mpr ((eval_subst ..).trans hpy))
    obtain ⟨g, hg, hng⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hp (y j)
    rw [hg, map_mul, map_pow, map_sub, Polynomial.aeval_C, Polynomial.aeval_X] at hz
    apply hq.1.mem_of_pow_mem (p.map φ |>.rootMultiplicity (y j))
    apply (hq.1.mem_or_mem hz).resolve_right
    intro hmem
    have hy := RingHom.mem_ker.mp (hqle hmem)
    apply hng (Polynomial.dvd_iff_isRoot.mpr ?_)
    have hc : (eval y).comp C = RingHom.id L := by ext; simp
    change Polynomial.eval (y j) g = 0
    simpa only [Polynomial.aeval_def, Polynomial.hom_eval₂, algebraMap_eq, hc, eval_X,
      Polynomial.eval₂_id] using hy
  intro f hf
  obtain ⟨D,hD,_⟩ := FiberSeparator.exists_divided_row f y
  rw [RingHom.mem_ker.mp hf, map_zero, sub_zero] at hD
  rw [hD]
  exact q.sum_mem (fun j _ ↦ q.mul_mem_left _ (hvar j))

private theorem min_map_surj {A B T : Type*} [CommRing A] [CommRing B] [Field T]
    (f : A →+* B) (hf : Function.Surjective f) (g : B →+* T) (I : Ideal A)
    (h : I.IsMinimalPrime (RingHom.ker (g.comp f))) :
    (I.map f).IsMinimalPrime (RingHom.ker g) := by
  refine ⟨⟨RingHom.ker_isPrime _, Ideal.map_le_iff_le_comap.mpr h.le⟩, ?_⟩
  intro q hq hqp
  have := hq.1
  have hh : RingHom.ker (g.comp f) ≤ q.comap f := h.2
    ⟨Ideal.IsPrime.comap f, Ideal.map_le_iff_le_comap.mp hq.2⟩
    (show q.comap f ≤ RingHom.ker (g.comp f) from Ideal.comap_mono hqp)
  intro x hx
  obtain ⟨x, rfl⟩ := hf x
  exact hh (show x ∈ RingHom.ker (g.comp f) from hx)

section Split
variable {k K t : Type*} [Field k] [Field K] [Algebra k K]

/-- Evaluate the second summand of variables at constants before changing the coefficient field. -/
noncomputable def sectionMap (φ : K →+* L) (c : t → K) :
    MvPolynomial (s ⊕ t) k →+* MvPolynomial s L :=
  (MvPolynomial.map (φ.comp (aeval (R := k) c).toRingHom)).comp (sumRingEquiv k s t).toRingHom

omit [Fintype s] in
@[simp] theorem sectionMap_Xl (φ : K →+* L) (c : t → K) (j : s) :
    sectionMap (k := k) φ c (X (.inl j)) = X j := by
  simp [sectionMap, sumRingEquiv_X_inl]

omit [Fintype s] in
@[simp] theorem sectionMap_Xr (φ : K →+* L) (c : t → K) (j : t) :
    sectionMap (k := k) (s := s) φ c (X (.inr j)) = C (φ (c j)) := by
  simp [sectionMap, sumRingEquiv_X_inr]

omit [Fintype s] in
@[simp] theorem sectionMap_C (φ : K →+* L) (c : t → K) (a : k) :
    sectionMap (s := s) φ c (C a) = C (φ (algebraMap k K a)) := by
  simp [sectionMap, sumRingEquiv_C]

omit [Fintype s] in
private theorem sectionMap_eval (φ : K →+* L) (c : t → K) (y : s → K) :
    (eval (φ ∘ y)).comp (sectionMap (k := k) φ c) = φ.comp (aeval (R := k) (Sum.elim y c)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp
  · intro j; cases j <;> simp

omit [Fintype s] in
private theorem exists_annihilator (c : t → K) (hc : AlgebraicIndependent k c) (y : K)
    (h : IsAlgebraic (Algebra.adjoin k (Set.range c)) y) (φ : K →+* L) :
    ∃ p : Polynomial (MvPolynomial t k),
      p.map (φ.comp (aeval (R := k) c).toRingHom) ≠ 0 ∧ Polynomial.eval₂ (φ.comp (aeval (R := k) c).toRingHom) (φ y) p = 0 := by
  obtain ⟨p, hp, he⟩ := h
  let e := hc.aevalEquiv.symm.toRingEquiv.toRingHom
  have hm : ((aeval (R := k) c).toRingHom).comp e = algebraMap (Algebra.adjoin k (Set.range c)) K := by
    ext x
    change MvPolynomial.aeval c (hc.aevalEquiv.symm x) = _
    rw [← hc.algebraMap_aevalEquiv, AlgEquiv.apply_symm_apply]
  refine ⟨p.map e, ?_, ?_⟩
  · rw [Polynomial.map_map, RingHom.comp_assoc, hm]
    exact (Polynomial.map_ne_zero_iff (f := φ.comp (algebraMap (Algebra.adjoin k (Set.range c)) K))
      (φ.injective.comp Subtype.val_injective)).mpr hp
  · rw [Polynomial.eval₂_map, RingHom.comp_assoc, hm, ← Polynomial.hom_eval₂]
    simp only [← Polynomial.aeval_def, he, map_zero]

/-- At a component with generic point `(y,c)`, freeze `c` and allow *any* extension `φ`
of the ambient field. If the remaining coordinates are algebraic over `k[c]`, the extended
fiber is isolated at `φ ∘ y`. The ideal need not be radical. -/
theorem minimalPrime_fiber (φ : K →+* L) (c : t → K) (hc : AlgebraicIndependent k c) (y : s → K)
    (hy : ∀ j, IsAlgebraic (Algebra.adjoin k (Set.range c)) (y j))
    (I : Ideal (MvPolynomial (s ⊕ t) k))
    (hmin : I.IsMinimalPrime (RingHom.ker (aeval (Sum.elim y c)))) :
    (I.map (sectionMap φ c)).IsMinimalPrime (RingHom.ker (eval (φ ∘ y))) := by
  let e := sumRingEquiv k s t
  let g := eval₂Hom (φ.comp (aeval (R := k) c).toRingHom) (φ ∘ y)
  have hh : RingHom.ker (g.comp e.toRingHom) = RingHom.ker (aeval (Sum.elim y c)) := by
    ext p
    have h := RingHom.congr_fun (sectionMap_eval φ c y (k := k)) p
    change (eval (φ ∘ y)) (MvPolynomial.map _ (e p)) = _ at h
    change (eval₂ (φ.comp (aeval (R := k) c).toRingHom) (φ ∘ y) (e p)) = 0 ↔ _
    rw [eval₂_eq_eval_map, h]
    change φ (aeval (Sum.elim y c) p) = 0 ↔ (aeval (Sum.elim y c) p = 0)
    exact map_eq_zero φ
  have H := min_map_surj e.toRingHom e.surjective g I (hh.symm ▸ hmin)
  simpa only [sectionMap, Ideal.map_map] using
    minimalPrime_specialize _ _ _ H (fun j ↦ exists_annihilator c hc (y j) (hy j) φ)

/-- Special case for a transcendence basis of the old function field. -/
theorem minimalPrime_of_basis (φ : K →+* L) (c : t → K) (hc : IsTranscendenceBasis k c)
    (y : s → K) (I : Ideal (MvPolynomial (s ⊕ t) k))
    (hmin : I.IsMinimalPrime (RingHom.ker (aeval (Sum.elim y c)))) :
    (I.map (sectionMap φ c)).IsMinimalPrime (RingHom.ker (eval (φ ∘ y))) :=
  minimalPrime_fiber φ c hc.1 y (fun j ↦ hc.isAlgebraic.isAlgebraic (y j)) I hmin

omit [Fintype s] in
/-- Freezing variables does not increase any surviving coordinate degree, including for
nonreduced equations or after cancellations of coefficients on specialization. -/
theorem sectionMap_degree (φ : K →+* L) (c : t → K) (l : s) (p : MvPolynomial (s ⊕ t) k) :
    degreeOf l (sectionMap φ c p) ≤ degreeOf (.inl l) p := by
  classical
  let f := sectionMap (s := s) (k := k) φ c
  let G (p : MvPolynomial (s ⊕ t) k) := degreeOf l (f p) ≤ degreeOf (.inl l) p
  have step (p : MvPolynomial (s ⊕ t) k) (j : s ⊕ t) (hp : G p) : G (p * X j) := by
    change degreeOf l (f p) ≤ degreeOf (.inl l) p at hp
    change degreeOf l (f (p * X j)) ≤ _
    rw [map_mul]
    rcases j with j | j
    · change degreeOf l (f p * sectionMap (k := k) φ c (X (.inl j))) ≤ _
      rw [sectionMap_Xl]
      by_cases hl : l = j
      · subst j
        by_cases h : p = 0
        · simp [h]
        rw [(degreeOf_mul_X_eq_degreeOf_add_one_iff _ _).mpr h]
        exact (degreeOf_mul_X_self ..).trans (Nat.succ_le_succ hp)
      · simpa only [degreeOf_mul_X_of_ne _ hl,
          degreeOf_mul_X_of_ne _ (fun e ↦ hl (Sum.inl.inj e))] using hp
    · change degreeOf l (f p * sectionMap (k := k) φ c (X (.inr j))) ≤ _
      rw [sectionMap_Xr, degreeOf_mul_X_of_ne _ Sum.inl_ne_inr]
      exact (degreeOf_mul_C_le ..).trans hp
  have hm (d : (s ⊕ t) →₀ ℕ) (a : k) : G (monomial d a) :=
    induction_on_monomial (fun a ↦ by change degreeOf l (sectionMap φ c (C a)) ≤ _; simp)
      step d a
  change degreeOf l (f p) ≤ _
  conv_lhs => rw [as_sum p, map_sum]
  apply (degreeOf_sum_le ..).trans
  apply Finset.sup_le
  intro d hd
  refine (hm d (coeff d p)).trans ?_
  rw [degreeOf_monomial_eq _ _ (mem_support_iff.mp hd)]
  exact monomial_le_degreeOf _ hd

omit [Fintype s] in
/-- A specialization can be presented over a smaller field whenever just the frozen
coordinates and the ground coefficients descend there. -/
theorem sectionMap_descend {F : Type*} [Field F] [Algebra k F] (η : F →+* L) (u : t → F)
    (φ : K →+* L) (c : t → K) (hc : ∀ j, η (u j) = φ (c j))
    (hk : η.comp (algebraMap k F) = φ.comp (algebraMap k K)) :
    (MvPolynomial.map (σ := s) η).comp (sectionMap (k := k) (RingHom.id F) u) = sectionMap φ c := by
  apply MvPolynomial.ringHom_ext
  · intro a
    have ha := RingHom.congr_fun hk a
    simpa using congrArg (C (σ := s)) ha
  · rintro (j|j) <;> simp [hc]

end Split

/-- A common exponent suffices to put every coordinate power into the localized ideal.
The multipliers are ordinary polynomials and are nonzero on the fiber point. -/
theorem uniform_local_power (y : s → L) (J : Ideal (MvPolynomial s L))
    (h : J.IsMinimalPrime (RingHom.ker (eval y))) :
    ∃ N : ℕ, 0 < N ∧ ∀ j : s, ∃ d : MvPolynomial s L,
      eval y d ≠ 0 ∧ d * (X j - C (y j)) ^ N ∈ J := by
  classical
  let A := MvPolynomial s L
  let q : Ideal A := RingHom.ker (eval y)
  have : q.IsPrime := h.isPrime
  let S := Localization.AtPrime q
  let f := algebraMap A S
  have hv (j : s) : f (X j - C (y j)) ∈ (J.map f).radical := by
    rw [IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes S q J h]
    apply Ideal.mem_map_of_mem
    change eval y (X j - C (y j)) = 0
    simp
  choose n hn using hv
  let N := univ.sup n + 1
  refine ⟨N, by dsimp [N]; omega, fun j ↦ ?_⟩
  have hj : n j ≤ N := Nat.le_add_right_of_le (Finset.le_sup (mem_univ j))
  have hN : f ((X j - C (y j)) ^ N) ∈ J.map f := by
    rw [map_pow, show N = (N - n j) + n j by omega, pow_add]
    exact (J.map f).mul_mem_left _ (hn j)
  obtain ⟨d,hd,hm⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl S _ _).mp hN
  exact ⟨d, hd, hm⟩

end Erdos104.FiberIsolation
