import Submission.AlgebraicLowerPointCount

/-!
# Uniform bounds for finite geometric fibres of a fixed polynomial family

The proof uses Chevalley's theorem over one fixed algebraically closed field and
univariate root counts. All parameter coordinates remain variables until after
Chevalley is applied. No Lang–Weil, multivariate Bézout, or additional axiom is used.
-/

namespace Erdos571.AlgebraicLower

open Polynomial PrimeSpectrum

section Univariate

variable {R K : Type*} [CommRing R] [Field K] [Infinite K]

/-- The field-valued locus of one basic constructible set of univariate polynomials. -/
def basicUnivariateLocus (g : R →+* K) (D : BasicConstructibleSetData R[X]) : Set K :=
  {t | (∀ j, Polynomial.eval₂ g t (D.g j) = 0) ∧ Polynomial.eval₂ g t D.f ≠ 0}

/-- A finite basic constructible subset of an infinite field is controlled by one of
its nonzero equations, unless it is empty. Only equation degrees enter the bound. -/
theorem ncard_basicUnivariateLocus_le (g : R →+* K)
    (D : BasicConstructibleSetData R[X]) (hfin : (basicUnivariateLocus g D).Finite) :
    (basicUnivariateLocus g D).ncard ≤ ∑ j, (D.g j).natDegree := by
  classical
  by_cases heq : ∃ j, Polynomial.map g (D.g j) ≠ 0
  · obtain ⟨j, hj⟩ := heq
    have hroot : hfin.toFinset.val ⊆ (Polynomial.map g (D.g j)).roots := by
      intro t ht
      apply (Polynomial.mem_roots hj).mpr
      have ht' : t ∈ basicUnivariateLocus g D := hfin.mem_toFinset.mp ht
      simpa only [Polynomial.IsRoot, Polynomial.eval_map] using ht'.1 j
    calc
      (basicUnivariateLocus g D).ncard = hfin.toFinset.card := Set.ncard_eq_toFinset_card _ hfin
      _ ≤ (Polynomial.map g (D.g j)).natDegree := Polynomial.card_le_degree_of_subset_roots hroot
      _ ≤ (D.g j).natDegree := Polynomial.natDegree_map_le
      _ ≤ ∑ i, (D.g i).natDegree := Finset.single_le_sum (f := fun i : Fin D.n => (D.g i).natDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  · have hall : ∀ j, Polynomial.map g (D.g j) = 0 := by simpa using heq
    by_cases hf : Polynomial.map g D.f = 0
    · have hempty : basicUnivariateLocus g D = ∅ := by
        ext t
        simp only [basicUnivariateLocus, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro ht
        exact ht.2 (by rw [← Polynomial.eval_map, hf, Polynomial.eval_zero])
      simp [hempty]
    · have hroots := Polynomial.finite_setOfPred_isRoot hf
      have hsub : {t | (Polynomial.map g D.f).IsRoot t}ᶜ ⊆ basicUnivariateLocus g D := by
        intro t ht
        refine ⟨fun j => ?_, ?_⟩
        · rw [← Polynomial.eval_map, hall j, Polynomial.eval_zero]
        · simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, Polynomial.IsRoot,
            Polynomial.eval_map] using ht
      exact (hroots.infinite_compl (hfin.subset hsub)).elim

/-- The field-valued locus of finite constructible data in one variable. -/
def univariateLocus (g : R →+* K) (S : ConstructibleSetData R[X]) : Set K :=
  ⋃ D ∈ S, basicUnivariateLocus g D

/-- Finite constructible subsets of the line have a bound uniform in every
specialization of the coefficient ring into an infinite field. -/
theorem ncard_univariateLocus_le (g : R →+* K) (S : ConstructibleSetData R[X])
    (hfin : (univariateLocus g S).Finite) :
    (univariateLocus g S).ncard ≤ ∑ D ∈ S, ∑ j, (D.g j).natDegree := by
  classical
  refine (S.set_ncard_biUnion_le (basicUnivariateLocus g)).trans ?_
  apply Finset.sum_le_sum
  intro D hD
  apply ncard_basicUnivariateLocus_le
  exact hfin.subset (by intro t ht; exact Set.mem_iUnion₂.mpr ⟨D, hD, ht⟩)

end Univariate

section ClosedPoints

variable {K R A : Type*} [Field K] [CommRing R] [CommRing A]
  [Algebra K R] [Algebra K A]

/-- The prime ideal determined by a field-valued ring homomorphism. -/
def kernelPoint {B L : Type*} [CommRing B] [Field L] (f : B →+* L) : PrimeSpectrum B :=
  ⟨RingHom.ker f, RingHom.ker_isPrime f⟩

/-- Maps into their coefficient field are determined even by containment of kernels. -/
theorem algHom_eq_of_ker_le {f g : R →ₐ[K] K}
    (h : RingHom.ker f.toRingHom ≤ RingHom.ker g.toRingHom) : f = g := by
  ext r
  have hr : r - algebraMap K R (f r) ∈ RingHom.ker f.toRingHom := by
    change f (r - algebraMap K R (f r)) = 0
    simp
  have hh : g (r - algebraMap K R (f r)) = 0 := h hr
  simpa using (sub_eq_zero.mp (by simpa using hh) : g r = f r).symm

/-- A point of the spectral image over an algebraically closed coefficient field
lifts to an actual field-valued point. This is the weak Nullstellensatz bridge. -/
theorem kernelPoint_mem_range_comap_iff [IsAlgClosed K] [Algebra.FiniteType K A]
    (b : R →ₐ[K] A) (g : R →ₐ[K] K) :
    kernelPoint g.toRingHom ∈ Set.range (PrimeSpectrum.comap b.toRingHom) ↔
      ∃ f : A →ₐ[K] K, f.comp b = g := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨m, hm, hqm⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
    let : m.IsMaximal := hm
    let : Field (A ⧸ m) := Ideal.Quotient.field m
    let : Module.Finite K (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
    let f : A →ₐ[K] K := (IsAlgClosed.lift : (A ⧸ m) →ₐ[K] K).comp (Ideal.Quotient.mkₐ K m)
    refine ⟨f, (algHom_eq_of_ker_le ?_).symm⟩
    intro r hr
    have hrq : b r ∈ q.asIdeal := by
      change r ∈ q.asIdeal.comap b.toRingHom
      rw [show q.asIdeal.comap b.toRingHom = RingHom.ker g.toRingHom from congrArg PrimeSpectrum.asIdeal hq]
      exact hr
    change f (b r) = 0
    simp only [f, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr (hqm hrq), map_zero]
  · rintro ⟨f, rfl⟩
    refine ⟨kernelPoint f.toRingHom, ?_⟩
    apply PrimeSpectrum.ext
    exact RingHom.comap_ker _ _

/-- Spectral membership in constructible polynomial data is precisely univariate
membership after specializing the coefficient ring. -/
theorem kernelPoint_mem_constructible_iff (g : R →ₐ[K] K) (t : K)
    (S : ConstructibleSetData R[X]) :
    kernelPoint (Polynomial.aevalTower g t).toRingHom ∈ S.toSet ↔
      t ∈ univariateLocus g.toRingHom S := by
  simp only [ConstructibleSetData.toSet, univariateLocus, Set.mem_iUnion, BasicConstructibleSetData.toSet,
    Set.mem_sdiff, PrimeSpectrum.mem_zeroLocus, Set.range_subset_iff, Set.singleton_subset_iff,
    basicUnivariateLocus, Set.mem_ofPred_eq, kernelPoint]
  rfl

end ClosedPoints

section FixedAlgebraicallyClosedField

variable {K R A : Type*} [Field K] [IsAlgClosed K] [CommRing R] [CommRing A]
  [Algebra K R] [Algebra K A] [IsNoetherianRing R] [Algebra.FiniteType K A]

/-- Values of one regular function on a fibre of an affine family. -/
def fibreValues (b : R →ₐ[K] A) (a : A) (g : R →ₐ[K] K) : Set K :=
  {t | ∃ f : A →ₐ[K] K, f.comp b = g ∧ f a = t}

/-- Chevalley for the map consisting of the parameters and one regular function,
followed by the finite/cofinite dichotomy on the line. The constant is chosen
before the parameter point. -/
theorem exists_uniform_finite_fibreValues_bound (b : R →ₐ[K] A) (a : A) :
    ∃ c : ℕ, ∀ g : R →ₐ[K] K,
      (fibreValues b a g).Finite → (fibreValues b a g).ncard ≤ c := by
  classical
  let h : R[X] →ₐ[K] A := Polynomial.aevalTower b a
  have hft : h.toRingHom.FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap K R[X])
    have heq : h.toRingHom.comp (algebraMap K R[X]) = algebraMap K A := h.comp_algebraMap
    rw [heq]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hfp : h.toRingHom.FinitePresentation :=
    RingHom.FinitePresentation.of_finiteType.mp hft
  obtain ⟨S, hS⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr
    (PrimeSpectrum.isConstructible_range_comap hfp)
  refine ⟨∑ D ∈ S, ∑ j, (D.g j).natDegree, ?_⟩
  intro g hfin
  have heq : fibreValues b a g = univariateLocus g.toRingHom S := by
    ext t
    rw [← kernelPoint_mem_constructible_iff, hS, kernelPoint_mem_range_comap_iff]
    constructor
    · rintro ⟨f, hf, hfa⟩
      refine ⟨f, ?_⟩
      apply AlgHom.coe_ringHom_injective
      ext r
      · simpa [h] using DFunLike.congr_fun hf r
      · simpa [h] using hfa
    · rintro ⟨f, hf⟩
      refine ⟨f, ?_, ?_⟩
      · ext r
        simpa [h] using DFunLike.congr_fun hf (Polynomial.C r)
      · simpa [h] using DFunLike.congr_fun hf Polynomial.X
  rw [heq] at hfin ⊢
  exact ncard_univariateLocus_le g.toRingHom S hfin

/-- Every fixed affine finite-type family over a fixed algebraically closed field
has a common bound on its finite point fibres. Parameters are arbitrary points
of the whole coefficient algebra `R`, not separately fixed constants. -/
theorem exists_uniform_finite_restrict_fibre_bound (b : R →ₐ[K] A) :
    ∃ c : ℕ, ∀ g : R →ₐ[K] K,
      Finite {f : A →ₐ[K] K // f.comp b = g} →
        Nat.card {f : A →ₐ[K] K // f.comp b = g} ≤ c := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := K) (A := A)
  choose c hc using fun a : s => exists_uniform_finite_fibreValues_bound b a.1
  refine ⟨∏ a : s, c a, ?_⟩
  intro g hfin
  let : Finite {f : A →ₐ[K] K // f.comp b = g} := hfin
  have hV (a : s) : (fibreValues b a.1 g).Finite := by
    have heq : fibreValues b a.1 g =
        (fun f : A →ₐ[K] K => f a.1) '' {f | f.comp b = g} := by
      ext t
      simp only [fibreValues, Set.mem_ofPred_eq, Set.mem_image]
    rw [heq]
    exact (@Set.toFinite (A →ₐ[K] K) {f | f.comp b = g} hfin).image _
  let : ∀ a : s, Fintype (fibreValues b a.1 g) := fun a => (hV a).fintype
  let v : {f : A →ₐ[K] K // f.comp b = g} → ∀ a : s, fibreValues b a.1 g :=
    fun f a => ⟨f.1 a.1, f.1, f.2, rfl⟩
  have hv : Function.Injective v := by
    intro f₁ f₂ heq
    apply Subtype.ext
    apply AlgHom.ext_of_adjoin_eq_top hs
    intro a ha
    exact congrArg Subtype.val (congrFun heq ⟨a, ha⟩)
  calc
    Nat.card {f : A →ₐ[K] K // f.comp b = g} ≤
        Nat.card (∀ a : s, fibreValues b a.1 g) := Nat.card_le_card_of_injective v hv
    _ = ∏ a : s, Nat.card (fibreValues b a.1 g) := Nat.card_pi
    _ ≤ ∏ a : s, c a := Finset.prod_le_prod' (fun a _ => hc a g (hV a))

end FixedAlgebraicallyClosedField

section PolynomialFamilies

variable {k L τ σ : Type*} [Field k] [Field L] [Algebra k L]

/-- A polynomial fibre. The left variable block contains *all* parameters,
including both edge-polynomial coefficients and root coordinates in the application. -/
def polynomialFibre (I : Ideal (MvPolynomial (τ ⊕ σ) k)) (p : τ → L) : Set (σ → L) :=
  {x | Sum.elim p x ∈ MvPolynomial.zeroLocus L I}

/-- The parameter-algebra map of a polynomial family. -/
noncomputable def polynomialParameterHom (I : Ideal (MvPolynomial (τ ⊕ σ) k)) :
    MvPolynomial τ k →ₐ[k] (MvPolynomial (τ ⊕ σ) k ⧸ I) :=
  (Ideal.Quotient.mkₐ k I).comp (MvPolynomial.rename Sum.inl)

/-- Polynomial solutions at a parameter point are exactly the lifts of that point
to the quotient coordinate algebra, over any extension field. -/
noncomputable def polynomialFibreEquivRestrict
    (I : Ideal (MvPolynomial (τ ⊕ σ) k)) (p : τ → L) :
    polynomialFibre I p ≃
      {f : (MvPolynomial (τ ⊕ σ) k ⧸ I) →ₐ[k] L //
        f.comp (polynomialParameterHom I) = MvPolynomial.aeval p} := by
  let F : polynomialFibre I p →
      {f : (MvPolynomial (τ ⊕ σ) k ⧸ I) →ₐ[k] L //
        f.comp (polynomialParameterHom I) = MvPolynomial.aeval p} := fun x =>
    ⟨zeroLocusToAlgHom I ⟨Sum.elim p x.1, x.2⟩, by
      ext i
      simp only [polynomialParameterHom, AlgHom.comp_apply, MvPolynomial.rename_X]
      change MvPolynomial.aeval (R := k) (Sum.elim p x.1) (MvPolynomial.X (Sum.inl i)) =
        MvPolynomial.aeval (R := k) p (MvPolynomial.X i)
      simp⟩
  apply Equiv.ofBijective F
  constructor
  · intro x y h
    have hxy := zeroLocusToAlgHom_injective I (congrArg Subtype.val h)
    apply Subtype.ext
    funext i
    exact congrFun (congrArg Subtype.val hxy) (Sum.inr i)
  · intro f
    let x : σ → L := fun i => f.1 (Ideal.Quotient.mk I (MvPolynomial.X (Sum.inr i)))
    have heval : MvPolynomial.aeval (Sum.elim p x) = f.1.comp (Ideal.Quotient.mkₐ k I) := by
      ext i
      cases i with
      | inl i =>
        have hi := DFunLike.congr_fun f.2 (MvPolynomial.X i)
        simpa [polynomialParameterHom] using hi.symm
      | inr i => simp [x]
    have hx : x ∈ polynomialFibre I p := by
      intro q hq
      rw [heval]
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr hq]
    refine ⟨⟨x, hx⟩, ?_⟩
    apply Subtype.ext
    apply Ideal.Quotient.algHom_ext k
    apply AlgHom.ext
    intro q
    change MvPolynomial.aeval (Sum.elim p x) q = f.1 (Ideal.Quotient.mk I q)
    exact DFunLike.congr_fun heval q

/-- Uniformity over every parameter in one fixed algebraically closed field.
No reducedness, nonemptiness, or dimension/rank assumption on the total space. -/
theorem exists_uniform_polynomialFibre_bound_algClosed
    [IsAlgClosed k] [Finite τ] [Finite σ] (I : Ideal (MvPolynomial (τ ⊕ σ) k)) :
    ∃ c : ℕ, ∀ p : τ → k,
      (polynomialFibre I p).Finite → Nat.card (polynomialFibre I p) ≤ c := by
  obtain ⟨c, hc⟩ := exists_uniform_finite_restrict_fibre_bound (polynomialParameterHom I)
  refine ⟨c, ?_⟩
  intro p hp
  let e := polynomialFibreEquivRestrict I p
  let : Finite (polynomialFibre I p) := hp.to_subtype
  have hfin := Finite.of_equiv _ e
  rw [Nat.card_congr e]
  exact hc (MvPolynomial.aeval p) hfin

/-- Extending the coefficient field does not change the geometric zero set. -/
theorem zeroLocus_map_algebraMap (I : Ideal (MvPolynomial σ k)) :
    MvPolynomial.zeroLocus L (I.map (MvPolynomial.map (algebraMap k L))) =
      MvPolynomial.zeroLocus L I := by
  ext x
  change (I.map _ ≤ RingHom.ker (MvPolynomial.aeval (R := L) x).toRingHom) ↔
    I ≤ RingHom.ker (MvPolynomial.aeval (R := k) x).toRingHom
  rw [Ideal.map_le_iff_le_comap]
  have heq : Ideal.comap (MvPolynomial.map (algebraMap k L))
      (RingHom.ker (MvPolynomial.aeval (R := L) x).toRingHom) =
        RingHom.ker (MvPolynomial.aeval (R := k) x).toRingHom := by
    ext q
    change MvPolynomial.aeval (R := L) x (MvPolynomial.map (algebraMap k L) q) = 0 ↔
      MvPolynomial.aeval (R := k) x q = 0
    rw [MvPolynomial.aeval_map_algebraMap]
  rw [heq]

/-- The analogous base-change identity with every parameter left free. -/
theorem polynomialFibre_map_algebraMap (I : Ideal (MvPolynomial (τ ⊕ σ) k)) (p : τ → L) :
    polynomialFibre (I.map (MvPolynomial.map (algebraMap k L))) p = polynomialFibre I p := by
  simp only [polynomialFibre, zeroLocus_map_algebraMap]

variable {M : Type*} [Field M] [Algebra k M]

/-- Transport of the defining equations under a field embedding, including parameters. -/
theorem mem_polynomialFibre_map_iff (e : L →ₐ[k] M)
    (I : Ideal (MvPolynomial (τ ⊕ σ) k)) (p : τ → L) (x : σ → L) :
    (fun i => e (x i)) ∈ polynomialFibre I (fun i => e (p i)) ↔ x ∈ polynomialFibre I p := by
  have heval (q : MvPolynomial (τ ⊕ σ) k) :
      MvPolynomial.aeval (Sum.elim (fun i => e (p i)) (fun i => e (x i))) q =
        e (MvPolynomial.aeval (Sum.elim p x) q) := by
    rw [MvPolynomial.comp_aeval_apply]
    congr 2
    funext i
    cases i <;> rfl
  simp only [polynomialFibre, Set.mem_ofPred_eq, MvPolynomial.mem_zeroLocus_iff,
    heval, map_eq_zero_iff e e.injective]

/-- Injective transport of solutions under an extension-field embedding. -/
def polynomialFibreMap (e : L →ₐ[k] M)
    (I : Ideal (MvPolynomial (τ ⊕ σ) k)) (p : τ → L) :
    polynomialFibre I p → polynomialFibre I (fun i => e (p i)) :=
  fun x => ⟨fun i => e (x.1 i), (mem_polynomialFibre_map_iff e I p x.1).mpr x.2⟩

theorem polynomialFibreMap_injective (e : L →ₐ[k] M)
    (I : Ideal (MvPolynomial (τ ⊕ σ) k)) (p : τ → L) :
    Function.Injective (polynomialFibreMap e I p) := by
  intro x y h
  apply Subtype.ext
  funext i
  exact e.injective (congrFun (congrArg Subtype.val h) i)

/-- Equivalence of solution fibres under an isomorphism of extension fields. -/
noncomputable def polynomialFibreEquivOfAlgEquiv (e : L ≃ₐ[k] M)
    (I : Ideal (MvPolynomial (τ ⊕ σ) k)) (p : τ → L) :
    polynomialFibre I p ≃ polynomialFibre I (fun i => e (p i)) :=
  Equiv.subtypeEquiv (Equiv.piCongrRight fun _ => e.toEquiv)
    (fun x => (mem_polynomialFibre_map_iff e.toAlgHom I p x).symm)

/-- A single constant works in every algebraic closure of the fixed base field,
for every value of every parameter. In particular the result applies to a fixed
finite base field; finiteness of the base itself is not needed. -/
theorem exists_uniform_polynomialFibre_bound_algebraicClosure
    [Finite τ] [Finite σ] (I : Ideal (MvPolynomial (τ ⊕ σ) k)) :
    ∃ c : ℕ, ∀ (K : Type*) [Field K] [Algebra k K] [IsAlgClosure k K] (p : τ → K),
      (polynomialFibre I p).Finite → Nat.card (polynomialFibre I p) ≤ c := by
  obtain ⟨c, hc⟩ := exists_uniform_polynomialFibre_bound_algClosed
    (I.map (MvPolynomial.map (algebraMap k (AlgebraicClosure k))))
  have hc' (p : τ → AlgebraicClosure k) :
      (polynomialFibre I p).Finite → Nat.card (polynomialFibre I p) ≤ c := by
    simpa only [polynomialFibre_map_algebraMap] using hc p
  refine ⟨c, ?_⟩
  intro K _ _ _ p hp
  let e := polynomialFibreEquivOfAlgEquiv (IsAlgClosure.equiv k K (AlgebraicClosure k)) I p
  let : Finite (polynomialFibre I p) := hp.to_subtype
  have hfin := Finite.of_equiv _ e
  rw [Nat.card_congr e]
  exact hc' _ (Set.finite_coe_iff.mp hfin)

/-- The geometric fibre at an extension-field parameter is the solution set in
an algebraic closure of that extension, not just the set of rational solutions. -/
def geometricPolynomialFibre (I : Ideal (MvPolynomial (τ ⊕ σ) k)) (p : τ → L) :
    Set (σ → AlgebraicClosure L) :=
  polynomialFibre I (fun i => algebraMap L (AlgebraicClosure L) (p i))

/-- **Uniform finite geometric fibre bound for a fixed polynomial family.**
The constant precedes the algebraic extension and the complete parameter tuple.
A finite geometric fibre has at most this many geometric points, and the rational
fibre is genuinely finite and satisfies the same bound. -/
theorem exists_uniform_finite_geometric_fibre_bound
    [Finite τ] [Finite σ] (I : Ideal (MvPolynomial (τ ⊕ σ) k)) :
    ∃ c : ℕ, ∀ (K : Type*) [Field K] [Algebra k K] [Algebra.IsAlgebraic k K] (p : τ → K),
      (geometricPolynomialFibre I p).Finite →
        Nat.card (geometricPolynomialFibre I p) ≤ c ∧
        Finite (polynomialFibre I p) ∧ Nat.card (polynomialFibre I p) ≤ c := by
  obtain ⟨c, hc⟩ := exists_uniform_polynomialFibre_bound_algebraicClosure I
  refine ⟨c, ?_⟩
  intro K _ _ _ p hp
  have hgeom : Nat.card (geometricPolynomialFibre I p) ≤ c :=
    hc (AlgebraicClosure K) _ hp
  let : Finite (geometricPolynomialFibre I p) := hp.to_subtype
  let e : K →ₐ[k] AlgebraicClosure K := IsScalarTower.toAlgHom k K (AlgebraicClosure K)
  let : Finite (polynomialFibre I (fun i => e (p i))) := hp.to_subtype
  have hi := polynomialFibreMap_injective e I p
  have hfin := Finite.of_injective (polynomialFibreMap e I p) hi
  exact ⟨hgeom, hfin, (Nat.card_le_card_of_injective (polynomialFibreMap e I p) hi).trans hgeom⟩

/-- Direct equations interface: an arbitrary fixed system is represented by its
spanned ideal. No finite-generation certificate has to be supplied by the caller. -/
theorem polynomialFibre_span_range {ι : Type*}
    (P : ι → MvPolynomial (τ ⊕ σ) k) (p : τ → L) :
    polynomialFibre (Ideal.span (Set.range P)) p =
      {x : σ → L | ∀ j, MvPolynomial.aeval (Sum.elim p x) (P j) = 0} := by
  simp only [polynomialFibre, MvPolynomial.zeroLocus_span, Set.mem_ofPred_eq,
    Set.forall_mem_range]

/-- Explicit equation-system version of the uniform bound on geometric solutions. -/
theorem exists_uniform_system_bound_algebraicClosure {ι : Type*}
    [Finite τ] [Finite σ] (P : ι → MvPolynomial (τ ⊕ σ) k) :
    ∃ c : ℕ, ∀ (K : Type*) [Field K] [Algebra k K] [IsAlgClosure k K] (p : τ → K),
      ({x : σ → K | ∀ j, MvPolynomial.aeval (Sum.elim p x) (P j) = 0}).Finite →
        Nat.card {x : σ → K | ∀ j, MvPolynomial.aeval (Sum.elim p x) (P j) = 0} ≤ c := by
  simpa only [polynomialFibre_span_range] using
    exists_uniform_polynomialFibre_bound_algebraicClosure (Ideal.span (Set.range P))

/-- A principal locally closed fibre: equations together with one nonvanishing
condition. A product can encode any fixed finite list of nonvanishing conditions. -/
def principalPolynomialFibre (I : Ideal (MvPolynomial (τ ⊕ σ) k))
    (D : MvPolynomial (τ ⊕ σ) k) (p : τ → L) : Set (σ → L) :=
  {x | x ∈ polynomialFibre I p ∧ MvPolynomial.aeval (Sum.elim p x) D ≠ 0}

/-- Add one inverse variable without moving any parameter into the fibre block. -/
def inverseVariableInclusion : τ ⊕ σ → τ ⊕ (σ ⊕ Unit) := Sum.map id Sum.inl

/-- The Rabinowitsch affine presentation of a principal locally closed family:
the original equations and `z * D - 1 = 0`. -/
noncomputable def inverseChartIdeal (I : Ideal (MvPolynomial (τ ⊕ σ) k))
    (D : MvPolynomial (τ ⊕ σ) k) : Ideal (MvPolynomial (τ ⊕ (σ ⊕ Unit)) k) :=
  I.map (MvPolynomial.rename inverseVariableInclusion).toRingHom ⊔
    Ideal.span {MvPolynomial.X (Sum.inr (Sum.inr ())) *
      MvPolynomial.rename inverseVariableInclusion D - 1}

/-- The extra inverse equation has its expected meaning over every extension field. -/
theorem mem_polynomialFibre_inverseChartIdeal_iff
    (I : Ideal (MvPolynomial (τ ⊕ σ) k)) (D : MvPolynomial (τ ⊕ σ) k)
    (p : τ → L) (y : σ ⊕ Unit → L) :
    y ∈ polynomialFibre (inverseChartIdeal I D) p ↔
      (fun i => y (Sum.inl i)) ∈ polynomialFibre I p ∧
      y (Sum.inr ()) * MvPolynomial.aeval (Sum.elim p (fun i => y (Sum.inl i))) D = 1 := by
  have heval (q : MvPolynomial (τ ⊕ σ) k) :
      MvPolynomial.aeval (Sum.elim p y) (MvPolynomial.rename inverseVariableInclusion q) =
        MvPolynomial.aeval (Sum.elim p (fun i => y (Sum.inl i))) q := by
    rw [MvPolynomial.aeval_rename]
    congr 2
    funext i
    cases i <;> rfl
  have hker : Ideal.comap (MvPolynomial.rename inverseVariableInclusion).toRingHom
      (RingHom.ker (MvPolynomial.aeval (R := k) (Sum.elim p y)).toRingHom) =
        RingHom.ker (MvPolynomial.aeval (R := k)
          (Sum.elim p (fun i => y (Sum.inl i)))).toRingHom := by
    ext q
    exact (heval q).congr_left
  change (inverseChartIdeal I D ≤
    RingHom.ker (MvPolynomial.aeval (R := k) (Sum.elim p y)).toRingHom) ↔ _
  rw [inverseChartIdeal, sup_le_iff, Ideal.map_le_iff_le_comap, hker,
    Ideal.span_le, Set.singleton_subset_iff]
  change (_ ∧ MvPolynomial.aeval (R := k) (Sum.elim p y)
    (MvPolynomial.X (Sum.inr (Sum.inr ())) *
      MvPolynomial.rename inverseVariableInclusion D - 1) = 0) ↔ _
  simp only [map_sub, map_mul, map_one, MvPolynomial.aeval_X, Sum.elim_inr, heval, sub_eq_zero]
  rfl

/-- The inverse variable is unique. Thus the affine presentation preserves the
number of points and finiteness, not merely nonemptiness. -/
noncomputable def principalFibreEquivInverseChart
    (I : Ideal (MvPolynomial (τ ⊕ σ) k)) (D : MvPolynomial (τ ⊕ σ) k) (p : τ → L) :
    principalPolynomialFibre I D p ≃ polynomialFibre (inverseChartIdeal I D) p where
  toFun x := ⟨Sum.elim x.1 (fun _ => (MvPolynomial.aeval (Sum.elim p x.1) D)⁻¹),
    (mem_polynomialFibre_inverseChartIdeal_iff I D p _).mpr
      ⟨x.2.1, inv_mul_cancel₀ x.2.2⟩⟩
  invFun y := ⟨fun i => y.1 (Sum.inl i), by
    have hy := (mem_polynomialFibre_inverseChartIdeal_iff I D p y.1).mp y.2
    exact ⟨hy.1, right_ne_zero_of_mul_eq_one hy.2⟩⟩
  left_inv x := by apply Subtype.ext; rfl
  right_inv y := by
    apply Subtype.ext
    funext i
    cases i with
    | inl i => rfl
    | inr i =>
      cases i
      exact inv_eq_of_mul_eq_one_left
        ((mem_polynomialFibre_inverseChartIdeal_iff I D p y.1).mp y.2).2

/-- Uniform finite geometric point bounds for principal locally closed families.
This includes each collision-free chart used in the rooted-embedding family. -/
theorem exists_uniform_finite_principal_fibre_bound
    [Finite τ] [Finite σ] (I : Ideal (MvPolynomial (τ ⊕ σ) k))
    (D : MvPolynomial (τ ⊕ σ) k) :
    ∃ c : ℕ, ∀ (K : Type*) [Field K] [Algebra k K] [Algebra.IsAlgebraic k K] (p : τ → K),
      (principalPolynomialFibre I D (fun i => algebraMap K (AlgebraicClosure K) (p i))).Finite →
        Nat.card (principalPolynomialFibre I D
          (fun i => algebraMap K (AlgebraicClosure K) (p i))) ≤ c ∧
        Finite (principalPolynomialFibre I D p) ∧ Nat.card (principalPolynomialFibre I D p) ≤ c := by
  obtain ⟨c, hc⟩ := exists_uniform_finite_geometric_fibre_bound (inverseChartIdeal I D)
  refine ⟨c, ?_⟩
  intro K _ _ _ p hp
  let eg := principalFibreEquivInverseChart I D
    (fun i => algebraMap K (AlgebraicClosure K) (p i))
  let er := principalFibreEquivInverseChart I D p
  let : Finite (principalPolynomialFibre I D
      (fun i => algebraMap K (AlgebraicClosure K) (p i))) := hp.to_subtype
  have hfin := Finite.of_equiv _ eg
  obtain ⟨hg, hrfin, hr⟩ := hc K p (Set.finite_coe_iff.mp hfin)
  let : Finite (polynomialFibre (inverseChartIdeal I D) p) := hrfin
  refine ⟨?_, Finite.of_equiv _ er.symm, ?_⟩
  · rw [Nat.card_congr eg]
    exact hg
  · rw [Nat.card_congr er]
    exact hr

/-- A fixed finite collection of principal charts, with overlaps allowed. -/
def chartUnionFibre {ι : Type*} (I : ι → Ideal (MvPolynomial (τ ⊕ σ) k))
    (D : ι → MvPolynomial (τ ⊕ σ) k) (p : τ → L) : Set (σ → L) :=
  ⋃ j, principalPolynomialFibre (I j) (D j) p

/-- Uniform finite geometric fibre bound for a finite union of locally closed
charts. In particular, finiteness of the embedding fibre, rather than of its
possibly larger closed equation locus, is the sufficient hypothesis. -/
theorem exists_uniform_finite_chartUnion_fibre_bound {ι : Type*}
    [Fintype ι] [Finite τ] [Finite σ]
    (I : ι → Ideal (MvPolynomial (τ ⊕ σ) k)) (D : ι → MvPolynomial (τ ⊕ σ) k) :
    ∃ c : ℕ, ∀ (K : Type*) [Field K] [Algebra k K] [Algebra.IsAlgebraic k K] (p : τ → K),
      (chartUnionFibre I D (fun i => algebraMap K (AlgebraicClosure K) (p i))).Finite →
        Nat.card (chartUnionFibre I D (fun i => algebraMap K (AlgebraicClosure K) (p i))) ≤ c ∧
        Finite (chartUnionFibre I D p) ∧ Nat.card (chartUnionFibre I D p) ≤ c := by
  classical
  choose c hc using fun j => exists_uniform_finite_principal_fibre_bound (I j) (D j)
  refine ⟨∑ j, c j, ?_⟩
  intro K _ _ _ p hp
  have hchart (j : ι) := hc j K p
    (hp.subset (Set.subset_iUnion (fun j => principalPolynomialFibre (I j) (D j)
      (fun i => algebraMap K (AlgebraicClosure K) (p i))) j))
  refine ⟨?_, ?_, ?_⟩
  · exact (Set.ncard_iUnion_le_of_fintype _).trans
      (Finset.sum_le_sum (fun j _ => (hchart j).1))
  · exact (Set.finite_iUnion (fun j => Set.finite_coe_iff.mp (hchart j).2.1)).to_subtype
  · exact (Set.ncard_iUnion_le_of_fintype _).trans
      (Finset.sum_le_sum (fun j _ => (hchart j).2.2))

end PolynomialFamilies

end Erdos571.AlgebraicLower
