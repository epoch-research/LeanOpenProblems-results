import Mathlib

/-!
# Coordinate-algebra dimension lemmas for the Bukh--Conlon lower route

This file develops the algebraic part of the bad-fibre codimension argument. It does
not assume reducedness, geometric irreducibility, or a dimension theorem for schemes.
Chevalley and uniform bounds on finite fibres are separate inputs, not axioms here.
-/

noncomputable section

open scoped TensorProduct
open Cardinal

namespace Erdos571.AlgebraicLower.Dimension

universe u

section PrimeQuotients

variable {k A S : Type u} [Field k] [CommRing A] [CommRing S]
  [Algebra k A] [Algebra k S]

/-- An injected domain survives in a prime quotient of the target. In particular,
an entire algebraically independent family can be preserved at once. -/
theorem exists_prime_quotient_injective [IsDomain S]
    (f : S →ₐ[k] A) (hf : Function.Injective f) :
    ∃ q : Ideal A, q.IsPrime ∧
      Function.Injective ((Ideal.Quotient.mkₐ k q).comp f) := by
  obtain ⟨q, _, hq, hqf⟩ := Ideal.exists_ideal_comap_le_prime
    (f := f.toRingHom) (⊥ : Ideal S) (⊥ : Ideal A)
    (Ideal.comap_bot_of_injective f.toRingHom hf).le
  refine ⟨q, hq, ?_⟩
  apply (injective_iff_map_eq_zero ((Ideal.Quotient.mkₐ k q).comp f)).mpr
  intro x hx
  have hfx : f x ∈ q := Ideal.Quotient.eq_zero_iff_mem.mp hx
  exact hqf hfx

/-- Transcendence-degree upper bounds may be checked on prime quotients. No
Noetherian, reducedness, or finite-type hypothesis is needed. -/
theorem trdeg_le_of_prime_quotients (d : Cardinal.{u})
    (h : ∀ q : Ideal A, q.IsPrime → Algebra.trdeg k (A ⧸ q) ≤ d) :
    Algebra.trdeg k A ≤ d := by
  rw [Algebra.trdeg]
  refine ciSup_le' fun ⟨s, hs⟩ => ?_
  obtain ⟨q, hq, hqinj⟩ := exists_prime_quotient_injective
    (MvPolynomial.aeval ((↑) : s → A)) hs
  have hi : AlgebraicIndependent k (fun x : s => Ideal.Quotient.mk q (x : A)) := by
    change Function.Injective (MvPolynomial.aeval _)
    convert hqinj using 1
    congr 1
    ext x
    simp
  exact hi.cardinalMk_le_trdeg.trans (h q hq)

/-- Prime-quotient formulation of a global transcendence-degree bound. -/
theorem trdeg_le_iff_prime_quotients (d : Cardinal.{u}) :
    Algebra.trdeg k A ≤ d ↔
      ∀ q : Ideal A, q.IsPrime → Algebra.trdeg k (A ⧸ q) ≤ d := by
  refine ⟨fun h q _ => ?_, trdeg_le_of_prime_quotients d⟩
  exact (trdeg_le_of_surjective (Ideal.Quotient.mkₐ k q)
    Ideal.Quotient.mk_surjective).trans h

/-- Passing from an integral coordinate algebra to its fraction field preserves
transcendence degree. -/
theorem trdeg_fractionRing_eq (K : Type u) [Field K] [IsDomain A]
    [Algebra A K] [Algebra k K] [IsScalarTower k A K] [IsFractionRing A K] :
    Algebra.trdeg k K = Algebra.trdeg k A := by
  let : Algebra.IsAlgebraic A K := IsLocalization.isAlgebraic K (nonZeroDivisors A)
  let : FaithfulSMul A K :=
    (faithfulSMul_iff_algebraMap_injective A K).mpr (IsFractionRing.injective A K)
  simpa only [trdeg_eq_zero, add_zero] using (trdeg_add_eq k A (A := K)).symm

/-- The residue field of a prime has the same transcendence degree as its
integral quotient coordinate algebra. -/
theorem trdeg_residueField_eq (q : Ideal A) [q.IsPrime] :
    Algebra.trdeg k q.ResidueField = Algebra.trdeg k (A ⧸ q) :=
  trdeg_fractionRing_eq q.ResidueField

/-- A map surjective on local rings cannot increase transcendence degree. This
single statement covers quotients, localizations, and their base changes. -/
theorem trdeg_le_of_surjectiveOnStalks (f : A →ₐ[k] S)
    (hf : f.toRingHom.SurjectiveOnStalks) :
    Algebra.trdeg k S ≤ Algebra.trdeg k A := by
  apply trdeg_le_of_prime_quotients
  intro q hq
  let : q.IsPrime := hq
  let p := q.comap f.toRingHom
  let : p.IsPrime := Ideal.IsPrime.comap f.toRingHom
  let e : p.ResidueField ≃ₐ[k] q.ResidueField :=
    AlgEquiv.ofBijective (Ideal.ResidueField.mapₐ p q f rfl)
      (hf.residueFieldMap_bijective p q rfl)
  calc
    Algebra.trdeg k (S ⧸ q) = Algebra.trdeg k q.ResidueField :=
      (trdeg_residueField_eq q).symm
    _ = Algebra.trdeg k p.ResidueField := e.trdeg_eq.symm
    _ = Algebra.trdeg k (A ⧸ p) := trdeg_residueField_eq p
    _ ≤ Algebra.trdeg k A := trdeg_le_of_surjective (Ideal.Quotient.mkₐ k p)
      Ideal.Quotient.mk_surjective

/-- The hypothesis “all irreducible components have transcendence degree at
most `d`” implies the same bound for the whole ring, even in the presence of
nilpotents. No finiteness of the set of minimal primes is required. -/
theorem trdeg_le_of_minimalPrimes (d : Cardinal.{u})
    (h : ∀ q ∈ minimalPrimes A, Algebra.trdeg k (A ⧸ q) ≤ d) :
    Algebra.trdeg k A ≤ d := by
  apply trdeg_le_of_prime_quotients
  intro p hp
  let : p.IsPrime := hp
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal A) ≤ p)
  exact (trdeg_le_of_surjective (Ideal.Quotient.factorₐ k hqp)
    (Ideal.Quotient.factor_surjective hqp)).trans (h q hq)

/-- Nilpotent thickening has no effect on transcendence degree. -/
theorem trdeg_quotient_eq_of_le_nilradical (I : Ideal A) (hI : I ≤ nilradical A) :
    Algebra.trdeg k (A ⧸ I) = Algebra.trdeg k A := by
  refine (trdeg_le_of_surjective (Ideal.Quotient.mkₐ k I)
    Ideal.Quotient.mk_surjective).antisymm ?_
  apply trdeg_le_of_prime_quotients
  intro q hq
  let : q.IsPrime := hq
  let hIq := hI.trans (nilradical_le_prime q)
  exact trdeg_le_of_surjective (Ideal.Quotient.factorₐ k hIq)
    (Ideal.Quotient.factor_surjective hIq)

end PrimeQuotients

section TensorGrowth

variable {K A C : Type u} [Field K] [CommRing A] [CommRing C]
  [Algebra K A] [Algebra K C]

/-- Independent families in separate tensor factors contribute independently.
The tensor product need not be a domain (or even reduced). -/
theorem cardinalMk_add_le_trdeg_tensor {ι τ : Type u} {x : ι → A} {y : τ → C}
    (hx : AlgebraicIndependent K x) (hy : AlgebraicIndependent K y) :
    Cardinal.mk ι + Cardinal.mk τ ≤ Algebra.trdeg K (A ⊗[K] C) := by
  let f : (MvPolynomial ι K ⊗[K] MvPolynomial τ K) →ₐ[K] (A ⊗[K] C) :=
    Algebra.TensorProduct.map (MvPolynomial.aeval x) (MvPolynomial.aeval y)
  have hf : Function.Injective f :=
    TensorProduct.map_injective_of_flat_flat
      (MvPolynomial.aeval x).toLinearMap (MvPolynomial.aeval y).toLinearMap hx hy
  let e := MvPolynomial.tensorEquivSum K ι τ K
  have hg := trdeg_le_of_injective (f.comp e.symm.toAlgHom) (hf.comp e.symm.injective)
  simpa only [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_sum] using hg

/-- Superadditivity of transcendence degree for nonzero algebras over a field.
Only the lower bound is needed for geometric moments. -/
theorem trdeg_add_le_tensor [Nontrivial A] [Nontrivial C] :
    Algebra.trdeg K A + Algebra.trdeg K C ≤ Algebra.trdeg K (A ⊗[K] C) := by
  unfold Algebra.trdeg
  rw [Cardinal.ciSup_add_ciSup _ Cardinal.bddAbove_of_small _ Cardinal.bddAbove_of_small]
  refine ciSup_le' fun ⟨s, hs⟩ => ciSup_le' fun ⟨t, ht⟩ => ?_
  exact cardinalMk_add_le_trdeg_tensor hs ht

/-- For a finite-type algebra over a field, zero transcendence degree is
precisely module finiteness. This does not require the algebra to be reduced. -/
theorem trdeg_eq_zero_iff_moduleFinite [Algebra.FiniteType K A] :
    Algebra.trdeg K A = 0 ↔ Module.Finite K A := by
  constructor
  · intro h
    let : Algebra.IsAlgebraic K A := trdeg_eq_zero_iff.mp h
    exact Algebra.IsIntegral.finite
  · intro h
    let : Module.Finite K A := h
    exact trdeg_eq_zero

/-- The positive-dimensional-fibre condition in algebraic form. -/
theorem transcendental_iff_not_moduleFinite [Algebra.FiniteType K A] :
    Algebra.Transcendental K A ↔ ¬ Module.Finite K A := by
  rw [← trdeg_ne_zero_iff, ne_eq, trdeg_eq_zero_iff_moduleFinite]

/-- Positivity of dimension is geometric: it is unchanged by extending the
coefficient field. Faithfully flat descent deals with arbitrary field extensions. -/
theorem transcendental_baseChange_iff (L : Type u) [Field L] [Algebra K L]
    [Algebra.FiniteType K A] :
    Algebra.Transcendental L (L ⊗[K] A) ↔ Algebra.Transcendental K A := by
  rw [transcendental_iff_not_moduleFinite, transcendental_iff_not_moduleFinite]
  apply not_congr
  constructor
  · intro h
    let : Module.Finite L (L ⊗[K] A) := h
    exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat L
  · intro h
    let : Module.Finite K A := h
    infer_instance

/-- Positive transcendence degree agrees with positive Krull dimension for
finite-type field algebras, including the empty and nonreduced cases. -/
theorem transcendental_iff_ringKrullDim_pos [Algebra.FiniteType K A] :
    Algebra.Transcendental K A ↔ 0 < ringKrullDim A := by
  have hzero : Module.Finite K A ↔ Ring.KrullDimLE 0 A := by
    rw [Module.finite_iff_isArtinianRing K A,
      isArtinianRing_iff_isNoetherianRing_krullDimLE_zero]
    exact and_iff_right (Algebra.FiniteType.isNoetherianRing K A)
  rw [transcendental_iff_not_moduleFinite, hzero, Ring.krullDimLE_iff]
  simp only [Nat.cast_zero, not_le]

/-- Geometric positivity after any field extension is exactly the algebraic
bad-fibre condition used in the codimension theorem. -/
theorem geometric_ringKrullDim_pos_iff (L : Type u) [Field L] [Algebra K L]
    [Algebra.FiniteType K A] :
    0 < ringKrullDim (L ⊗[K] A) ↔ Algebra.Transcendental K A := by
  rw [← transcendental_iff_ringKrullDim_pos (K := L), transcendental_baseChange_iff]

end TensorGrowth

section FibresAndLocalizations

variable {k B A : Type u} [Field k] [CommRing B] [CommRing A]
  [Algebra k B] [Algebra k A] [Algebra B A] [IsScalarTower k B A]

/-- Localization, including the inversion of any inequality-chart denominator,
does not increase transcendence degree. Zero divisors are allowed. -/
theorem trdeg_localization_le (M : Submonoid B) [IsLocalization M A] :
    Algebra.trdeg k A ≤ Algebra.trdeg k B :=
  trdeg_le_of_surjectiveOnStalks (IsScalarTower.toAlgHom k B A)
    (RingHom.surjectiveOnStalks_of_isLocalization M A)

/-- A faithful localization preserves transcendence degree. For a domain,
this applies whenever no inverted element is zero. -/
theorem trdeg_localization_eq (M : Submonoid B) [IsLocalization M A]
    (hinj : Function.Injective (algebraMap B A)) :
    Algebra.trdeg k A = Algebra.trdeg k B :=
  (trdeg_localization_le M).antisymm
    (trdeg_le_of_injective (IsScalarTower.toAlgHom k B A) hinj)

/-- The total transcendence degree of a residue-field fibre is no larger than
that of the original coordinate algebra. This includes the base-point's
transcendence degree, since the left-hand side is measured over `k`, not `κ(p)`. -/
theorem trdeg_fibre_le (p : Ideal B) [p.IsPrime] :
    Algebra.trdeg k (p.Fiber A) ≤ Algebra.trdeg k A := by
  let f : A →ₐ[k] p.Fiber A :=
    (Algebra.TensorProduct.includeRight : A →ₐ[B] p.Fiber A).restrictScalars k
  exact trdeg_le_of_surjectiveOnStalks f p.surjectiveOnStalks_residueField.baseChange'

/-- The algebraic generic-fibre inequality, before the tensor-power input.
A fibre with `s` independent parameters forces `trdeg(k,B/p) + s` dimensions
in the total coordinate algebra. -/
theorem base_trdeg_add_le_of_fibre (p : Ideal B) [p.IsPrime]
    [Nontrivial (p.Fiber A)] (s : Cardinal.{u})
    (hs : s ≤ Algebra.trdeg p.ResidueField (p.Fiber A)) :
    Algebra.trdeg k (B ⧸ p) + s ≤ Algebra.trdeg k A := by
  calc
    Algebra.trdeg k (B ⧸ p) + s = Algebra.trdeg k p.ResidueField + s := by
      rw [trdeg_residueField_eq]
    _ ≤ Algebra.trdeg k p.ResidueField + Algebra.trdeg p.ResidueField (p.Fiber A) :=
      add_le_add le_rfl hs
    _ ≤ Algebra.trdeg k (p.Fiber A) := trdeg_add_le
    _ ≤ Algebra.trdeg k A := trdeg_fibre_le p

end FibresAndLocalizations

/-- Encoding the inequation `Δ ≠ 0` by a variable `z` and the equation
`Δ*z = 1` adds no transcendence degree. This remains true for zero divisors,
nilpotent denominators, and empty charts. -/
theorem trdeg_inverseChart_le {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    (Δ : A) :
    Algebra.trdeg k (MvPolynomial Unit A ⧸
      Ideal.span {MvPolynomial.C Δ * MvPolynomial.X () - 1}) ≤ Algebra.trdeg k A := by
  let e := (IsLocalization.Away.mvPolynomialQuotientEquiv (Localization.Away Δ) Δ).restrictScalars k
  rw [e.trdeg_eq]
  exact trdeg_localization_le (Submonoid.powers Δ)


section TensorPowers

variable (B A : Type u) [CommRing B] [CommRing A] [Algebra B A]

/-- Coordinate algebra of the `n`-fold fibre product: the zero-fold power is the
base algebra and the successor is a tensor product. `CommAlgCat` is used only
as a bundle of a ring and an algebra structure, not for any scheme machinery. -/
def tensorPower : ℕ → CommAlgCat.{u} B
  | 0 => CommAlgCat.of B B
  | n + 1 => CommAlgCat.of B (tensorPower n ⊗[B] A)

/-- Restriction of scalars on the bundled tensor-power coordinate algebra. -/
instance tensorPowerAlgebra (k : Type u) [CommRing k] [Algebra k B] (n : ℕ) :
    Algebra k (tensorPower B A n) := Algebra.compHom _ (algebraMap k B)

instance tensorPowerTower (k : Type u) [CommRing k] [Algebra k B] (n : ℕ) :
    IsScalarTower k B (tensorPower B A n) := by
  apply IsScalarTower.of_algebraMap_eq'
  rfl

/-- Forming a residue-field fibre commutes with the successor tensor product. -/
def fibreTensorPowerSucc (p : Ideal B) [p.IsPrime] (n : ℕ) :
    p.Fiber (tensorPower B A (n + 1)) ≃ₐ[p.ResidueField]
      (p.Fiber (tensorPower B A n)) ⊗[p.ResidueField] (p.Fiber A) :=
  (Algebra.TensorProduct.assoc B B p.ResidueField p.ResidueField
    (tensorPower B A n) A).symm.trans
      (Algebra.TensorProduct.cancelBaseChange B p.ResidueField p.ResidueField
        (p.Fiber (tensorPower B A n)) A).symm

/-- A nonempty fibre has nonempty tensor powers, including the zero-fold power. -/
theorem nontrivial_fibre_tensorPower (p : Ideal B) [p.IsPrime]
    [Nontrivial (p.Fiber A)] (n : ℕ) :
    Nontrivial (p.Fiber (tensorPower B A n)) := by
  induction n with
  | zero =>
      exact (Algebra.TensorProduct.rid B p.ResidueField p.ResidueField).symm.injective.nontrivial
  | succ n ih =>
      let : Nontrivial (p.Fiber (tensorPower B A n)) := ih
      exact (fibreTensorPowerSucc B A p n).symm.injective.nontrivial

/-- The `n` independent fibre factors contribute at least `n` times the
transcendence degree of one fibre. There is no geometric-integrality assumption. -/
theorem mul_trdeg_le_fibre_tensorPower (p : Ideal B) [p.IsPrime]
    [Nontrivial (p.Fiber A)] (n : ℕ) :
    (n : Cardinal.{u}) * Algebra.trdeg p.ResidueField (p.Fiber A) ≤
      Algebra.trdeg p.ResidueField (p.Fiber (tensorPower B A n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      let : Nontrivial (p.Fiber (tensorPower B A n)) := nontrivial_fibre_tensorPower B A p n
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      calc
        (n : Cardinal.{u}) * Algebra.trdeg p.ResidueField (p.Fiber A) +
            Algebra.trdeg p.ResidueField (p.Fiber A) ≤
            Algebra.trdeg p.ResidueField (p.Fiber (tensorPower B A n)) +
              Algebra.trdeg p.ResidueField (p.Fiber A) := add_le_add ih le_rfl
        _ ≤ Algebra.trdeg p.ResidueField
            ((p.Fiber (tensorPower B A n)) ⊗[p.ResidueField] (p.Fiber A)) :=
          trdeg_add_le_tensor
        _ = _ := (fibreTensorPowerSucc B A p n).trdeg_eq.symm

variable (k : Type u) [Field k] [Algebra k B]

/-- The essential algebraic moment bridge. A positive-dimensional fibre over
`p` contributes at least one independent parameter in each of the `s` copies,
in addition to all the parameters of `B/p`. -/
theorem base_trdeg_add_le_tensorPower (p : Ideal B) [p.IsPrime] (s : ℕ)
    (hp : Algebra.Transcendental p.ResidueField (p.Fiber A)) :
    Algebra.trdeg k (B ⧸ p) + (s : Cardinal.{u}) ≤
      Algebra.trdeg k (tensorPower B A s) := by
  let : Algebra.Transcendental p.ResidueField (p.Fiber A) := hp
  let : Nontrivial (p.Fiber A) :=
    (Algebra.injective_of_transcendental (R := p.ResidueField) (A := p.Fiber A)).nontrivial
  let : Nontrivial (p.Fiber (tensorPower B A s)) := nontrivial_fibre_tensorPower B A p s
  apply base_trdeg_add_le_of_fibre
  calc
    (s : Cardinal.{u}) = (s : Cardinal.{u}) * 1 := (mul_one _).symm
    _ ≤ (s : Cardinal.{u}) * Algebra.trdeg p.ResidueField (p.Fiber A) :=
      mul_le_mul le_rfl (Cardinal.one_le_iff_pos.mpr (trdeg_pos p.ResidueField (p.Fiber A)))
        zero_le zero_le
    _ ≤ _ := mul_trdeg_le_fibre_tensorPower B A p s

/-- Natural-number codimension version, ready to take `D = P + b*r`.
The component bound is on the tensor-power algebra, not on a diagonal copy. -/
theorem base_trdeg_le_sub_of_tensorPower (p : Ideal B) [p.IsPrime] (s D : ℕ)
    (hp : Algebra.Transcendental p.ResidueField (p.Fiber A))
    (hD : Algebra.trdeg k (tensorPower B A s) ≤ D) :
    Algebra.trdeg k (B ⧸ p) ≤ (D - s : ℕ) := by
  have h := (base_trdeg_add_le_tensorPower B A k p s hp).trans hD
  have hfin : Algebra.trdeg k (B ⧸ p) < Cardinal.aleph0 :=
    (le_self_add.trans h).trans_lt Cardinal.natCast_lt_aleph0
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.mp hfin
  rw [hd] at h ⊢
  have hn : d + s ≤ D := by exact_mod_cast h
  exact_mod_cast (Nat.le_sub_of_add_le hn)

end TensorPowers

section ConstructibleClosure

open Set Topology

/-- Constructible subsets are clopen for the constructible (patch) topology. -/
theorem isClopen_constructibleTopology {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {s : Set X} (hs : Topology.IsConstructible s) :
    @IsClopen X (constructibleTopology X) s := by
  induction hs using Topology.IsConstructible.empty_union_induction with
  | open_retrocompact U hU hUc =>
      have hc : IsCompact U := hUc.isCompact
      refine ⟨?_, hc.isOpen_constructibleTopology_of_isOpen hU⟩
      apply (@isOpen_compl_iff X U (constructibleTopology X)).mp
      apply IsCompact.isOpen_constructibleTopology_of_isClosed
      · simpa only [compl_compl] using hc
      · exact hU.isClosed_compl
  | union s hs t ht ihs iht =>
      exact @IsClopen.union X (constructibleTopology X) _ _ ihs iht
  | compl s hs ih => exact @IsClopen.compl X (constructibleTopology X) _ ih

/-- Every point in the closure of a constructible subset of an affine spectrum
is a specialization of a point of the subset. The proof uses compactness of the
patch topology, not Chevalley or a scheme-theoretic dimension theorem. -/
theorem exists_generization_mem_of_mem_closure {R : Type u} [CommRing R]
    {s : Set (PrimeSpectrum R)} (hs : Topology.IsConstructible s)
    {p : PrimeSpectrum R} (hp : p ∈ closure s) :
    ∃ q ∈ s, q ≤ p := by
  let X := WithConstructibleTopology (PrimeSpectrum R)
  let t : Set X := WithTopology.ofTopology ⁻¹' s
  have ht : IsCompact t := by
    apply IsClosed.isCompact
    rw [WithConstructibleTopology.isClosed_iff]
    exact (isClopen_constructibleTopology hs).1
  let U : p.asIdeal.primeCompl → Set X := fun r =>
    WithTopology.ofTopology ⁻¹' (PrimeSpectrum.basicOpen (r : R))
  have hU (r : p.asIdeal.primeCompl) : IsClosed (U r) := by
    rw [WithConstructibleTopology.isClosed_iff]
    exact (isClopen_constructibleTopology
      ((PrimeSpectrum.isCompact_basicOpen (r : R)).isConstructible
        PrimeSpectrum.isOpen_basicOpen)).1
  have hfinite (v : Finset p.asIdeal.primeCompl) : (t ∩ ⋂ i ∈ v, U i).Nonempty := by
    have ho : IsOpen (⋂ i ∈ v, (PrimeSpectrum.basicOpen (i : R) : Set (PrimeSpectrum R))) :=
      isOpen_biInter_finset fun i _ => PrimeSpectrum.isOpen_basicOpen
    have hpU : p ∈ ⋂ i ∈ v, (PrimeSpectrum.basicOpen (i : R) : Set (PrimeSpectrum R)) := by
      simp only [mem_iInter]
      exact fun i _ => i.2
    obtain ⟨q, hqU, hqs⟩ := (mem_closure_iff.mp hp) _ ho hpU
    refine ⟨WithTopology.toTopology _ q, hqs, ?_⟩
    simpa only [mem_iInter, mem_preimage, U] using hqU
  obtain ⟨q, hqs, hqU⟩ := ht.inter_iInter_nonempty U hU hfinite
  refine ⟨WithTopology.ofTopology q, hqs, ?_⟩
  intro r hr
  by_contra hrp
  exact (Set.mem_iInter.mp hqU ⟨r, hrp⟩) hr

/-- The generic point of each component of the closure of a constructible
locus belongs to that locus. This is the precise generic-point step in the
usual geometric proof. -/
theorem minimalPrime_vanishingIdeal_mem {R : Type u} [CommRing R]
    {S : Set (PrimeSpectrum R)} (hS : Topology.IsConstructible S)
    {p : Ideal R} (hp : p ∈ (PrimeSpectrum.vanishingIdeal S).minimalPrimes) :
    (⟨p, hp.isPrime⟩ : PrimeSpectrum R) ∈ S := by
  have hpcl : (⟨p, hp.isPrime⟩ : PrimeSpectrum R) ∈ closure S := by
    rw [← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
    exact hp.le
  obtain ⟨q, hq, hqp⟩ := exists_generization_mem_of_mem_closure hS hpcl
  have hIq : PrimeSpectrum.vanishingIdeal S ≤ q.asIdeal := by
    intro r hr
    exact (PrimeSpectrum.mem_vanishingIdeal S r).mp hr q hq
  have heq : q = (⟨p, hp.isPrime⟩ : PrimeSpectrum R) :=
    hqp.antisymm (hp.2 ⟨q.isPrime, hIq⟩ hqp)
  exact heq ▸ hq

variable {k B : Type u} [Field k] [CommRing B] [Algebra k B]

/-- A transcendence-degree bound on all points of a constructible locus bounds
the coordinate algebra of its affine closure. Constructibility is essential:
all closed points of an affine line are a counterexample without it. -/
theorem trdeg_quotient_vanishingIdeal_le {S : Set (PrimeSpectrum B)}
    (hS : Topology.IsConstructible S) (d : Cardinal.{u})
    (h : ∀ p ∈ S, Algebra.trdeg k (B ⧸ p.asIdeal) ≤ d) :
    Algebra.trdeg k (B ⧸ PrimeSpectrum.vanishingIdeal S) ≤ d := by
  let I := PrimeSpectrum.vanishingIdeal S
  apply trdeg_le_of_prime_quotients
  intro q hq
  let : q.IsPrime := hq
  let f : B →ₐ[k] (B ⧸ I) ⧸ q := (Ideal.Quotient.mkₐ k q).comp (Ideal.Quotient.mkₐ k I)
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  let p := RingHom.ker f.toRingHom
  have hp : p.IsPrime := RingHom.ker_isPrime f.toRingHom
  have hIp : I ≤ p := by
    intro x hx
    change f x = 0
    simp only [f, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  have hpcl : (⟨p, hp⟩ : PrimeSpectrum B) ∈ closure S := by
    rw [← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
    exact hIp
  obtain ⟨z, hz, hzp⟩ := exists_generization_mem_of_mem_closure hS hpcl
  calc
    Algebra.trdeg k ((B ⧸ I) ⧸ q) = Algebra.trdeg k (B ⧸ p) :=
      (Ideal.quotientKerAlgEquivOfSurjective hf).trdeg_eq.symm
    _ ≤ Algebra.trdeg k (B ⧸ z.asIdeal) :=
      trdeg_le_of_surjective (Ideal.Quotient.factorₐ k hzp)
        (Ideal.Quotient.factor_surjective hzp)
    _ ≤ d := h z hz

/-- Any subset of a controlled constructible locus has a controlled closure.
This allows one to use only bad closed points, or points valued in a chosen
algebraic closure, without re-proving constructibility for that subset. -/
theorem trdeg_quotient_vanishingIdeal_le_of_subset {S T : Set (PrimeSpectrum B)}
    (hST : T ⊆ S) (hS : Topology.IsConstructible S) (d : Cardinal.{u})
    (h : ∀ p ∈ S, Algebra.trdeg k (B ⧸ p.asIdeal) ≤ d) :
    Algebra.trdeg k (B ⧸ PrimeSpectrum.vanishingIdeal T) ≤ d := by
  have hI := PrimeSpectrum.vanishingIdeal_anti_mono hST
  exact (trdeg_le_of_surjective (Ideal.Quotient.factorₐ k hI)
    (Ideal.Quotient.factor_surjective hI)).trans
      (trdeg_quotient_vanishingIdeal_le hS d h)

end ConstructibleClosure

section Codimension

open Set Topology

variable (k B A : Type u) [Field k] [CommRing B] [CommRing A]
  [Algebra k B] [Algebra B A]

/-- Positive-dimensional fibres expressed entirely in coordinate algebras.
For finite-type families this is equivalent to positive dimension after
extending each residue field to its algebraic closure. -/
def badFibreLocus : Set (PrimeSpectrum B) :=
  {p | Algebra.Transcendental p.asIdeal.ResidueField (p.asIdeal.Fiber A)}

/-- Exact comparison with the geometric fibre over an algebraic closure of
the residue field. Thus `badFibreLocus` is not merely a convenient sufficient
condition for geometric badness. -/
theorem mem_badFibreLocus_iff_geometric [Algebra.FiniteType B A] (p : PrimeSpectrum B) :
    p ∈ badFibreLocus B A ↔
      0 < ringKrullDim (AlgebraicClosure p.asIdeal.ResidueField ⊗[p.asIdeal.ResidueField]
        (p.asIdeal.Fiber A)) :=
  (geometric_ringKrullDim_pos_iff (AlgebraicClosure p.asIdeal.ResidueField)).symm

/-- Codimension bridge for any constructible locus of positive-dimensional
fibres. The input bound is allowed component by component on the `s`-fold
fibre product; the output is the trdeg bound required by the fixed-variety
point-count theorem. Constructibility is an explicit input, not an axiom. -/
theorem codimension_of_constructible_badLocus (s D : ℕ)
    (hD : ∀ q ∈ minimalPrimes (tensorPower B A s),
      Algebra.trdeg k ((tensorPower B A s) ⧸ q) ≤ D)
    {S : Set (PrimeSpectrum B)} (hS : Topology.IsConstructible S)
    (hbad : S ⊆ badFibreLocus B A) :
    Algebra.trdeg k (B ⧸ PrimeSpectrum.vanishingIdeal S) ≤ (D - s : ℕ) := by
  apply trdeg_quotient_vanishingIdeal_le hS
  intro p hp
  exact base_trdeg_le_sub_of_tensorPower B A k p.asIdeal s D (hbad hp)
    (trdeg_le_of_minimalPrimes _ hD)

/-- The full affine bad-locus closure bound, with only constructibility left to
the separate Chevalley/quasi-finite-locus interface. -/
theorem codimension_badFibreLocus (s D : ℕ)
    (hD : ∀ q ∈ minimalPrimes (tensorPower B A s),
      Algebra.trdeg k ((tensorPower B A s) ⧸ q) ≤ D)
    (hbad : Topology.IsConstructible (badFibreLocus B A)) :
    Algebra.trdeg k (B ⧸ PrimeSpectrum.vanishingIdeal (badFibreLocus B A)) ≤ (D - s : ℕ) :=
  codimension_of_constructible_badLocus k B A s D hD hbad Subset.rfl

/-- If the putative codimension is larger than the total dimension bound,
there cannot be a bad fibre. This is the unsaturated version of `D - s`. -/
theorem badFibreLocus_eq_empty_of_lt (s D : ℕ)
    (hD : Algebra.trdeg k (tensorPower B A s) ≤ D) (hDs : D < s) :
    badFibreLocus B A = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have h := (base_trdeg_add_le_tensorPower B A k p.asIdeal s hp).trans hD
  have hsD : s ≤ D := by
    exact_mod_cast ((le_add_self : (s : Cardinal.{u}) ≤
      Algebra.trdeg k (B ⧸ p.asIdeal) + s).trans h)
  exact (Nat.not_le_of_lt hDs) hsD

end Codimension

section QuasiaffineCharts

open Set Topology

variable (k B : Type u) [Field k] [CommRing B] [Algebra k B]
  {ι : Type u} (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra B (A i)]

/-- Chartwise codimension bridge. In a finite affine cover of a quasiaffine
family, a positive-dimensional fibre is positive-dimensional on some chart.
Only the pure `s`-fold power of that chart is needed, not a choice of mutually
isomorphic geometric irreducible components. -/
theorem codimension_of_constructible_chart_badLocus (s D : ℕ)
    (hD : ∀ i, ∀ q ∈ minimalPrimes (tensorPower B (A i) s),
      Algebra.trdeg k ((tensorPower B (A i) s) ⧸ q) ≤ D)
    {S : Set (PrimeSpectrum B)} (hS : Topology.IsConstructible S)
    (hbad : ∀ p ∈ S, ∃ i, p ∈ badFibreLocus B (A i)) :
    Algebra.trdeg k (B ⧸ PrimeSpectrum.vanishingIdeal S) ≤ (D - s : ℕ) := by
  apply trdeg_quotient_vanishingIdeal_le hS
  intro p hp
  obtain ⟨i, hi⟩ := hbad p hp
  exact base_trdeg_le_sub_of_tensorPower B (A i) k p.asIdeal s D hi
    (trdeg_le_of_minimalPrimes _ (hD i))

/-- Finite unions of principal inequality charts have the same codimension
bound. Constructibility of each chart's bad locus is supplied separately. -/
theorem codimension_finite_chart_union [Finite ι] (s D : ℕ)
    (hD : ∀ i, ∀ q ∈ minimalPrimes (tensorPower B (A i) s),
      Algebra.trdeg k ((tensorPower B (A i) s) ⧸ q) ≤ D)
    (hc : ∀ i, Topology.IsConstructible (badFibreLocus B (A i))) :
    Algebra.trdeg k (B ⧸ PrimeSpectrum.vanishingIdeal (⋃ i, badFibreLocus B (A i))) ≤
      (D - s : ℕ) := by
  apply codimension_of_constructible_chart_badLocus k B A s D hD (.iUnion hc)
  intro p hp
  exact Set.mem_iUnion.mp hp

end QuasiaffineCharts

end Erdos571.AlgebraicLower.Dimension
