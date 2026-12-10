import Mathlib

/-!
# Polynomial constructible point sets

A constructible description is a finite union of basic pieces, each consisting of finitely
many polynomial equalities and one polynomial inequation.  The coefficients are in an arbitrary
commutative ring (in particular, `ℤ` or a field).  This file adds pointwise evaluation semantics
to Mathlib's `PrimeSpectrum.ConstructibleSetData`; the description itself is independent of the
field in which it is interpreted.
-/

noncomputable section

namespace Erdos571LowerAudit

open MvPolynomial PrimeSpectrum

universe u v w

/-- A basic polynomial condition: finitely many equalities and one inequation. -/
abbrev BasicPolynomialCondition (R : Type u) [CommRing R] (σ : Type v) :=
  BasicConstructibleSetData (MvPolynomial σ R)

/-- A finite union of basic polynomial conditions. -/
abbrev PolynomialConstructible (R : Type u) [CommRing R] (σ : Type v) :=
  ConstructibleSetData (MvPolynomial σ R)

namespace BasicPolynomialCondition

variable {R K L : Type*} [CommRing R] [CommRing K] [CommRing L] {σ τ : Type*}

/-- Evaluation semantics, with an explicit coefficient homomorphism. -/
def Holds (B : BasicPolynomialCondition R σ) (φ : R →+* K) (x : σ → K) : Prop :=
  (∀ i, eval₂ φ x (B.g i) = 0) ∧ eval₂ φ x B.f ≠ 0

@[simp] theorem holds_map (B : BasicPolynomialCondition R σ) (φ : R →+* K)
    (ψ : K →+* L) (x : σ → L) :
    Holds (B.map (MvPolynomial.map φ)) ψ x ↔ B.Holds (ψ.comp φ) x := by
  simp [Holds, BasicConstructibleSetData.map, eval₂_map]

@[simp] theorem holds_rename (B : BasicPolynomialCondition R σ) (f : σ → τ)
    (φ : R →+* K) (x : τ → K) :
    Holds (B.map (rename f).toRingHom) φ x ↔ B.Holds φ (x ∘ f) := by
  simp [Holds, BasicConstructibleSetData.map, eval₂_rename]

theorem holds_comp_iff (B : BasicPolynomialCondition R σ) (φ : R →+* K)
    (ψ : K →+* L) (hψ : Function.Injective ψ) (x : σ → K) :
    B.Holds (ψ.comp φ) (ψ ∘ x) ↔ B.Holds φ x := by
  simp only [Holds, ← eval₂_comp_left]
  simp only [ne_eq, ← map_zero ψ, hψ.eq_iff]

end BasicPolynomialCondition

namespace PolynomialConstructible

variable {R K L : Type*} [CommRing R] [CommRing K] [CommRing L] {σ τ : Type*}

/-- Semantic membership in the finite union. -/
def Holds (S : PolynomialConstructible R σ) (φ : R →+* K) (x : σ → K) : Prop :=
  ∃ B ∈ S, BasicPolynomialCondition.Holds B φ x

/-- The set of geometric points satisfying a fixed description. -/
def points (S : PolynomialConstructible R σ) (φ : R →+* K) : Set (σ → K) :=
  {x | S.Holds φ x}

@[simp] theorem mem_points (S : PolynomialConstructible R σ) (φ : R →+* K) (x : σ → K) :
    x ∈ S.points φ ↔ S.Holds φ x := Iff.rfl

/-- Change coefficients without changing the finite logical form. -/
def map (S : PolynomialConstructible R σ) (φ : R →+* K) : PolynomialConstructible K σ :=
  ConstructibleSetData.map (MvPolynomial.map φ) S

/-- Substitute variables. -/
def rename (S : PolynomialConstructible R σ) (f : σ → τ) : PolynomialConstructible R τ :=
  ConstructibleSetData.map (MvPolynomial.rename f).toRingHom S

@[simp] theorem holds_map (S : PolynomialConstructible R σ) (φ : R →+* K)
    (ψ : K →+* L) (x : σ → L) :
    (S.map φ).Holds ψ x ↔ S.Holds (ψ.comp φ) x := by
  simp [Holds, map, ConstructibleSetData.map]

@[simp] theorem holds_rename (S : PolynomialConstructible R σ) (f : σ → τ)
    (φ : R →+* K) (x : τ → K) :
    (S.rename f).Holds φ x ↔ S.Holds φ (x ∘ f) := by
  simp [Holds, rename, ConstructibleSetData.map, BasicPolynomialCondition.Holds,
    BasicConstructibleSetData.map, eval₂_rename]

theorem holds_comp_iff (S : PolynomialConstructible R σ) (φ : R →+* K)
    (ψ : K →+* L) (hψ : Function.Injective ψ) (x : σ → K) :
    S.Holds (ψ.comp φ) (ψ ∘ x) ↔ S.Holds φ x := by
  simp only [Holds, BasicPolynomialCondition.holds_comp_iff _ _ _ hψ]

/-- A closed locus can be used directly, with the inequation `1 ≠ 0`.
No representation from the prime-field counting development is needed. -/
def ofEquations (p : Finset (MvPolynomial σ R)) : PolynomialConstructible R σ :=
  {⟨1, p.card, fun i => (p.equivFin.symm i).1⟩}

@[simp] theorem holds_ofEquations [Nontrivial K] (p : Finset (MvPolynomial σ R))
    (φ : R →+* K) (x : σ → K) :
    (ofEquations p).Holds φ x ↔ ∀ f ∈ p, eval₂ φ x f = 0 := by
  classical
  simp only [Holds, ofEquations, Finset.mem_singleton, exists_eq_left,
    BasicPolynomialCondition.Holds, eval₂_one, ne_eq, one_ne_zero, not_false_eq_true, and_true]
  constructor
  · intro h f hf
    simpa using h (p.equivFin ⟨f, hf⟩)
  · intro h i
    exact h _ (p.equivFin.symm i).2

/-- A fixed polynomial family with parameter coordinates `α` and witness coordinates `β`. -/
def fiber {α β : Type*} (S : PolynomialConstructible R (α ⊕ β))
    (φ : R →+* K) (t : α → K) : Set (β → K) :=
  {z | S.Holds φ (Sum.elim t z)}

end PolynomialConstructible

section Spectrum

variable {R K : Type*} [CommRing R] [Field K] {σ : Type*}

/-- The prime kernel of the evaluation of a tuple; it need not be maximal over `R`. -/
def evaluationPrime (φ : R →+* K) (x : σ → K) : PrimeSpectrum (MvPolynomial σ R) :=
  ⟨RingHom.ker (eval₂Hom φ x), RingHom.ker_isPrime _⟩

@[simp] theorem mem_evaluationPrime (φ : R →+* K) (x : σ → K) (p : MvPolynomial σ R) :
    p ∈ (evaluationPrime φ x).asIdeal ↔ eval₂ φ x p = 0 := Iff.rfl

@[simp] theorem evaluationPrime_mem_basic (B : BasicPolynomialCondition R σ)
    (φ : R →+* K) (x : σ → K) :
    evaluationPrime φ x ∈ B.toSet ↔ B.Holds φ x := by
  simp [BasicConstructibleSetData.toSet, mem_zeroLocus, Set.range_subset_iff,
    BasicPolynomialCondition.Holds]

@[simp] theorem evaluationPrime_mem_constructible (S : PolynomialConstructible R σ)
    (φ : R →+* K) (x : σ → K) :
    evaluationPrime φ x ∈ S.toSet ↔ S.Holds φ x := by
  simp [ConstructibleSetData.toSet, PolynomialConstructible.Holds]

@[simp] theorem comap_evaluationPrime_rename {τ : Type*} (f : σ → τ)
    (φ : R →+* K) (x : τ → K) :
    comap (MvPolynomial.rename f).toRingHom (evaluationPrime φ x) =
      evaluationPrime φ (x ∘ f) := by
  ext p
  simp [Ideal.mem_comap, eval₂_rename]

end Spectrum

end Erdos571LowerAudit
