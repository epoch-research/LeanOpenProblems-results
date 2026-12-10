import Submission.ModelTheory.FieldCompactness
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.RingTheory.AlgebraicIndependent.Basic

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace TuranLower.ModelTheory

open FirstOrder FirstOrder.Language MvPolynomial

attribute [local instance 50] ZMod.algebra

universe v

private theorem freePrime_surjective (σ : Type*) :
    Function.Surjective (FreeCommRing.lift (X : σ → MvPolynomial σ (ZMod 2))) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective a
    exact ⟨z, by simp⟩
  | add p q hp hq =>
    obtain ⟨p, rfl⟩ := hp
    obtain ⟨q, rfl⟩ := hq
    exact ⟨p + q, by simp⟩
  | mul_X p i hp =>
    obtain ⟨p, rfl⟩ := hp
    exact ⟨p * FreeCommRing.of i, by simp⟩

/-- A ring term representing a polynomial over the prime field of characteristic two. -/
noncomputable def primeTerm {σ : Type*} (p : MvPolynomial σ (ZMod 2)) :
    Language.ring.Term σ :=
  Ring.termOfFreeCommRing ((freePrime_surjective σ p).choose)

@[simp] theorem realize_primeTerm {σ K : Type*} [CommRing K] [Ring.CompatibleRing K]
    [CharP K 2] (p : MvPolynomial σ (ZMod 2)) (x : σ → K) :
    (primeTerm p).realize x = aeval x p := by
  let f := FreeCommRing.lift (X : σ → MvPolynomial σ (ZMod 2))
  have hh : (aeval x).toRingHom.comp f = FreeCommRing.lift x := by
    apply FreeCommRing.hom_ext
    intro i
    simp [f]
  rw [primeTerm, Ring.realize_termOfFreeCommRing, ← hh]
  change aeval x (f _) = _
  rw [(freePrime_surjective σ p).choose_spec]

/-- Nonvanishing of a prime-field polynomial, as a formula. -/
noncomputable def primeNonzero {σ : Type*} (p : MvPolynomial σ (ZMod 2)) :
    Language.ring.Formula σ := (Term.equal (primeTerm p) 0).not

@[simp] theorem realize_primeNonzero {σ K : Type*} [CommRing K] [Ring.CompatibleRing K]
    [CharP K 2] (p : MvPolynomial σ (ZMod 2)) (x : σ → K) :
    (primeNonzero p).Realize x ↔ aeval x p ≠ 0 := by
  simp [primeNonzero]

private theorem freeCoeffs_surjective (σ R : Type*) [CommRing R] :
    Function.Surjective
      (FreeCommRing.lift (Sum.elim C X : R ⊕ σ → MvPolynomial σ R)) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨FreeCommRing.of (Sum.inl a), by simp⟩
  | add p q hp hq =>
    obtain ⟨p, rfl⟩ := hp
    obtain ⟨q, rfl⟩ := hq
    exact ⟨p + q, by simp⟩
  | mul_X p i hp =>
    obtain ⟨p, rfl⟩ := hp
    exact ⟨p * FreeCommRing.of (Sum.inr i), by simp⟩

/-- A polynomial term with its coefficients represented by extra named variables. -/
noncomputable def coeffTerm {σ R : Type*} [CommRing R] (p : MvPolynomial σ R) :
    Language.ring.Term (R ⊕ σ) :=
  Ring.termOfFreeCommRing ((freeCoeffs_surjective σ R p).choose)

@[simp] theorem realize_coeffTerm {σ R K : Type*} [CommRing R] [CommRing K]
    [Ring.CompatibleRing K] (f : R →+* K) (p : MvPolynomial σ R) (x : σ → K) :
    (coeffTerm p).realize (Sum.elim f x) = eval₂ f x p := by
  let g := FreeCommRing.lift (Sum.elim C X : R ⊕ σ → MvPolynomial σ R)
  have hh : (eval₂Hom f x).comp g = FreeCommRing.lift (Sum.elim f x) := by
    apply FreeCommRing.hom_ext
    intro i
    cases i <;> simp [g]
  rw [coeffTerm, Ring.realize_termOfFreeCommRing, ← hh]
  change eval₂ f x (g _) = _
  rw [(freeCoeffs_surjective σ R p).choose_spec]

noncomputable def coeffNonzero {σ R : Type*} [CommRing R] (p : MvPolynomial σ R) :
    Language.ring.Formula (R ⊕ σ) := (Term.equal (coeffTerm p) 0).not

@[simp] theorem realize_coeffNonzero {σ R K : Type*} [CommRing R] [CommRing K]
    [Ring.CompatibleRing K] (f : R →+* K) (p : MvPolynomial σ R) (x : σ → K) :
    (coeffNonzero p).Realize (Sum.elim f x) ↔ eval₂ f x p ≠ 0 := by
  simp [coeffNonzero]

/-- Tuple disequality, including the empty-tuple case. -/
noncomputable def tupleNe {α J : Type*} [Finite J] (x y : J → α) :
    Language.ring.Formula α :=
  Formula.iSup fun j => (Term.equal (Term.var (x j)) (Term.var (y j))).not

@[simp] theorem realize_tupleNe {α J K : Type*} [Finite J] [Language.ring.Structure K]
    (x y : J → α) (v : α → K) :
    (tupleNe x y).Realize v ↔ (v ∘ x) ≠ (v ∘ y) := by
  simp [tupleNe, funext_iff]

/-- Vanishing of a prime-field polynomial, as a formula. -/
noncomputable def primeZero {σ : Type*} (p : MvPolynomial σ (ZMod 2)) :
    Language.ring.Formula σ := Term.equal (primeTerm p) 0

@[simp] theorem realize_primeZero {σ K : Type*} [CommRing K] [Ring.CompatibleRing K]
    [CharP K 2] (p : MvPolynomial σ (ZMod 2)) (x : σ → K) :
    (primeZero p).Realize x ↔ aeval x p = 0 := by
  simp [primeZero]

end TuranLower.ModelTheory
