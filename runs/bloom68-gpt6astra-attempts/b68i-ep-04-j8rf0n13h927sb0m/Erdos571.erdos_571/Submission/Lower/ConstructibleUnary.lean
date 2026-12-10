import Submission.Lower.ConstructibleProjection

/-!
# Unary constructible sets

Over an infinite field a unary constructible set is finite or cofinite.  Its finite
cardinality is bounded by the sum of the degrees of its equality polynomials. For a family,
we first view its polynomials as univariate polynomials over the parameter polynomial ring;
coefficient specialization can only lower these fixed degrees.
-/

noncomputable section

namespace Erdos571LowerAudit

open MvPolynomial PrimeSpectrum
open scoped BigOperators

/-- Regard a polynomial in one variable as an ordinary polynomial. -/
def unaryPolynomial {R : Type*} [CommRing R] :
    MvPolynomial Unit R →+* Polynomial R :=
  eval₂Hom Polynomial.C (fun _ => Polynomial.X)

@[simp] theorem eval_unaryPolynomial {R K : Type*} [CommRing R] [CommRing K]
    (φ : R →+* K) (x : K) (p : MvPolynomial Unit R) :
    Polynomial.eval₂ φ x (unaryPolynomial p) = eval₂ φ (fun _ => x) p := by
  have h : (Polynomial.eval₂RingHom φ x).comp unaryPolynomial =
      eval₂Hom φ (fun _ : Unit => x) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [unaryPolynomial]
    · intro i; simp [unaryPolynomial]
  exact DFunLike.congr_fun h p

/-- Regard the final coordinate as a univariate variable, leaving all parameters formal. -/
def parametricUnary {R α : Type*} [CommRing R] :
    MvPolynomial (α ⊕ Unit) R →+* Polynomial (MvPolynomial α R) :=
  eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (Sum.elim (fun a => Polynomial.C (X a)) (fun _ => Polynomial.X))

/-- Specialize only the coefficients of that univariate polynomial. -/
def specializedUnary {R K α : Type*} [CommRing R] [CommRing K]
    (φ : R →+* K) (t : α → K) :
    MvPolynomial (α ⊕ Unit) R →+* Polynomial K :=
  (Polynomial.mapRingHom (eval₂Hom φ t)).comp parametricUnary

@[simp] theorem eval_specializedUnary {R K α : Type*} [CommRing R] [CommRing K]
    (φ : R →+* K) (t : α → K) (x : K) (p : MvPolynomial (α ⊕ Unit) R) :
    (specializedUnary φ t p).eval x = eval₂ φ (Sum.elim t (fun _ => x)) p := by
  have h : (Polynomial.evalRingHom x).comp (specializedUnary φ t) =
      eval₂Hom φ (Sum.elim t (fun _ => x)) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [specializedUnary, parametricUnary]
    · intro i; cases i <;> simp [specializedUnary, parametricUnary]
  exact DFunLike.congr_fun h p

theorem specializedUnary_natDegree_le {R K α : Type*} [CommRing R] [CommRing K]
    (φ : R →+* K) (t : α → K) (p : MvPolynomial (α ⊕ Unit) R) :
    (specializedUnary φ t p).natDegree ≤ (parametricUnary p).natDegree :=
  Polynomial.natDegree_map_le

namespace UnaryCondition

variable {K ι : Type*} [Field K]

/-- Solutions of finitely many unary equations and one inequation. -/
def points (g : ι → Polynomial K) (f : Polynomial K) : Set K :=
  {x | (∀ i, (g i).eval x = 0) ∧ f.eval x ≠ 0}

theorem zeroSet_finite {p : Polynomial K} (hp : p ≠ 0) :
    Set.Finite {x | p.eval x = 0} :=
  Polynomial.finite_setOfPred_isRoot hp

theorem zeroSet_ncard_le {p : Polynomial K} (hp : p ≠ 0) :
    Set.ncard {x | p.eval x = 0} ≤ p.natDegree := by
  classical
  have hsub : {x | p.eval x = 0} ⊆ (p.roots.toFinset : Set K) := by
    intro x hx
    simpa only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp,
      Polynomial.IsRoot, Set.mem_ofPred_eq] using hx
  calc
    _ ≤ (p.roots.toFinset : Set K).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = p.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ p.natDegree := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)

theorem finite_of_nonzero_equality (g : ι → Polynomial K) (f : Polynomial K)
    (i : ι) (hi : g i ≠ 0) : (points g f).Finite :=
  (zeroSet_finite hi).subset (fun _ hx => hx.1 i)

theorem cofinite_of_zero_equalities (g : ι → Polynomial K) (f : Polynomial K)
    (hg : ∀ i, g i = 0) (hf : f ≠ 0) : (points g f)ᶜ.Finite := by
  simpa [points, hg, Set.compl_ofPred] using zeroSet_finite hf

theorem finite_or_cofinite (g : ι → Polynomial K) (f : Polynomial K) :
    (points g f).Finite ∨ (points g f)ᶜ.Finite := by
  classical
  by_cases hg : ∀ i, g i = 0
  · by_cases hf : f = 0
    · left; simp [points, hf]
    · exact Or.inr (cofinite_of_zero_equalities g f hg hf)
  · obtain ⟨i, hi⟩ := not_forall.mp hg
    exact Or.inl (finite_of_nonzero_equality g f i hi)

theorem zero_equalities_of_infinite (g : ι → Polynomial K) (f : Polynomial K)
    (h : (points g f).Infinite) : (∀ i, g i = 0) ∧ f ≠ 0 := by
  constructor
  · intro i
    by_contra hi
    exact h (finite_of_nonzero_equality g f i hi)
  · intro hf
    apply h
    simp [points, hf]

theorem infinite_iff [Infinite K] (g : ι → Polynomial K) (f : Polynomial K) :
    (points g f).Infinite ↔ (∀ i, g i = 0) ∧ f ≠ 0 := by
  refine ⟨zero_equalities_of_infinite g f, fun h => ?_⟩
  exact Set.infinite_of_finite_compl (cofinite_of_zero_equalities g f h.1 h.2)

/-- The finite case needs only the degrees of equality polynomials, not the inequality. -/
theorem ncard_le [Infinite K] [Fintype ι] (g : ι → Polynomial K) (f : Polynomial K)
    (h : (points g f).Finite) : (points g f).ncard ≤ ∑ i, (g i).natDegree := by
  classical
  by_cases hg : ∀ i, g i = 0
  · have hf : f = 0 := by
      by_contra hf
      exact ((infinite_iff g f).mpr ⟨hg, hf⟩) h
    simp [points, hf]
  · obtain ⟨i, hi⟩ := not_forall.mp hg
    exact (Set.ncard_le_ncard (fun _ hx => hx.1 i) (zeroSet_finite hi)).trans
      ((zeroSet_ncard_le hi).trans (Finset.single_le_sum (f := fun j => (g j).natDegree) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)))

end UnaryCondition

/-- A finite union of finite-or-cofinite sets is finite or cofinite. -/
theorem finite_or_cofinite_biUnion {ι K : Type*} (s : Finset ι) (A : ι → Set K)
    (h : ∀ i ∈ s, (A i).Finite ∨ (A i)ᶜ.Finite) :
    (⋃ i ∈ s, A i).Finite ∨ (⋃ i ∈ s, A i)ᶜ.Finite := by
  classical
  by_cases hf : ∀ i ∈ s, (A i).Finite
  · exact Or.inl (s.finite_toSet.biUnion hf)
  · push Not at hf
    obtain ⟨i, hi, hif⟩ := hf
    exact Or.inr (((h i hi).resolve_left hif).subset
      (Set.compl_subset_compl.mpr (Set.subset_iUnion₂ (s := fun i _ => A i) i hi)))

theorem exists_infinite_of_biUnion {ι K : Type*} (s : Finset ι) (A : ι → Set K)
    (h : (⋃ i ∈ s, A i).Infinite) : ∃ i ∈ s, (A i).Infinite := by
  classical
  by_contra hn
  push Not at hn
  exact h (s.finite_toSet.biUnion hn)

namespace PolynomialConstructible

variable {R K α : Type*} [CommRing R] [Field K]

/-- Unary solutions, represented as field elements rather than functions on `Unit`. -/
def unaryPoints (S : PolynomialConstructible R Unit) (φ : R →+* K) : Set K :=
  {x | S.Holds φ (fun _ => x)}

/-- A unary fiber, with parameter values fixed. -/
def unaryFiber (S : PolynomialConstructible R (α ⊕ Unit)) (φ : R →+* K)
    (t : α → K) : Set K := {x | S.Holds φ (Sum.elim t (fun _ => x))}

theorem unaryPoints_eq_biUnion (S : PolynomialConstructible R Unit) (φ : R →+* K) :
    S.unaryPoints φ = ⋃ B ∈ S, UnaryCondition.points
      (fun i => (unaryPolynomial (B.g i)).map φ) ((unaryPolynomial B.f).map φ) := by
  ext x
  simp [unaryPoints, Holds, UnaryCondition.points, BasicPolynomialCondition.Holds,
    Polynomial.eval_map]
  aesop

theorem unaryFiber_eq_biUnion (S : PolynomialConstructible R (α ⊕ Unit))
    (φ : R →+* K) (t : α → K) :
    S.unaryFiber φ t = ⋃ B ∈ S, UnaryCondition.points
      (fun i => specializedUnary φ t (B.g i)) (specializedUnary φ t B.f) := by
  ext x
  simp [unaryFiber, Holds, UnaryCondition.points, BasicPolynomialCondition.Holds]
  aesop

/-- Qualitative unary constructibility: finite or cofinite. -/
theorem unaryPoints_finite_or_cofinite (S : PolynomialConstructible R Unit) (φ : R →+* K) :
    (S.unaryPoints φ).Finite ∨ (S.unaryPoints φ)ᶜ.Finite := by
  rw [unaryPoints_eq_biUnion]
  exact finite_or_cofinite_biUnion _ _ (fun _ _ => UnaryCondition.finite_or_cofinite _ _)

theorem unaryFiber_finite_or_cofinite (S : PolynomialConstructible R (α ⊕ Unit))
    (φ : R →+* K) (t : α → K) :
    (S.unaryFiber φ t).Finite ∨ (S.unaryFiber φ t)ᶜ.Finite := by
  rw [unaryFiber_eq_biUnion]
  exact finite_or_cofinite_biUnion _ _ (fun _ _ => UnaryCondition.finite_or_cofinite _ _)

/-- A field- and parameter-independent degree bound for finite unary fibers. -/
def unaryBound (S : PolynomialConstructible R (α ⊕ Unit)) : ℕ :=
  ∑ B ∈ S, ∑ i, (parametricUnary (B.g i)).natDegree

theorem unaryFiber_ncard_le [Infinite K] (S : PolynomialConstructible R (α ⊕ Unit))
    (φ : R →+* K) (t : α → K) (hf : (S.unaryFiber φ t).Finite) :
    (S.unaryFiber φ t).ncard ≤ S.unaryBound := by
  classical
  let A : BasicPolynomialCondition R (α ⊕ Unit) → Set K := fun B =>
    UnaryCondition.points (fun i => specializedUnary φ t (B.g i)) (specializedUnary φ t B.f)
  rw [unaryFiber_eq_biUnion] at hf ⊢
  change (⋃ B ∈ S, A B).ncard ≤ ∑ B ∈ S, ∑ i, (parametricUnary (B.g i)).natDegree
  refine (Finset.set_ncard_biUnion_le S A).trans (Finset.sum_le_sum ?_)
  intro B hB
  have hBfinite : (A B).Finite := hf.subset (by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨B, Set.mem_iUnion.mpr ⟨hB, hx⟩⟩)
  have hcount : (A B).ncard ≤ ∑ i, (specializedUnary φ t (B.g i)).natDegree :=
    UnaryCondition.ncard_le _ _ hBfinite
  exact hcount.trans (Finset.sum_le_sum (fun i _ => specializedUnary_natDegree_le φ t (B.g i)))

/-- An infinite unary projection has a piece whose equality polynomials vanish identically
and whose inequality polynomial is nonzero already over the coefficient field. -/
theorem exists_generic_unary_piece {E : Type*} [Field E]
    (S : PolynomialConstructible E Unit) (φ : E →+* K)
    (h : (S.unaryPoints φ).Infinite) :
    ∃ B ∈ S, (∀ i, unaryPolynomial (B.g i) = 0) ∧ unaryPolynomial B.f ≠ 0 := by
  rw [unaryPoints_eq_biUnion] at h
  obtain ⟨B, hB, hInf⟩ := exists_infinite_of_biUnion S _ h
  have hb := UnaryCondition.zero_equalities_of_infinite _ _ hInf
  refine ⟨B, hB, ?_, ?_⟩
  · intro i
    exact (Polynomial.map_injective φ φ.injective) (by simpa using hb.1 i)
  · intro hzero
    exact hb.2 (by simp [hzero])

/-- Every transcendental element over the coefficient field belongs to an infinite unary
constructible set. Infinitude may have been witnessed in a different field extension. -/
theorem holds_of_transcendental_of_infinite_unary {E L : Type*} [Field E] [Field L]
    [Algebra E L] (S : PolynomialConstructible E Unit) (φ : E →+* K)
    (h : (S.unaryPoints φ).Infinite) {x : L} (hx : Transcendental E x) :
    S.Holds (algebraMap E L) (fun _ => x) := by
  obtain ⟨B, hB, hg, hf⟩ := S.exists_generic_unary_piece φ h
  refine ⟨B, hB, ?_, ?_⟩
  · intro i
    rw [← eval_unaryPolynomial, hg, Polynomial.eval₂_zero]
  · rw [← eval_unaryPolynomial]
    intro hz
    apply hf
    change Polynomial.aeval x (unaryPolynomial B.f) = 0 at hz
    exact (transcendental_iff_injective.mp hx) (by simpa only [map_zero] using hz)

/-- Chevalley plus the unary classification, for an arbitrary coordinate projection. -/
theorem coordinateImage_finite_or_cofinite {σ : Type*} [Finite σ] [IsAlgClosed K]
    (S : PolynomialConstructible R σ) (i : σ) (φ : R →+* K) :
    ((fun z : σ → K => z i) '' S.points φ).Finite ∨
      ((fun z : σ → K => z i) '' S.points φ)ᶜ.Finite := by
  have heq : (fun z : σ → K => z i) '' S.points φ = (S.coordinateImage i).unaryPoints φ := by
    ext x
    simp [unaryPoints]
  rw [heq]
  exact unaryPoints_finite_or_cofinite _ _

end PolynomialConstructible

end Erdos571LowerAudit
