import Submission.Lower.Geometry.FiniteFibers

/-!
# Operations on fixed constructible presentations

Finite Boolean combinations, fixed systems of equations and inequations, and
existential quantification over a block of coordinates.  The latter uses the
proved geometric Chevalley bridge, rather than an assumed quantifier elimination
principle.
-/

noncomputable section

namespace Submission.Lower.Geometry

open MvPolynomial PrimeSpectrum Topology

variable {k K V P X : Type*} [CommRing k] [Field K] [Algebra k K]

namespace Presentation

/-- Choose polynomial data for an already proved constructible spectrum set. -/
def ofSet (s : Set (PrimeSpectrum (MvPolynomial V k))) (hs : IsConstructible s) :
    Presentation k V := (exists_constructibleSetData_iff.mpr hs).choose

@[simp] theorem toSet_ofSet (s : Set (PrimeSpectrum (MvPolynomial V k)))
    (hs : IsConstructible s) : (ofSet s hs).toSet = s :=
  (exists_constructibleSetData_iff.mpr hs).choose_spec

/-- Conjunction of two fixed presentations. -/
def inter (S T : Presentation k V) : Presentation k V :=
  ofSet (S.toSet ∩ T.toSet) (S.isConstructible_toSet.inter T.isConstructible_toSet)

@[simp] theorem realize_inter (S T : Presentation k V) (x : V → K) :
    (S.inter T).Realize x ↔ S.Realize x ∧ T.Realize x := by
  simp [Realize, inter]

/-- Finite conjunction. -/
def all {ι : Type*} [Finite ι] (S : ι → Presentation k V) : Presentation k V :=
  ofSet (⋂ i, (S i).toSet) (.iInter fun i => (S i).isConstructible_toSet)

@[simp] theorem realize_all {ι : Type*} [Finite ι] (S : ι → Presentation k V) (x : V → K) :
    (all S).Realize x ↔ ∀ i, (S i).Realize x := by
  simp [Realize, all]

/-- Finite disjunction, including the empty disjunction. -/
def any {ι : Type*} [Finite ι] (S : ι → Presentation k V) : Presentation k V :=
  ofSet (⋃ i, (S i).toSet) (.iUnion fun i => (S i).isConstructible_toSet)

@[simp] theorem realize_any {ι : Type*} [Finite ι] (S : ι → Presentation k V) (x : V → K) :
    (any S).Realize x ↔ ∃ i, (S i).Realize x := by
  simp [Realize, any]

/-- A polynomial equation. -/
def equation (p : MvPolynomial V k) : Presentation k V :=
  {⟨1, 1, fun _ => p⟩}

@[simp] theorem realize_equation (p : MvPolynomial V k) (x : V → K) :
    (equation p).Realize x ↔ aeval x p = 0 := by
  simp [realize_iff, equation]

/-- A polynomial inequation. -/
def inequation (p : MvPolynomial V k) : Presentation k V :=
  {⟨p, 0, Fin.elim0⟩}

@[simp] theorem realize_inequation (p : MvPolynomial V k) (x : V → K) :
    (inequation p).Realize x ↔ aeval x p ≠ 0 := by
  simp [realize_iff, inequation]

/-- An arbitrary fixed finite system of equations and inequations.  In
particular, inequations can express injectivity of a tuple of vertices. -/
def system {E N : Type*} [Finite E] [Finite N]
    (eqs : E → MvPolynomial V k) (neqs : N → MvPolynomial V k) : Presentation k V :=
  (all fun e => equation (eqs e)).inter (all fun n => inequation (neqs n))

@[simp] theorem realize_system {E N : Type*} [Finite E] [Finite N]
    (eqs : E → MvPolynomial V k) (neqs : N → MvPolynomial V k) (x : V → K) :
    (system eqs neqs).Realize x ↔
      (∀ e, aeval x (eqs e) = 0) ∧ (∀ n, aeval x (neqs n) ≠ 0) := by
  simp [system]

section Existential

variable [IsNoetherianRing k] [Finite P] [Finite X]

/-- Eliminate the fiber-coordinate block. -/
def existsFiber (S : Presentation k (P ⊕ X)) : Presentation k P := S.project Sum.inl

@[simp] theorem realize_existsFiber [IsAlgClosed K]
    (S : Presentation k (P ⊕ X)) (a : P → K) :
    S.existsFiber.Realize a ↔ ∃ x : X → K, S.Realize (Sum.elim a x) := by
  rw [existsFiber, realize_project]
  constructor
  · rintro ⟨y, hy, hya⟩
    refine ⟨y ∘ Sum.inr, ?_⟩
    have heq : Sum.elim a (y ∘ Sum.inr) = y := by
      funext v
      cases v with
      | inl p => exact (congrFun hya p).symm
      | inr x => rfl
    rwa [heq]
  · rintro ⟨x, hx⟩
    exact ⟨Sum.elim a x, hx, rfl⟩

end Existential

/-- The coordinate inclusion for the `i`th of `n` simultaneous solutions. -/
def copyMap {n : ℕ} (i : Fin n) : P ⊕ X → P ⊕ (Fin n × X) :=
  Sum.map id (fun x => (i, x))

/-- Injectivity of a tuple of vectors in a finite coordinate block.  A pair
of vectors is different if *some* coordinate differs; the disjunction matters
over algebraically closed fields. -/
def injectiveTuples {I B : Type*} [Finite I] [Finite B]
    (coord : I → B → V) : Presentation k V :=
  all fun ij : {ij : I × I // ij.1 ≠ ij.2} =>
    any fun b : B => inequation
      (MvPolynomial.X (coord ij.val.1 b) - MvPolynomial.X (coord ij.val.2 b))

@[simp] theorem realize_injectiveTuples {I B : Type*} [Finite I] [Finite B]
    (coord : I → B → V) (x : V → K) :
    (injectiveTuples (k := k) coord).Realize x ↔ Function.Injective (fun i b => x (coord i b)) := by
  classical
  simp only [injectiveTuples, realize_all, realize_any, realize_inequation,
    map_sub, aeval_X, sub_ne_zero]
  constructor
  · intro h i j hij
    by_contra hne
    obtain ⟨b, hb⟩ := h ⟨(i, j), hne⟩
    exact hb (congrFun hij b)
  · intro h ij
    by_contra! heq
    exact ij.property (h (funext heq))

/-- Data for `n` pairwise distinct points of a single fiber.  Distinctness of
vectors is a finite disjunction of coordinate inequations, not an inequation
asserting that every coordinate differs. -/
def copies [Finite X] (S : Presentation k (P ⊕ X)) (n : ℕ) :
    Presentation k (P ⊕ (Fin n × X)) :=
  (all fun i : Fin n => S.pullback (copyMap i)).inter
    (injectiveTuples fun (i : Fin n) (x : X) => Sum.inr (i, x))

/-- Exact semantics of the simultaneous-solution presentation. -/
theorem realize_copies [Finite X] (S : Presentation k (P ⊕ X)) (n : ℕ)
    (a : P → K) (x : Fin n → X → K) :
    (S.copies n).Realize (Sum.elim a (fun ix => x ix.1 ix.2)) ↔
      (∀ i, x i ∈ S.fiber a) ∧ Function.Injective x := by
  classical
  have heq (i : Fin n) :
      (Sum.elim a (fun ix => x ix.1 ix.2)) ∘ copyMap i = Sum.elim a (x i) := by
    funext v
    cases v <;> rfl
  simp only [copies, realize_inter, realize_all, realize_pullback, heq,
    mem_fiber, realize_injectiveTuples, Sum.elim_inr]

section ManyPoints

variable [IsNoetherianRing k] [Finite P] [Finite X]

/-- The locus of parameters admitting `n` distinct geometric fiber points. -/
def atLeast (S : Presentation k (P ⊕ X)) (n : ℕ) : Presentation k P :=
  (S.copies n).existsFiber

@[simp] theorem realize_atLeast [IsAlgClosed K]
    (S : Presentation k (P ⊕ X)) (n : ℕ) (a : P → K) :
    (S.atLeast n).Realize a ↔
      ∃ x : Fin n → X → K, (∀ i, x i ∈ S.fiber a) ∧ Function.Injective x := by
  rw [atLeast, realize_existsFiber]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨fun i x => y (i, x), (realize_copies S n a _).mp hy⟩
  · rintro ⟨x, hx⟩
    exact ⟨fun ix => x ix.1 ix.2, (realize_copies S n a x).mpr hx⟩

end ManyPoints

end Presentation

end Submission.Lower.Geometry
