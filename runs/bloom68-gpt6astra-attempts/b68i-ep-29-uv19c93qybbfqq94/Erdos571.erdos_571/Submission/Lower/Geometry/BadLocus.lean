import Submission.Lower.Geometry.Operations
import Submission.Lower.Geometry.GenericAvoidance
import Submission.Lower.Geometry.GenericPoint

/-!
# Elimination of the bad rooted-fiber locus

For a fixed family with separate coefficient, root, and fiber coordinates,
the coefficient tuples admitting an infinite rooted geometric fiber form a
constructible set.  If every rooted fiber at generic coefficients is finite,
this locus misses the generic point, so one nonzero coefficient polynomial
vanishes on it.
-/

noncomputable section

namespace Submission.Lower.Geometry

open MvPolynomial PrimeSpectrum

variable {k K P R X : Type*} [Field k] [Field K] [Algebra k K]

namespace Presentation

section Cardinality

variable [Finite P] [Finite X] [IsAlgClosed K]

/-- A finite fiber admitting `n` distinct points has cardinality at least `n`. -/
theorem le_ncard_of_atLeast (S : Presentation k (P ⊕ X)) (n : ℕ) (a : P → K)
    (hfin : (S.fiber a).Finite) (hn : (S.atLeast n).Realize a) :
    n ≤ (S.fiber a).ncard := by
  obtain ⟨x, hx, hi⟩ := (realize_atLeast S n a).mp hn
  let e : Fin n → S.fiber a := fun i => ⟨x i, hx i⟩
  have he : Function.Injective e := fun i j h => hi (congrArg Subtype.val h)
  have := hfin.to_subtype
  simpa only [Nat.card_fin, Nat.card_coe_set_eq] using Nat.card_le_card_of_injective e he

/-- An infinite fiber admits arbitrarily many distinct points. -/
theorem atLeast_of_infinite (S : Presentation k (P ⊕ X)) (n : ℕ) (a : P → K)
    (hinf : (S.fiber a).Infinite) : (S.atLeast n).Realize a := by
  have := hinf.to_subtype
  let e := Infinite.natEmbedding (S.fiber a)
  apply (realize_atLeast S n a).mpr
  refine ⟨fun i => (e i.val).val, fun i => (e i.val).property, ?_⟩
  intro i j h
  exact Fin.val_injective (e.injective (Subtype.ext h))

end Cardinality

section InfiniteLocus

variable [Finite P] [Fintype X] [IsAlgClosed K]

/-- Infinite geometric fibers are detected by `U+1` distinct points, with the
universal bound `U` already fixed independently of all parameters. -/
@[simp] theorem realize_atLeast_bound_succ (S : Presentation k (P ⊕ X)) (a : P → K) :
    (S.atLeast (S.finiteBound + 1)).Realize a ↔ (S.fiber a).Infinite := by
  constructor
  · intro hn hfin
    exact Nat.not_succ_le_self S.finiteBound
      ((le_ncard_of_atLeast S _ a hfin hn).trans (ncard_fiber_le S a hfin))
  · exact atLeast_of_infinite S _ a

end InfiniteLocus

section Coefficients

variable [Finite P] [Finite R] [Fintype X]

/-- Coefficients for which some choice of roots has an infinite geometric
fiber.  Both existential eliminations are over fixed finite polynomial data. -/
def badCoefficients (S : Presentation k ((P ⊕ R) ⊕ X)) : Presentation k P :=
  (S.atLeast (S.finiteBound + 1)).existsFiber

/-- Exact geometric meaning of the bad coefficient presentation. -/
@[simp] theorem realize_badCoefficients [IsAlgClosed K]
    (S : Presentation k ((P ⊕ R) ⊕ X)) (c : P → K) :
    S.badCoefficients.Realize c ↔ ∃ r : R → K, (S.fiber (Sum.elim c r)).Infinite := by
  simp only [badCoefficients, realize_existsFiber, realize_atLeast_bound_succ]

/-- Outside the bad coefficient locus, all root assignments have finite fibers
with the same uniform bound. -/
theorem finite_and_ncard_le_of_not_bad [IsAlgClosed K]
    (S : Presentation k ((P ⊕ R) ⊕ X)) (c : P → K)
    (hc : ¬ S.badCoefficients.Realize c) (r : R → K) :
    (S.fiber (Sum.elim c r)).Finite ∧
      (S.fiber (Sum.elim c r)).ncard ≤ S.finiteBound := by
  have hfin : (S.fiber (Sum.elim c r)).Finite := by
    by_contra h
    exact hc ((realize_badCoefficients S c).mpr ⟨r, h⟩)
  exact ⟨hfin, ncard_fiber_le S _ hfin⟩

/-- A field-independent certificate excluding bad coefficients.  It records a
nonzero polynomial and its vanishing on the *spectrum* bad locus; consequently
it can be specialized into fields of arbitrary size and universe. -/
def Exceptional (S : Presentation k ((P ⊕ R) ⊕ X)) (h : MvPolynomial P k) : Prop :=
  h ≠ 0 ∧ ∀ q ∈ S.badCoefficients.toSet, h ∈ q.asIdeal

/-- **Bad-locus elimination.** Generic finiteness is the only conditional
geometric input.  There are no assumptions of quantifier elimination,
Lang–Weil, a point-count dichotomy, or a separate uniform bound. -/
theorem exists_exceptional_of_generic_finite {L : Type*} [Field L] [IsAlgClosed L] [Algebra k L]
    (S : Presentation k ((P ⊕ R) ⊕ X)) (c : P → L)
    (hc : AlgebraicIndependent k c)
    (hfin : ∀ r : R → L, (S.fiber (Sum.elim c r)).Finite) :
    ∃ h : MvPolynomial P k, S.Exceptional h := by
  apply exists_nonzero_vanishing_of_generic_notMem S.badCoefficients
  rw [← point_eq_generic_of_independent c hc]
  change ¬ S.badCoefficients.Realize c
  rw [realize_badCoefficients]
  rintro ⟨r, hr⟩
  exact hr (hfin r)

/-- It suffices to prove generic finiteness in the canonical algebraic closure
of the coefficient fraction field. -/
theorem exists_exceptional_of_canonical_generic_finite
    (S : Presentation k ((P ⊕ R) ⊕ X))
    (hfin : ∀ r : R → GenericField k P,
      (S.fiber (Sum.elim (genericCoefficients k P) r)).Finite) :
    ∃ h : MvPolynomial P k, S.Exceptional h :=
  exists_exceptional_of_generic_finite S _ (genericCoefficients_independent k P) hfin

/-- Specialization of an exceptional polynomial over any algebraically closed
extension: every root assignment has at most `finiteBound` geometric points. -/
theorem Exceptional.geometric_fiber [IsAlgClosed K]
    {S : Presentation k ((P ⊕ R) ⊕ X)} {h : MvPolynomial P k} (hh : S.Exceptional h)
    (c : P → K) (hc : aeval c h ≠ 0) (r : R → K) :
    (S.fiber (Sum.elim c r)).Finite ∧
      (S.fiber (Sum.elim c r)).ncard ≤ S.finiteBound := by
  apply finite_and_ncard_le_of_not_bad S c _ r
  intro hbad
  exact hc (hh.2 (point c) hbad)

end Coefficients

end Presentation

end Submission.Lower.Geometry
