import Submission.Lower.Geometry.Specialization

/-!
# Geometry bridge for the Lang–Weil-free lower-bound route

The main interfaces are in `Submission.Lower.Geometry.Presentation`:

* `system`, `injectiveTuples`: fixed polynomial equations, inequations, and
  injectivity conditions with arbitrary finite coordinate labels;
* `exists_uniform_projection`: one constructible presentation for a coordinate
  projection in every algebraically closed extension;
* `finiteBound`, `ncard_fiber_le`, `exists_uniform_finite_fiber_bound`: one bound
  on every finite geometric fiber of the fixed family;
* `exists_exceptional_of_generic_finite`: eliminate all root parameters from
  the infinite-fiber locus, conditional only on generic finiteness;
* `Exceptional.geometric_fiber`, `Exceptional.fiber`: specialize the resulting
  nonzero polynomial to geometric or ordinary field-valued fibers;
* `exists_uniform_bound_of_canonical_generic_finite`: the fully quantified
  coefficient/root interface using the canonical generic coefficient field.

The generic transcendence-degree argument, finite-field probability estimates,
and graph-theoretic applications are separate inputs, not assumed here.
-/

namespace Submission.Lower.Geometry.Presentation

universe v

variable {k V W P X : Type*} [Field k]

/-- One fixed polynomial presentation describes a coordinate projection
simultaneously in every algebraically closed extension of the base field. -/
theorem exists_uniform_projection [Finite V] [Finite W]
    (S : Presentation k V) (ρ : W → V) :
    ∃ T : Presentation k W,
      ∀ (F : Type v) [Field F] [IsAlgClosed F] [Algebra k F] (a : W → F),
        T.Realize a ↔ ∃ x : V → F, S.Realize x ∧ x ∘ ρ = a :=
  ⟨S.project ρ, fun _F _ _ _ a => S.realize_project ρ a⟩

/-- A universal cardinal bound on the finite geometric fibers of a fixed
family.  No generic-finiteness hypothesis is needed for this theorem. -/
theorem exists_uniform_finite_fiber_bound [Finite P] [Fintype X]
    (S : Presentation k (P ⊕ X)) :
    ∃ U : ℕ,
      ∀ (F : Type v) [Field F] [IsAlgClosed F] [Algebra k F] (a : P → F),
        (S.fiber a).Finite → (S.fiber a).ncard ≤ U :=
  ⟨S.finiteBound, fun _F _ _ _ a ha => S.ncard_fiber_le a ha⟩

end Submission.Lower.Geometry.Presentation
