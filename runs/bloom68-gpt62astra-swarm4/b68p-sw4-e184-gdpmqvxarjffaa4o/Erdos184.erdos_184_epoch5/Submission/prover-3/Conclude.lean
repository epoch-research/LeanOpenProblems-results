import Submission.Global

/-! Convert a near-dense bound into the asymptotic subgraph decomposition. -/

open Filter SimpleGraph

namespace Erdos184.Core

universe u

open scoped Classical in
/-- Shape of a graph on an arbitrary finite vertex type, as in the problem statement. -/
abbrev GraphShape {U : Type*} [Fintype U] (H : SimpleGraph U) : Prop :=
  (H.Connected ∧ H.IsRegularOfDegree 2) ∨ H.edgeFinset.card = 1

open scoped Classical in
/-- `Shape H` can use a subgraph-specific enumeration of the neighbors. The graph-level
predicate uses the generic enumeration instead; the `Fintype` instances are subsingletons. -/
theorem graphShape_coe_iff {V : Type*} [Fintype V] {G : SimpleGraph V} (H : G.Subgraph) :
    GraphShape H.coe ↔ Shape H := by
  unfold GraphShape Shape
  congr!

variable (nearDense : open scoped Classical in
  ∃ C n₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    n₀ ≤ Fintype.card V → (∀ v, (Fintype.card V) ^ 999 ≤ (G.degree v) ^ 1000) →
    Bound G (C * Fintype.card V))

include nearDense

open scoped Classical in
/-- The eventual near-dense bound gives a global linear bound on subgraph pieces. -/
theorem conclude_shape :
    ∃ f : ℕ → ℝ,
      (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        ∃ D : Finset G.Subgraph, (∀ H ∈ D, Shape H) ∧ IsDecomposition G D ∧
          (D.card : ℝ) ≤ f (Fintype.card V) := by
  obtain ⟨C, n₀, h⟩ := nearDense
  obtain ⟨K, hK⟩ := global_of_dense (denseBound_of_eventually C n₀ h)
  refine ⟨fun n ↦ (K : ℝ) * n, Asymptotics.isBigO_const_mul_self .., ?_⟩
  intro V _ _ G
  obtain ⟨T, ht, hd, hu, hT⟩ := hK G
  obtain ⟨D, hshape, hdecomp, hD⟩ := build T ht hd hu
  refine ⟨D, hshape, hdecomp, ?_⟩
  change (D.card : ℝ) ≤ (K : ℝ) * (Fintype.card V : ℝ)
  exact_mod_cast hD.trans hT

open scoped Classical in
/-- The graph-level formulation matches the original theorem by definitional equality. -/
theorem conclude :
    ∃ f : ℕ → ℝ,
      (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        ∃ D : Finset G.Subgraph, (∀ H ∈ D, GraphShape H.coe) ∧ IsDecomposition G D ∧
          (D.card : ℝ) ≤ f (Fintype.card V) := by
  simpa only [graphShape_coe_iff] using conclude_shape nearDense

end Erdos184.Core
