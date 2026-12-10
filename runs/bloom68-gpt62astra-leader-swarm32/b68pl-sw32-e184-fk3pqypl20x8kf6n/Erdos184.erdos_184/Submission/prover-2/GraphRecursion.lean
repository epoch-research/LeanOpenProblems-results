import Submission.SizeRecursion

/-! Heterogeneous finite-graph wrapper for the dyadic size recurrence. -/

open Filter SimpleGraph
namespace Erdos184.SizeRecursion

/-- A recursion step on an arbitrary collection of finite cost states. -/
def Step {X : Type*} (size : X → ℕ) (cost : X → ℝ) (c : ℝ) (x : X) : Prop :=
  (∃ y : X, size y < size x ∧ cost x ≤ cost y + c*((size x:ℝ)-(size y:ℝ))) ∨
  ∃ (s : ℕ) (ys : Fin s → X),
    (∀ i, 2*size (ys i) ≤ size x) ∧
    (∑ i, (size (ys i):ℝ)) ≤ size x * (1+c/(scale (size x))^2) ∧
    cost x ≤ c*size x / (scale (size x))^2 + ∑ i, cost (ys i)

/-- State-indexed form of `linear_bound`. -/
theorem linear_bound_states {X : Type*} (size : X → ℕ) (cost : X → ℝ)
    (N : ℕ) (base c : ℝ) (hbase : 0 ≤ base) (hc : 1 ≤ c)
    (small : ∀ x, cost x ≤ base*(size x:ℝ)^2)
    (rec : ∀ x, N ≤ size x → Step size cost c x) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x, cost x ≤ K*size x := by
  let P : ℕ → ℝ → Prop := fun n d ↦ ∃ x, n = size x ∧ d = cost x
  have p₀ (x : X) : P (size x) (cost x) := ⟨x, rfl, rfl⟩
  obtain ⟨K,hK,hB⟩ := linear_bound P N base c hbase hc (by
    rintro _ _ ⟨x,rfl,rfl⟩; exact small x) (by
    rintro n d hN ⟨x,rfl,rfl⟩
    rcases rec x hN with ⟨y,hy,hc⟩ | ⟨s,ys,hsize,hsum,hcost⟩
    · exact Or.inl ⟨size y, hy, cost y, p₀ y, hc⟩
    · exact Or.inr ⟨s, fun i ↦ size (ys i), fun i ↦ cost (ys i),
        fun i ↦ ⟨hsize i, p₀ _⟩, hsum, hcost⟩)
  exact ⟨K,hK,fun x ↦ hB (p₀ x)⟩

universe u

/-- All simple graphs on finite types of a fixed universe; induced graphs and portal-extended graphs can be used directly as recursively generated states. -/
structure GraphState where
  V : Type u
  instFintype : Fintype V
  instDecidableEq : DecidableEq V
  graph : SimpleGraph V

attribute [instance] GraphState.instFintype GraphState.instDecidableEq

/-- Regard any graph with finite vertex type as a state. -/
abbrev state {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : GraphState.{u} :=
  ⟨V, inferInstance, inferInstance, G⟩

abbrev GraphState.order (S : GraphState) := Fintype.card S.V

open scoped Classical in
/-- Convert the state recurrence and realization of the cost to the exact existential asymptotic conclusion, for any admissibility predicate on the pieces. -/
theorem graph_theorem
    (good : ∀ {U : Type u} [Fintype U], SimpleGraph U → Prop) (cost : GraphState.{u} → ℕ)
    (realize : ∀ S, ∃ D : Finset S.graph.Subgraph,
       (∀ H ∈ D, good H.coe) ∧ IsDecomposition S.graph D ∧ D.card ≤ cost S)
    (N : ℕ) (base c : ℝ) (hbase : 0 ≤ base) (hc : 1 ≤ c)
    (small : ∀ S, (cost S:ℝ) ≤ base*(S.order:ℝ)^2)
    (rec : ∀ S, N ≤ S.order → Step GraphState.order (fun R ↦ (cost R : ℝ)) c S) :
    ∃ f : ℕ → ℝ, (f =O[atTop] fun n : ℕ ↦ (n:ℝ)) ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ D : Finset G.Subgraph, (∀ H ∈ D, good H.coe) ∧ IsDecomposition G D ∧
        (D.card : ℝ) ≤ f (Fintype.card V) := by
  obtain ⟨K,-,hK⟩ := linear_bound_states _ _ N base c hbase hc small rec
  refine ⟨fun n ↦ K*n, Asymptotics.isBigO_const_mul_self _ _ _, ?_⟩
  intro V _ _ G
  obtain ⟨D,ha,hb,hd⟩ := realize (state G)
  refine ⟨D, ha,hb, le_trans ?_ (hK (state G))⟩
  exact_mod_cast hd

end Erdos184.SizeRecursion
