import Submission.ParityForest

/-!
# Reduction from exact even-graph cycle partitions

This is a conditional reduction, not a proof of the cycle decomposition
conjecture.  The sole quantitative hypothesis `EvenCycleBound C` asserts an
exact finite cycle partition with at most `C * n` pieces for every finite
**even-degree** graph on its given vertex type.  Isolates are not discarded.

`linear_bound_of_even_cycle_bound` proves the arbitrary-graph bound with
coefficient `C + 1`, using the proved parity forest and its exact singleton-edge
partition. `target_of_even_cycle_bound` supplies a real function that is `O(n)`.
`reduction_for_predicate` allows this result to be used with any definitionally
or propositionally equivalent cycle-or-edge predicate, without importing a
problem file or any unresolved theorem.  Natural-number constants are supported
as well.
-/

open Filter SimpleGraph

namespace PhysicalGraph

universe u

open scoped Classical in
/-- The explicit remaining quantitative hypothesis.  Each cycle is connected
and 2-regular on the piece's own vertex subtype, and the partition is exact. -/
def EvenCycleBound (C : ℝ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    EvenGraph G → ∃ D : Finset G.Subgraph,
      (∀ A ∈ D, IsCycle A.coe) ∧ IsDecomposition G D ∧
      (D.card : ℝ) ≤ C * (Fintype.card V : ℝ)

open scoped Classical in
/-- Natural-number version of the same explicit hypothesis. -/
def EvenCycleBoundNat (C : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    EvenGraph G → ∃ D : Finset G.Subgraph,
      (∀ A ∈ D, IsCycle A.coe) ∧ IsDecomposition G D ∧
      D.card ≤ C * Fintype.card V

open scoped Classical in
/-- Insert singleton-edge pieces for the deleted spanning subgraph.  The
resulting family is a genuine edge partition, not just an edge cover. -/
theorem add_deleted_edges {V : Type*} [Fintype V] {G F : SimpleGraph V} (hF : F ≤ G)
    {D : Finset (G \ F).Subgraph}
    (hcycle : ∀ A ∈ D, IsCycle A.coe) (hd : IsDecomposition (G \ F) D) :
    ∃ E : Finset G.Subgraph,
      (∀ A ∈ E, IsCycleOrEdge A.coe) ∧ IsDecomposition G E ∧
      E.card ≤ D.card + F.edgeFinset.card := by
  let hR : G \ F ≤ G := sdiff_le
  let E := liftFamily hR D ∪ liftFamily hF (edgeDecomposition F)
  refine ⟨E, ?_, ?_, ?_⟩
  · intro A ha
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨B, hb, rfl⟩ := (mem_liftFamily hR D A).mp ha
      exact Or.inl (hcycle B hb)
    · obtain ⟨B, hb, rfl⟩ := (mem_liftFamily hF (edgeDecomposition F) A).mp ha
      exact Or.inr (edgeDecomposition_single_edges B hb)
  · exact assemble_isDecomposition hR hF disjoint_sdiff_self_left (sdiff_sup_cancel hF)
      hd (edgeDecomposition_isDecomposition F)
  · simpa only [card_edgeDecomposition] using card_assemble_le hR hF D (edgeDecomposition F)

open scoped Classical in
/-- The sharper pointwise bound, with `n - 1` interpreted in `ℕ` so that the
empty vertex type is covered without a side condition. -/
theorem bound_of_even_cycle_bound {C : ℝ} (hC : EvenCycleBound.{u} C)
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph,
      (∀ A ∈ D, IsCycleOrEdge A.coe) ∧ IsDecomposition G D ∧
      (D.card : ℝ) ≤ C * (Fintype.card V : ℝ) + ((Fintype.card V - 1 : ℕ) : ℝ) := by
  obtain ⟨F, hFG, _, hfcard, _, heven⟩ := exists_parityForest G
  obtain ⟨D, hcycle, hd, hcount⟩ := hC (G \ F) heven
  obtain ⟨E, he, hexact, hcard⟩ := add_deleted_edges hFG hcycle hd
  refine ⟨E, he, hexact, ?_⟩
  have hcard' : (E.card : ℝ) ≤ (D.card : ℝ) + (F.edgeFinset.card : ℝ) := by
    exact_mod_cast hcard
  have hfcard' : (F.edgeFinset.card : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by
    exact_mod_cast hfcard
  exact hcard'.trans (add_le_add hcount hfcard')

open scoped Classical in
/-- Uniform `C * n` for even graphs implies uniform `(C + 1) * n` for all
finite graphs.  There are no unproved parity or lifting helper hypotheses. -/
theorem linear_bound_of_even_cycle_bound {C : ℝ} (hC : EvenCycleBound.{u} C)
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph,
      (∀ A ∈ D, IsCycleOrEdge A.coe) ∧ IsDecomposition G D ∧
      (D.card : ℝ) ≤ (C + 1) * (Fintype.card V : ℝ) := by
  obtain ⟨D, hp, hd, hc⟩ := bound_of_even_cycle_bound hC G
  refine ⟨D, hp, hd, hc.trans ?_⟩
  have hn : ((Fintype.card V - 1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Nat.sub_le (Fintype.card V) 1
  nlinarith

open scoped Classical in
/-- The target-shaped conclusion, independent of any problem source. -/
def TargetProperty : Prop :=
  ∃ f : ℕ → ℝ,
    (f =O[atTop] fun n : ℕ => (n : ℝ)) ∧
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ D : Finset G.Subgraph,
        (∀ A ∈ D, IsCycleOrEdge A.coe) ∧ IsDecomposition G D ∧
        (D.card : ℝ) ≤ f (Fintype.card V)

open scoped Classical in
/-- Complete reduction to the target-shaped Big-O statement.  The only input
is the uniform exact cycle-partition bound for even-degree graphs. -/
theorem target_of_even_cycle_bound (h : ∃ C : ℝ, EvenCycleBound.{u} C) :
    TargetProperty.{u} := by
  obtain ⟨C, hC⟩ := h
  refine ⟨fun n => (C + 1) * (n : ℝ),
    Asymptotics.isBigO_const_mul_self (C + 1) (fun n : ℕ => (n : ℝ)) atTop, ?_⟩
  exact fun G => linear_bound_of_even_cycle_bound hC G

open scoped Classical in
lemma EvenCycleBoundNat.to_real {C : ℕ} (h : EvenCycleBoundNat.{u} C) :
    EvenCycleBound.{u} (C : ℝ) := by
  intro V _ _ G heven
  obtain ⟨D, hp, hd, hc⟩ := h G heven
  exact ⟨D, hp, hd, by exact_mod_cast hc⟩

open scoped Classical in
/-- The natural-number quantitative reduction. -/
theorem linear_bound_nat_of_even_cycle_bound_nat {C : ℕ} (hC : EvenCycleBoundNat.{u} C)
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph,
      (∀ A ∈ D, IsCycleOrEdge A.coe) ∧ IsDecomposition G D ∧
      D.card ≤ (C + 1) * Fintype.card V := by
  obtain ⟨D, hp, hd, hc⟩ := linear_bound_of_even_cycle_bound hC.to_real G
  exact ⟨D, hp, hd, by exact_mod_cast hc⟩

open scoped Classical in
theorem target_of_even_cycle_bound_nat (h : ∃ C : ℕ, EvenCycleBoundNat.{u} C) :
    TargetProperty.{u} := by
  obtain ⟨C, hC⟩ := h
  exact target_of_even_cycle_bound ⟨(C : ℝ), hC.to_real⟩

open scoped Classical in
/-- Predicate-parametric interface for later use in an unchanged specification.
The predicate can be the specification's own connected-2-regular-or-one-edge
definition; its equivalence is an explicit input and needs no target theorem. -/
theorem reduction_for_predicate
    (P : {U : Type u} → [Fintype U] → SimpleGraph U → Prop)
    (hP : ∀ {U : Type u} [Fintype U] (J : SimpleGraph U),
      P J ↔ (J.Connected ∧ J.IsRegularOfDegree 2) ∨ J.edgeFinset.card = 1)
    (h : ∃ C : ℝ, EvenCycleBound.{u} C) :
    ∃ f : ℕ → ℝ,
      (f =O[atTop] fun n : ℕ => (n : ℝ)) ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        ∃ D : Finset G.Subgraph,
          (∀ A ∈ D, P A.coe) ∧ IsDecomposition G D ∧
          (D.card : ℝ) ≤ f (Fintype.card V) := by
  obtain ⟨f, hf, hD⟩ := target_of_even_cycle_bound h
  refine ⟨f, hf, ?_⟩
  intro V _ _ G
  obtain ⟨D, hp, hd, hc⟩ := hD G
  exact ⟨D, fun A ha => (hP A.coe).mpr ((isCycleOrEdge_iff A.coe).mp (hp A ha)), hd, hc⟩

end PhysicalGraph
