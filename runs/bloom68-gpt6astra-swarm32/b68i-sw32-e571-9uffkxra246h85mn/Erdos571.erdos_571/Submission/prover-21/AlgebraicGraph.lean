import Submission.RandomPolynomial

/-! Random-algebraic bipartite graphs over finite fields. -/

namespace Erdos571

open MvPolynomial SimpleGraph
open scoped ENNReal

section RelationGraph

variable {U V : Type*}

/-- A bipartite graph specified by its cross-part relation. -/
def relationGraph (r : U → V → Prop) : SimpleGraph (U ⊕ V) where
  Adj
    | .inl u, .inr v => r u v
    | .inr v, .inl u => r u v
    | _, _ => False
  symm.symm := by
    intro u v h
    cases u <;> cases v <;> exact h
  loopless.irrefl := by
    intro u
    cases u <;> exact id

@[simp]
theorem relationGraph_adj_inl_inr (r : U → V → Prop) (u : U) (v : V) :
    (relationGraph r).Adj (.inl u) (.inr v) ↔ r u v := Iff.rfl

@[simp]
theorem relationGraph_adj_inr_inl (r : U → V → Prop) (u : U) (v : V) :
    (relationGraph r).Adj (.inr v) (.inl u) ↔ r u v := Iff.rfl

@[simp]
theorem relationGraph_not_adj_inl (r : U → V → Prop) (u u' : U) :
    ¬(relationGraph r).Adj (.inl u) (.inl u') := id

@[simp]
theorem relationGraph_not_adj_inr (r : U → V → Prop) (v v' : V) :
    ¬(relationGraph r).Adj (.inr v) (.inr v') := id

theorem relationGraph_isBipartite (r : U → V → Prop) : (relationGraph r).IsBipartite := by
  refine ⟨Sum.elim (fun _ => 0) (fun _ => 1), ?_⟩
  intro u v h
  cases u <;> cases v <;> simp_all

open scoped Classical in
theorem relationGraph_degree_inl [Fintype U] [Fintype V]
    (r : U → V → Prop) (u : U) :
    (relationGraph r).degree (.inl u) = (Finset.univ.filter (r u)).card := by
  classical
  have hn : (relationGraph r).neighborFinset (.inl u) =
      (Finset.univ.filter (r u)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext v
    cases v <;> simp [SimpleGraph.mem_neighborFinset]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hn, Finset.card_map]

open scoped Classical in
theorem relationGraph_edge_count [Fintype U] [Fintype V] (r : U → V → Prop) :
    (relationGraph r).edgeFinset.card =
      (Finset.univ.filter fun uv : U × V => r uv.1 uv.2).card := by
  classical
  let s : Finset (U ⊕ V) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let t : Finset (U ⊕ V) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hb : (relationGraph r).IsBipartiteWith s t := by
    constructor
    · simp [s, t, Set.disjoint_left]
    · intro u v h
      cases u <;> cases v <;> simp_all [s, t, relationGraph]
  rw [← SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hb]
  simp only [s, Finset.sum_map, Function.Embedding.coeFn_mk, relationGraph_degree_inl]
  simp only [Finset.card_filter]
  exact (Fintype.sum_prod_type (fun uv : U × V => if r uv.1 uv.2 then (1 : ℕ) else 0)).symm

end RelationGraph

section AlgebraicGraph

variable {σ τ K κ ι : Type*} [Field K]

/-- Polynomial zero-sets supply the cross-part adjacency relation. -/
noncomputable def algebraicGraph (d : ℕ)
    (p : κ → restrictTotalDegree (σ ⊕ τ) K d) :
    SimpleGraph ((σ → K) ⊕ (τ → K)) :=
  relationGraph fun u v => ∀ k, eval (Sum.elim u v) (p k) = 0

theorem algebraicGraph_isBipartite (d : ℕ)
    (p : κ → restrictTotalDegree (σ ⊕ τ) K d) : (algebraicGraph d p).IsBipartite :=
  relationGraph_isBipartite _

omit [Field K] in
/-- Pairing the left and right coordinates is an injective operation. -/
theorem combine_coordinates_injective :
    Function.Injective (fun x : (σ → K) × (τ → K) => Sum.elim x.1 x.2) := by
  intro x y h
  apply Prod.ext
  · funext i
    exact congrFun h (.inl i)
  · funext i
    exact congrFun h (.inr i)

variable [Finite σ] [Finite τ] [Fintype K] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]

/-- Any specified collection of `m` distinct cross-part edges is present with
probability `|K|^(-am)`, for `a` independent random polynomials. -/
theorem algebraicGraph_edges_probability
    (x : ι → (σ → K) × (τ → K)) (hx : Function.Injective x)
    (d : ℕ) (hd : Fintype.card ι - 1 ≤ d) :
    (PMF.uniformOfFintype (κ → restrictTotalDegree (σ ⊕ τ) K d)).toOuterMeasure
        {p | ∀ i, (algebraicGraph d p).Adj (.inl (x i).1) (.inr (x i).2)} =
      ((Fintype.card K : ℝ≥0∞) ^ (Fintype.card κ * Fintype.card ι))⁻¹ := by
  classical
  let x' : ι → (σ ⊕ τ) → K := fun i => Sum.elim (x i).1 (x i).2
  have hx' : Function.Injective x' := combine_coordinates_injective.comp hx
  have hevent : {p : κ → restrictTotalDegree (σ ⊕ τ) K d |
      ∀ i, (algebraicGraph d p).Adj (.inl (x i).1) (.inr (x i).2)} =
      boundedMultiEvaluation κ x' d ⁻¹' {0} := by
    ext p
    change (∀ i k, eval (Sum.elim (x i).1 (x i).2) (p k) = 0) ↔
      boundedMultiEvaluation κ x' d p = 0
    constructor
    · intro h
      funext k i
      exact h i k
    · intro h i k
      exact congrFun (congrFun h k) i
  rw [hevent, ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton]
  exact boundedMultiEvaluation_probability κ x' hx' d hd 0

omit [Fintype ι] [DecidableEq ι] in
/-- A specified edge is present with probability `|K|⁻ᵃ`. -/
theorem algebraicGraph_edge_probability (d : ℕ) (u : σ → K) (v : τ → K) :
    (PMF.uniformOfFintype (κ → restrictTotalDegree (σ ⊕ τ) K d)).toOuterMeasure
        {p | (algebraicGraph d p).Adj (.inl u) (.inr v)} =
      ((Fintype.card K : ℝ≥0∞) ^ Fintype.card κ)⁻¹ := by
  simpa using algebraicGraph_edges_probability (κ := κ) (fun _ : Unit => (u, v))
    (fun _ _ _ => Subsingleton.elim _ _) d (by simp)

end AlgebraicGraph

section ExpectedEdges

variable {σ τ K κ : Type*} [Field K] [Fintype K]
    [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    [Fintype κ] [DecidableEq κ]

open scoped Classical in
theorem algebraicGraph_edge_count (d : ℕ)
    (p : κ → restrictTotalDegree (σ ⊕ τ) K d) :
    (algebraicGraph d p).edgeFinset.card =
      (Finset.univ.filter fun uv : (σ → K) × (τ → K) =>
        ∀ k, eval (Sum.elim uv.1 uv.2) (p k) = 0).card :=
by
  convert! relationGraph_edge_count (fun u : σ → K => fun v : τ → K =>
      ∀ k, eval (Sum.elim u v) (p k) = 0)

open scoped Classical in
/-- The exact expected edge count of the random-algebraic bipartite graph. -/
theorem algebraicGraph_expected_edges (d : ℕ) :
    (∑ p : κ → restrictTotalDegree (σ ⊕ τ) K d,
      PMF.uniformOfFintype (κ → restrictTotalDegree (σ ⊕ τ) K d) p *
        ((algebraicGraph d p).edgeFinset.card : ℝ≥0∞)) =
      (Fintype.card K : ℝ≥0∞) ^ (Fintype.card σ + Fintype.card τ) /
        (Fintype.card K : ℝ≥0∞) ^ Fintype.card κ := by
  classical
  calc
    _ = ∑ uv : (σ → K) × (τ → K),
        (PMF.uniformOfFintype (κ → restrictTotalDegree (σ ⊕ τ) K d)).toOuterMeasure
          {p | (algebraicGraph d p).Adj (.inl uv.1) (.inr uv.2)} := by
      simp only [algebraicGraph_edge_count, Finset.card_filter,
        Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro uv _
      rw [PMF.toOuterMeasure_apply_fintype]
      apply Finset.sum_congr rfl
      intro p _
      simp [Set.indicator, algebraicGraph]
    _ = ∑ _uv : (σ → K) × (τ → K),
        ((Fintype.card K : ℝ≥0∞) ^ Fintype.card κ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro uv _
      exact algebraicGraph_edge_probability d uv.1 uv.2
    _ = _ := by
      simp [pow_add, div_eq_mul_inv]

end ExpectedEdges

end Erdos571
