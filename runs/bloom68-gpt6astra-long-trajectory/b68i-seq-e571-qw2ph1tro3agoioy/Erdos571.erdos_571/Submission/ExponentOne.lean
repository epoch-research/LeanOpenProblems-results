import FormalConjecturesUtil

/-!
# The exponent-one endpoint of Erdős Problem 571

The three-vertex path `P₃ = K₁,₂` is bipartite. A graph avoids `P₃` exactly when
all vertices have at most one neighbor, so the degree-sum formula gives the
upper bound `⌊n / 2⌋`. A matching with an isolated vertex when necessary attains
this bound. Consequently its extremal number is `Θ(n¹)`.

This file proves only the endpoint `α = 1`, not the universal existence statement.
-/

open Filter SimpleGraph Asymptotics

namespace Erdos571

/-- The three-vertex path, with vertex `0` as its center. -/
def exponentOneGraph : SimpleGraph (Fin 3) := starGraph 0

theorem exponentOneGraph_isBipartite : exponentOneGraph.IsBipartite :=
  (isTree_starGraph (0 : Fin 3)).isBipartite

/-- A graph is `P₃`-free exactly when each vertex has at most one neighbor. -/
theorem exponentOneGraph_free_iff {V : Type*} (H : SimpleGraph V) :
    exponentOneGraph.Free H ↔
      ∀ (v u w : V), H.Adj v u → H.Adj v w → u = w := by
  classical
  constructor
  · intro h v u w hvu hvw
    by_contra huw
    apply h
    refine ⟨{
      toHom := {
        toFun := ![v, u, w]
        map_rel' := ?_ }
      injective' := ?_ }⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [exponentOneGraph, SimpleGraph.adj_comm]
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [hvu.ne, hvw.ne, Ne.symm hvu.ne, Ne.symm hvw.ne, Ne.symm huw]
  · intro h ⟨f⟩
    have h01 := f.toHom.map_rel (show exponentOneGraph.Adj 0 1 by
      simp [exponentOneGraph])
    have h02 := f.toHom.map_rel (show exponentOneGraph.Adj 0 2 by
      simp [exponentOneGraph])
    have heq : (1 : Fin 3) = 2 := f.injective (h _ _ _ h01 h02)
    exact (by decide : (1 : Fin 3) ≠ 2) heq

/-- Degree bound for a graph with no three-vertex path. -/
theorem degree_le_one_of_exponentOneGraph_free {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : exponentOneGraph.Free H) (v : V) :
    H.degree v ≤ 1 := by
  rw [← H.card_neighborFinset_eq_degree, Finset.card_le_one]
  intro u hu w hw
  exact (exponentOneGraph_free_iff H).mp hH v u w
    ((H.mem_neighborFinset v u).mp hu) ((H.mem_neighborFinset v w).mp hw)

theorem exponentOneGraph_extremalNumber_upper (n : ℕ) :
    extremalNumber n exponentOneGraph ≤ n / 2 := by
  classical
  rw [← Fintype.card_fin n, extremalNumber_le_iff]
  intro H _ hH
  have hsum : ∑ v : Fin n, H.degree v ≤ n := by
    calc
      _ ≤ ∑ _v : Fin n, 1 := Finset.sum_le_sum fun v _ ↦
        degree_le_one_of_exponentOneGraph_free H hH v
      _ = n := by simp
  rw [H.sum_degrees_eq_twice_card_edges] at hsum
  simp only [Fintype.card_fin]
  omega

/-- A disjoint union of `k` edges. -/
private def exponentOneMatching (k : ℕ) : SimpleGraph (Fin k × Fin 2) :=
  (⊥ : SimpleGraph (Fin k)) □ (⊤ : SimpleGraph (Fin 2))

private theorem exponentOneMatching_unique_neighbor (k : ℕ)
    (v u w : Fin k × Fin 2)
    (hu : (exponentOneMatching k).Adj v u)
    (hw : (exponentOneMatching k).Adj v w) : u = w := by
  simp only [exponentOneMatching, boxProd_adj, bot_adj, false_and, top_adj, false_or]
    at hu hw
  apply Prod.ext
  · exact hu.2.symm.trans hw.2
  · rcases v with ⟨i, a⟩
    rcases u with ⟨j, b⟩
    rcases w with ⟨l, c⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

open scoped Classical in
private theorem exponentOneMatching_card_edges (k : ℕ) :
    (exponentOneMatching k).edgeFinset.card = k := by
  classical
  have hd : ∀ v, (exponentOneMatching k).degree v = 1 := by
    intro v
    rw [exponentOneMatching, degree_boxProd]
    simp
  have hsum := (exponentOneMatching k).sum_degrees_eq_twice_card_edges
  simp only [hd, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, smul_eq_mul, mul_one] at hsum
  omega

/-- Matchings, with an isolated vertex added when necessary, attain `⌊n / 2⌋` edges. -/
theorem exponentOneGraph_extremalNumber_lower (n : ℕ) :
    n / 2 ≤ extremalNumber n exponentOneGraph := by
  classical
  let M := exponentOneMatching (n / 2)
  let H := M ⊕g (⊥ : SimpleGraph (Fin (n % 2)))
  have hfree : exponentOneGraph.Free H := by
    apply (exponentOneGraph_free_iff H).mpr
    rintro (v | v) (u | u) (w | w) hu hw <;>
      simp only [H, SimpleGraph.sum_adj, bot_adj] at hu hw
    exact congrArg Sum.inl (exponentOneMatching_unique_neighbor (n / 2) v u w hu hw)
  have hcard : Fintype.card ((Fin (n / 2) × Fin 2) ⊕ Fin (n % 2)) = n := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have he : H.edgeFinset.card = n / 2 := by
    rw [edgeFinset_card, Fintype.card_congr (edgeSetSumEquiv (G := M)
      (H := (⊥ : SimpleGraph (Fin (n % 2))))), Fintype.card_sum,
      card_edgeSet, card_edgeSet]
    simp only [edgeFinset_bot, Finset.card_empty, add_zero]
    exact exponentOneMatching_card_edges (n / 2)
  have hb := card_edgeFinset_le_extremalNumber hfree
  rwa [hcard, he] at hb

/-- The extremal number for the three-vertex path is exactly `⌊n / 2⌋`. -/
theorem exponentOneGraph_extremalNumber (n : ℕ) :
    extremalNumber n exponentOneGraph = n / 2 :=
  le_antisymm (exponentOneGraph_extremalNumber_upper n)
    (exponentOneGraph_extremalNumber_lower n)

/-- The extremal number of the three-vertex path grows as `Θ(n¹)`. -/
theorem exponentOneGraph_isTheta :
    IsTheta atTop (fun n : ℕ ↦ (extremalNumber n exponentOneGraph : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ)) := by
  simp_rw [Real.rpow_one, exponentOneGraph_extremalNumber]
  constructor
  · apply isBigO_iff'.mpr
    refine ⟨1, by norm_num, Filter.Eventually.of_forall fun n ↦ ?_⟩
    have h : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.div_le_self n 2
    simpa using h
  · apply isBigO_iff'.mpr
    refine ⟨4, by norm_num, eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
    have hnat : n ≤ 4 * (n / 2) := by omega
    have h : (n : ℝ) ≤ 4 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa using h

/-- The endpoint `α = 1` of the existence statement in Erdős Problem 571. -/
theorem exponent_one :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta Filter.atTop
        (fun n : ℕ ↦ (SimpleGraph.extremalNumber n G : ℝ))
        (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ)) :=
  ⟨3, exponentOneGraph, exponentOneGraph_isBipartite, exponentOneGraph_isTheta⟩

end Erdos571
