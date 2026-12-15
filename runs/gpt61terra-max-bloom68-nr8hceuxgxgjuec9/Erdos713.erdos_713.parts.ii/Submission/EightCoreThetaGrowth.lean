import Submission.EightCoreThetaBounded

/-!
# The three-path theta has `Θ(n^(4/3))` extremal growth

The bound is proved here from the local heavy-codegree obstruction, a
nine-color edge decomposition, and nonbacktracking three-path counting. The
six-cycle contained in the theta supplies the matching lower bound.
No external theta extremal theorem is assumed.
-/
open SimpleGraph Filter Asymptotics
open scoped BigOperators
namespace Erdos713EightCoreTheta
open Erdos713EightCore

open scoped Classical in
/-- A theta-free bipartite graph is the union of nine bounded-codegree
    graphs, each satisfying the explicit Moore-derived edge bound. -/
theorem bipartite_free_edge_nthRoot {V : Type*} [Fintype V] (G : SimpleGraph V)
    (s : Set V) (hparts : G.IsBipartiteWith s sᶜ) (hfree : Theta333.Free G) :
    G.edgeFinset.card ≤ 9 * (Fintype.card V * (Nat.nthRoot 3 (28 * Fintype.card V) + 1)) := by
  classical
  have hpiece (p : Fin 3 × Fin 3) :
      (piece G hparts.isBipartite hfree s p.1 p.2).edgeFinset.card ≤
        Fintype.card V * (Nat.nthRoot 3 (28 * Fintype.card V) + 1) := by
    let H := piece G hparts.isBipartite hfree s p.1 p.2
    have hle : H ≤ G := piece_le G hparts.isBipartite hfree s p.1 p.2
    have hbipH : H.IsBipartite := Colorable.of_hom (Hom.ofLE hle) hparts.isBipartite
    have hfreeH : Theta333.Free H := fun h => hfree (h.trans (IsContained.of_le hle))
    have hcH : ∀ u v, u ≠ v → (Erdos713SixVertex.commonNeighbors H u v).card ≤ 7 := by
      intro u v huv
      exact piece_codegree_le_seven G s hparts hfree p.1 p.2 huv
    exact bounded_edge_nthRoot H hbipH hfreeH hcH
  calc
    G.edgeFinset.card ≤ ∑ p : Fin 3 × Fin 3,
        (piece G hparts.isBipartite hfree s p.1 p.2).edgeFinset.card :=
      edge_count_le_sum_pieces G s hparts hfree
    _ ≤ ∑ _p : Fin 3 × Fin 3,
        (Fintype.card V * (Nat.nthRoot 3 (28 * Fintype.card V) + 1)) := by
      exact Finset.sum_le_sum (fun p _ => hpiece p)
    _ = 9 * (Fintype.card V * (Nat.nthRoot 3 (28 * Fintype.card V) + 1)) := by
      simp

open scoped Classical in
/-- Max-cut extends the theta upper bound to all finite hosts. -/
theorem free_edge_nthRoot {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hfree : Theta333.Free G) :
    G.edgeFinset.card ≤ 18 * (Fintype.card V * (Nat.nthRoot 3 (28 * Fintype.card V) + 1)) := by
  classical
  obtain ⟨H, hHG, hbip, hhalf⟩ := Erdos713SixVertexMaxCut.exists_bipartite_subgraph_half G
  have hfreeH : Theta333.Free H := fun h => hfree (h.trans (IsContained.of_le hHG))
  obtain ⟨s, t, hst⟩ := hbip.exists_isBipartiteWith
  have hparts := Erdos713SmallSide.bipartiteWith_compl hst
  have hb := bipartite_free_edge_nthRoot H s hparts hfreeH
  omega

open scoped Classical in
/-- An explicit natural upper bound for the theta extremal number. -/
theorem extremal_nthRoot_le (n : ℕ) :
    extremalNumber n Theta333 ≤ 18 * (n * (Nat.nthRoot 3 (28 * n) + 1)) := by
  classical
  unfold extremalNumber
  apply Finset.sup_le
  intro G hG
  have hfree : Theta333.Free G := by simpa using hG
  simpa only [Fintype.card_fin] using free_edge_nthRoot G hfree

/-- A deliberately non-sharp real upper bound for all positive orders. -/
theorem extremal_le_rpow (n : ℕ) (hn : 1 ≤ n) :
    (extremalNumber n Theta333 : ℝ) ≤ 522 * (n : ℝ) ^ (4 / 3 : ℝ) := by
  have hnat : (extremalNumber n Theta333 : ℝ) ≤
      18 * ((n : ℝ) * ((Nat.nthRoot 3 (28*n) : ℝ) + 1)) := by
    exact_mod_cast extremal_nthRoot_le n
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnp : 0 < (n : ℝ) := by linarith
  have hr1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    calc
      (1 : ℝ) = (1 : ℝ) ^ (1 / 3 : ℝ) := by norm_num
      _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by norm_num) hn1 (by norm_num)
  have hconst : (28 : ℝ) ^ (1 / 3 : ℝ) ≤ 28 :=
    Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  have hroot : (Nat.nthRoot 3 (28*n) : ℝ) ≤ 28 * (n : ℝ) ^ (1 / 3 : ℝ) := by
    have hh := Erdos713SixVertexC6.nthRoot_three_le_rpow (28*n)
    norm_num only [Nat.cast_mul, Nat.cast_ofNat] at hh
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 28) (Nat.cast_nonneg n)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have hr : (Nat.nthRoot 3 (28*n) : ℝ) + 1 ≤ 29 * (n : ℝ) ^ (1 / 3 : ℝ) := by
    linarith
  have hprod : (n : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) ^ (4 / 3 : ℝ) := by
    calc
      _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ ((1 : ℝ) + 1 / 3) := (Real.rpow_add hnp _ _).symm
      _ = _ := by norm_num
  calc
    _ ≤ 18 * ((n : ℝ) * ((Nat.nthRoot 3 (28*n) : ℝ) + 1)) := hnat
    _ = (18 * (n : ℝ)) * ((Nat.nthRoot 3 (28*n) : ℝ) + 1) := by ring
    _ ≤ (18 * (n : ℝ)) * (29 * (n : ℝ) ^ (1 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = 522 * (n : ℝ) ^ (4 / 3 : ℝ) := by rw [← hprod]; ring

/-- The upper bound is `O(n^(4/3))`. -/
theorem extremal_isBigO :
    IsBigO atTop (fun n : ℕ => (extremalNumber n Theta333 : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (4 / 3 : ℝ)) := by
  refine IsBigO.of_bound 522 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simpa only [Real.norm_eq_abs, Nat.abs_cast,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using extremal_le_rpow n hn

/-- The three-path theta has full two-sided `Θ(n^(4/3))` extremal growth. -/
theorem Theta333_isTheta :
    IsTheta atTop (fun n : ℕ => (extremalNumber n Theta333 : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (4 / 3 : ℝ)) := by
  refine ⟨extremal_isBigO, IsBigO.of_bound 256 ?_⟩
  filter_upwards [eventually_ge_atTop 16] with n hn
  have hlow := Erdos713SixVertexTheta.extremal_C6_lower_all_large n hn
  have hmono : (extremalNumber n (cycleGraph 6) : ℝ) ≤ (extremalNumber n Theta333 : ℝ) := by
    exact_mod_cast (cycle6_contained_Theta333.extremalNumber_le (n := n))
  simp only [Real.norm_eq_abs, Nat.abs_cast,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  linarith

/-- A positive sharp power for the theta pattern has rational exponent 4/3. -/
theorem Theta333_power_exponent {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n Theta333 : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a = 4 / 3 :=
  exponent_eq_of_theta Theta333 hc heq Theta333_isTheta

#print axioms bipartite_free_edge_nthRoot
#print axioms free_edge_nthRoot
#print axioms extremal_nthRoot_le
#print axioms extremal_isBigO
#print axioms Theta333_isTheta
#print axioms Theta333_power_exponent
end Erdos713EightCoreTheta
