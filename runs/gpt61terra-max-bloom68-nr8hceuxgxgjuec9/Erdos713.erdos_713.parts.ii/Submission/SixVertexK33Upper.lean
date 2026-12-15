import Submission.SixVertexK33Minus

/-!
# An elementary `K₃,₃` upper bound

Count ordered triples of common neighbours and use the power-mean
inequality.  The constant is deliberately very crude; no Kővári--Sós--Turán
or Füredi result is assumed.  This file does not contain the matching lower
construction, which is a separate issue.
-/

open SimpleGraph Filter Asymptotics
open scoped BigOperators

namespace Erdos713SixVertexK33

abbrev K33 := completeBipartiteGraph (Fin 3) (Fin 3)

open scoped Classical in
/-- Common neighbours of an ordered triple of vertices. -/
noncomputable def common3 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v w : V) : Finset V :=
  Erdos713SixVertex.commonNeighbors G u v ∩ G.neighborFinset w

@[simp] theorem mem_common3 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v w x : V} :
    x ∈ common3 G u v w ↔ G.Adj u x ∧ G.Adj v x ∧ G.Adj w x := by
  simp [common3, and_assoc]

/-- In a `K₃,₃`-free graph, three distinct vertices have at most two common
neighbours. -/
theorem common3_card_le_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hfree : K33.Free G) {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) : (common3 G u v w).card ≤ 2 := by
  classical
  by_contra hn
  have hlarge : 3 ≤ (common3 G u v w).card := by omega
  obtain ⟨right, hsub, hcard⟩ := Finset.exists_subset_card_eq hlarge
  apply hfree
  apply completeBipartiteGraph_isContained_iff.mpr
  refine ⟨{u, v, w}, right, ?_, ?_, ?_⟩
  · simp [huv, huw, hvw]
  · simpa using hcard
  · intro x hx y hy
    have hY := (mem_common3 G).mp (hsub hy)
    have hx' : x = u ∨ x = v ∨ x = w := by simpa using hx
    rcases hx' with rfl | rfl | rfl
    · exact hY.1
    · exact hY.2.1
    · exact hY.2.2

/-- Counting ordered triples of neighbours in two ways. -/
theorem sum_common3_eq_sum_degree_cube {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ u : V, ∑ v : V, ∑ w : V, (common3 G u v w).card) =
      ∑ x : V, (G.degree x)^3 := by
  classical
  have hcount (u v w : V) : (common3 G u v w).card =
      ∑ x : V, if G.Adj u x ∧ G.Adj v x ∧ G.Adj w x then 1 else 0 := by
    rw [Finset.sum_boole]
    congr 1
    ext x
    simp
  calc
    (∑ u : V, ∑ v : V, ∑ w : V, (common3 G u v w).card) =
        ∑ u : V, ∑ v : V, ∑ w : V, ∑ x : V,
          if G.Adj u x ∧ G.Adj v x ∧ G.Adj w x then 1 else 0 := by simp_rw [hcount]
    _ = ∑ u : V, ∑ v : V, ∑ x : V, ∑ w : V,
          if G.Adj u x ∧ G.Adj v x ∧ G.Adj w x then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      exact Finset.sum_comm
    _ = ∑ u : V, ∑ x : V, ∑ v : V, ∑ w : V,
          if G.Adj u x ∧ G.Adj v x ∧ G.Adj w x then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      exact Finset.sum_comm
    _ = ∑ x : V, ∑ u : V, ∑ v : V, ∑ w : V,
          if G.Adj u x ∧ G.Adj v x ∧ G.Adj w x then 1 else 0 := Finset.sum_comm
    _ = ∑ x : V, (G.degree x)^3 := by
      apply Finset.sum_congr rfl
      intro x _
      have hdeg : G.degree x = ∑ y : V, if G.Adj x y then 1 else 0 := by
        simpa using (G.degree_eq_sum_if_adj (R := ℕ) x)
      rw [hdeg, pow_succ, pow_two, Finset.sum_mul_sum, Finset.sum_mul_sum]
      simp_rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro w _
      simp only [G.adj_comm x u, G.adj_comm x v, G.adj_comm x w]
      by_cases hu : G.Adj u x <;> by_cases hv : G.Adj v x <;>
        by_cases hw : G.Adj w x <;> simp [hu, hv, hw]

open scoped Classical in
/-- The contribution from repeated triples is at most `3n³`; distinct triples
contribute at most `2n³`. -/
theorem sum_degree_cube_le_five {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hfree : K33.Free G) :
    (∑ x : V, (G.degree x)^3) ≤ 5 * (Fintype.card V)^3 := by
  classical
  let n := Fintype.card V
  have hpoint (u v w : V) : (common3 G u v w).card ≤
      2 + (if u = v then n else 0) + (if u = w then n else 0) +
        (if v = w then n else 0) := by
    have htriv : (common3 G u v w).card ≤ n := Finset.card_le_univ _
    by_cases huv : u = v
    · simp only [if_pos huv]
      omega
    · by_cases huw : u = w
      · simp only [if_neg huv, if_pos huw]
        omega
      · by_cases hvw : v = w
        · simp only [if_neg huv, if_neg huw, if_pos hvw]
          omega
        · have hsmall := common3_card_le_two G hfree huv huw hvw
          simp only [if_neg huv, if_neg huw, if_neg hvw]
          omega
  rw [← sum_common3_eq_sum_degree_cube G]
  change (∑ u : V, ∑ v : V, ∑ w : V, (common3 G u v w).card) ≤ 5 * n^3
  calc
    _ ≤ ∑ u : V, ∑ v : V, ∑ w : V,
          (2 + (if u = v then n else 0) + (if u = w then n else 0) +
            (if v = w then n else 0)) := by
      apply Finset.sum_le_sum
      intro u _
      apply Finset.sum_le_sum
      intro v _
      exact Finset.sum_le_sum (fun w _ => hpoint u v w)
    _ = 5 * n^3 := by
      simp [Finset.sum_add_distrib, Finset.sum_ite_eq,
        n, pow_succ, mul_add, mul_comm, mul_assoc]
      ring

open scoped Classical in
/-- For a `K₃,₃`-free host, `8e³ ≤ 5n⁵`. -/
theorem K33_free_edge_cube_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hfree : K33.Free G) :
    8 * G.edgeFinset.card^3 ≤ 5 * (Fintype.card V)^5 := by
  classical
  have hjensen : (∑ x : V, G.degree x)^3 ≤
      (Fintype.card V)^2 * ∑ x : V, (G.degree x)^3 := by
    simpa using (pow_sum_le_card_mul_sum_pow
      (s := Finset.univ) (f := fun x : V => G.degree x) (by intros; omega) 2)
  rw [G.sum_degrees_eq_twice_card_edges] at hjensen
  calc
    8 * G.edgeFinset.card^3 = (2 * G.edgeFinset.card)^3 := by ring
    _ ≤ (Fintype.card V)^2 * ∑ x : V, (G.degree x)^3 := hjensen
    _ ≤ (Fintype.card V)^2 * (5 * (Fintype.card V)^3) := by
      gcongr
      exact sum_degree_cube_le_five G hfree
    _ = 5 * (Fintype.card V)^5 := by ring

open scoped Classical in
/-- The bound at the extremal number, even for small orders. -/
theorem extremal_K33_cube_le (n : ℕ) :
    8 * (extremalNumber n K33)^3 ≤ 5 * n^5 := by
  classical
  have hmono : Monotone (fun m : ℕ => 8 * m^3) := by
    intro a b hab
    exact Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hab 3)
  unfold extremalNumber
  change (fun m : ℕ => 8 * m^3)
    (Finset.sup {G : SimpleGraph (Fin n) | K33.Free G}
      (fun G => G.edgeFinset.card)) ≤ _
  calc
    _ = Finset.sup {G : SimpleGraph (Fin n) | K33.Free G}
          (fun G => 8 * G.edgeFinset.card^3) :=
      Finset.apply_sup_eq_sup_comp_of_linearOrder (fun m : ℕ => 8 * m^3) hmono (by simp)
    _ ≤ _ := by
      apply Finset.sup_le
      intro G hG
      have hfree : K33.Free G := by simpa using hG
      simpa only [Fintype.card_fin] using K33_free_edge_cube_le G hfree

open scoped Classical in
/-- An explicit non-sharp `O(n^(5/3))` bound, in fact with coefficient 1. -/
theorem extremal_K33_le_rpow (n : ℕ) :
    (extremalNumber n K33 : ℝ) ≤ (n : ℝ) ^ (5 / 3 : ℝ) := by
  have hreal : (8 : ℝ) * (extremalNumber n K33 : ℝ)^3 ≤ 5 * (n : ℝ)^5 := by
    exact_mod_cast extremal_K33_cube_le n
  have hpower : ((n : ℝ) ^ (5 / 3 : ℝ))^3 = (n : ℝ)^5 := by
    calc
      ((n : ℝ) ^ (5 / 3 : ℝ))^3 = ((n : ℝ) ^ (5 / 3 : ℝ)) ^ (3 : ℝ) :=
        (Real.rpow_natCast _ 3).symm
      _ = (n : ℝ) ^ ((5 / 3 : ℝ) * (3 : ℝ)) :=
        (Real.rpow_mul (by positivity) _ _).symm
      _ = (n : ℝ)^5 := by norm_num [Real.rpow_natCast]
  have hcub : (extremalNumber n K33 : ℝ)^3 ≤ ((n : ℝ) ^ (5 / 3 : ℝ))^3 := by
    rw [hpower]
    nlinarith [hreal, show (0 : ℝ) ≤ (n : ℝ)^5 by positivity]
  exact (pow_le_pow_iff_left₀ (by positivity) (Real.rpow_nonneg (by positivity) _)
    (by norm_num : 3 ≠ 0)).mp hcub

open scoped Classical in
/-- The complete `3+3` graph has the standard `O(n^(5/3))` upper bound. -/
theorem extremal_K33_isBigO :
    Asymptotics.IsBigO atTop (fun n : ℕ => (extremalNumber n K33 : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (5 / 3 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall ?_)
  intro n
  simpa only [Real.norm_eq_abs, Nat.abs_cast, one_mul,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using extremal_K33_le_rpow n

open scoped Classical in
/-- Any positive equivalent power for `K₃,₃` has exponent at most `5/3`. -/
theorem exponent_le_five_thirds {a c : ℝ} (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n K33 : ℝ))
      (fun n : ℕ => c * (n : ℝ)^a)) : a ≤ 5 / 3 := by
  by_contra hnot
  have ha : (5 / 3 : ℝ) < a := lt_of_not_ge hnot
  have hlittle : Asymptotics.IsLittleO atTop (fun n : ℕ => (n : ℝ) ^ (5 / 3 : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a) :=
    (Erdos713C4Upper.natCast_rpow_isLittleO_of_lt ha).const_mul_right (ne_of_gt hc)
  have hbig : Asymptotics.IsBigO atTop (fun n : ℕ => c * (n : ℝ) ^ a)
      (fun n : ℕ => (n : ℝ) ^ (5 / 3 : ℝ)) := heq.isBigO_symm.trans extremal_K33_isBigO
  have hfreq : ∃ᶠ n : ℕ in atTop, (n : ℝ) ^ (5 / 3 : ℝ) ≠ 0 := by
    apply Filter.Eventually.frequently
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact ne_of_gt (Real.rpow_pos_of_pos hn' _)
  exact hlittle.not_isBigO hfreq hbig

/-- `K₃,₃` contains `C₄`, hence its exponent is at least `3/2`.  The stronger
`5/3` lower bound requires a separate finite-field construction. -/
theorem cycle4_contained_K33 : cycleGraph 4 ⊑ K33 :=
  Erdos713SixVertex.cycle4_contained_K33Minus.trans
    (IsContained.of_le Erdos713SixVertex.K33Minus_le_K33)

open scoped Classical in
theorem exponent_ge_three_halves {a c : ℝ}
    (heq : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n K33 : ℝ))
      (fun n : ℕ => c * (n : ℝ)^a)) : (3 / 2 : ℝ) ≤ a := by
  apply Erdos713SmallSide.exponent_ge_three_halves_of_contains_C4 K33 cycle4_contained_K33 a
  exact heq.isBigO.trans (Asymptotics.isBigO_const_mul_self c (fun n : ℕ => (n : ℝ)^a) atTop)

end Erdos713SixVertexK33
