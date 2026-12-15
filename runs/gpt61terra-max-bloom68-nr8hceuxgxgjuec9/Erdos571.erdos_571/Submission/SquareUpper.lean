import Mathlib

open Finset Asymptotics Filter
open scoped BigOperators

namespace E571SquareUpper

/-- A square-free graph has at most one common neighbour for two distinct vertices. -/
theorem no_two_common_neighbors {V : Type*} (G : SimpleGraph V)
    (hfree : (SimpleGraph.cycleGraph 4).Free G)
    {u x v w : V} (hux : u ≠ x) (hvw : v ≠ w)
    (huv : G.Adj u v) (huw : G.Adj u w)
    (hxv : G.Adj x v) (hxw : G.Adj x w) : False := by
  have huv' : u ≠ v := huv.ne
  have huw' : u ≠ w := huw.ne
  have hxv' : x ≠ v := hxv.ne
  have hxw' : x ≠ w := hxw.ne
  apply hfree
  refine ⟨⟨⟨![u, v, x, w], ?_⟩, ?_⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact huv | exact huv.symm | exact huw | exact huw.symm |
        exact hxv | exact hxv.symm | exact hxw | exact hxw.symm |
        exact False.elim ((by decide : ¬ (SimpleGraph.cycleGraph 4).Adj _ _) hij)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

section FiniteGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The sets of second neighbours reached through different first neighbours
are disjoint after removing the initial vertex. -/
theorem disjoint_erased_neighbors [DecidableEq V]
    (hfree : (SimpleGraph.cycleGraph 4).Free G) (u : V) :
    ((G.neighborFinset u : Finset V) : Set V).PairwiseDisjoint
      (fun v => (G.neighborFinset v).erase u) := by
  classical
  intro v hv w hw hvw
  change Disjoint ((G.neighborFinset v).erase u) ((G.neighborFinset w).erase u)
  rw [Finset.disjoint_left]
  intro x hxv hxw
  have hxv' := Finset.mem_erase.mp hxv
  have hxw' := Finset.mem_erase.mp hxw
  exact no_two_common_neighbors G hfree hxv'.1.symm hvw
    ((G.mem_neighborFinset u v).mp hv) ((G.mem_neighborFinset u w).mp hw)
    (((G.mem_neighborFinset v x).mp hxv'.2).symm)
    (((G.mem_neighborFinset w x).mp hxw'.2).symm)

/-- For a fixed initial vertex, non-returning 2-walks reach distinct other vertices. -/
theorem sum_neighbors_degree_add_one_le
    (hfree : (SimpleGraph.cycleGraph 4).Free G) (u : V) :
    (∑ v ∈ G.neighborFinset u, G.degree v) + 1 ≤ Fintype.card V + G.degree u := by
  classical
  have hcard : (∑ v ∈ G.neighborFinset u, #((G.neighborFinset v).erase u)) + 1 ≤
      Fintype.card V := by
    rw [← Finset.card_biUnion (disjoint_erased_neighbors G hfree u)]
    apply Nat.succ_le_of_lt
    apply Finset.card_lt_univ_of_notMem
    intro hu
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hu
    exact (Finset.mem_erase.mp hv).1 rfl
  have hcnt : ∀ v ∈ G.neighborFinset u,
      G.degree v = #((G.neighborFinset v).erase u) + 1 := by
    intro v hv
    have hu : u ∈ G.neighborFinset v :=
      (G.mem_neighborFinset v u).mpr ((G.mem_neighborFinset u v).mp hv).symm
    rw [Finset.card_erase_of_mem hu, G.card_neighborFinset_eq_degree]
    have := (G.mem_neighborFinset u v).mp hv
    have := this.degree_pos_right
    omega
  have heq : (∑ v ∈ G.neighborFinset u, G.degree v) =
      (∑ v ∈ G.neighborFinset u, #((G.neighborFinset v).erase u)) + G.degree u := by
    calc
      _ = ∑ v ∈ G.neighborFinset u, (#((G.neighborFinset v).erase u) + 1) := by
        exact Finset.sum_congr rfl hcnt
      _ = _ := by simp [Finset.sum_add_distrib]
  rw [heq]
  omega

/-- A weaker form without the off-diagonal correction. -/
theorem sum_neighbors_degree_le
    (hfree : (SimpleGraph.cycleGraph 4).Free G) (u : V) :
    (∑ v ∈ G.neighborFinset u, G.degree v) ≤ Fintype.card V + G.degree u := by
  have h := sum_neighbors_degree_add_one_le G hfree u
  omega

/-- Double count ordered 2-walks by their starting vertex and by their centre. -/
theorem sum_neighbors_degree_eq_sum_degree_sq :
    (∑ u : V, ∑ v ∈ G.neighborFinset u, G.degree v) =
      ∑ v : V, (G.degree v) ^ 2 := by
  classical
  simp_rw [G.neighborFinset_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  have hswap : (∑ u : V, if G.Adj u v then G.degree v else 0) =
      ∑ u ∈ G.neighborFinset v, G.degree v := by
    rw [G.neighborFinset_eq_filter, Finset.sum_filter]
    simp only [G.adj_comm]
  rw [hswap]
  simp [pow_two]

/-- The sharp two-walk count: all off-diagonal ordered pairs are counted at most once. -/
theorem sum_degree_sq_add_card_le
    (hfree : (SimpleGraph.cycleGraph 4).Free G) :
    (∑ v : V, (G.degree v) ^ 2) + Fintype.card V ≤
      (Fintype.card V) ^ 2 + 2 * #G.edgeFinset := by
  classical
  have hsum : (∑ u : V, ((∑ v ∈ G.neighborFinset u, G.degree v) + 1)) ≤
      ∑ u : V, (Fintype.card V + G.degree u) := by
    exact Finset.sum_le_sum (fun u _ => sum_neighbors_degree_add_one_le G hfree u)
  simpa [Finset.sum_add_distrib, sum_neighbors_degree_eq_sum_degree_sq,
    G.sum_degrees_eq_twice_card_edges, pow_two] using hsum

/-- A simpler, slightly weaker, sum-of-squares bound. -/
theorem sum_degree_sq_le
    (hfree : (SimpleGraph.cycleGraph 4).Free G) :
    (∑ v : V, (G.degree v) ^ 2) ≤
      (Fintype.card V) ^ 2 + 2 * #G.edgeFinset := by
  have h := sum_degree_sq_add_card_le G hfree
  omega

/-- Cauchy--Schwarz and the two-walk count give an explicit polynomial bound. -/
theorem four_mul_edges_sq_add_card_sq_le
    (hfree : (SimpleGraph.cycleGraph 4).Free G) :
    4 * (#G.edgeFinset) ^ 2 + (Fintype.card V) ^ 2 ≤
      (Fintype.card V) ^ 3 + 2 * Fintype.card V * #G.edgeFinset := by
  classical
  have hc : (∑ v : V, G.degree v) ^ 2 ≤
      Fintype.card V * ∑ v : V, (G.degree v) ^ 2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V))
      (f := fun v : V => G.degree v))
  rw [G.sum_degrees_eq_twice_card_edges] at hc
  have hcount := sum_degree_sq_add_card_le G hfree
  have hmul := Nat.mul_le_mul_left (Fintype.card V) hcount
  nlinarith

/-- The easy upper bound on the number of ordered edges, valid for every graph. -/
theorem two_mul_edges_le_card_sq :
    2 * #G.edgeFinset ≤ (Fintype.card V) ^ 2 := by
  classical
  rw [← G.sum_degrees_eq_twice_card_edges]
  calc
    _ ≤ ∑ _u : V, Fintype.card V := by
      apply Finset.sum_le_sum
      intro u _
      exact Nat.le_of_lt (G.degree_lt_card_verts u)
    _ = _ := by simp [pow_two]

/-- A convenient universal cubic estimate, without floors or square roots. -/
theorem two_mul_edges_sq_le_card_cube
    (hfree : (SimpleGraph.cycleGraph 4).Free G) :
    2 * (#G.edgeFinset) ^ 2 ≤ (Fintype.card V) ^ 3 := by
  have hpoly := four_mul_edges_sq_add_card_sq_le G hfree
  have hsize := two_mul_edges_le_card_sq G
  have hmul := Nat.mul_le_mul_left (Fintype.card V) hsize
  nlinarith

end FiniteGraph

/-- The standard four-cycle has an edge. -/
theorem cycleGraph_four_ne_bot : SimpleGraph.cycleGraph 4 ≠ ⊥ := by
  intro h
  have h01 : (SimpleGraph.cycleGraph 4).Adj (0 : Fin 4) 1 := by decide
  simp [h] at h01

/-- The sharpened counting polynomial holds for the actual extremal number. -/
theorem extremalNumber_cycle_four_polynomial (n : ℕ) :
    4 * (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4)) ^ 2 + n ^ 2 ≤
      n ^ 3 + 2 * n * SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4) := by
  classical
  obtain ⟨G, _, hG⟩ :=
    SimpleGraph.exists_isExtremal_free (V := Fin n) cycleGraph_four_ne_bot
  have hpoly := four_mul_edges_sq_add_card_sq_le G hG.1
  have hedges := SimpleGraph.card_edgeFinset_of_isExtremal_free hG
  simpa only [Fintype.card_fin, hedges] using hpoly

/-- A clean, all-n cubic bound for the extremal number. -/
theorem extremalNumber_cycle_four_cubic (n : ℕ) :
    2 * (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4)) ^ 2 ≤ n ^ 3 := by
  classical
  obtain ⟨G, _, hG⟩ :=
    SimpleGraph.exists_isExtremal_free (V := Fin n) cycleGraph_four_ne_bot
  have hcube := two_mul_edges_sq_le_card_cube G hG.1
  have hedges := SimpleGraph.card_edgeFinset_of_isExtremal_free hG
  simpa only [Fintype.card_fin, hedges] using hcube

/-- A convenient identity for taking square roots of cubic bounds. -/
theorem rpow_three_halves_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = x ^ (3 : ℕ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num [Real.rpow_natCast]

/-- The Reiman upper bound, expressed without integer floors. -/
theorem extremalNumber_cycle_four_le_reiman (n : ℕ) :
    (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4) : ℝ) ≤
      (n : ℝ) / 4 * (1 + Real.sqrt (4 * (n : ℝ) - 3)) := by
  by_cases hn : n = 0
  · subst n
    have hcube := extremalNumber_cycle_four_cubic 0
    have he : SimpleGraph.extremalNumber 0 (SimpleGraph.cycleGraph 4) = 0 := by nlinarith
    simp [he]
  · let x : ℝ := n
    let e : ℝ := SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4)
    let s : ℝ := Real.sqrt (4 * x - 3)
    have hx0 : 0 ≤ x := by dsimp [x]; positivity
    have hx1 : 1 ≤ x := by
      dsimp [x]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hdisc : 0 ≤ 4 * x - 3 := by linarith
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = 4 * x - 3 := Real.sq_sqrt hdisc
    have hpoly : 4 * e ^ 2 + x ^ 2 ≤ x ^ 3 + 2 * x * e := by
      dsimp [e, x]
      exact_mod_cast extremalNumber_cycle_four_polynomial n
    have hsquares : (4 * e - x) ^ 2 ≤ (x * s) ^ 2 := by
      rw [mul_pow, hs2]
      nlinarith only [hpoly]
    have hlinear : 4 * e - x ≤ x * s := by
      calc
        _ ≤ |4 * e - x| := le_abs_self _
        _ ≤ |x * s| := sq_le_sq.mp hsquares
        _ = x * s := abs_of_nonneg (mul_nonneg hx0 hs0)
    change e ≤ x / 4 * (1 + s)
    nlinarith only [hlinear]

/-- A refined all-n estimate with leading coefficient 1/2. -/
theorem extremalNumber_cycle_four_le_rpow_refined (n : ℕ) :
    (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4) : ℝ) ≤
      (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) + (1 / 4 : ℝ) * (n : ℝ) := by
  let x : ℝ := n
  let e : ℝ := SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4)
  let t : ℝ := x ^ (3 / 2 : ℝ)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have ht : 0 ≤ t := Real.rpow_nonneg hx _
  have ht2 : t ^ 2 = x ^ 3 := rpow_three_halves_sq hx
  have hpoly : 4 * e ^ 2 + x ^ 2 ≤ x ^ 3 + 2 * x * e := by
    dsimp [e, x]
    exact_mod_cast extremalNumber_cycle_four_polynomial n
  have hsquares : (2 * e - x / 2) ^ 2 ≤ t ^ 2 := by
    rw [ht2]
    nlinarith [sq_nonneg x]
  have hlinear : 2 * e - x / 2 ≤ t := by
    calc
      _ ≤ |2 * e - x / 2| := le_abs_self _
      _ ≤ |t| := sq_le_sq.mp hsquares
      _ = t := abs_of_nonneg ht
  change e ≤ (1 / 2 : ℝ) * t + (1 / 4 : ℝ) * x
  linarith

/-- The square root of the cubic bound is an everywhere pointwise upper bound. -/
theorem extremalNumber_cycle_four_le_rpow (n : ℕ) :
    (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4) : ℝ) ≤
      (n : ℝ) ^ (3 / 2 : ℝ) := by
  have hnat : (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4)) ^ 2 ≤ n ^ 3 := by
    have h := extremalNumber_cycle_four_cubic n
    nlinarith
  have hreal : (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4) : ℝ) ^ 2 ≤
      (n : ℝ) ^ (3 : ℕ) := by
    exact_mod_cast hnat
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpow : ((n : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = (n : ℝ) ^ (3 : ℕ) :=
    rpow_three_halves_sq hn
  apply (sq_le_sq₀ (Nat.cast_nonneg _) (Real.rpow_nonneg hn _)).mp
  simpa [hpow] using hreal

/-- The alpha = 3/2 upper-bound partial case for the four-cycle. -/
theorem extremalNumber_cycle_four_isBigO :
    (fun n : ℕ => (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4) : ℝ))
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  apply Asymptotics.isBigO_of_le atTop
  intro n
  have hleft : (0 : ℝ) ≤ SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4) :=
    Nat.cast_nonneg _
  have hright : (0 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) :=
    Real.rpow_nonneg (Nat.cast_nonneg n) _
  simpa [Real.norm_eq_abs, abs_of_nonneg hleft, abs_of_nonneg hright] using
    extremalNumber_cycle_four_le_rpow n

end E571SquareUpper

