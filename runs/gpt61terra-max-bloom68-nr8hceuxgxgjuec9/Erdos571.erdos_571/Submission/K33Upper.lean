import Mathlib

/-!
# An upper bound for the K₃,₃ extremal number

We count ordered triples of neighbors. A triple of distinct vertices has at
most two common neighbors in a K₃,₃-free graph; the triples with repetitions
are bounded by a diagonal correction. A power-mean inequality then bounds
the number of edges.
-/

open Finset Asymptotics Filter
open scoped BigOperators

namespace E571K33Upper

abbrev K33 : SimpleGraph (Fin 3 ⊕ Fin 3) :=
  completeBipartiteGraph (Fin 3) (Fin 3)

/-- A complete bipartite incidence pattern with three distinct vertices on
both sides would give a (not necessarily induced) copy of K₃,₃. -/
theorem no_three_common_neighbors {V : Type*} (G : SimpleGraph V)
    (hfree : K33.Free G) (a b c x y z : V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hax : G.Adj a x) (hay : G.Adj a y) (haz : G.Adj a z)
    (hbx : G.Adj b x) (hby : G.Adj b y) (hbz : G.Adj b z)
    (hcx : G.Adj c x) (hcy : G.Adj c y) (hcz : G.Adj c z) : False := by
  apply hfree
  refine ⟨⟨⟨Sum.elim ![a,b,c] ![x,y,z], ?_⟩, ?_⟩⟩
  · intro i j hij
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [K33] at hij
      | inr j =>
        fin_cases i <;> fin_cases j <;>
          first | exact hax | exact hay | exact haz | exact hbx | exact hby |
            exact hbz | exact hcx | exact hcy | exact hcz
    | inr i =>
      cases j with
      | inr j => simp [K33] at hij
      | inl j =>
        fin_cases i <;> fin_cases j <;>
          first | exact hax.symm | exact hay.symm | exact haz.symm |
            exact hbx.symm | exact hby.symm | exact hbz.symm |
            exact hcx.symm | exact hcy.symm | exact hcz.symm
  · have hax' := hax.ne
    have hay' := hay.ne
    have haz' := haz.ne
    have hbx' := hbx.ne
    have hby' := hby.ne
    have hbz' := hbz.ne
    have hcx' := hcx.ne
    have hcy' := hcy.ne
    have hcz' := hcz.ne
    intro i j hij
    cases i with
    | inl i =>
      cases j with
      | inl j => fin_cases i <;> fin_cases j <;> simp_all
      | inr j => fin_cases i <;> fin_cases j <;> simp_all
    | inr i =>
      cases j with
      | inl j => fin_cases i <;> fin_cases j <;> simp_all
      | inr j => fin_cases i <;> fin_cases j <;> simp_all

section FiniteGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The common-neighbor set of an ordered triple. -/
noncomputable def commonNeighbors (a b c : V) : Finset V :=
  Finset.univ.filter (fun v => G.Adj a v ∧ G.Adj b v ∧ G.Adj c v)

/-- For three distinct vertices there are at most two common neighbors. -/
theorem card_commonNeighbors_le_two (hfree : K33.Free G) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    #(commonNeighbors G a b c) ≤ 2 := by
  classical
  by_contra hn
  have hn' : 2 < #(commonNeighbors G a b c) := Nat.lt_of_not_ge hn
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp hn'
  simp only [commonNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy hz
  exact no_three_common_neighbors G hfree a b c x y z hab hac hbc hxy hxz hyz
    hx.1 hy.1 hz.1 hx.2.1 hy.2.1 hz.2.1 hx.2.2 hy.2.2 hz.2.2

open Classical in
/-- A uniform bound, using diagonal correction terms for repeated vertices. -/
theorem card_commonNeighbors_le_diagonal (hfree : K33.Free G) (a b c : V) :
    #(commonNeighbors G a b c) ≤
      2 + (if a = b then Fintype.card V else 0) +
          (if a = c then Fintype.card V else 0) +
          (if b = c then Fintype.card V else 0) := by
  classical
  have hcard : #(commonNeighbors G a b c) ≤ Fintype.card V := Finset.card_le_univ _
  by_cases hab : a = b
  · rw [if_pos hab]
    omega
  by_cases hac : a = c
  · rw [if_pos hac]
    omega
  by_cases hbc : b = c
  · rw [if_pos hbc]
    omega
  · simpa only [hab, hac, hbc, if_false, add_zero] using
      card_commonNeighbors_le_two G hfree hab hac hbc

/-- Double-count ordered triples of neighbors by the triple and by its center. -/
theorem sum_commonNeighbors_eq_sum_degree_cube :
    (∑ a : V, ∑ b : V, ∑ c : V, #(commonNeighbors G a b c)) =
      ∑ v : V, (G.degree v) ^ 3 := by
  classical
  calc
    _ = ∑ a : V, ∑ b : V, ∑ c : V, ∑ v : V,
        if G.Adj a v ∧ G.Adj b v ∧ G.Adj c v then 1 else 0 := by
      simp only [commonNeighbors, Finset.card_filter]
    _ = ∑ v : V, ∑ a : V, ∑ b : V, ∑ c : V,
        if G.Adj a v ∧ G.Adj b v ∧ G.Adj c v then 1 else 0 := by
      calc
        _ = ∑ p : V × V × V, ∑ v : V,
            if G.Adj p.1 v ∧ G.Adj p.2.1 v ∧ G.Adj p.2.2 v then 1 else 0 := by
          simp only [Fintype.sum_prod_type]
        _ = ∑ v : V, ∑ p : V × V × V,
            if G.Adj p.1 v ∧ G.Adj p.2.1 v ∧ G.Adj p.2.2 v then 1 else 0 := by
          rw [Finset.sum_comm]
        _ = _ := by simp only [Fintype.sum_prod_type]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      have h : (∑ a : V, ∑ b : V, ∑ c : V,
          if G.Adj a v ∧ G.Adj b v ∧ G.Adj c v then (1 : ℕ) else 0) =
          ∑ a ∈ G.neighborFinset v, ∑ b ∈ G.neighborFinset v,
            ∑ c ∈ G.neighborFinset v, (1 : ℕ) := by
        simp only [G.neighborFinset_eq_filter, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : G.Adj a v
        · simp only [G.adj_comm v a, ha, if_true, true_and]
          apply Finset.sum_congr rfl
          intro b _
          by_cases hb : G.Adj b v
          · simp only [G.adj_comm v b, hb, if_true, true_and]
            apply Finset.sum_congr rfl
            intro c _
            simp only [G.adj_comm v c]
          · simp [hb, G.adj_comm v b]
        · simp [ha, G.adj_comm v a]
      rw [h]
      simp [G.card_neighborFinset_eq_degree, pow_succ, mul_assoc]

/-- Ordered neighbor triples, with a simple bound on the repeated triples. -/
theorem sum_degree_cube_le (hfree : K33.Free G) :
    (∑ v : V, (G.degree v) ^ 3) ≤ 5 * (Fintype.card V) ^ 3 := by
  classical
  rw [← sum_commonNeighbors_eq_sum_degree_cube G]
  calc
    _ ≤ ∑ a : V, ∑ b : V, ∑ c : V,
        (2 + (if a = b then Fintype.card V else 0) +
          (if a = c then Fintype.card V else 0) +
          (if b = c then Fintype.card V else 0)) := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      apply Finset.sum_le_sum
      intro c _
      exact card_commonNeighbors_le_diagonal G hfree a b c
    _ = _ := by
      simp_rw [Finset.sum_add_distrib]
      simp [Finset.sum_ite_eq, pow_succ]; ring

/-- A polynomial edge bound obtained from the ordered-triple count and Jensen. -/
theorem eight_mul_edges_cube_le_five_card_fifth (hfree : K33.Free G) :
    8 * (#G.edgeFinset) ^ 3 ≤ 5 * (Fintype.card V) ^ 5 := by
  classical
  have hjensen : (∑ v : V, G.degree v) ^ 3 ≤
      (Fintype.card V) ^ 2 * ∑ v : V, (G.degree v) ^ 3 := by
    simpa using (pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset V))
      (f := fun v : V => G.degree v) (by intros; omega) 2)
  rw [G.sum_degrees_eq_twice_card_edges] at hjensen
  calc
    _ = (2 * #G.edgeFinset) ^ 3 := by ring
    _ ≤ (Fintype.card V) ^ 2 * ∑ v : V, (G.degree v) ^ 3 := hjensen
    _ ≤ (Fintype.card V) ^ 2 * (5 * (Fintype.card V) ^ 3) :=
      Nat.mul_le_mul_left _ (sum_degree_cube_le G hfree)
    _ = _ := by ring

/-- A simple coefficient-one cubic estimate. -/
theorem edges_cube_le_card_fifth (hfree : K33.Free G) :
    (#G.edgeFinset) ^ 3 ≤ (Fintype.card V) ^ 5 := by
  have h := eight_mul_edges_cube_le_five_card_fifth G hfree
  omega

end FiniteGraph

/-- K₃,₃ has at least one edge. -/
theorem K33_ne_bot : K33 ≠ ⊥ := by
  intro h
  have h01 : K33.Adj (Sum.inl (0 : Fin 3)) (Sum.inr (0 : Fin 3)) := by simp [K33]
  simp [h] at h01

/-- The cubic estimate holds for the extremal number itself, for every n. -/
theorem extremalNumber_cube_le (n : ℕ) :
    (SimpleGraph.extremalNumber n K33) ^ 3 ≤ n ^ 5 := by
  classical
  obtain ⟨G, _, hG⟩ := SimpleGraph.exists_isExtremal_free (V := Fin n) K33_ne_bot
  have h := edges_cube_le_card_fifth G hG.1
  have hedges := SimpleGraph.card_edgeFinset_of_isExtremal_free hG
  simpa only [Fintype.card_fin, hedges] using h

/-- An all-n pointwise upper bound at the exponent 5/3. -/
theorem extremalNumber_le_rpow_five_thirds (n : ℕ) :
    (SimpleGraph.extremalNumber n K33 : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 3) := by
  have hreal : (SimpleGraph.extremalNumber n K33 : ℝ) ^ 3 ≤ (n : ℝ) ^ 5 := by
    exact_mod_cast extremalNumber_cube_le n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpow : ((n : ℝ) ^ ((5 : ℝ) / 3)) ^ (3 : ℕ) = (n : ℝ) ^ (5 : ℕ) := by
    rw [← Real.rpow_mul_natCast hn (5 / 3) 3]
    norm_num [Real.rpow_natCast]
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _)
    (Real.rpow_nonneg hn _) (by decide : 3 ≠ 0)).mp
  simpa only [hpow] using hreal

/-- The standard upper bound, as a Big-O statement. -/
theorem extremalNumber_isBigO :
    (fun n : ℕ => (SimpleGraph.extremalNumber n K33 : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ ((5 : ℝ) / 3)) := by
  apply Asymptotics.isBigO_of_le atTop
  intro n
  have he : (0 : ℝ) ≤ SimpleGraph.extremalNumber n K33 := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 3) :=
    Real.rpow_nonneg (Nat.cast_nonneg n) _
  simpa only [Real.norm_eq_abs, abs_of_nonneg he, abs_of_nonneg hn] using
    extremalNumber_le_rpow_five_thirds n

end E571K33Upper
