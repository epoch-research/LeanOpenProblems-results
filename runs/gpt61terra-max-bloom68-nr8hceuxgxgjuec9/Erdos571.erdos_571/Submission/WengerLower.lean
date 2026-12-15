import Submission.Wenger
import Submission.NormThreeLower

/-!
# A 4/3 lower bound from the girth-eight incidence graph

The graph construction works over every finite field. Using primes and padding
produces a graph on every sufficiently large number of vertices with at most
one rooted path of length at most three between each pair of vertices. In
particular this handles overlapping rooted copies of the three-edge path.
-/

open Finset Asymptotics Filter
open scoped BigOperators Classical

namespace E571WengerLower

abbrev C4 : SimpleGraph (Fin 4) := SimpleGraph.cycleGraph 4
abbrev C6 : SimpleGraph (Fin 6) := SimpleGraph.cycleGraph 6

lemma C6_no_isolated : ∀ a : Fin 6, ∃ b, C6.Adj a b := by
  intro a
  fin_cases a
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨0, by decide⟩

/-- The prime-field graph gives p⁴ edges and fits into any n ≥ 2p³. -/
theorem prime_fourth_le_extremal (p n : ℕ) (hp : p.Prime) (hn : 2*p^3 ≤ n) :
    p^4 ≤ SimpleGraph.extremalNumber n C6 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hcard : Fintype.card (E571Wenger.Vertices (ZMod p)) ≤ n := by
    simpa only [E571Wenger.card_vertices, ZMod.card] using hn
  have h := E571SquareLower.edge_le_extremal_of_card_le C6_no_isolated
    (E571Wenger.incidenceGraph_hexagon_free (ZMod p)) hcard
  simpa only [E571Wenger.card_edges, ZMod.card] using h

/-- Polynomial version of the exact C₆ lower exponent. -/
theorem fourth_le_cube_extremal (n : ℕ) (hn : 16 ≤ n) :
    n^4 ≤ 65536 * (SimpleGraph.extremalNumber n C6)^3 := by
  obtain ⟨p, hp, hsmall, hlarge⟩ := E571NormLower.exists_comparable_prime n hn
  have hedges := prime_fourth_le_extremal p n hp hsmall
  calc
    n^4 ≤ (16*p^3)^4 := Nat.pow_le_pow_left hlarge 4
    _ = 65536 * (p^4)^3 := by ring
    _ ≤ 65536 * (SimpleGraph.extremalNumber n C6)^3 := by gcongr

/-- A constant-factor lower bound at the exact exponent 4/3. -/
theorem rpow_le_extremal (n : ℕ) (hn : 16 ≤ n) :
    (n : ℝ) ^ ((4 : ℝ) / 3) ≤ 64 * (SimpleGraph.extremalNumber n C6 : ℝ) := by
  have hpoly : (n : ℝ)^4 ≤ 65536 * (SimpleGraph.extremalNumber n C6 : ℝ)^3 := by
    exact_mod_cast fourth_le_cube_extremal n hn
  have hrpow : ((n : ℝ) ^ ((4 : ℝ) / 3))^3 = (n : ℝ)^4 := by
    rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ n) (4/3) 3]
    norm_num [Real.rpow_natCast]
  have hx : 0 ≤ (n : ℝ) ^ ((4 : ℝ) / 3) := Real.rpow_nonneg (by positivity) _
  have he : 0 ≤ (SimpleGraph.extremalNumber n C6 : ℝ) := by positivity
  apply (pow_le_pow_iff_left₀ hx (show 0 ≤ 64 * (SimpleGraph.extremalNumber n C6 : ℝ) by positivity)
    (by decide : 3 ≠ 0)).mp
  rw [hrpow]
  nlinarith [pow_nonneg he 3]

theorem rpow_four_thirds_isBigO :
    (fun n : ℕ => (n : ℝ) ^ ((4 : ℝ) / 3)) =O[atTop]
      (fun n : ℕ => (SimpleGraph.extremalNumber n C6 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 64 ?_
  filter_upwards [Filter.eventually_ge_atTop 16] with n hn
  have hx : (0 : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have he : (0 : ℝ) ≤ (SimpleGraph.extremalNumber n C6 : ℝ) := Nat.cast_nonneg _
  simpa only [Real.norm_eq_abs, abs_of_nonneg hx, abs_of_nonneg he] using rpow_le_extremal n hn

/-- For every large n, one graph simultaneously has the right number of edges,
    is bipartite, and avoids both C₄ and C₆. -/
theorem exists_dense_girth_eight_graph (n : ℕ) (hn : 16 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.IsBipartite ∧ C4.Free G ∧ C6.Free G ∧
      n^4 ≤ 65536 * (#G.edgeFinset)^3 := by
  classical
  obtain ⟨p, hp, hsmall, hlarge⟩ := E571NormLower.exists_comparable_prime n hn
  let : Fact p.Prime := ⟨hp⟩
  let I := E571Wenger.incidenceGraph (ZMod p)
  have hcard : Fintype.card (E571Wenger.Vertices (ZMod p)) ≤ n := by
    simpa only [E571Wenger.card_vertices, ZMod.card] using hsmall
  let e : E571Wenger.Vertices (ZMod p) ↪ Fin n :=
    (Function.Embedding.nonempty_of_card_le (by simpa using hcard)).some
  let G : SimpleGraph (Fin n) := I.map e
  have hb : G.IsBipartite := (E571Wenger.incidenceGraph_isBipartite (ZMod p)).map e
  have h4 : C4.Free G := E571SquareLower.free_map_of_no_isolated
    E571SquareLower.cycle_four_no_isolated (E571Wenger.incidenceGraph_square_free (ZMod p)) e
  have h6 : C6.Free G := E571SquareLower.free_map_of_no_isolated C6_no_isolated
    (E571Wenger.incidenceGraph_hexagon_free (ZMod p)) e
  have hedges : Nat.card G.edgeSet = p^4 := by
    have hx := SimpleGraph.card_edgeFinset_map e I
    have hy := E571Wenger.card_edges (ZMod p)
    rw [ZMod.card] at hy
    simp only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] at hx hy
    exact hx.trans hy
  refine ⟨G, hb, h4, h6, ?_⟩
  simp only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, hedges]
  calc
    n^4 ≤ (16*p^3)^4 := Nat.pow_le_pow_left hlarge 4
    _ = 65536 * (p^4)^3 := by ring

/-- The witness has at most one simple path of length ≤ 3 between any ordered
    pair of vertices, even if the possible paths overlap. -/
theorem exists_dense_unique_short_paths_graph (n : ℕ) (hn : 16 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.IsBipartite ∧
      (∀ (u v : Fin n) (p q : G.Walk u v),
        p.IsPath → q.IsPath → p.length ≤ 3 → q.length ≤ 3 → p = q) ∧
      n^4 ≤ 65536 * (#G.edgeFinset)^3 := by
  obtain ⟨G, hb, h4, h6, hedges⟩ := exists_dense_girth_eight_graph n hn
  refine ⟨G, hb, ?_, hedges⟩
  intro u v p q hp hq hpl hql
  exact E571Wenger.short_path_unique hb h4 h6 p q hp hq hpl hql

end E571WengerLower
