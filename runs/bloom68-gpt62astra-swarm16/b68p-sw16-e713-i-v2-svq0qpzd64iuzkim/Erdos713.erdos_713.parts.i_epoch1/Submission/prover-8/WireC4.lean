import FormalConjecturesUtil

/-! # Edge bound for square-free graphs on a square number of vertices -/

namespace Erdos713.WireC4

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Two distinct endpoints cannot have two distinct common neighbors: in cyclic order
`a, x, b, y` would give an injective copy of the square. -/
private theorem codegree_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : (cycleGraph 4).Free G) {a b : V} (hab : a ≠ b) :
    (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  simp only [mem_inter, mem_neighborFinset] at hx hy
  obtain ⟨hax, hbx⟩ := hx
  obtain ⟨hay, hby⟩ := hy
  by_contra hxy
  apply hc
  refine ⟨⟨⟨![a, x, b, y], ?_⟩, ?_⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact hax | exact hbx | exact hay | exact hby
            | exact hax.symm | exact hbx.symm | exact hay.symm | exact hby.symm
            | exact absurd hij (by decide)
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd hij hab | exact absurd hij hab.symm
            | exact absurd hij hxy | exact absurd hij (Ne.symm hxy)
            | exact absurd hij hax.ne | exact absurd hij hax.ne.symm
            | exact absurd hij hbx.ne | exact absurd hij hbx.ne.symm
            | exact absurd hij hay.ne | exact absurd hij hay.ne.symm
            | exact absurd hij hby.ne | exact absurd hij hby.ne.symm

/-- Count ordered two-edge walks by their middle vertex and then by their endpoints.
Off the diagonal there is at most one middle vertex; on the diagonal there are `degree a`. -/
private theorem degree_moment (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : (cycleGraph 4).Free G) :
    (∑ v, G.degree v ^ 2) ≤ Fintype.card V ^ 2 + ∑ v, G.degree v := by
  let r (v : V) (p : V × V) := G.Adj v p.1 ∧ G.Adj v p.2
  have above (v : V) : univ.bipartiteAbove r v = G.neighborFinset v ×ˢ G.neighborFinset v := by
    ext p
    simp [r]
  have below (a b : V) : univ.bipartiteBelow r (a, b) = G.neighborFinset a ∩ G.neighborFinset b := by
    ext v
    simp [r, G.adj_comm v]
  have bound (a b : V) : (G.neighborFinset a ∩ G.neighborFinset b).card ≤
      1 + (if a = b then G.degree a else 0) := by
    by_cases h : a = b
    · subst b; simp
    · simpa [h] using codegree_le_one G hc h
  calc
    _ = ∑ v : V, (univ.bipartiteAbove r v).card := by simp [above, sq]
    _ = ∑ p : V × V, (univ.bipartiteBelow r p).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    _ = ∑ a : V, ∑ b : V, (G.neighborFinset a ∩ G.neighborFinset b).card := by
      rw [Fintype.sum_prod_type]; simp only [below]
    _ ≤ ∑ a : V, ∑ b : V, (1 + (if a = b then G.degree a else 0)) :=
      sum_le_sum fun a _ => sum_le_sum fun b _ => bound a b
    _ = _ := by simp [sum_add_distrib, sq]

/-- The degree-sum formula and Cauchy–Schwarz turn the walk count into an edge bound. -/
theorem square_upper (q : ℕ) (G : SimpleGraph (Fin (q^2))) [DecidableRel G.Adj]
    (hc : (SimpleGraph.cycleGraph 4).Free G) : 2 * G.edgeFinset.card ≤ q^3 + q^2 := by
  have hquad : (2 * G.edgeFinset.card)^2 ≤ q^2 * ((q^2)^2 + 2 * G.edgeFinset.card) := by
    calc
      _ = (∑ v, G.degree v)^2 := by rw [G.sum_degrees_eq_twice_card_edges]
      _ ≤ q^2 * ∑ v, G.degree v ^ 2 := by
        simpa only [card_univ, Fintype.card_fin, Nat.cast_id] using
          sq_sum_le_card_mul_sum_sq (s := univ) (f := fun v : Fin (q^2) => G.degree v)
      _ ≤ _ := Nat.mul_le_mul_left _ (by
        simpa only [Fintype.card_fin, G.sum_degrees_eq_twice_card_edges] using degree_moment G hc)
  by_contra! h
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
  rw [hk] at hquad
  simp only [Nat.succ_eq_add_one] at hquad
  ring_nf at hquad
  omega

end Erdos713.WireC4
