import Submission.E713.PBDCounts
import Submission.E713.UAvg

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The ordered two-path identity, Cauchy–Schwarz, and the finite deficit
inequality for the uniform distribution on the full square (diagonal included). -/
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Erdos713Partial.Prism.PBD
variable {V : Type} [Fintype V] (G : SimpleGraph V)

lemma paths : ∑ v, G.degree v * (G.degree v - 1) = mass G (pairs V) := by
  have swap : (∑ v, ∑ _p ∈ (G.neighborFinset v).offDiag, (1 : ℕ)) =
      ∑ p ∈ pairs V, ∑ _v ∈ (G.commonNeighbors p.1 p.2).toFinset, 1 := by
    apply sum_comm'; intro v p
    simp only [mem_univ, true_and, mem_offDiag, mem_neighborFinset, Set.mem_toFinset, mem_commonNeighbors]
    rw [G.adj_comm v p.1, G.adj_comm v p.2]; tauto
  simpa only [sum_const, nsmul_eq_mul, mul_one, offDiag_card, card_neighborFinset_eq_degree,
    ← Nat.mul_sub_one, Set.toFinset_card, Nat.cast_id, code, Nat.card_eq_fintype_card, mass] using swap

/-- Use `∑ d² = (ordered two-paths) + 2e` without subtracting any real
quantity at a zero degree vertex. -/
lemma degree_cs : (2*G.edgeFinset.card)^2 ≤ Nat.card V * (mass G (pairs V) + 2*G.edgeFinset.card) := by
  have he (d : ℕ) : d^2 = d*(d-1) + d := by cases d <;> simp; ring
  have hid : ∑ v, (G.degree v)^2 = mass G (pairs V) + 2*G.edgeFinset.card := by
    simp only [he, sum_add_distrib, paths, G.sum_degrees_eq_twice_card_edges]
  simpa only [card_univ, Nat.cast_id, G.sum_degrees_eq_twice_card_edges, hid, Nat.card_eq_fintype_card]
    using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun v : V ↦ G.degree v)

/-- Each off-diagonal pair below 3 has a deficit of at least one; high
pairs can pay for both their excess and their bad-pair indicator from their
first mass. A diagonal pair is bad and contributes no two-path mass. -/
lemma deficit : num (fun p : V × V ↦ ¬(p.1 ≠ p.2 ∧ code G p = 3)) + mass G (pairs V) ≤
    3*(Nat.card V)^2 + highMass G := by
  have ho : pairs V = univ.filter (fun p : V × V ↦ p.1 ≠ p.2) := by
    ext p; simp only [mem_offDiag, mem_filter, mem_univ, true_and]
  have h3 : ∑ _p : V × V, (3:ℕ) = 3*(Nat.card V)^2 := by
    simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, Fintype.card_prod, Nat.card_eq_fintype_card, sq]; ring
  rw [← h3, num_eq_sum]
  simp only [highMass, tail, mass, above, ho, sum_filter, ← sum_add_distrib]
  apply sum_le_sum; intro p _
  by_cases hn : p.1 ≠ p.2
  · rw [if_pos hn, if_pos hn]; simp only [and_iff_right hn]
    split_ifs <;> omega
  · simp [hn]

end Erdos713Partial.Prism.PBD
