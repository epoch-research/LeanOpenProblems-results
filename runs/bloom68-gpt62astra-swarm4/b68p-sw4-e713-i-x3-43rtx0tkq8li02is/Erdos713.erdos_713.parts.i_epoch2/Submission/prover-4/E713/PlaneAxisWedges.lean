import Submission.E713.PlaneDefs

/-! Counting ordered wedges with their diagonal included.  A missing join and an
actual wedge with distinct endpoints cannot be charged to the same ordered pair. -/
open Finset SimpleGraph
open scoped Classical BigOperators
namespace E713.Pencil
noncomputable section
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

namespace PlaneAxisDetail
private def edgeInd (a b : V) : ℕ := if G.Adj a b then 1 else 0
omit [Fintype V] in
private theorem edgeInd_symm (a b : V) : edgeInd G a b = edgeInd G b a := by
  simp only [edgeInd, G.adj_comm a b]
private theorem sum_edgeInd (a : V) : ∑ b, edgeInd G a b = G.degree a := by
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, card_filter]
  rfl
private def common (a b : V) := (univ.filter (fun w => G.Adj a w ∧ G.Adj b w)).card
private theorem common_sum (a b : V) :
    common G a b = ∑ w, edgeInd G a w * edgeInd G b w := by
  rw [common, card_filter]
  apply sum_congr rfl; intro w _
  by_cases ha : G.Adj a w <;> by_cases hb : G.Adj b w <;> simp [edgeInd, ha, hb]

private theorem sum_common : ∑ a, ∑ b, common G a b = ∑ w, (G.degree w)^2 := by
  simp_rw [common_sum G]
  calc
    _ = ∑ a, ∑ w, ∑ b, edgeInd G a w * edgeInd G b w := by
      apply sum_congr rfl; intro a _; rw [sum_comm]
    _ = ∑ w, ∑ a, ∑ b, edgeInd G a w * edgeInd G b w := sum_comm
    _ = _ := by
      apply sum_congr rfl; intro w _
      simp_rw [← mul_sum, edgeInd_symm G _ w, sum_edgeInd, ← sum_mul, sum_edgeInd, pow_two]

private theorem point_charge (hG : Linear G) (a b : V) :
    (if join G a b = none then 1 else 0) + common G a b ≤
      1 + (if b = a then G.degree a else 0) := by
  by_cases hab : b = a
  · subst b
    have hc : common G a a = G.degree a := by
      rw [common, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]; simp
    rw [if_pos rfl, hc]; split_ifs <;> omega
  · rw [if_neg hab]
    by_cases hj : join G a b = none
    · have no (w : V) : ¬(G.Adj a w ∧ G.Adj b w) := fun h => by
        rw [join_eq hG (Ne.symm hab) h.1 h.2] at hj; contradiction
      simp [hj, common, no]
    · simp only [if_neg hj, zero_add, add_zero]
      apply card_le_one.mpr
      intro u hu v hv
      exact hG (Ne.symm hab) (mem_filter.mp hu).2.1 (mem_filter.mp hu).2.2
        (mem_filter.mp hv).2.1 (mem_filter.mp hv).2.2

/-- Missing joins plus the squared degrees fit inside the ordered square, up to
one degree sum for the repeated endpoints. -/
theorem wedge_budget (hG : Linear G) :
    totalHoles G + ∑ w, (G.degree w)^2 ≤ Fintype.card V ^ 2 + ∑ w, G.degree w := by
  have h := sum_le_sum (s := univ) fun a _ => sum_le_sum (s := univ) fun b _ => point_charge G hG a b
  simpa only [totalHoles, holes, card_filter, sum_add_distrib, sum_common G, sum_const, card_univ, smul_eq_mul,
    mul_one, sum_ite_eq', mem_univ, if_true, ← pow_two] using h

/-- Combined nonnegative error; regularity and local join coverage can be
selected simultaneously by excluding just the large values of this score. -/
def score (d : ℝ) (x : V) : ℝ := ((G.degree x : ℝ) - d)^2 + holes G x

theorem score_nonneg (d : ℝ) (x : V) : 0 ≤ score G d x := by unfold score; positivity

theorem score_budget (hG : Linear G) (d : ℝ) (hd : d^2 = Fintype.card V) :
    ∑ x, score G d x ≤ 2*d^4 + ((∑ x, G.degree x : ℕ) : ℝ) - 2*d*(∑ x, G.degree x : ℕ) := by
  have h : (totalHoles G : ℝ) + ∑ x, (G.degree x : ℝ)^2 ≤ (Fintype.card V : ℝ)^2 + ∑ x, (G.degree x : ℝ) := by
    exact_mod_cast wedge_budget G hG
  have e (x : V) : score G d x = (G.degree x : ℝ)^2 - 2*d*(G.degree x) + d^2 + holes G x := by
    unfold score; ring
  simp_rw [e]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul,
    Nat.cast_sum, ← hd]
  unfold totalHoles at h
  push_cast at h
  rw [← hd] at h
  linarith only [h, show d^2*d^2 = d^4 by ring, show (d^2)^2 = d^4 by ring]

end PlaneAxisDetail
end
end E713.Pencil
