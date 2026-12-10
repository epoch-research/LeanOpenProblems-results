import Submission.Parabola

/-! Optional parabola-graph indicators in the grid calculation, with the exact
local factors for a pair of active, one-sided, or unrestricted coordinates. -/
namespace Erdos66.RawMean
open Finset

section Chart
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Raw support indicator for a coordinate: the whole square when inactive. -/
def graph (a : Option K) (z : K × K) : ℝ :=
  match a with
  | none => 1
  | some u => if z.2 = z.1^2/u then 1 else 0

theorem graph_sum (u : K) : (∑ z : K × K, graph (some u) z) = Fintype.card K := by
  rw [Fintype.sum_prod_type]; simp [graph]

theorem chart_both (u v : K) (a : K × K) :
    (∑ z, graph (some u) z * graph (some v) (a-z)) = ↑(Construction.parabCount u v a.1 a.2) := by
  rw [Fintype.sum_prod_type]
  change (∑ x : K, ∑ y : K, (if y = x^2/u then (1:ℝ) else 0) * (if a.2 - y = (a.1-x)^2/v then 1 else 0)) = _
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  simp only [Construction.parabCount, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply sum_congr rfl; intro x _
  congr 1; apply propext; constructor <;> intro h <;> linear_combination -h

theorem chart_pair (u v : Option K) (a : K × K) : (∑ z, graph u z * graph v (a-z)) =
    match u,v with
    | some s,some t => (Construction.parabCount s t a.1 a.2 : ℝ)
    | some _, none | none, some _ => Fintype.card K
    | none,none => (Fintype.card K : ℝ)^2 := by
  cases u with
  | none => cases v with
    | none => simp [graph, Fintype.card_prod, sq]
    | some t =>
      simpa only [graph, one_mul] using (show ∑ z, graph (some t) (a-z) = _ from ((Equiv.subLeft a).sum_comp (graph (some t))).trans (graph_sum t))
  | some s => cases v with
    | none => simpa only [graph, mul_one] using graph_sum s
    | some t => exact chart_both s t a

end Chart
end Erdos66.RawMean
