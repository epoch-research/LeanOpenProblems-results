import Submission.Erdos548DegreeFlowReduction

/-! Uniform-integer discharging from local excess inequalities to degree
flow. This generic lemma does not assert its hypotheses for arbitrary trees. -/
open Finset SimpleGraph Erdos548DegreeFlowReduction
open scoped Classical BigOperators
namespace Erdos548UniformDischarge
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false

/-- If every vertex has at most `w` high neighbors and each high vertex's
`w`-fold excess is covered by the sum of adjacent deficits, then all-set
degree flow holds. -/
theorem uniform_discharge_degree_flow {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r w : ℕ) (hw : 0 < w)
    (hdegree : ∀ y, ((highSet G r).filter (G.Adj y)).card ≤ w)
    (hlocal : ∀ x, r < G.degree x →
      w * (G.degree x - r) ≤ ∑ y ∈ G.neighborFinset x, (r - G.degree y)) :
    DegreeFlow G r := by
  classical
  intro X hX
  let L := lowNbr G r X
  have hxhigh (x : V) (hx : x ∈ X) : r < G.degree x := by
    have hh := hX hx
    simpa [highSet] using hh
  have hlocalSum : w * (∑ x ∈ X, (G.degree x - r)) ≤
      ∑ x ∈ X, ∑ y ∈ G.neighborFinset x, (r - G.degree y) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    exact hlocal x (hxhigh x hx)
  have hneighborSum (x : V) (hx : x ∈ X) :
      (∑ y ∈ G.neighborFinset x, (r - G.degree y)) =
        ∑ y ∈ L, if G.Adj x y then (r - G.degree y) else 0 := by
    rw [← Finset.sum_filter]
    symm
    apply Finset.sum_subset
    · intro y hy
      exact (G.mem_neighborFinset x y).mpr (Finset.mem_filter.mp hy).2
    · intro y hy hynot
      have hadj : G.Adj x y := (G.mem_neighborFinset x y).mp hy
      have hnL : y ∉ L := by
        intro hyL
        exact hynot (Finset.mem_filter.mpr ⟨hyL,hadj⟩)
      have hnlow : ¬ G.degree y < r := by
        intro hlow
        apply hnL
        dsimp [L,lowNbr]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ y,hlow,x,hx,hadj⟩
      exact Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hnlow)
  have hdouble : (∑ x ∈ X, ∑ y ∈ G.neighborFinset x, (r - G.degree y)) =
      ∑ y ∈ L, (r - G.degree y) * (X.filter (G.Adj y)).card := by
    calc
      (∑ x ∈ X, ∑ y ∈ G.neighborFinset x, (r - G.degree y)) =
          ∑ x ∈ X, ∑ y ∈ L, if G.Adj x y then (r - G.degree y) else 0 := by
        apply Finset.sum_congr rfl
        exact hneighborSum
      _ = ∑ y ∈ L, ∑ x ∈ X, if G.Adj y x then (r - G.degree y) else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro y hy
        apply Finset.sum_congr rfl
        intro x hx
        by_cases hh : G.Adj x y
        · simp [hh,hh.symm]
        · have hr : ¬ G.Adj y x := fun h => hh h.symm
          simp [hh,hr]
      _ = ∑ y ∈ L, (r - G.degree y) * (X.filter (G.Adj y)).card := by
        apply Finset.sum_congr rfl
        intro y hy
        rw [← Finset.sum_filter]
        simp [Nat.mul_comm]
  have hcap : (∑ y ∈ L, (r - G.degree y) * (X.filter (G.Adj y)).card) ≤
      w * (∑ y ∈ L, (r - G.degree y)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y hy
    have hsub : X.filter (G.Adj y) ⊆ (highSet G r).filter (G.Adj y) := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨hX (Finset.mem_filter.mp hx).1,
        (Finset.mem_filter.mp hx).2⟩
    have hc := (Finset.card_le_card hsub).trans (hdegree y)
    calc
      (r - G.degree y) * (X.filter (G.Adj y)).card ≤ (r - G.degree y) * w :=
        Nat.mul_le_mul_left _ hc
      _ = w * (r - G.degree y) := Nat.mul_comm _ _
  apply Nat.le_of_mul_le_mul_left _ hw
  exact hlocalSum.trans (hdouble ▸ hcap)

#print axioms uniform_discharge_degree_flow
end Erdos548UniformDischarge
