import Submission.Erdos548BipartiteGeneral

/-! A rational local-surplus identity used to search for degree-rich roots.
The host sets may overlap.  This is an auxiliary lemma, not Erdős--Sós. -/
open Finset SimpleGraph Erdos548BipartiteGeneral
open scoped Classical BigOperators
namespace Erdos548StarRichRoot
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false

/-- Average A-degree exceeding R forces some B-vertex b to have strictly
positive reciprocal-degree surplus among its A-neighbors.  No disjointness
or graph density hypothesis is needed. -/
theorem exists_positive_neighbor_surplus {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (A B : Finset W) (R : ℕ)
    (hdense : R*A.card < cross G A B) :
    ∃ b ∈ B, 0 < ∑ a ∈ A.filter (G.Adj b),
      (1 - (R : ℚ) / ((B.filter (G.Adj a)).card : ℚ)) := by
  classical
  let d : W → ℕ := fun a => (B.filter (G.Adj a)).card
  let w : W → ℚ := fun a => 1 - (R : ℚ)/(d a : ℚ)
  have hsum : (∑ b ∈ B, ∑ a ∈ A.filter (G.Adj b), w a) =
      ∑ a ∈ A, (d a : ℚ)*w a := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    have heq : (∑ b ∈ B, if G.Adj b a then w a else 0) =
        ∑ b ∈ B.filter (G.Adj a), w a := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b hb
      by_cases h : G.Adj b a
      · simp [h,h.symm]
      · have h' : ¬ G.Adj a b := fun hh => h hh.symm
        simp [h,h']
    rw [heq]
    simp [d]
  have hlower (a : W) : (d a : ℚ)-(R : ℚ) ≤ (d a : ℚ)*w a := by
    by_cases hd : d a = 0
    · simp [w,hd]
    · have hdq : (d a : ℚ) ≠ 0 := by exact_mod_cast hd
      have heq : (d a : ℚ)*w a = (d a : ℚ)-(R : ℚ) := by
        dsimp [w]
        field_simp
      rw [heq]
  have hsumlow := Finset.sum_le_sum (s := A) (fun a _ => hlower a)
  have hsimpl : (∑ a ∈ A, ((d a : ℚ)-(R : ℚ))) =
      (cross G A B : ℚ) - (R : ℚ)*(A.card : ℚ) := by
    simp [Finset.sum_sub_distrib,cross,d,mul_comm]
  rw [hsimpl,← hsum] at hsumlow
  have hdense' : (R : ℚ)*(A.card : ℚ) < (cross G A B : ℚ) := by exact_mod_cast hdense
  have hpos : 0 < ∑ b ∈ B, ∑ a ∈ A.filter (G.Adj b), w a := by linarith
  by_contra hn
  push Not at hn
  have hnonpos : (∑ b ∈ B, ∑ a ∈ A.filter (G.Adj b), w a) ≤ 0 := by
    apply Finset.sum_nonpos
    intro b hb
    exact hn b hb
  linarith

#print axioms exists_positive_neighbor_surplus
end Erdos548StarRichRoot
