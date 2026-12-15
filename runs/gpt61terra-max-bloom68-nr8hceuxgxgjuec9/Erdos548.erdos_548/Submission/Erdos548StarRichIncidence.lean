import Submission.Erdos548StarRichRoot
import Submission.Erdos548StarRankGreedy

/-! Rich incidence roots for arbitrary branch-degree sequences. The host sets
may overlap. This is a partial incidence theorem, not unrestricted
Erdős--Sós. -/
open Finset SimpleGraph Erdos548BipartiteGeneral Erdos548StarRichRoot
open Erdos548StarMajorization Erdos548StarRank Erdos548StarRankGreedy
open scoped Classical BigOperators
namespace Erdos548StarRichIncidence
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false

/-- A reciprocal-degree counting argument supplies a vertex b and p distinct
A-neighbors whose B-degrees strictly exceed the corresponding tail sums of
any nonincreasing sequence r. The sets A and B may overlap. -/
theorem incidence_rich_branch_sequence {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (A B : Finset W)
    (p : ℕ) (r : ℕ → ℕ)
    (hsorted : ∀ i j, i ≤ j → j < p → r j ≤ r i)
    (hmin : ∀ b ∈ B, p ≤ (A.filter (G.Adj b)).card)
    (hdense : (branchPrefix r p)*A.card < cross G A B) :
    ∃ b ∈ B, ∃ f : Fin p → W, Function.Injective f ∧
      (∀ i, f i ∈ A ∧ G.Adj b (f i) ∧
        branchTail r p i.val < (B.filter (G.Adj (f i))).card) := by
  classical
  obtain ⟨b,hb,hpos⟩ := exists_positive_neighbor_surplus G A B (branchPrefix r p) hdense
  let S : Finset W := A.filter (G.Adj b)
  let d : W → ℕ := fun a => (B.filter (G.Adj a)).card
  have hS : p ≤ S.card := hmin b hb
  have hd : ∀ a ∈ S, 0 < d a := by
    intro a ha
    have hadj : G.Adj a b := (Finset.mem_filter.mp ha).2.symm
    have hh : b ∈ B.filter (G.Adj a) := Finset.mem_filter.mpr ⟨hb,hadj⟩
    exact Finset.card_pos.mpr ⟨b,hh⟩
  have hpos' : 0 < ∑ a ∈ S, (1-(branchPrefix r p : ℚ)/(d a : ℚ)) := by
    simpa [S,d] using hpos
  have hrank := positive_surplus_forces_rank S d p r hS hd hsorted hpos'
  obtain ⟨f,hf,hfinj⟩ := ordered_rank_selection S d p (branchTail r p) b hrank
  let F : Fin p → W := fun i => f i.val
  have hF : Function.Injective F := by
    intro i j he
    apply Fin.ext
    exact hfinj i.val j.val i.isLt j.isLt he
  refine ⟨b,hb,F,hF,?_⟩
  intro i
  have hh := hf i.val i.isLt
  have hi := Finset.mem_filter.mp hh.1
  exact ⟨hi.1,hi.2,hh.2⟩

#print axioms incidence_rich_branch_sequence
end Erdos548StarRichIncidence
