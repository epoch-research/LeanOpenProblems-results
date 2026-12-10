import Submission.E101.Bridge.DirectionOffsets
import Submission.E101.Bridge.DirectionRestriction

/-! # The finite direction-exit lemma, independent of codes or cameras -/
namespace E101.Bridge.Direction
open Finset Function Terminal.Sampler
open scoped Classical Pointwise
noncomputable section
variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A uniform reciprocal density. No dependence on the frozen fraction. -/
def lengthCost (k : ℕ) := let M := restrictionCost k; (2*M)*(2*M*(projectionCost M+1))

/-- Finite projection and private-length conclusion, on *nested subsets of
original rows*. `Q.image b - Q.image a` includes unassigned pairs. -/
theorem direction_exit (P : Finset ι) (a b d : ι → V) (H : Bearings P a b d) {α β : ℝ} (ha : α ≠ 0) (hb : β ≠ 0)
    {k n : ℕ} (hk : 0 < k) (mass : n*n ≤ k*P.card)
    (asz : (P.image a).card ≤ n) (bsz : (P.image b).card ≤ n) (dsz : (P.image d).card ≤ n)
    (csz : (P.image fun i => α • a i + β • b i).card ≤ n) (pair : (P : Set ι).InjOn fun i => (a i,b i)) :
    ∃ Q ⊆ P, n*n ≤ restrictionCost k*Q.card ∧ (Q.image b - Q.image a).card ≤ projectionCost (restrictionCost k)*n ∧
      ∃ S ⊆ Q, ∃ length : V → V, n*n ≤ lengthCost k*S.card ∧ ∀ p ∈ S, b p-a p = length (d p) := by
  let M := restrictionCost k
  have pos : 0 < M := by dsimp [M,restrictionCost]; omega
  by_cases hz : n = 0
  · subst n; exact ⟨∅,empty_subset _,by simp,by simp,∅,Subset.rfl,fun _ => 0,by simp,by simp⟩
  have hn := Nat.pos_of_ne_zero hz
  obtain ⟨Q,sub,den,left,right⟩ := restrict_one_sum P a b ha hb hk hn mass asz bsz csz pair
  have G := H.mono sub
  have qa := (card_le_card (image_subset_image (f := a) sub)).trans asz
  have qd := (card_le_card (image_subset_image (f := d) sub)).trans dsz
  have full : (Q.image b - Q.image a).card ≤ projectionCost M*n := by
    by_cases large : 4*M ≤ n
    · exact full_differences Q a b d G pos large den qa qd left right
    · -- Below the incidence threshold the full Cartesian bound already suffices.
      have qb := (card_le_card (image_subset_image (f := b) sub)).trans bsz
      have le : 2*M ≤ (2*M)*M^2 := Nat.le_mul_of_pos_right _ (Nat.pow_pos pos)
      have budget : n ≤ projectionCost M := by unfold projectionCost; dsimp only; omega
      exact card_sub_le.trans ((Nat.mul_le_mul qb qa).trans (Nat.mul_le_mul_right n budget))
  have used : Q.image (fun p => b p-a p) ⊆ Q.image b - Q.image a := by
    intro w hw; obtain ⟨p,hp,rfl⟩ := mem_image.mp hw; exact sub_mem_sub (mem_image_of_mem _ hp) (mem_image_of_mem _ hp)
  refine ⟨Q,sub,den,full,?_⟩
  exact private_values Q d (fun p => b p-a p) hn (Nat.zero_lt_succ (projectionCost M)) den
    (((card_le_card used).trans full).trans (Nat.mul_le_mul_right n (Nat.le_succ _)))
    (fun u => (G.fiber_cap u).trans qa) (fun _ h _ h' => G.key_of_diff h h')

end
end E101.Bridge.Direction
