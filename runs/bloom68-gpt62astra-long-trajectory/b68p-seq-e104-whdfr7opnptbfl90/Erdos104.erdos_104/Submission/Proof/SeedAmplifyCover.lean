import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! An additive-cost greedy partial transversal. Rows are counted with
multiplicity (by their labels), not merged when their ticket lists agree. -/
namespace SeedAmplify
noncomputable section
open Finset
open scoped Classical
variable {α β : Type*}

private theorem greedy (U : Finset β) (r : α → β → Prop) (P : Finset α) {q g : ℝ}
    (hg : 0 < g) (step : ∀ Q ⊆ P, q < (Q.card : ℝ) → ∃ b ∈ U, g ≤ ((Q.bipartiteBelow r b).card : ℝ)) :
    ∃ A ⊆ U, ∃ E ⊆ P, (A.card : ℝ)*g ≤ P.card ∧ (P.card : ℝ) ≤ E.card + q ∧
      ∀ p ∈ E, ∃ b ∈ A, r p b := by
  by_cases h : (P.card : ℝ) ≤ q
  · exact ⟨∅,empty_subset _,∅,empty_subset _,by simp,by simpa using h,by simp⟩
  obtain ⟨b,hb,hb'⟩ := step P Subset.rfl (lt_of_not_ge h)
  let H := P.bipartiteBelow r b
  have hH : H ⊆ P := filter_subset ..
  have bpos : 0 < H.card := by exact_mod_cast hg.trans_le hb'
  have eq : (P \ H).card + H.card = P.card := card_sdiff_add_card_eq_card hH
  have lt : (P \ H).card < P.card := by omega
  obtain ⟨A,hA,E,hE,cost,miss,served⟩ := greedy U r (P \ H) hg
    (fun Q hQ => step Q (hQ.trans sdiff_subset))
  have dis : Disjoint E H := disjoint_left.mpr fun _ he => (mem_sdiff.mp (hE he)).2
  refine ⟨insert b A,insert_subset hb hA,E ∪ H,union_subset (hE.trans sdiff_subset) hH,?_,?_,?_⟩
  · have hh : ((insert b A).card : ℝ) ≤ A.card + 1 := by exact_mod_cast card_insert_le b A
    have eq' : ((P \ H).card : ℝ) + H.card = P.card := by exact_mod_cast eq
    change g ≤ (H.card : ℝ) at hb'
    linarith only [mul_le_mul_of_nonneg_right hh hg.le, cost,eq',hb']
  · rw [card_union_of_disjoint dis,Nat.cast_add]
    have eq' : ((P \ H).card : ℝ) + H.card = P.card := by exact_mod_cast eq
    linarith
  · intro p hp; rcases mem_union.mp hp with he | hh
    · obtain ⟨c,hc,hr⟩ := served p he; exact ⟨c,mem_insert_of_mem hc,hr⟩
    · exact ⟨b,mem_insert_self ..,(mem_filter.mp hh).2⟩
termination_by P.card

/-- Row density ρ and an absolute residual budget q cost at most |P|/(ρq)
columns. Positive row size also handles an empty universe without 0/0. -/
theorem cover (U : Finset β) (r : α → β → Prop) (P : Finset α) {q ρ : ℝ}
    (hq : 0 < q) (hρ : 0 < ρ)
    (rows : ∀ p ∈ P, (U.bipartiteAbove r p).Nonempty ∧ ρ*U.card ≤ ((U.bipartiteAbove r p).card : ℝ)) :
    ∃ A ⊆ U, ∃ E ⊆ P, (A.card : ℝ)*(ρ*q) ≤ P.card ∧ (P.card : ℝ) ≤ E.card + q ∧
      ∀ p ∈ E, ∃ b ∈ A, r p b := by
  apply greedy _ _ _ (mul_pos hρ hq)
  intro Q hs hQ
  have hQ' : 0 < Q.card := by exact_mod_cast hq.trans hQ
  obtain ⟨p,hp⟩ := card_pos.mp hQ'
  have hU := ((rows p (hs hp)).1).mono (show U.bipartiteAbove r p ⊆ U from filter_subset ..)
  by_contra! no
  have bad := card_nsmul_lt_card_nsmul_of_le_of_lt r hU (fun p hp => (rows p (hs hp)).2)
    (fun b hb => (no b hb).trans (mul_lt_mul_of_pos_left hQ hρ))
  simp only [nsmul_eq_mul] at bad
  linarith only [bad]

end
end SeedAmplify
