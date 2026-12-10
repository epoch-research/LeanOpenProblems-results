import Submission.EG.SpacingProb

/-! # A deterministic split of pivots from comparison vertices -/
namespace EG184.Spacing
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

def opposite (G : SimpleGraph V) (c : V → Bool) (u : V) :=
  (G.neighborFinset u).filter fun j => c j ≠ c u

/-- At a maximum cut, each row retains at least half its neighbors on the
opposite side, allowing its own side's positions to be resampled independently. -/
lemma exists_cut (G : SimpleGraph V) : ∃ c : V → Bool, ∀ u,
    (G.neighborFinset u).card ≤ 2 * (opposite G c u).card := by
  let w (c : V → Bool) (i j : V) : ℝ := flag (G.Adj i j ∧ c j = c i)
  let cost (c : V → Bool) := ∑ i, ∑ j, w c i j
  obtain ⟨c, _, hc⟩ := univ.exists_min_image cost univ_nonempty
  refine ⟨c, fun u => ?_⟩
  let c' := Function.update c u (!c u)
  let d (j : V) : ℝ := flag (G.Adj u j ∧ c j ≠ c u) - flag (G.Adj u j ∧ c j = c u)
  have hd (i j : V) : w c' i j - w c i j =
      (if i = u then d j else 0) + (if j = u then d i else 0) := by
    by_cases hi : i = u <;> by_cases hj : j = u
    · subst i; subst j; simp [w,d,flag]
    · subst i; by_cases h : G.Adj u j <;> cases h₁ : c u <;> cases h₂ : c j <;>
        simp [w,d,flag,c',hj,h,h₁,h₂]
    · subst j; by_cases h : G.Adj u i <;> cases h₁ : c u <;> cases h₂ : c i <;>
        simp [w,d,flag,c',hi,G.adj_comm i u,h,h₁,h₂]
    · simp [w,c',hi,hj]
  have hdiff : cost c' - cost c = 2 * ∑ j, d j := by
    simp only [cost, ← sum_sub_distrib, hd, sum_add_distrib, sum_ite_irrel, sum_ite_eq',
      mem_univ, if_true, sum_const_zero]; ring
  have hh := hc c' (mem_univ _)
  have hnn : 0 ≤ ∑ j, d j := by linarith
  simp only [d, sum_sub_distrib, sum_flag, sub_nonneg, Nat.cast_le] at hnn
  have he := (G.neighborFinset u).card_filter_add_card_filter_not (fun j => c j = c u)
  simp only [opposite, G.neighborFinset_eq_filter, filter_filter] at he ⊢
  rw [← he]
  rw [two_mul]
  apply Nat.add_le_add
  · convert hnn using 2 <;> ext i <;> simp
  · apply le_of_eq; congr 1

end
end EG184.Spacing
