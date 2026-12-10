import Submission.BlocksSpill
import Submission.BlocksOrient

/-! Peel a ceiling-half of a maximizing block, then discard tails with high external degree. -/

namespace EG.ScoreBlocks

open Finset

private theorem peel {E : Edges} {W P : Finset ℕ} {d : ℕ}
    (hloop : ∀ x : ℕ, s(x,x) ∉ E) (b : Best E W P d) (S : Finset ℕ) :
    S ⊆ P → ∃ C ⊆ S, ∃ A, Orients A E C ∧ S.card ≤ C.card + P.card / 2 ∧
      ∀ x ∈ C, (outN A x).card ≤ 4*d := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hSP
    by_cases stop : S.card ≤ P.card / 2
    · exact ⟨∅, empty_subset _, ∅, independent_orient (by simp), by simpa using stop, by simp⟩
    · have hS : S.Nonempty := card_pos.mp (by omega)
      obtain ⟨x, hx, hsmall⟩ := exists_peel_vertex b hSP hS (by omega)
      obtain ⟨C, hCe, A, oa, hc, hload⟩ := ih (S.erase x) (erase_ssubset hx) ((erase_subset x S).trans hSP)
      have hCS : C ⊆ S := hCe.trans (erase_subset x S)
      have ox : Orients ∅ E {x} := independent_orient (by simpa using hloop x)
      have dj : Disjoint {x} C := disjoint_singleton_left.mpr fun h => notMem_erase x S (hCe h)
      obtain ⟨M, om, hhead, htail⟩ := join_orient ox oa dj
      refine ⟨{x} ∪ C, union_subset (singleton_subset_iff.mpr hx) hCS, M, om, ?_, ?_⟩
      · rw [card_union_of_disjoint dj, card_singleton]
        rw [card_erase_of_mem hx] at hc
        omega
      · intro y hy
        rcases mem_union.mp hy with hy | hy
        · have heq : y = x := mem_singleton.mp hy
          subst y
          have hm : (outN M x).card ≤ (nbr E C x).card := by simpa [outN] using hhead x (mem_singleton_self x)
          exact (hm.trans (card_le_card (nbr_mono hCS x))).trans hsmall
        · exact (htail y hy).trans (hload y hy)

/-- The pointwise block consequence: keep at least a quarter of this block,
with at most `8*d` outgoing edges even if *all* external neighbors are later tails/heads. -/
theorem select_block {E : Edges} {W P : Finset ℕ} {d : ℕ}
    (hloop : ∀ x : ℕ, s(x,x) ∉ E) (b : Best E W P d) :
    ∃ U ⊆ P, ∃ A, Orients A E U ∧ P.card ≤ 4 * U.card ∧
      ∀ x ∈ U, (outN A x).card + (nbr E (W \ P) x).card ≤ 8*d := by
  obtain ⟨C, hCP, A, oa, hc, hload⟩ := peel hloop b P Subset.rfl
  let B := bad E W P d
  let U := C \ B
  have hUC : U ⊆ C := sdiff_subset
  obtain ⟨M, om, hm⟩ := restrict_orient oa hUC
  refine ⟨U, hUC.trans hCP, M, om, ?_, ?_⟩
  · have hbad : 4 * B.card ≤ P.card := card_bad b
    have hdiff : C.card ≤ U.card + B.card := card_le_card_sdiff_add_card
    omega
  · intro x hx
    have h₁ := (hm x).trans (hload x (hUC hx))
    have h₂ : (nbr E (W \ P) x).card ≤ 4*d := by
      exact le_of_not_gt fun hg => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hCP (hUC hx), hg⟩)
    omega

end EG.ScoreBlocks
