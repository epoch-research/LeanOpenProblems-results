import Submission.Core
import Submission.BlocksPeel

/-! Score-block preparation of a pointwise-budgeted orientation with disjoint supply blocks. -/

namespace EG
namespace ScoreBlocks

open Finset

private theorem independent_prepared {W : Finset ℕ} {E : Edges}
    (h : ∀ x ∈ W, ∀ y ∈ W, s(x,y) ∉ E) : Nonempty (Prepared W E) := by
  exact ⟨{
    T := W
    d := fun _ => 0
    opts := fun _ => ∅
    A := ∅
    sub := Subset.rfl
    ori := independent_orient h
    supply := by simp
    large := by omega
    avail := by simp
    load := by simp [outN] }⟩

/-- Prepend a block to an already prepared remainder. All vertices of `P` get
its degree `d`, including vertices not chosen as targets: they may be on a list. -/
private theorem prepend {W P : Finset ℕ} {E : Edges} {d : ℕ} (hloop : ∀ x : ℕ, s(x,x) ∉ E)
    (b : Best E W P d) (q : Prepared (W \ P) E) : Nonempty (Prepared W E) := by
  classical
  obtain ⟨U, hUP, A, ori, hlarge, budget⟩ := select_block hloop b
  have dj : Disjoint U q.T := Disjoint.mono hUP q.sub Finset.disjoint_sdiff
  obtain ⟨M, om, loadU, loadQ⟩ := join_orient ori q.ori dj
  have lists (x : ℕ) (hx : x ∈ P) : ∃ O ⊆ nbr E P x, O.card = d := exists_subset_card_eq (b.degree x hx)
  let D (x : ℕ) := if x ∈ P then d else q.d x
  let O (x : ℕ) := if hx : x ∈ P then (lists x hx).choose else q.opts x
  exact ⟨{
    T := U ∪ q.T
    d := D
    opts := O
    A := M
    sub := union_subset (hUP.trans b.sub) (q.sub.trans sdiff_subset)
    ori := om
    supply := by
      intro x hx y hy
      rcases mem_union.mp hx with hx | hx
      · have hp := hUP hx
        simp only [O, dif_pos hp] at hy
        obtain ⟨hyp, he⟩ := mem_nbr.mp ((lists x hp).choose_spec.1 hy)
        exact ⟨b.sub hyp, he, by simp only [D, if_pos hyp, if_pos hp]⟩
      · have hp := (mem_sdiff.mp (q.sub hx)).2
        simp only [O, dif_neg hp] at hy
        obtain ⟨hyr, he, hd⟩ := q.supply x hx y hy
        obtain ⟨hyw, hyp⟩ := mem_sdiff.mp hyr
        exact ⟨hyw, he, by simpa only [D, if_neg hyp, if_neg hp] using hd⟩
    large := by
      rw [card_union_of_disjoint dj]
      have := card_sdiff_add_card_eq_card b.sub
      have := q.large
      omega
    avail := by
      intro x hx
      rcases mem_union.mp hx with hx | hx
      · have hp := hUP hx
        simpa only [O, D, dif_pos hp, if_pos hp] using (lists x hp).choose_spec.2
      · have hp := (mem_sdiff.mp (q.sub hx)).2
        simpa only [O, D, dif_neg hp, if_neg hp] using q.avail x hx
    load := by
      intro x hx
      rcases mem_union.mp hx with hx | hx
      · have hm := card_le_card (nbr_mono (E := E) q.sub x)
        have h := ((loadU x hx).trans (Nat.add_le_add_left hm _)).trans (budget x hx)
        simp only [D, if_pos (hUP hx)]
        omega
      · have hp := (mem_sdiff.mp (q.sub hx)).2
        simpa only [D, if_neg hp] using (loadQ x hx).trans (q.load x hx) }⟩

/-- Keep `E` fixed during recursion; only the set of unassigned vertices shrinks. -/
private theorem prepare_on {E : Edges} (W : Finset ℕ) (hloop : ∀ x : ℕ, s(x,x) ∉ E) :
    Nonempty (Prepared W E) := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases he : ∃ x ∈ W, ∃ y ∈ W, s(x,y) ∈ E
    · obtain ⟨P, d, b⟩ := exists_best he
      obtain ⟨q⟩ := ih (W \ P) (sdiff_ssubset b.sub b.ne)
      exact prepend hloop b q
    · exact independent_prepared fun x hx y hy hxy => he ⟨x, hx, y, hy, hxy⟩

end ScoreBlocks

/-- A loopless finite graph admits a large pointwise-budgeted set of tails with
same-degree supply lists. -/
theorem prepare {V : Finset ℕ} {E : Edges} (ho : On E V) : Nonempty (Prepared V E) :=
  ScoreBlocks.prepare_on V fun x h => (ho x x h).2.2 rfl

end EG
