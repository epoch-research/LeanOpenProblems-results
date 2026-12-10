import Submission.BlocksBasic
import Submission.BlocksSqrt

/-! A maximizing block spills at most `d * |P|` edges into the remaining graph. -/

namespace EG.ScoreBlocks

open Finset

private def level (E : Edges) (P R : Finset ℕ) (t : ℕ) : Finset ℕ :=
  R.filter fun y => t ≤ (nbr E P y).card

private theorem level_score {E : Edges} {W P : Finset ℕ} {d : ℕ} (b : Best E W P d)
    {t : ℕ} (ht : t ≤ d) :
    t * (P.card + (level E P (W \ P) t).card)^2 ≤ d * P.card^2 := by
  let L := level E P (W \ P) t
  have hL : L ⊆ W \ P := filter_subset _ _
  have hdj : Disjoint P L := Finset.disjoint_sdiff.mono_right hL
  change t * (P.card + L.card)^2 ≤ _
  rw [← card_union_of_disjoint hdj]
  apply b.bound (P ∪ L) (union_subset b.sub (hL.trans sdiff_subset)) t
  intro y hy
  have hmono := card_le_card (nbr_mono (E := E) (subset_union_left (s₂ := L) : P ⊆ P ∪ L) y)
  rcases mem_union.mp hy with hy | hy
  · exact (ht.trans (b.degree _ hy)).trans hmono
  · exact (mem_filter.mp hy).2.trans hmono

private theorem outside_lt {E : Edges} {W P : Finset ℕ} {d : ℕ} (b : Best E W P d)
    {y : ℕ} (hy : y ∈ W \ P) : (nbr E P y).card < d := by
  have h := le_of_mul_le_mul_left (level_score b (le_refl d)) b.pos
  have hs := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) h
  have hz : (level E P (W \ P) d).card = 0 := by omega
  refine lt_of_not_ge fun hn => ?_
  have hy' : y ∈ level E P (W \ P) d := mem_filter.mpr ⟨hy, hn⟩
  exact (Finset.card_pos.mpr ⟨y, hy'⟩).ne' hz

/-- The sharp spill estimate, by double counting incidences and then degree levels. -/
theorem spill {E : Edges} {W P : Finset ℕ} {d : ℕ} (b : Best E W P d) :
    ∑ x ∈ P, (nbr E (W \ P) x).card ≤ d * P.card := by
  let R := W \ P
  let g (y : ℕ) := (nbr E P y).card
  have counts (y : ℕ) (hy : y ∈ R) : ((range d).filter fun i => i+1 ≤ g y) = range (g y) := by
    ext i
    simp only [mem_filter, mem_range]
    have hg : g y < d := outside_lt b hy
    omega
  calc
    ∑ x ∈ P, (nbr E R x).card = ∑ y ∈ R, (P.filter fun x => s(x,y) ∈ E).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun x y : ℕ => s(x,y) ∈ E)
    _ = ∑ y ∈ R, g y := by
      refine sum_congr rfl fun y _ => congrArg Finset.card ?_
      ext x
      simp only [mem_filter, mem_nbr, Sym2.eq_swap (a := x) (b := y)]
    _ = ∑ y ∈ R, ((range d).bipartiteAbove (fun y i => i+1 ≤ g y) y).card := by
      refine sum_congr rfl fun y hy => ?_
      simp only [Finset.bipartiteAbove, counts y hy, card_range]
    _ = ∑ i ∈ range d, (level E P R (i+1)).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun y i => i+1 ≤ g y)
    _ ≤ d * P.card := sum_levels_le _ (fun i hi => level_score b (by omega : i+1 ≤ d))

/-- Vertices of the block which cannot be used as tails of cross-block edges. -/
def bad (E : Edges) (W P : Finset ℕ) (d : ℕ) : Finset ℕ :=
  P.filter fun x => 4*d < (nbr E (W \ P) x).card

theorem card_bad {E : Edges} {W P : Finset ℕ} {d : ℕ} (b : Best E W P d) :
    4 * (bad E W P d).card ≤ P.card := by
  let B := bad E W P d
  have hB : B ⊆ P := filter_subset _ _
  apply le_of_mul_le_mul_left (a := d) _ b.pos
  calc
    d * (4 * B.card) = B.card • (4*d) := by simp; ring
    _ ≤ ∑ x ∈ B, (nbr E (W \ P) x).card := B.card_nsmul_le_sum _ _ fun x hx => (mem_filter.mp hx).2.le
    _ ≤ ∑ x ∈ P, (nbr E (W \ P) x).card := sum_le_sum_of_subset hB
    _ ≤ d * P.card := spill b

end EG.ScoreBlocks
