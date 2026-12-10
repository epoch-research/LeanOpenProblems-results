import Submission.TagProbSlots
import Submission.TagFineDefs

/-! Simultaneous sparse edits and preservation tests, even on an infinite key type. -/

namespace Erdos138.TagFine

open Finset Erdos138.TagProb

/-- All requested local match and global flip bounds hold for one table.
Only finitely many keys are used. The extra `none` key lets us use a total
encoding even if no slot is selected in any test. -/
theorem jointTable : JointTable := by
  classical
  intro A I J R hR L G ss tt u hL hG hsum
  let K : Finset A := (ss.biUnion fun i => (L i).s.image (L i).key) ∪
    (tt.biUnion fun j => (G j).s.image (G j).key)
  let code (a : A) : Option (↥K) := if ha : a ∈ K then some ⟨a, ha⟩ else none
  have hinj : Set.InjOn code (K : Set A) := by
    intro a ha b hb hab
    simpa only [code, dif_pos (show a ∈ K from ha), dif_pos (show b ∈ K from hb),
      Option.some.injEq, Subtype.mk.injEq] using hab
  have locK (i) (hi : i ∈ ss) (l) (hl : l ∈ (L i).s) : (L i).key l ∈ K :=
    mem_union_left _ (mem_biUnion.mpr ⟨i, hi, mem_image_of_mem _ hl⟩)
  have globK (j) (hj : j ∈ tt) (l) (hl : l ∈ (G j).s) : (G j).key l ∈ K :=
    mem_union_right _ (mem_biUnion.mpr ⟨j, hj, mem_image_of_mem _ hl⟩)
  have two (t : Test A) (ht : t.two) (hK : ∀ i ∈ t.s, t.key i ∈ K) :
      ∀ b ∈ t.s.image (fun i => code (t.key i)),
        (t.s.filter (fun i => code (t.key i) = b)).card ≤ 2 := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
    apply le_trans (card_le_card ?_) (ht (t.key i))
    intro j hj
    obtain ⟨hjs, he⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hjs, hinj (hK j hjs) (hK i hi) he⟩
  let out (σ : Option (↥K) → Fin R) (a : A) := decide ((σ (code a)).val = 0)
  let bad : I ⊕ J → (Option (↥K) → Fin R) → Prop := Sum.elim
    (fun i σ => ((L i).matches (out σ) : ℝ) < ((L i).s.card : ℝ) / (8*R))
    (fun j σ => u ≤ ((G j).flips (out σ) : ℝ))
  have pl (i) (hi : i ∈ ss) : Pr R (bad (.inl i)) ≤
      Real.exp (-((L i).s.card : ℝ) / (8*R)) := by
    exact pr_few_matching_slots hR (L i).s (fun l => code ((L i).key l))
      (two (L i) (hL i hi) (locK i hi)) (L i).flag
  have pg (j) (hj : j ∈ tt) : Pr R (bad (.inr j)) ≤
      (2 : ℝ) ^ (G j).s.card / (R : ℝ) ^ (u/2) := by
    simpa only [bad, Sum.elim_inr, Test.flips, out, decide_eq_true_eq] using
      pr_many_flipped_slots hR (G j).s (fun l => code ((G j).key l))
        (two (G j) (hG j hj) (globK j hj)) u
  have hs : ∑ z ∈ ss.disjSum tt, Pr R (bad z) < 1 := by
    rw [sum_disjSum]
    exact lt_of_le_of_lt (add_le_add (sum_le_sum pl) (sum_le_sum pg)) hsum
  obtain ⟨σ, hσ⟩ := exists_avoid hR (ss.disjSum tt) bad hs
  exact ⟨out σ, fun i hi => not_lt.mp (hσ (.inl i) (inl_mem_disjSum.mpr hi)),
    fun j hj => not_le.mp (hσ (.inr j) (inr_mem_disjSum.mpr hj))⟩

end Erdos138.TagFine
