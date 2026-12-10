import Submission.Proof.RobustRate

/-! Deterministic row estimates for the sparse flag refit. An exceptional row is
controlled by the flags on the address set of just one majority guide color. -/
namespace Erdos138.Bootstrap
open Finset FiberTransfer Guide
universe u

/-- Full template. The full guide word and full label vector are both retained;
the outside mask makes the resulting bounds independent of the old seam filler. -/
abbrev FlagTemplate (k : ℕ) (X : Type u) := (Fin k → Bool) × (Fin k → Fin 2) × (Fin k → X)

def flagTemplate {X : Type u} (k a d : ℕ) (o : ℕ → Bool) (h : ℕ → Fin 2) (t : ℕ → X) :
    FlagTemplate k X :=
  (fun j ↦ o (a+j.val*d), fun j ↦ h (a+j.val*d), fun j ↦ t (a+j.val*d))

/-- Refit on the whole line: preserve `f` on the seam; off it, flip `h` according
to one common flag for each label. Addition by one on `Fin 2` is complementation. -/
def flagWord {X : Type u} (f h : ℕ → Fin 2) (o : ℕ → Bool) (t : ℕ → X) (F : X → Bool)
    (n : ℕ) : Fin 2 :=
  if o n = true then (if F (t n) = true then h n + 1 else h n) else f n

namespace FlagRows
variable {k : ℕ} {X : Type u} [DecidableEq X]

def slots (p : FlagTemplate k X) (b : Fin 2) :=
  univ.filter (fun j ↦ p.1 j = true ∧ p.2.1 j = b)

def signs (p : FlagTemplate k X) (b : Fin 2) := (slots p b).image p.2.2

/-- Each slot with a given outside-majority guide color costs at most two
visits per label. Hence the corresponding distinct-label set is large. -/
theorem majority (p : FlagTemplate k X)
    (ht : ∀ x, (univ.filter (fun j ↦ p.2.2 j = x)).card ≤ 2) :
    ∃ b : Fin 2, (univ.filter (fun j ↦ p.1 j = true)).card ≤ 4*(signs p b).card := by
  let O := univ.filter (fun j ↦ p.1 j = true)
  have e : O.card = (slots p 0).card + (slots p 1).card := by
    simpa only [Fin.sum_univ_two, O, filter_filter, slots] using
      (card_eq_sum_card_fiberwise (s := O) (t := (univ : Finset (Fin 2))) (f := p.2.1)
        (fun _ _ ↦ mem_univ _))
  obtain ⟨b, hb⟩ : ∃ b : Fin 2, O.card ≤ 2*(slots p b).card := by
    by_cases hc : (slots p 0).card ≤ (slots p 1).card
    · exact ⟨1, by omega⟩
    · exact ⟨0, by omega⟩
  have hh : (slots p b).card ≤ 2*(signs p b).card := card_le_mul_card_image _ _
    (fun x _ ↦ (card_le_card (filter_subset_filter _ (subset_univ _))).trans (ht x))
  exact ⟨b, by change O.card ≤ _; omega⟩

/-- Cover-count inequality used for transporting hits across deletions. -/
theorem card_cover {I : Type*} [DecidableEq I] {S U V : Finset I}
    (hh : ∀ j ∈ S, j ∈ U ∨ j ∈ V) : S.card ≤ U.card + V.card :=
  (card_le_card (fun j hj ↦ mem_union.mpr (hh j hj))).trans (card_union_le U V)

/-- Every flag of the appropriate value on the guide-`b` class contributes at
least one actual outside site of output color different from `c`. -/
theorem signs_contribute (a d : ℕ) (f h : ℕ → Fin 2) (o : ℕ → Bool) (t : ℕ → X)
    (F : X → Bool) (b c : Fin 2) :
    (((signs (flagTemplate k a d o h t) b).filter (fun x ↦ F x = decide (b=c))).card) ≤
      (univ.filter (fun j : Fin k ↦ flagWord f h o t F (a+j.val*d) ≠ c)).card := by
  classical
  rw [signs, filter_image]
  apply card_image_le.trans (card_le_card ?_)
  intro j hj
  obtain ⟨hj, hflag⟩ := mem_filter.mp hj
  obtain ⟨ho, hc⟩ := (mem_filter.mp hj).2
  change o (a+j.val*d) = true at ho
  change h (a+j.val*d) = b at hc
  change F (t (a+j.val*d)) = decide (b=c) at hflag
  apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩
  by_cases e : b=c
  · simp [flagWord, ho, hc, hflag, e]
  · simp [flagWord, ho, hc, hflag, e]

/-- Upper flags on distinct labels imply an upper bound on marked slots, with
exactly the two-hit loss (this also bounds marks on the outside). -/
theorem slots_marked_le (t : Fin k → X) (F : X → Bool)
    (ht : ∀ x, (univ.filter (fun j ↦ t j = x)).card ≤ 2) :
    (univ.filter (fun j ↦ F (t j) = true)).card ≤
      2*((univ.image t).filter (fun x ↦ F x = true)).card := by
  rw [filter_image]
  apply card_le_mul_card_image
  intro x _
  exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (ht x)

omit [DecidableEq X] in
/-- A nonexceptional dense row retains all of its outside witnesses except
possibly marked slots. -/
theorem rich_cover (a d : ℕ) (f h : ℕ → Fin 2) (o : ℕ → Bool) (t : ℕ → X)
    (F : X → Bool) (c : Fin 2) :
    (slots (flagTemplate k a d o h t) (c+1)).card ≤
      (univ.filter (fun j : Fin k ↦ flagWord f h o t F (a+j.val*d) ≠ c)).card +
      (univ.filter (fun j : Fin k ↦ F (t (a+j.val*d)) = true)).card := by
  apply card_cover
  intro j hj
  obtain ⟨ho, hh⟩ := (mem_filter.mp hj).2
  change o (a+j.val*d) = true at ho
  change h (a+j.val*d) = c+1 at hh
  by_cases e : F (t (a+j.val*d)) = true
  · exact Or.inr (mem_filter.mpr ⟨mem_univ _, e⟩)
  · exact Or.inl (mem_filter.mpr ⟨mem_univ _, by simp [flagWord, ho, hh, e]⟩)

omit [DecidableEq X] in
/-- On a sparse-outside row the old word loses at most the full outside size. -/
theorem seam_cover (a d : ℕ) (f h : ℕ → Fin 2) (o : ℕ → Bool) (t : ℕ → X)
    (F : X → Bool) (c : Fin 2) :
    (univ.filter (fun j : Fin k ↦ f (a+j.val*d) ≠ c)).card ≤
      (univ.filter (fun j : Fin k ↦ flagWord f h o t F (a+j.val*d) ≠ c)).card +
      (univ.filter (fun j : Fin k ↦ o (a+j.val*d) = true)).card := by
  apply card_cover
  intro j hj
  by_cases e : o (a+j.val*d) = true
  · exact Or.inr (mem_filter.mpr ⟨mem_univ _, e⟩)
  · exact Or.inl (mem_filter.mpr ⟨mem_univ _, by simpa [flagWord, e] using (mem_filter.mp hj).2⟩)

omit [DecidableEq X] in
/-- Global error costs at most all seam sites and all flagged sites, even if
some labels occur many times on the whole interval. -/
theorem err_cover (L : ℕ) (f h : ℕ → Fin 2) (o : ℕ → Bool) (t : ℕ → X) (F : X → Bool) :
    (err L (flagWord f h o t F) h).card ≤ ((Icc 1 L).filter (fun n ↦ o n = false)).card +
      ((Icc 1 L).filter (fun n ↦ F (t n) = true)).card := by
  apply card_cover
  intro n hn
  obtain ⟨hn, he⟩ := mem_filter.mp hn
  cases e : o n
  · exact Or.inl (mem_filter.mpr ⟨hn,e⟩)
  · right; apply mem_filter.mpr; refine ⟨hn, ?_⟩
    by_contra hF
    simp [flagWord, e, hF] at he

end FlagRows
end Erdos138.Bootstrap
