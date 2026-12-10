import Submission.D713CompleteCount

/-! Simultaneous selection of full legal books, before any pages are discarded. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Pack.Complete
open SimpleGraph Finset Function
open scoped Classical
noncomputable section

abbrev Root := Gadget.BookID len
abbrev Tests := (Root × Bare) ⊕ (Root × Root × Role)

def permitted (r : Root) (w : Bare) : Prop := w = rt r ∨ ∃ j, r = .inr j ∧ w = other j

variable {V : Type} [Fintype V] {G : SimpleGraph V} {D : Deck G} {b : Bool} {θ : ℝ}

structure Selection (S : Site D b θ) where
  book : Root → Role → V
  mem : ∀ r, book r ∈ D.fiber b (S.v (rt r))
  old : ∀ r w, S.v w ∈ Set.range (book r) → permitted r w
  apart : ∀ r s, r ≠ s → ∀ i j, book r i ≠ book s j

/-- For book-book collisions the test is directed: it charges a name outside the
*target* reserve, at each role (including the spine) of the source. The two
directions together cost at most `2 * card Role * θ` for each distinct pair. -/
private def bad (S : Site D b θ) : Tests → (Root → Role → V) → Prop
  | .inl (r,w), g => ¬ permitted r w ∧ S.v w ∈ Set.range (g r)
  | .inr (r,s,i), g => r ≠ s ∧ g r i ∉ D.reserve b θ (S.v (rt s)) ∧ g r i ∈ Set.range (g s)

theorem select (S : Site D b θ) (hθ : 0 ≤ θ) (cost : (Fintype.card Tests : ℝ) * θ < 1) :
    Nonempty (Selection S) := by
  let F (r : Root) := D.fiber b (S.v (rt r))
  let R (r : Root) := D.reserve b θ (S.v (rt r))
  let box := Fintype.piFinset F
  have small (r : Root) (z : V) (hz : z ∉ R r) :
      (((F r).filter (fun f ↦ z ∈ Set.range f)).card : ℝ) ≤ θ * (F r).card :=
    le_of_not_gt fun gt ↦ hz (mem_filter.mpr ⟨mem_univ _, gt⟩)
  have bound (t : Tests) : ((box.filter (bad S t)).card : ℝ) ≤ θ * box.card := by
    rcases t with ⟨r,w⟩ | ⟨r,s,i⟩
    · apply one_test F r (fun f ↦ ¬ permitted r w ∧ S.v w ∈ Set.range f)
      by_cases ok : permitted r w
      · simpa [ok] using mul_nonneg hθ (Nat.cast_nonneg (α := ℝ) (F r).card)
      · simpa only [ok, not_false_eq_true, true_and] using
          small r (S.v w) (fun hit ↦ ok (S.avoid r w hit))
    · by_cases ne : r = s
      · rw [filter_false_of_mem (fun g _ (h : bad S (.inr (r,s,i)) g) ↦ h.1 ne), card_empty, Nat.cast_zero]
        exact mul_nonneg hθ (Nat.cast_nonneg _)
      apply two_test F ne (fun f g ↦ r ≠ s ∧ f i ∉ R s ∧ f i ∈ Set.range g)
      intro f _
      by_cases heavy : f i ∈ R s
      · simpa [heavy] using mul_nonneg hθ (Nat.cast_nonneg (α := ℝ) (F s).card)
      · apply le_trans _ (small s (f i) heavy)
        apply Nat.cast_le.mpr; apply card_le_card
        intro g hg; simp only [mem_filter] at hg ⊢
        exact ⟨hg.1,hg.2.2.2⟩
  obtain ⟨g,hg,good⟩ := miss_all box (Fintype.piFinset_nonempty.mpr S.live) (bad S) cost bound
  refine ⟨⟨g,Fintype.mem_piFinset.mp hg,?_,?_⟩⟩
  · intro r w hit; by_contra h
    exact good (.inl (r,w)) ⟨h,hit⟩
  · have charge {r s : Root} (ne : r ≠ s) (i : Role) (hit : g r i ∈ Set.range (g s)) :
        g r i ∈ R s := by
      by_contra h; exact good (.inr (r,s,i)) ⟨ne,h,hit⟩
    intro r s ne i j e
    have hr := charge ne.symm j ⟨i,e⟩
    have hs := charge ne i ⟨j,e.symm⟩
    exact Finset.disjoint_left.mp (S.sep r s ne) hr (e ▸ hs)

end
end D713.Pack.Complete
