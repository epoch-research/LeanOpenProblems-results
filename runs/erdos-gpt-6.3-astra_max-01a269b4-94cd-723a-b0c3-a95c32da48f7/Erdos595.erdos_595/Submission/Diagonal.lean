import Mathlib.SetTheory.Cardinal.Order

/-!
A diagonal selection lemma. A block is indexed by a function `D → L`. Specifying its value
at one coordinate selects a slice of blocks. For any admissible assignments of labels and
patterns we can list assignments so that, at a suitable coordinate, every admissible
assignment agrees with one from the list on some block in its slice.
-/

namespace Erdos595

/-- Make a sequence of choices, each of which can depend on all preceding choices. -/
theorem earlierChoice {I : Type} [LinearOrder I] [WellFoundedLT I] {T : I → Type}
    (P : ∀ i, (∀ j, j < i → T j) → T i → Prop)
    (step : ∀ i g, ∃ t, P i g t) :
    ∃ f : ∀ i, T i, ∀ i, P i (fun j _ => f j) (f i) := by
  let F : ∀ i, (∀ j, j < i → T j) → T i := fun i g => Classical.choose (step i g)
  refine ⟨wellFounded_lt.fix F, fun i => ?_⟩
  have e := wellFounded_lt.fix_eq F i
  exact e.symm ▸ (Classical.choose_spec (step i (fun j _ => wellFounded_lt.fix F j)))

/-- If there are more coordinates than possible patterns at one block, we can select
one admissible assignment per coordinate so that at some coordinate, the list provides
a match for every admissible assignment. -/
theorem diagonal_list {D L A B : Type} (large : ∀ f : D → B, ¬ Function.Injective f)
    (ok : D → A → Prop) (possible : ∀ d, ∃ a, ok d a)
    (label : A → L) (pattern : A → (D → L) → B) :
    ∃ (book : D → A) (_ : ∀ d, ok d (book d)) (pivot : D),
      ∀ a, ok pivot a → ∃ (i : D → L) (e : D),
        i pivot = label a ∧ pattern a i = pattern (book e) i := by
  classical
  obtain ⟨ord, wf⟩ := exists_wellFoundedLT D
  let novel (d : D) (g : ∀ e, e < d → A) (a : A) :=
    ∀ (i : D → L) (e : D) (he : e < d), i d = label a → pattern a i ≠ pattern (g e he) i
  -- Choose something not yet matched whenever this is possible.
  have step (d : D) (g : ∀ e, e < d → A) : ∃ a,
      ok d a ∧ ((∃ b, ok d b ∧ novel d g b) → novel d g a) := by
    by_cases h : ∃ b, ok d b ∧ novel d g b
    · obtain ⟨b, hb, hn⟩ := h
      exact ⟨b, hb, fun _ => hn⟩
    · obtain ⟨b, hb⟩ := possible d
      exact ⟨b, hb, fun e => (h e).elim⟩
  obtain ⟨book, hs⟩ := earlierChoice (T := fun _ : D => A) _ step
  -- There is a single block belonging to all the chosen slices.
  let joint := fun d => label (book d)
  have repeat_pattern : ∃ d e, e < d ∧ pattern (book d) joint = pattern (book e) joint := by
    by_contra h
    apply large (fun d => pattern (book d) joint)
    intro d e hde
    rcases lt_trichotomy d e with hlt | heq | hgt
    · exact (h ⟨e, d, hlt, hde.symm⟩).elim
    · exact heq
    · exact (h ⟨d, e, hgt, hde⟩).elim
  obtain ⟨d, e, he, hmatch⟩ := repeat_pattern
  refine ⟨book, fun d => (hs d).1, d, fun a ha => ?_⟩
  by_contra h
  have hn : novel d (fun j _ => book j) a := fun i j _ hi heq => h ⟨i, j, hi, heq⟩
  exact (hs d).2 ⟨a, ha, hn⟩ joint e he rfl hmatch

variable {R : Type} [LinearOrder R]

/-- Each block has a place for every entry in every preceding row's list. -/
abbrev Slot (D : R → Type) (r : R) := Σ s : {s // s < r}, D s.val

/-- Choose all the lengths of the lists up front by well-founded recursion. -/
theorem exists_lengths (R : Type) [LinearOrder R] [WellFoundedLT R] :
    ∃ D : R → Type, ∀ r (f : D r → Slot D r → Option ℕ), ¬ Function.Injective f := by
  let F : ∀ r : R, (∀ s, s < r → Type) → Type := fun r g =>
    Set ((Σ s : {s // s < r}, g s.val s.property) → Option ℕ)
  let D : R → Type := wellFounded_lt.fix F
  refine ⟨D, fun r => ?_⟩
  have hd : D r = Set (Slot D r → Option ℕ) := wellFounded_lt.fix_eq F r
  rw [hd]
  exact fun f => Function.cantor_injective f

end Erdos595
