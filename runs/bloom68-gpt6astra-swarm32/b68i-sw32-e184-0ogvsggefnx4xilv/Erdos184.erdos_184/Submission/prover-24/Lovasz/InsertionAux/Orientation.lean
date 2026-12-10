import Submission.Lovasz.Forest

/-! A finite augmenting argument for independently reversible branches. -/

namespace Lovasz.InsertionAux

open scoped BigOperators

set_option linter.unusedSectionVars false

variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]

def attachment (a b : I → V) (o : I → Bool) (i : I) : V :=
  if o i then b i else a i

/-- All attachments are distinct, and `w` is the unique missing element of
    the original attachment set augmented by `v`. -/
def Missing (a b : I → V) (v : V) (o : I → Bool) (w : V) : Prop :=
  Function.Injective (attachment a b o) ∧
    w ∉ Finset.univ.image (attachment a b o) ∧
    insert w (Finset.univ.image (attachment a b o)) =
      insert v (Finset.univ.image a)

lemma missing_initial (a b : I → V) (ha : Function.Injective a) {v : V}
    (hv : v ∉ Finset.univ.image a) :
    Missing a b v (fun _ => false) v := by
  have he : attachment a b (fun _ => false) = a := by funext i; rfl
  rw [Missing, he]
  exact ⟨ha, hv, rfl⟩

lemma missing_mem {a b : I → V} {v w : V} {o : I → Bool}
    (h : Missing a b v o w) :
    w = v ∨ ∃ i, a i = w := by
  have hw : w ∈ insert v (Finset.univ.image a) := h.2.2 ▸ Finset.mem_insert_self _ _
  simpa using hw

lemma missing_step {a b : I → V} {v w : V} {o : I → Bool}
    (h : Missing a b v o w) (i : I) (hi : b i = w) :
    Missing a b v (Function.update o i true) (a i) := by
  let f := attachment a b o
  have hw (j : I) : f j ≠ w := by
    intro hj
    exact h.2.1 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
  have hoi : o i = false := by
    cases he : o i
    · rfl
    · exact (hw i (by simp [f, attachment, he, hi])).elim
  have hai : f i = a i := by simp [f, attachment, hoi]
  have hup : attachment a b (Function.update o i true) = Function.update f i w := by
    funext j
    by_cases hj : j = i
    · subst j; simp [attachment, hi]
    · simp [attachment, Function.update_of_ne hj, f]
  rw [Missing, hup]
  have hinj : Function.Injective (Function.update f i w) := by
    intro j k hjk
    by_cases hji : j = i <;> by_cases hki : k = i
    · exact hji.trans hki.symm
    · subst j
      exact (hw k (by simpa [hki] using hjk.symm)).elim
    · subst k
      exact (hw j (by simpa [hji] using hjk)).elim
    · exact h.1 (by simpa [hji, hki] using hjk)
  have hmiss : a i ∉ Finset.univ.image (Function.update f i w) := by
    rintro hh
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hh
    by_cases hji : j = i
    · subst j
      exact hw i (by simpa [hai] using hj.symm)
    · have he : f j = f i := by simpa [hji, hai] using hj
      exact hji (h.1 he)
  refine ⟨hinj, hmiss, ?_⟩
  rw [← h.2.2]
  ext x
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨j, hj⟩)
    · exact Or.inr ⟨i, hai⟩
    · by_cases hji : j = i
      · subst j; exact Or.inl (by simpa using hj.symm)
      · exact Or.inr ⟨j, by simpa [hji] using hj⟩
  · rintro (rfl | ⟨j, hj⟩)
    · exact Or.inr ⟨i, by simp⟩
    · by_cases hji : j = i
      · subst j
        change f i = x at hj
        exact Or.inl (hj.symm.trans hai)
      · exact Or.inr ⟨j, by simpa [hji] using hj⟩

/-- Endpoint bookkeeping for the one-missing-attachment invariant. -/
lemma missing_balance {a b : I → V} (ha : Function.Injective a) {v w : V}
    (hv : v ∉ Finset.univ.image a) {o : I → Bool} (h : Missing a b v o w) (x : V) :
    (∑ i, if attachment a b o i = x then (1 : ℕ) else 0) +
        (if w = x then 1 else 0) =
      (∑ i, if a i = x then 1 else 0) + (if v = x then 1 else 0) := by
  have hs := congrArg (fun S : Finset V => ∑ y ∈ S, if y = x then (1 : ℕ) else 0) h.2.2
  rw [Finset.sum_insert h.2.1, Finset.sum_insert hv,
    Finset.sum_image h.1.injOn, Finset.sum_image ha.injOn] at hs
  simpa only [Nat.add_comm] using hs

/-- A missing attachment can be transported to a free endpoint. This is the
finite basin/pigeonhole argument; no explicit choice of an exchange chain is
needed. -/
lemma orient_to_free (a b : I → V) (ha : Function.Injective a) (v : V)
    (hv : v ∉ Finset.univ.image a) (free : V → Prop)
    (hends : ∀ x, (x = v ∨ ∃ i, a i = x) → free x ∨ ∃ i, b i = x) :
    ∃ o w, Missing a b v o w ∧ free w := by
  classical
  let S : Set V := {w | ∃ o, Missing a b v o w}
  have hvS : v ∈ S := ⟨_, missing_initial a b ha hv⟩
  have hstep (i : I) (hi : b i ∈ S) : a i ∈ S := by
    obtain ⟨o, ho⟩ := hi
    exact ⟨_, missing_step ho i rfl⟩
  by_contra hno
  have hfree (w : V) (hw : w ∈ S) : ¬free w := by
    obtain ⟨o, ho⟩ := hw
    exact fun hf => hno ⟨o, w, ho, hf⟩
  have hex (w : S) : ∃ i, b i = w.1 := by
    obtain ⟨o, ho⟩ := w.2
    exact (hends w.1 (missing_mem ho)).resolve_left (hfree w.1 w.2)
  choose g hg using hex
  let f : S → S := fun w => ⟨a (g w), hstep (g w) (by simp only [hg w]; exact w.2)⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have hag : a (g x) = a (g y) := congrArg Subtype.val hxy
    have hgg := ha hag
    apply Subtype.ext
    exact (hg x).symm.trans ((congrArg b hgg).trans (hg y))
  obtain ⟨w, hw⟩ := (Finite.surjective_of_injective hf) ⟨v, hvS⟩
  have hav : a (g w) = v := congrArg Subtype.val hw
  exact hv (Finset.mem_image.mpr ⟨g w, Finset.mem_univ _, hav⟩)

end Lovasz.InsertionAux
