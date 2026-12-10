import Submission.Erdos713.BoolNetCommon

namespace Erdos713.BoolNet

open Finset

noncomputable def slot {α : Type*} (S : Finset α) (x : α) : ℕ := by
  classical
  exact if h : x ∈ S then (Fintype.equivFin S ⟨x,h⟩).val else 0

lemma slot_lt {α : Type*} {S : Finset α} {x : α} (hx : x ∈ S) : slot S x < S.card := by
  classical
  simpa [slot, hx] using (Fintype.equivFin S ⟨x,hx⟩).isLt

lemma eq_of_slot {α : Type*} {S : Finset α} {x y : α} (hx : x ∈ S) (hy : y ∈ S)
    (he : slot S x = slot S y) : x = y := by
  classical
  have h' := (Fintype.equivFin S).injective (Fin.ext (by simpa [slot,hx,hy] using he) :
    Fintype.equivFin S ⟨x,hx⟩ = Fintype.equivFin S ⟨y,hy⟩)
  exact congrArg Subtype.val h'

/-- Count a finite set of records by an injective code: first a root in `T`, then one
optional variable-width integer, then a tuple of bounded integers. -/
theorem card_le_codec {α β : Type*} (S : Finset α) (T : Finset β) (root : α → β)
    (w : β → ℕ) (u : α → ℕ) {k : ℕ} (lim : Fin k → ℕ) (tag : α → Fin k → ℕ)
    (hR : ∀ x ∈ S, root x ∈ T) (hU : ∀ x ∈ S, u x < w (root x))
    (hB : ∀ x ∈ S, ∀ i, tag x i < lim i)
    (hI : ∀ x ∈ S, ∀ y ∈ S, root x = root y → u x = u y → (∀ i, tag x i = tag y i) → x = y) :
    S.card ≤ (∑ b ∈ T, w b) * ∏ i, lim i := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise hR, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro b _
  let F := S.filter (fun x => root x = b)
  let enc (x : F) : Fin (w b) × ((i : Fin k) → Fin (lim i)) := by
    refine (⟨u x, ?_⟩, fun i => ⟨tag x i, hB x.val (Finset.mem_filter.mp x.prop).1 i⟩)
    have hx : root x.val = b := (Finset.mem_filter.mp x.prop).2
    simpa [hx] using hU x.val (Finset.mem_filter.mp x.prop).1
  have hi : Function.Injective enc := by
    intro x y hh
    apply Subtype.ext
    apply hI x (Finset.mem_filter.mp x.prop).1 y (Finset.mem_filter.mp y.prop).1
    · exact (Finset.mem_filter.mp x.prop).2.trans (Finset.mem_filter.mp y.prop).2.symm
    · exact congrArg (fun z => z.1.val) hh
    · intro i
      exact congrArg (fun z => (z.2 i).val) hh
  simpa [F, Fintype.card_pi] using Fintype.card_le_of_injective enc hi

/-- Average: from many eligible seeds and a small total of defective extensions,
pick one seed whose number of defective extensions is no larger than the indicated bound. -/
lemma exists_small_defects {σ : Type*} (S : Finset σ) (defects : σ → ℕ) {B : ℕ}
    (hpos : S.Nonempty) (h : ∑ s ∈ S, defects s ≤ S.card * B) :
    ∃ s ∈ S, defects s ≤ B := by
  classical
  by_contra! hn
  have hb := Finset.sum_lt_sum_of_nonempty hpos hn
  simp only [Finset.sum_const,nsmul_eq_mul] at hb
  exact hb.not_ge h

end Erdos713.BoolNet
