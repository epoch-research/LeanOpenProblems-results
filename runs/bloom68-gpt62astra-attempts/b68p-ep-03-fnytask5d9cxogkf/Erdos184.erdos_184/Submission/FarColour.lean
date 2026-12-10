import Submission.BandGoals

/-! Greedy list colouring for arcs with a palette at each receiver. -/
namespace EG.Bands.Far
open Finset

variable {V : Type*} [DecidableEq V]

/-- Choose a head in the receiver's list, without repeating a head in either
a row fibre or a receiver fibre. The default function works even for empty `V`. -/
theorem colour (Q : Finset (V × V)) (f : V → Finset V)
    (room : ∀ e ∈ Q, (Q.filter (fun a => a.1 = e.1)).card + (Q.filter (fun a => a.2 = e.2)).card <
      (f e.2).card) :
    ∃ h : V × V → V, (∀ e ∈ Q, h e ∈ f e.2) ∧
      ∀ a ∈ Q, ∀ b ∈ Q, (a.1 = b.1 ∨ a.2 = b.2) → h a = h b → a = b := by
  induction Q using Finset.induction_on with
  | empty => exact ⟨Prod.snd, by simp⟩
  | @insert e Q he ih =>
    have sub := subset_insert e Q
    have room' (a : V × V) (ha : a ∈ insert e Q) :
        (Q.filter (fun p => p.1 = a.1)).card + (Q.filter (fun p => p.2 = a.2)).card <
          (f a.2).card :=
      (Nat.add_le_add (card_le_card (filter_subset_filter _ sub))
        (card_le_card (filter_subset_filter _ sub))).trans_lt (room a ha)
    obtain ⟨h, hpick, hinj⟩ := ih (fun a ha => room' a (sub ha))
    let rows := Q.filter (fun a => a.1 = e.1)
    let mids := Q.filter (fun a => a.2 = e.2)
    obtain ⟨d, hd, hfresh⟩ := exists_mem_notMem_of_card_lt_card (calc
      (rows.image h ∪ mids.image h).card ≤ (rows.image h).card + (mids.image h).card := card_union_le ..
      _ ≤ rows.card + mids.card := Nat.add_le_add card_image_le card_image_le
      _ < (f e.2).card := room' e (mem_insert_self ..))
    let g := fun a => if a = e then d else h a
    have old (a : V × V) (ha : a ∈ Q) : g a = h a := by
      have hne : a ≠ e := fun eq => he (eq ▸ ha)
      exact if_neg hne
    have new_head : g e = d := if_pos rfl
    have mixed (a : V × V) (ha : a ∈ Q) (hc : a.1 = e.1 ∨ a.2 = e.2) : g a ≠ g e := by
      rw [old a ha, new_head]
      intro eq
      apply hfresh
      rw [← eq]
      rcases hc with hr | hm
      · exact mem_union_left _ (mem_image_of_mem h (mem_filter.mpr ⟨ha, hr⟩))
      · exact mem_union_right _ (mem_image_of_mem h (mem_filter.mpr ⟨ha, hm⟩))
    refine ⟨g, ?_, ?_⟩
    · intro a ha
      rcases mem_insert.mp ha with eq | ha
      · subst a; rwa [new_head]
      · rw [old a ha]; exact hpick a ha
    · intro a ha b hb hc eq
      rcases mem_insert.mp ha with ha | ha <;> rcases mem_insert.mp hb with hb | hb
      · exact ha.trans hb.symm
      · subst a; exact (mixed b hb (hc.imp Eq.symm Eq.symm) eq.symm).elim
      · subst b; exact (mixed a ha hc eq).elim
      · rw [old a ha, old b hb] at eq
        exact hinj a ha b hb hc eq

end EG.Bands.Far
