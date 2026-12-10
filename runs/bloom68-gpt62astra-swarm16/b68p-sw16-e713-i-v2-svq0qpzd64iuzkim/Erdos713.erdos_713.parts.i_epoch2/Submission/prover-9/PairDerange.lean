import FormalConjecturesUtil

/-! Exchangeable fresh witnesses from a finite bag by a cyclic permutation. -/

open scoped Classical
open Finset
namespace E713.PairDerange
variable {V W : Type*}

/-- A cyclic shift on `s`, fixing the complement. -/
noncomputable def perm (s : Finset V) : Equiv.Perm V :=
  (finRotate #s).extendDomain (s.equivFinOfCardEq rfl).symm

@[simp] lemma mem_iff (s : Finset V) (x : V) : perm s x ∈ s ↔ x ∈ s := by
  by_cases hx : x ∈ s
  · rw [perm, Equiv.Perm.extendDomain_apply_subtype _ _ hx]
    simp [hx]
  · rw [perm, Equiv.Perm.extendDomain_apply_not_subtype _ _ hx]

/-- The shift returns another witness whenever the bag contains at least two candidates. -/
lemma ne_self {s : Finset V} {x : V} (hs : 2 ≤ #s) (hx : x ∈ s) : perm s x ≠ x := by
  let e := s.equivFinOfCardEq rfl
  let i : Fin #s := e ⟨x,hx⟩
  have h (n : ℕ) (hn : 2 ≤ n) (j : Fin n) : finRotate n j ≠ j := by
    rcases n with (_ | n)
    · omega
    · by_cases he : j = Fin.last n
      · subst j; rw [finRotate_last]; exact fun h => by have := congrArg Fin.val h; simp at this; omega
      · exact fun h => ((lt_finRotate_iff_ne_last j).mpr he).ne h.symm
  rw [perm, Equiv.Perm.extendDomain_apply_subtype _ _ hx]
  intro H
  apply h _ hs i
  apply e.symm.injective
  change e.symm ((finRotate _) i) = e.symm (e ⟨x,hx⟩)
  rw [e.symm_apply_apply]
  exact Subtype.ext H

/-- Toggle one arm between its first and second witness. -/
noncomputable def pick (s : Finset V) (b : Bool) : Equiv.Perm V := if b then perm s else .refl _

@[simp] lemma pick_mem (s : Finset V) (b : Bool) (x : V) : pick s b x ∈ s ↔ x ∈ s := by
  cases b <;> simp [pick]

/-- Toggling any subset of two witnesses leaves the number of trials of each event unchanged. -/
lemma paired_count (s : Finset V) (t : Finset W) (bs bt : Bool) (P : V→W→Prop) :
    #((s ×ˢ t).filter (fun z => P (pick s bs z.1) (pick t bt z.2))) =
    #((s ×ˢ t).filter (fun z => P z.1 z.2)) := by
  let e := (pick s bs).prodCongr (pick t bt)
  apply card_bij (fun p _ => e p)
  · intro p hp
    rcases mem_filter.mp hp with ⟨h1,h2⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(pick_mem ..).mpr (mem_product.mp h1).1,(pick_mem ..).mpr (mem_product.mp h1).2⟩,h2⟩
  · exact fun _ _ _ _ h => e.injective h
  · intro p hp
    rcases e.surjective p with ⟨q,rfl⟩
    obtain ⟨hm,hp'⟩ := mem_filter.mp hp
    exact ⟨q,mem_filter.mpr ⟨mem_product.mpr ⟨(pick_mem ..).mp (mem_product.mp hm).1, (pick_mem ..).mp (mem_product.mp hm).2⟩,hp'⟩,rfl⟩

end E713.PairDerange
