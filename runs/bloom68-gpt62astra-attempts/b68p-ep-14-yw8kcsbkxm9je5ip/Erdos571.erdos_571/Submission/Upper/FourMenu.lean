import Submission.Upper.FourBasic

/-! Read menus of candidate names as slots of the specified clean power.
Only the true terminal name is shared over the sheets; no reservations are
made for entire menus, which need not be disjoint. -/

namespace Erdos571.Local.Four
open Finset SimpleGraph Batch Hub

variable {V : Type} {G : SimpleGraph V} {h t g Q : ℕ} {a : Hubs h → ℕ}

abbrev Extra (a : Hubs h → ℕ) (t : ℕ) := Term a ⊕ (Fin t × Hubs h)

structure Menu (G : SimpleGraph V) (h g Q : ℕ) where
  site : Hubs h ↪ V
  hubs : Hubs h → Finset V
  terminals : Hubs h → Finset V
  sizes : ∀ i, g ≤ (hubs i).card ∧ g ≤ (terminals i).card
  short : ∀ i, ∀ v ∈ hubs i, G.Adj v (site i)
  next : ∀ i : Fin h, ∀ v ∈ hubs i.castSucc, ∀ u ∈ hubs i.succ, v ≠ u → RichEnds G 4 Q v u
  arm : ∀ i, ∀ v ∈ hubs i, ∀ u ∈ terminals i, v ≠ u → RichEnds G 4 Q v u

private def slotName (c : Hubs h ↪ V) (f : Extra a t ↪ V) : Slots a t → V
  | .inl (.inl i) => c i
  | .inl (.inr l) => f (.inl l)
  | .inr (z,i) => f (.inr (z,i))

/-- Reserve the centers and choose all actual hub and terminal slots
simultaneously. In particular off-diagonal richness suffices. -/
theorem Menu.frame [Fintype V] (M : Menu G h g Q) (room : Fintype.card (Extra a t) + (h+1) ≤ g) :
    Nonempty (Frame a 4 t G Q) := by
  classical
  let T := univ.image M.site
  have size : T.card ≤ h+1 := card_image_le.trans_eq (by simp)
  let cand : Extra a t → Finset V := Sum.elim (fun l ↦ M.terminals l.1) (fun p ↦ M.hubs p.2)
  obtain ⟨f,inc,avoid⟩ := fresh_lists T cand (fun e ↦ (Nat.add_le_add_left size _).trans <| room.trans (by
    cases e with | inl l => exact (M.sizes _).2 | inr p => exact (M.sizes _).1))
  have apart (i : Hubs h) (j : Extra a t) : M.site i ≠ f j := fun eq ↦ avoid j (eq ▸ mem_image_of_mem _ (mem_univ i))
  let F := slotName M.site f
  have inj : Function.Injective F := by
    rintro ((i|l)|⟨z,i⟩) ((i'|l')|⟨z',i'⟩) eq
    · exact congrArg (fun i ↦ Sum.inl (Sum.inl i)) (M.site.injective eq)
    · exact (apart _ _ eq).elim
    · exact (apart _ _ eq).elim
    · exact (apart _ _ eq.symm).elim
    · simpa only [Sum.inl.injEq,Sum.inr.injEq] using f.injective eq
    · cases f.injective eq
    · exact (apart _ _ eq.symm).elim
    · cases f.injective eq
    · simpa only [Sum.inr.injEq] using f.injective eq
  refine ⟨⟨⟨F,inj⟩,fun z i ↦ M.short i _ (inc (.inr (z,i))),?_⟩⟩
  rintro z (i|l)
  · apply M.next i _ (inc (.inr (z,i.castSucc))) _ (inc (.inr (z,i.succ)))
    intro eq; have hh := f.injective eq
    exact i.castSucc_lt_succ.ne (congrArg Prod.snd (Sum.inr.inj hh))
  · exact M.arm l.1 _ (inc (.inr (z,l.1))) _ (inc (.inl l)) (fun eq ↦ by cases f.injective eq)

end Erdos571.Local.Four
