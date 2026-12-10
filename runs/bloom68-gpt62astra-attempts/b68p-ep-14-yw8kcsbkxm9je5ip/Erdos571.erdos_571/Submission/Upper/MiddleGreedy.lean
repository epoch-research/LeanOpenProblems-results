import Submission.Upper.LocalDefs

/-! # Greedy drawing by fresh blocks

A ranked parent map describes a finite rooted forest. An extension from any
active state must work against a blacklist bounded by the total number of
positions. Footprints may include unused or auxiliary positions. -/

namespace Erdos571.Local.Middle
open Finset

/-- Draw any bounded parent forest in a family of states with fresh successor
blocks. There is no minimum degree assumption on a simple graph of states:
only the stated avoidance property of the transitions is used. -/
theorem greedy_blocks {N J S V : Type*} [Fintype N] [Fintype J]
    (parent : N → Option N) (rank : N → ℕ) (earlier : ∀ x p, parent x = some p → rank p < rank x)
    (value : S → J → V) (active : S → Prop) (link : S → S → Prop) (seed : ∃ s, active s)
    (step : ∀ s, active s → ∀ T : Finset V, T.card ≤ Fintype.card N * Fintype.card J →
      ∃ z, active z ∧ link s z ∧ Function.Injective (value z) ∧ ∀ j, value z j ∉ T) :
    ∃ f : N → S, (∀ x, active (f x)) ∧ (∀ x p, parent x = some p → link (f p) (f x)) ∧
      Function.Injective (fun v : N × J ↦ value (f v.1) v.2) := by
  classical
  have draw (U : Finset N) : ∃ f : N → S, (∀ x ∈ U, active (f x)) ∧
      (∀ x ∈ U, ∀ p ∈ U, parent x = some p → link (f p) (f x)) ∧
      ∀ x ∈ U, ∀ y ∈ U, ∀ i j, value (f x) i = value (f y) j → x = y ∧ i = j := by
    induction U using Finset.strongInduction with
    | H U ih =>
      by_cases pos : U.Nonempty
      · obtain ⟨x,hx,top⟩ := U.exists_max_image rank pos
        let W := U.erase x
        have old {p : N} (hp : p ∈ U) (hne : p ≠ x) : p ∈ W := mem_erase.mpr ⟨hne,hp⟩
        obtain ⟨f,ok,edges,inj⟩ := ih W (erase_ssubset hx)
        let T := (W ×ˢ (univ : Finset J)).image (fun v ↦ value (f v.1) v.2)
        have size : T.card ≤ Fintype.card N * Fintype.card J := card_image_le.trans (by
          rw [card_product,card_univ]; exact Nat.mul_le_mul_right _ (card_le_univ _))
        have src : ∃ s, active s ∧ ∀ p ∈ W, parent x = some p → s = f p := by
          by_cases has : ∃ p ∈ W, parent x = some p
          · obtain ⟨p,hp,eq⟩ := has
            exact ⟨f p,ok _ hp,fun q _ hq ↦ congrArg f (Option.some.inj (eq.symm.trans hq))⟩
          · obtain ⟨s,hs⟩ := seed; exact ⟨s,hs,fun q hq he ↦ (has ⟨q,hq,he⟩).elim⟩
        obtain ⟨s,hs,srcEq⟩ := src
        obtain ⟨z,hz,edge,zi,fresh⟩ := step s hs T size
        have sep {p} (hp : p ∈ W) (i j : J) : value z i ≠ value (f p) j := fun eq ↦
          fresh i (eq ▸ mem_image.mpr ⟨(p,j),mem_product.mpr ⟨hp,mem_univ j⟩,rfl⟩)
        let g := Function.update f x z
        have gx : g x = z := Function.update_self ..
        have keep {p} (hp : p ≠ x) : g p = f p := Function.update_of_ne hp ..
        refine ⟨g,?_,?_,?_⟩
        · intro p hp; rcases eq_or_ne p x with rfl | hn
          · rwa [gx]
          · rw [keep hn]; exact ok p (old hp hn)
        · intro y hy p hp he
          have lt := earlier y p he
          have pn : p ≠ x := by rintro rfl; exact lt.not_ge (top y hy)
          rw [keep pn]
          rcases eq_or_ne y x with rfl | yn
          · rw [gx,← srcEq p (old hp pn) he]; exact edge
          · rw [keep yn]; exact edges y (old hy yn) p (old hp pn) he
        · intro p hp q hq i j eq
          by_cases pn : p = x <;> by_cases qn : q = x
          · subst p; subst q; rw [gx] at eq; exact ⟨rfl,zi eq⟩
          · subst p; rw [gx,keep qn] at eq; exact (sep (old hq qn) i j eq).elim
          · subst q; rw [gx,keep pn] at eq; exact (sep (old hp pn) j i eq.symm).elim
          · rw [keep pn,keep qn] at eq; exact inj p (old hp pn) q (old hq qn) i j eq
      · obtain rfl := not_nonempty_iff_eq_empty.mp pos
        obtain ⟨z,_⟩ := seed; exact ⟨fun _ ↦ z,by simp,by simp,by simp⟩
  obtain ⟨f,ok,edges,inj⟩ := draw univ
  refine ⟨f,fun x ↦ ok x (mem_univ _),fun x p ↦ edges x (mem_univ _) p (mem_univ _),?_⟩
  rintro ⟨x,i⟩ ⟨y,j⟩ e
  obtain ⟨rfl,rfl⟩ := inj x (mem_univ _) y (mem_univ _) i j e
  rfl

end Erdos571.Local.Middle
