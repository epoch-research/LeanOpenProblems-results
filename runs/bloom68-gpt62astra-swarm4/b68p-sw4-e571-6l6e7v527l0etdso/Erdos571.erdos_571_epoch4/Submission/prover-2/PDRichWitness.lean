import Submission.PDRichPaths

/-! # Tagged complete bipartite path systems from rich cores -/

namespace Erdos571.PDRich

open Finset Function

/-- An explicit tagged subdivision of `K_{t,t}`. Old and anchor labels are
injective; all edge interiors are globally injective and avoid both kinds of
labels. No assumption is placed on extra edges in the ambient graph. -/
structure Witness {V : Type*} (G : SimpleGraph V) (L t : ℕ) where
  old : Bool × Fin t → V
  anchor : Bool → V
  old_inj : Injective old
  anchor_inj : Injective anchor
  old_ne : ∀ i b, old i ≠ anchor b
  tag : ∀ i, G.Adj (old i) (anchor i.1)
  path : Fin t × Fin t → PDW V L
  start : ∀ e, path e 0 = old (false,e.1)
  finish : ∀ e, path e (Fin.last L) = old (true,e.2)
  step : ∀ e (i : Fin L), G.Adj (path e i.castSucc) (path e i.succ)
  inner_inj : Injective (fun z : (Fin t × Fin t) × Fin (L-1) ↦ path z.1 (inside z.2))
  inner_old : ∀ e i v, path e (inside i) ≠ old v
  inner_anchor : ∀ e i b, path e (inside i) ≠ anchor b

/-- Upper bound for the reservation during greedy selection, including the tail
of the current path. -/
def budget (t L : ℕ) := 2*t+2 + t*t*(L+1) + L

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {j b t k B : ℕ} {A : Finset (PDW V j)}

private structure Frame (C : CoreData G A b t k) (s : ℕ) where
  old : Bool × Fin t → V
  anchor : Bool → V
  oi : Injective old
  ai : Injective anchor
  ne : ∀ i b, old i ≠ anchor b
  tag : ∀ i, G.Adj (old i) (anchor i.1)
  hl : ∀ i, old (false,i) ∈ C.left
  hr : ∀ i, old (true,i) ∈ C.shore s

private theorem getFrame (C : CoreData G A b t k) (s : ℕ) (hk : 2*t+2 ≤ k) :
    Nonempty (Frame C s) := by
  classical
  let H := insert C.tag C.left
  have cH : H.card ≤ t+1 := by simpa only [C.size] using card_insert_le C.tag C.left
  obtain ⟨a,ha,haH⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (by omega : H.card ≤ k) (C.shore_large (s+1)))
  let T := (C.shore s).filter (G.Adj a)
  have cT : k < T.card := C.extend s a ha
  let D := insert a H
  have cD : D.card ≤ t+2 := by dsimp only [D]; have := card_insert_le a H; omega
  have rem : t ≤ (T \ D).card := by have := card_le_card_sdiff_add_card (s := T) (t := D); omega
  obtain ⟨R,hR,cs⟩ := exists_subset_card_eq rem
  let leftE : Fin t ≃ C.left := (equivFinOfCardEq C.size).symm
  let rightE : Fin t ≃ R := (equivFinOfCardEq cs).symm
  let l (i : Fin t) : V := leftE i
  let r (i : Fin t) : V := rightE i
  have hl (i) : l i ∈ C.left := (leftE i).property
  have hrt (i) : r i ∈ T := (mem_sdiff.mp (hR (rightE i).property)).1
  have hrD (i) : r i ∉ D := (mem_sdiff.mp (hR (rightE i).property)).2
  have li : Injective l := Subtype.coe_injective.comp leftE.injective
  have ri : Injective r := Subtype.coe_injective.comp rightE.injective
  have lr (i j) : l i ≠ r j := fun h ↦ hrD j (h ▸ mem_insert_of_mem (mem_insert_of_mem (hl i)))
  have atag : a ≠ C.tag := fun h ↦ haH (h ▸ mem_insert_self ..)
  have ltg (i) : l i ≠ C.tag := (C.tagged _ (hl i)).ne.symm
  have la (i) : l i ≠ a := fun h ↦ haH (h ▸ mem_insert_of_mem (hl i))
  have rtg (i) : r i ≠ C.tag := fun h ↦ hrD i (h ▸ mem_insert_of_mem (mem_insert_self ..))
  have ra (i) : r i ≠ a := fun h ↦ hrD i (h ▸ mem_insert_self ..)
  let old (i : Bool × Fin t) := if i.1 then r i.2 else l i.2
  let anchor (b : Bool) := if b then a else C.tag
  refine ⟨⟨old,anchor,?_,?_,?_,?_,hl,fun i ↦ (mem_filter.mp (hrt i)).1⟩⟩
  · rintro ⟨x,i⟩ ⟨y,j⟩ he
    cases x <;> cases y
    · exact Prod.ext rfl (li he)
    · exact (lr _ _ he).elim
    · exact (lr _ _ he.symm).elim
    · exact Prod.ext rfl (ri he)
  · intro x y h
    cases x <;> cases y <;> first | rfl | exact (atag h).elim | exact (atag h.symm).elim
  · rintro ⟨x,i⟩ y
    cases x <;> cases y <;> first | exact ltg i | exact la i | exact rtg i | exact ra i
  · rintro ⟨x,i⟩; cases x
    · exact (C.tagged _ (hl i)).symm
    · exact (mem_filter.mp (hrt i)).2.symm

/-- In a common-rich terminal core, arbitrary excess length `s` is possible.
Restrictions are on the actual host labels (including both anchors). -/
theorem fromCore (C : CoreData G A b t k) (hj : 2 ≤ j) (hA : A ⊆ pdPaths G j)
    (hB : PDProperBound A B) (hb : (j-1)*k*(B*B) ≤ b) (s : ℕ)
    (hk : budget t (j+s) ≤ k) : Nonempty (Witness G (j+s) t) := by
  classical
  let L := j+s
  change budget t L ≤ k at hk
  obtain ⟨F⟩ := getFrame C s (by unfold budget at hk; omega)
  let O := univ.image F.old
  let A' := univ.image F.anchor
  let H0 := O ∪ A'
  have hH0 : H0.card ≤ 2*t+2 := calc
    _ ≤ _ := card_union_le O A'
    _ ≤ (univ : Finset (Bool × Fin t)).card + (univ : Finset Bool).card := Nat.add_le_add card_image_le card_image_le
    _ = _ := by simp
  let ok (e : Fin t × Fin t) (p : PDW V L) := p ∈ pdPaths G L ∧
    p 0 = F.old (false,e.1) ∧ p (Fin.last L) = F.old (true,e.2)
  have hold (i) : F.old i ∈ H0 := mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  have hanc (b) : F.anchor b ∈ H0 := mem_union_right _ (mem_image_of_mem _ (mem_univ b))
  have : Nonempty (PDW V L) := ⟨fun _ ↦ C.tag⟩
  obtain ⟨q,hq,clean,pairs⟩ := pack (interior (V := V) (L := L)) ok (L+1)
    (fun _ ↦ card_image_le.trans (by simp; omega)) H0 (by
      intro e H hsub hc
      have hs : H.card+s ≤ k := by
        simp only [Fintype.card_prod, Fintype.card_fin] at hc
        unfold budget at hk; dsimp only [L] at *; omega
      have hne : F.old (false,e.1) ≠ F.old (true,e.2) := F.oi.ne (by simp)
      obtain ⟨p,hp,h0,hL,hi⟩ := C.freshPath hj hA hB hb _ (F.hl e.1) s _ (F.hr e.2)
        H hs (hsub (hold _)) (hsub (hold _)) hne
      refine ⟨p,⟨hp,h0,hL⟩,disjoint_left.mpr ?_⟩
      intro z hz; obtain ⟨i,rfl⟩ := (mem_interior _ _).mp hz
      exact hi (inside i) (by change 0 < i.val+1; omega) (by change i.val+1 < j+s; have := i.isLt; dsimp [L] at this; omega))
  refine ⟨⟨F.old,F.anchor,F.oi,F.ai,F.ne,F.tag,q,fun e ↦ (hq e).2.1,fun e ↦ (hq e).2.2,
    fun e ↦ mem_pdWalks.mp (mem_pdPaths.mp (hq e).1).1,?_,?_,?_⟩⟩
  · rintro ⟨e,i⟩ ⟨e',i'⟩ he
    by_cases h : e=e'
    · subst e'; exact Prod.ext rfl (inside_inj L ((mem_pdPaths.mp (hq e).1).2 he))
    · exact (disjoint_iff_ne.mp (pairs e e' h) _ ((mem_interior _ _).mpr ⟨i,rfl⟩)
        _ ((mem_interior _ _).mpr ⟨i',rfl⟩) he).elim
  · intro e i v
    exact disjoint_iff_ne.mp (clean e) _ ((mem_interior _ _).mpr ⟨i,rfl⟩) _ (hold v)
  · intro e i b
    exact disjoint_iff_ne.mp (clean e) _ ((mem_interior _ _).mpr ⟨i,rfl⟩) _ (hanc b)

end Erdos571.PDRich
