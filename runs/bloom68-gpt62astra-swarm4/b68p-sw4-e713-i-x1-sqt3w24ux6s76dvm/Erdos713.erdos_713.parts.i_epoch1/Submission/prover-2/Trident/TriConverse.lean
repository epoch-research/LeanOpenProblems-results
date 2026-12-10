import Submission.Trident.TriBundle

/-!
# Lifting a logical configuration

Use the given parents for the thirteen labels of each logical object. Every
other line is private to one point group. Hall's theorem gives one fresh
neighboring parent per such line, avoiding all fifteen prescribed parents.
Only the seven point degrees are needed; no bound on codegrees is used.
-/

namespace Trident
open SimpleGraph Finset Function TriIndex

namespace TriLift

/-- Relevant only on private lines. -/
def anchor (j : tri.Line) : Fin 7 := Sum.elim id (fun _ => 0) (role j)

open Classical in
theorem fresh_parents {V : Type*} [Fintype V] (Q : SimpleGraph V) (f : (Fin 7 ⊕ Fin 8) ↪ V)
    (hd : ∀ p, Fintype.card tri.Vertex + 16 ≤ Q.degree (f (.inl p))) :
    ∃ fresh : tri.Line ↪ V, (∀ j, Q.Adj (f (.inl (anchor j))) (fresh j)) ∧
      (∀ j a, fresh j ≠ f a) := by
  classical
  let used : Finset V := univ.image f
  have hu : used.card ≤ 15 := by
    simpa only [Fintype.card_sum, Fintype.card_fin, card_univ] using
      (card_image_le (s := univ) (f := (f : (Fin 7 ⊕ Fin 8) → V)))
  let cand (j : tri.Line) := Q.neighborFinset (f (.inl (anchor j))) \ used
  have enough (j : tri.Line) : Fintype.card tri.Line ≤ (cand j).card := by
    have hl : Fintype.card tri.Line ≤ Fintype.card tri.Vertex :=
      Fintype.card_le_of_injective (fun j : tri.Line => (Sum.inr j : tri.Vertex)) Sum.inr_injective
    have hn := hd (anchor j)
    change _ ≤ (Q.neighborFinset _).card at hn
    have hs := le_card_sdiff (s := used) (t := Q.neighborFinset (f (.inl (anchor j))))
    dsimp only [cand]
    omega
  have hall (s : Finset tri.Line) : s.card ≤ (s.biUnion cand).card := by
    rcases s.eq_empty_or_nonempty with rfl|⟨j,hj⟩
    · simp
    · exact s.card_le_univ.trans ((enough j).trans (card_le_card (subset_biUnion_of_mem cand hj)))
  obtain ⟨m,hm,hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' cand).mp hall
  refine ⟨⟨m,hm⟩, ?_, ?_⟩
  · intro j
    exact (Q.mem_neighborFinset _ _).mp (mem_sdiff.mp (hmem j)).1
  · intro j a h
    exact (mem_sdiff.mp (hmem j)).2 (mem_image.mpr ⟨a,mem_univ _,h.symm⟩)

variable {V : Type*} (f : (Fin 7 ⊕ Fin 8) ↪ V)

def putPoint (p : tri.Point) : V × Fin 25 :=
  (f (.inl (cell p).1), (cell p).2.castLE (by decide))

def putLine (fresh : tri.Line ↪ V) (j : tri.Line) : V × Fin 25 :=
  match role j with
  | .inl _ => (fresh j,0)
  | .inr l => (f (.inr l), (sheet j).castLE (by decide))

theorem putPoint_injective : Injective (putPoint f) := by
  intro p q h
  apply coords.injective
  exact Prod.ext (Sum.inl.inj (f.injective (congrArg Prod.fst h)))
    (Fin.castLE_injective (by decide : 13 ≤ 25) (congrArg Prod.snd h))

variable (fresh : tri.Line ↪ V) (hn : ∀ j a, fresh j ≠ f a)
include hn

theorem putLine_injective : Injective (putLine f fresh) := by
  intro j k h
  have hp := congrArg Prod.fst h
  have hs := congrArg Prod.snd h
  rcases hj : role j with g|l <;> rcases hk : role k with g'|l' <;>
    simp only [putLine, hj, hk] at hp hs
  · exact fresh.injective hp
  · exact (hn j (.inr l') hp).elim
  · exact (hn k (.inr l) hp.symm).elim
  · have el := Sum.inr.inj (f.injective hp)
    have es := Fin.castLE_injective (by decide : 13 ≤ 25) hs
    calc j = realLine l (sheet j) := (realLine_of_role j l hj).symm
         _ = realLine l' (sheet k) := by rw [el,es]
         _ = k := realLine_of_role k l' hk

theorem put_disjoint (p : tri.Point) (j : tri.Line) : putPoint f p ≠ putLine f fresh j := by
  intro h
  have hp := congrArg Prod.fst h
  rcases hj : role j with g|l <;> simp only [putPoint, putLine, hj] at hp
  · exact hn j (.inl (cell p).1) hp.symm
  · cases f.injective hp

end TriLift

open TriLift

open Classical in
/-- Converse cap test for an ordinary host. Even at a point that is also
adjacent to other flags we only need the adjacencies explicitly in `F2Flags`. -/
theorem tri_cap_converse {V : Type*} [Fintype V] (Q : SimpleGraph V) (f : (Fin 7 ⊕ Fin 8) ↪ V)
    (hf : F2Flags Q f) (hd : ∀ p, Fintype.card tri.Vertex + 16 ≤ Q.degree (f (.inl p))) :
    tri.graph ⊑ blow 25 Q := by
  obtain ⟨fresh, ha, hn⟩ := fresh_parents Q f hd
  apply tri.contains_of_inc (putPoint f) (putLine f fresh)
    ((putPoint_injective f).sumElim (putLine_injective f fresh hn) (put_disjoint f fresh hn))
  intro p j h
  have H := inc_role p j h
  change Q.Adj (f (.inl (cell p).1)) (putLine f fresh j).1
  rcases hj : role j with g|l
  · rw [hj] at H
    change (cell p).1 = g at H
    simpa only [H,putLine,hj,anchor,Sum.elim_inl,id_eq] using ha j
  · rw [hj] at H
    simpa only [putLine,hj] using hf (cell p).1 l H

end Trident
