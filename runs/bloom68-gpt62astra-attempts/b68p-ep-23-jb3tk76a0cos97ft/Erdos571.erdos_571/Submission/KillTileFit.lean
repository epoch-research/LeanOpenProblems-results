import Submission.KillTileFrame
import Submission.KillTileSection

/-! Fit the two standalone satellites, still without inserting any new tile
interiors. A fitted row is an *observed ample* row witnessing its entire active
vector. Only those root labels (not the old interiors) are used subsequently. -/
namespace E571.KillTile
open Finset SimpleGraph Chain Chain.Word Chain.Piece Abundance
noncomputable section

variable {n K d M C l h t : ℕ} {W : Word} {b : Bool} {H : Host n}

structure Fitted (F : Fibre W b l h H d M C) (ok : W.Valid l h) (t : ℕ) where
  pl : Pl H W (outside W l h) t
  oriented : pl.Oriented (H := H) b
  fresh : ∀ p, Live (outside W l h) W.k (Permanent W.k) p → pl.get p ∉ F.reserved
  row : Fin t → Row W l h n
  mem : ∀ i, row i ∈ F.rows
  fits : ∀ i e (ex : W.Exits l h e), row i (tip ok e ex) = pl.get (some i,.core (port l h e))

structure Side (F : Fibre W b l h H d M C) (e : End) (t : ℕ) where
  pl : Pl H W (W.sat l h e) t
  oriented : pl.Oriented (H := H) b
  fresh : ∀ p, Live (W.sat l h e) W.k (Permanent W.k) p → pl.get p ∉ F.reserved

namespace Fibre
variable (F : Fibre W b l h H d M C) (ok : W.Valid l h)

def vacant [Nonempty (Fin n)] (e : End) (no : ¬W.Exits l h e) (t : ℕ) : Side F e t :=
  ⟨emptyPl (empty_sat e no) t,fun p hp => (not_live_empty (empty_sat e no) p hp).elim,
   fun p hp => (not_live_empty (empty_sat e no) p hp).elim⟩

/-- The satellites have disjoint roles and were grown on disjoint labels. -/
theorem combine (a : Side F .left t) (z : Side F .right t)
    (apart : ∀ p, Live (W.leftSat l) W.k (Permanent W.k) p → ∀ q, Live (W.rightSat h) W.k (Permanent W.k) q → a.pl.get p ≠ z.pl.get q)
    (row : Fin t → Row W l h n) (mem : ∀ i, row i ∈ F.rows)
    (ha : ∀ i (ex : W.Exits l h .left), row i (tip ok .left ex) = a.pl.get (some i,.core (port l h .left)))
    (hz : ∀ i (ex : W.Exits l h .right), row i (tip ok .right ex) = z.pl.get (some i,.core (port l h .right))) :
    Nonempty (Fitted F ok t) := by
  have m : a.pl.Matches z.pl :=
    ⟨fun _ hp hq => (Finset.disjoint_left.mp (W.satellites_disjoint ok) hp.1 hq.1).elim,
      fun p hp q hq he => (apart p hp q hq he).elim⟩
  refine ⟨⟨a.pl.glue z.pl m,a.oriented.glue z.oriented m,?_,row,mem,?_⟩⟩
  · intro p hp; change a.pl.paste z.pl p ∉ _
    rcases live_union.mp hp with h|h
    · rw [Placement.paste_left a.pl z.pl h]; exact a.fresh p h
    · rw [Placement.paste_right m h]; exact z.fresh p h
  · intro i e ex; change row i _ = a.pl.paste z.pl _; cases e
    · rw [Placement.paste_left a.pl z.pl (tip_live ok .left ex i)]; exact ha i ex
    · rw [Placement.paste_right m (tip_live ok .right ex i)]; exact hz i ex

/-- A one-coordinate fibre is identified with its actual distinct centre labels. -/
theorem one_side (e : End) (ex : W.Exits l h e) (only : ∀ e', W.Exits l h e' → e' = e)
    {budget : ℕ} (room : F.reserved.card ≤ budget)
    (ask : Request W b l h e t C budget d H (F.anchor ok e)) :
    ∃ (a : Side F e t) (f : Fin t → Row W l h n), (∀ i, f i ∈ F.rows) ∧
      ∀ i, f i (tip ok e ex) = a.pl.get (some i,.core (port l h e)) := by
  classical
  let atTip (f : Row W l h n) := f (tip ok e ex)
  let Y := F.rows.image atTip
  have hi : (F.rows : Set _).InjOn atTip := by
    intro f hf g hg hfg; apply F.ext_rows ok hf hg; intro e' ex'; obtain rfl := only e' ex'; exact hfg
  have hw : W.width l h = 1 := by
    cases e with
    | left => have hr : ¬h < W.stop := fun hh => End.noConfusion (only .right hh)
              simp [Word.width,show W.start < l from ex,hr]
    | right => have hl : ¬W.start < l := fun hh => End.noConfusion (only .left hh)
               simp [Word.width,show h < W.stop from ex,hl]
  have hy : d ≤ C*#Y := by simpa [Y,card_image_of_injOn hi,hw] using F.dense
  have sub : Y ⊆ H.G.neighborFinset (F.anchor ok e) := by
    intro y hy; obtain ⟨f,hf,rfl⟩ := mem_image.mp hy; exact F.neighbor ok hf e ex
  obtain ⟨a,ha,_,cent,hfree⟩ := ask Y sub hy F.reserved room (F.anchor_free ok e ex)
  choose f hf he using fun i => mem_image.mp (cent i)
  exact ⟨⟨a,ha,hfree⟩,f,hf,he⟩

end Fibre

def budget (W : Word) (l h C K t : ℕ) :=
  Fintype.card (TV W l h) + 1 + capacity (W.leftSat l) W.k (oversize C K t)

def powerAt (W : Word) (l h C K t : ℕ) (e : End) :=
  if W.Exits l h .left ∧ W.Exits l h .right ∧ e = .left then oversize C K t else t

def denAt (W : Word) (l h C K t : ℕ) (e : End) :=
  if W.Exits l h .left ∧ W.Exits l h .right then
    match e with | .left => headCost C K | .right => tailCost C K t
  else C

lemma le_powerAt (W : Word) (l h C K t : ℕ) (e : End) : t ≤ powerAt W l h C K t e := by
  unfold powerAt; split <;> first | exact le_oversize .. | rfl

namespace Fibre
variable (F : Fibre W b l h H d M C) (ok : W.Valid l h)

theorem two_sides (a : W.Exits l h .left) (z : W.Exits l h .right)
    (reg : H.Regular d K) (hd : 0 < d)
    (ask₁ : Request W b l h .left (oversize C K t) (headCost C K) (budget W l h C K t) d H (F.anchor ok .left))
    (ask₂ : Request W b l h .right t (tailCost C K t) (budget W l h C K t) d H (F.anchor ok .right)) :
    Nonempty (Fitted F ok t) := by
  classical
  let v := F.anchor ok .left; let w := F.anchor ok .right
  let A := H.G.neighborFinset v; let B := H.G.neighborFinset w
  let pair (f : Row W l h n) := (f (tip ok .left a),f (tip ok .right z))
  let D := F.rows.image pair
  have hi : (F.rows : Set _).InjOn pair := by
    intro f hf g hg eqn; apply F.ext_rows ok hf hg; rintro (_|_) _
    · exact congrArg Prod.fst eqn
    · exact congrArg Prod.snd eqn
  have hw : W.width l h = 2 := by simp [Word.width,show W.start < l from a,show h < W.stop from z]
  have dense : d^2 ≤ C*#D := by simpa [D,card_image_of_injOn hi,hw] using F.dense
  have sub : D ⊆ A ×ˢ B := by
    intro p hp; obtain ⟨f,hf,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨F.neighbor ok hf _ a,F.neighbor ok hf _ z⟩
  have hA : #A ≤ K*d := by simpa [A] using (reg v).2
  have hB : #B ≤ K*d := by simpa [B] using (reg w).2
  obtain ⟨s,Y,hY,dy,ds,sections⟩ := large_heads A B D sub hA hB hd dense
  have room₁ : (insert w F.reserved).card ≤ budget W l h C K t :=
    (card_insert_le ..).trans (by have := F.card_reserved; unfold budget; omega)
  obtain ⟨f,fo,_,cent,fx⟩ := ask₁ Y hY dy (insert w F.reserved) room₁
    (fun hv => (mem_insert.mp hv).elim (F.anchors_ne ok a z) (F.anchor_free ok _ a))
  let x (i : Fin (oversize C K t)) := f.get (some i,.core (port l h .left))
  obtain ⟨e,Z,hZ,dz,allPairs⟩ := select_heads B D x hB ds (fun i => sections _ (cent i))
  have room₂ : (F.reserved ∪ used f).card ≤ budget W l h C K t :=
    (card_union_le ..).trans ((Nat.add_le_add F.card_reserved (card_used f)).trans (Nat.add_le_add_right (Nat.le_succ _) _))
  have wfree : w ∉ F.reserved ∪ used f := by
    intro hw; rcases mem_union.mp hw with hw|hw
    · exact F.anchor_free ok .right z hw
    · obtain ⟨p,hp,he⟩ := (mem_used f w).mp hw
      exact fx p hp (he ▸ mem_insert_self ..)
  obtain ⟨g,go,_,gy,gx⟩ := ask₂ Z hZ dz _ room₂ wfree
  let first : Side F .left t := ⟨f.select e,fun p hp => fo _ (live_select e hp),fun p hp hm =>
    fx _ (live_select e hp) (mem_insert_of_mem hm)⟩
  let last : Side F .right t := ⟨g,go,fun p hp hm => gx p hp (mem_union_left _ hm)⟩
  choose r hr he using fun i => mem_image.mp (allPairs i _ (gy i))
  refine F.combine ok first last ?_ r hr (fun i _ => congrArg Prod.fst (he i)) (fun i _ => congrArg Prod.snd (he i))
  intro p hp q hq eqn
  apply gx q hq; apply mem_union_right; apply (mem_used f _).mpr
  exact ⟨_,live_select e hp,eqn⟩

/-- All configurations, including the full frame with no satellites. -/
theorem fit [Nonempty (Fin n)] (reg : H.Regular d K) (hd : 0 < d)
    (ask : ∀ e, W.Exits l h e → Request W b l h e (powerAt W l h C K t e) (denAt W l h C K t e)
      (budget W l h C K t) d H (F.anchor ok e)) : Nonempty (Fitted F ok t) := by
  classical
  have room : F.reserved.card ≤ budget W l h C K t := F.card_reserved.trans (by unfold budget; omega)
  by_cases a : W.Exits l h .left <;> by_cases z : W.Exits l h .right
  · exact F.two_sides ok a z reg hd (by simpa [powerAt,denAt,a,z] using ask .left a)
      (by simpa [powerAt,denAt,a,z] using ask .right z)
  · obtain ⟨f,r,hr,he⟩ := F.one_side ok .left a (by rintro (_|_) h <;> first | rfl | exact (z h).elim)
      room (by simpa [powerAt,denAt,z] using ask .left a)
    exact F.combine ok f (F.vacant .right z t) (fun _ _ q hq => (not_live_empty (empty_sat _ z) q hq).elim)
      r hr (fun i _ => he i) (fun _ hz => (z hz).elim)
  · obtain ⟨g,r,hr,he⟩ := F.one_side ok .right z (by rintro (_|_) h <;> first | rfl | exact (a h).elim)
      room (by simpa [powerAt,denAt,a] using ask .right z)
    exact F.combine ok (F.vacant .left a t) g (fun p hp => (not_live_empty (empty_sat _ a) p hp).elim)
      r hr (fun _ ha => (a ha).elim) (fun i _ => he i)
  · exact F.combine ok (F.vacant .left a t) (F.vacant .right z t) (fun p hp => (not_live_empty (empty_sat _ a) p hp).elim)
      (fun _ => F.base) (fun _ => F.mem) (fun _ ha => (a ha).elim) (fun _ hz => (z hz).elim)

end Fibre
end
end E571.KillTile
