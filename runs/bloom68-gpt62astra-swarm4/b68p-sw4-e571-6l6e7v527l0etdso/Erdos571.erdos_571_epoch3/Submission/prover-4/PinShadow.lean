import Submission.PinRoutesDef

/-! A family of routes gives a two-pole copy of its endpoint shadow. -/

open Finset SimpleGraph Function

namespace Erdos571.TwoPin

variable {V : Type} {G : SimpleGraph V} {s : ℕ}

/-- The route indexed by an edge of the shadow. -/
private noncomputable abbrev route (R : Routes G s) (e : Fin R.P.card) : R.P :=
  R.P.equivFin.symm e

private def pinLabel (R : Routes G s) (a : Fin 2) : V :=
  if a = 0 then R.poleL else R.poleR

private noncomputable def midLabel (R : Routes G s) (ei : Fin R.P.card × Fin s) : V :=
  (route R ei.1).val (rMid ei.2)

/-- Colors distinguish the pole, endpoint and midpoint slots. Within a midpoint slot,
`hmid` recovers the entire route, hence the edge index. -/
private theorem labels_injective {U : Type} (R : Routes G s) (old : U ↪ V)
    (hold : ∀ u, R.color (old u) = rLeft s ∨ R.color (old u) = rRight s) :
    Injective (Sum.elim (pinLabel R) (Sum.elim old (midLabel R))) := by
  let slot (v : V) := (R.color v).val
  have hc (p) (hp : p ∈ R.P) (i) : slot (p i) = i.val := congrArg Fin.val (R.hcolor p hp i)
  obtain ⟨p, hp⟩ := R.nonempty
  have cL : slot R.poleL = 0 := by rw [← R.hstart p hp]; exact hc p hp 0
  have cR : slot R.poleR = s+3 := by rw [← R.hfinish p hp]; exact hc p hp _
  have different : R.poleL ≠ R.poleR := by intro h; rw [h, cR] at cL; omega
  have hpin : Injective (pinLabel R) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | exact (different h).elim | exact (different h.symm).elim
  have cPin (a) : slot (pinLabel R a) = 0 ∨ slot (pinLabel R a) = s+3 := by
    unfold pinLabel
    split
    · exact Or.inl cL
    · exact Or.inr cR
  have cOld (u) : slot (old u) = 1 ∨ slot (old u) = s+2 :=
    (hold u).imp (congrArg Fin.val) (congrArg Fin.val)
  have cMid (e) (i : Fin s) : slot (midLabel R (e, i)) = i.val + 2 :=
    hc _ (route R e).property _
  have hmid : Injective (midLabel R) := by
    rintro ⟨e, i⟩ ⟨f, j⟩ he
    have hij := (cMid e i).symm.trans ((congrArg slot he).trans (cMid f j))
    obtain rfl : i = j := Fin.ext (Nat.add_right_cancel hij)
    have hef := R.hmid _ (route R e).property _ (route R f).property i he
    obtain rfl : e = f := R.P.equivFin.symm.injective (Subtype.ext hef)
    rfl
  refine hpin.sumElim (old.injective.sumElim hmid ?_) ?_
  · intro u ⟨e, i⟩ he
    have hu := cOld u
    have hm := cMid e i
    rw [← he] at hm
    have := i.isLt
    omega
  · intro a v he
    have ha := cPin a
    rcases v with u | ⟨e, i⟩
    · have eq : slot (pinLabel R a) = slot (old u) := congrArg slot he
      have hu := cOld u
      omega
    · have eq : slot (pinLabel R a) = slot (midLabel R (e,i)) := congrArg slot he
      have hm := cMid e i
      have := i.isLt
      omega

private theorem shadowContained {U : Type} (R : Routes G s) (Q : Pattern U (Fin R.P.card))
    (old : U ↪ V) (hl : ∀ e, old (Q.left e) = (route R e).val (rLeft s))
    (hr : ∀ e, old (Q.right e) = (route R e).val (rRight s))
    (hold : ∀ u, (Q.side u = 0 ∧ R.color (old u) = rLeft s ∧ G.Adj R.poleL (old u)) ∨
      (Q.side u = 1 ∧ R.color (old u) = rRight s ∧ G.Adj R.poleR (old u))) : Q.pinned s ⊑ G := by
  let f : Node U (Fin R.P.card) s → V := Sum.elim (pinLabel R) (Sum.elim old (midLabel R))
  -- Point j of the substituted edge is at offset j+1 on its route.
  have point_eq (e) (j : Fin (s+2)) : f (Q.point s e j) = (route R e).val j.castSucc.succ := by
    cases j using Fin.cases with
    | zero => rw [Q.point_zero]; exact hl e
    | succ j =>
      cases j using Fin.lastCases with
      | last => rw [Fin.succ_last, Q.point_last]; exact hr e
      | cast i => rw [Q.point_mid]; rfl
  apply Q.pinned_contained f (labels_injective R old (fun u =>
    (hold u).imp (fun h => h.2.1) (fun h => h.2.1)))
  · intro u
    rcases hold u with ⟨hs, _, hu⟩ | ⟨hs, _, hu⟩ <;> rw [hs] <;> exact hu
  · intro e i
    simp only [point_eq]
    exact R.hadj _ (route R e).property i.castSucc.succ

/-- The shadow has one edge per route and uses at most two pole neighborhoods. -/
theorem Routes.shadow {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : ℕ} (R : Routes G s) :
    ∃ n : ℕ, ∃ Q : Pattern (Fin n) (Fin R.P.card), n ≤ 2 * G.maxDegree ∧ Q.pinned s ⊑ G := by
  classical
  let L := R.P.image (fun p => p (rLeft s))
  let H := R.P.image (fun p => p (rRight s))
  let W := L ∪ H
  have hL (v : V) (hv : v ∈ L) : R.color v = rLeft s ∧ G.Adj R.poleL v := by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hv
    refine ⟨R.hcolor p hp _, ?_⟩
    rw [← R.hstart p hp]
    exact R.hadj p hp 0
  have hH (v : V) (hv : v ∈ H) : R.color v = rRight s ∧ G.Adj R.poleR v := by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hv
    refine ⟨R.hcolor p hp _, ?_⟩
    rw [← R.hfinish p hp]
    exact (R.hadj p hp (Fin.last (s+2))).symm
  have size (S : Finset V) (v : V) (h : ∀ w ∈ S, G.Adj v w) : S.card ≤ G.maxDegree :=
    (card_le_card (show S ⊆ G.neighborFinset v from fun w hw =>
      (G.mem_neighborFinset v w).2 (h w hw))).trans (G.degree_le_maxDegree v)
  have small : W.card ≤ 2 * G.maxDegree := by
    rw [two_mul]
    exact (card_union_le L H).trans (add_le_add (size L _ (fun v hv => (hL v hv).2))
      (size H _ (fun v hv => (hH v hv).2)))
  let old : Fin W.card ↪ V := ⟨fun u => (W.equivFin.symm u).val,
    Subtype.val_injective.comp W.equivFin.symm.injective⟩
  let left (e : Fin R.P.card) := W.equivFin ⟨(route R e).val (rLeft s),
    mem_union_left _ (mem_image_of_mem _ (route R e).property)⟩
  let right (e : Fin R.P.card) := W.equivFin ⟨(route R e).val (rRight s),
    mem_union_right _ (mem_image_of_mem _ (route R e).property)⟩
  have hl (e) : old (left e) = (route R e).val (rLeft s) := by simp [old, left]
  have hr (e) : old (right e) = (route R e).val (rRight s) := by simp [old, right]
  have hRL : rRight s ≠ rLeft s := by
    intro he
    have : s + 2 = 1 := congrArg Fin.val he
    omega
  let side (u : Fin W.card) : Fin 2 := if R.color (old u) = rLeft s then 0 else 1
  let Q : Pattern (Fin W.card) (Fin R.P.card) := {
    left := left, right := right, side := side
    side_left := fun e => if_pos ((congrArg R.color (hl e)).trans (R.hcolor _ (route R e).property _))
    side_right := fun e => by simp only [side, hr, R.hcolor _ (route R e).property, if_neg hRL]
    edge_inj := by
      intro e f he
      apply R.P.equivFin.symm.injective
      apply Subtype.ext
      apply R.hends _ (route R e).property _ (route R f).property
      · simpa only [hl] using congrArg old (congrArg Prod.fst he : left e = left f)
      · simpa only [hr] using congrArg old (congrArg Prod.snd he : right e = right f) }
  have old_spec (u) :
      (Q.side u = 0 ∧ R.color (old u) = rLeft s ∧ G.Adj R.poleL (old u)) ∨
      (Q.side u = 1 ∧ R.color (old u) = rRight s ∧ G.Adj R.poleR (old u)) := by
    have hu : old u ∈ L ∪ H := (W.equivFin.symm u).property
    rcases mem_union.mp hu with h | h
    · have hv := hL _ h
      exact Or.inl ⟨if_pos hv.1, hv⟩
    · have hv := hH _ h
      exact Or.inr ⟨if_neg (fun he => hRL (hv.1.symm.trans he)), hv⟩
  exact ⟨W.card, Q, small, shadowContained R Q old hl hr old_spec⟩

end Erdos571.TwoPin
