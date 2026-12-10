import Submission.Upper.LargeRoomy

/-! The large-moment case: choose compatible walks, then read a layout from
the two pivots and the positions adjacent to them. -/
namespace TuranLift
namespace LargeProof
open Finset Function

abbrev penult (h : ℕ) : Fin (h+2) := ⟨h, by omega⟩

/-- A common pair of pivots and an assignment of clean bridges, satisfying
all the antipodal roominess constraints indexed by `E`. -/
theorem select_bridges (rot : Rotate) {I E V : Type} [Fintype I] [Fintype E] [Fintype V]
    (G : SimpleGraph V) (h n : ℕ) (a b : E → I) (hne : ∀ e, a e ≠ b e)
    (hd : (Fintype.card I ^ 2 + Fintype.card E * (n+2)^2) * bad G (h+1) < mom G (h+1)) :
    ∃ x y, ∃ u : I → walks G (h+1) x y,
      (∀ i j, i ≠ j → Clean (u i).val (u j).val) ∧
      ∀ e, Roomy G (h+1) ((u (a e)).val 1) ((u (b e)).val (penult h)) n := by
  classical
  let Q := fun v w => ¬Roomy G (h+1) v w n
  have rotated : stat G (h+1) 1 (penult h) Q ≤ (n+2)^2 * bad G (h+1) := by
    rw [rot G h Q]
    exact stat_ends_le G (h+1) n
  let cost (x y : V) := Fintype.card I ^ 2 * badAt G (h+1) x y +
    Fintype.card E * statAt G (h+1) 1 (penult h) Q x y
  have good : ∃ x y, cost x y < (walks G (h+1) x y).card^2 := by
    by_contra! hall
    have hc := calc
      mom G (h+1) ≤ ∑ x, ∑ y, cost x y := sum_le_sum fun x _ => sum_le_sum fun y _ => hall x y
      _ = Fintype.card I ^ 2 * bad G (h+1) + Fintype.card E * stat G (h+1) 1 (penult h) Q := by
        simp only [cost, bad_eq_sum, stat_eq_sum, mul_sum, sum_add_distrib]
      _ ≤ Fintype.card I ^ 2 * bad G (h+1) + Fintype.card E * ((n+2)^2 * bad G (h+1)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ rotated) _
      _ = (Fintype.card I ^ 2 + Fintype.card E * (n+2)^2) * bad G (h+1) := by ring
    exact (not_le_of_gt hd) hc
  obtain ⟨x, y, hxy⟩ := good
  obtain ⟨u, hc, hr⟩ := avoid_pairs_edges (walks G (h+1) x y) a b hne
    (fun p q => ¬Clean p q) (fun p q => Q (p 1) (q (penult h))) hxy
  exact ⟨x, y, u, fun i j hij => not_not.mp (hc i j hij), fun e => not_not.mp (hr e)⟩

/-- Orient pattern edges from their false to their true side for sampling. -/
def falseEnd {W E : Type} (P : Pattern W E) (e : E) : W :=
  if P.side (P.lo e) then P.hi e else P.lo e

def trueEnd {W E : Type} (P : Pattern W E) (e : E) : W :=
  if P.side (P.lo e) then P.lo e else P.hi e

theorem ends_ne {W E : Type} (P : Pattern W E) (hp : P.Proper) (e : E) :
    falseEnd P e ≠ trueEnd P e := by
  have hne : P.lo e ≠ P.hi e := fun he => hp e (congrArg P.side he)
  cases h : P.side (P.lo e) <;> simp [falseEnd, trueEnd, h, hne, hne.symm]

/-- Interior position adjacent to the pivot on the given side. -/
def pick (h : ℕ) : Bool → Fin (h+2)
  | false => 1
  | true => penult h

private theorem pick_interior {h : ℕ} (hh : 0 < h) (b : Bool) :
    pick h b ≠ 0 ∧ pick h b ≠ Fin.last (h+1) := by
  cases b <;> simp [pick, penult, Fin.ext_iff] <;> omega

private theorem layout_of_bridges {W E V : Type} [Fintype W] [Fintype E] [Fintype V]
    (P : Pattern W E) (hp : P.Proper) (h : ℕ) (hh : 0 < h) (G : SimpleGraph V) (x y : V)
    (u : Bool ⊕ W → walks G (h+1) x y)
    (hc : ∀ i j, i ≠ j → Clean (u i).val (u j).val)
    (hr : ∀ e, Roomy G (h+1) ((u (.inr (falseEnd P e))).val 1)
      ((u (.inr (trueEnd P e))).val (penult h)) (Fintype.card (EV W E h))) : Layout P h G := by
  classical
  have spec (i : Bool ⊕ W) := walk_spec (u i).property
  have simple (i : Bool ⊕ W) : Injective (u i).val := by
    by_cases hi : i = .inl false
    · subst i
      exact (hc (.inl false) (.inl true) (by simp)).1
    · exact (hc i (.inl false) hi).1
  let apex (b : Bool) : V := if b then y else x
  let tip (w : W) : V := (u (.inr w)).val (pick h (P.side w))
  have hxy : x ≠ y := by
    intro he
    have he' := simple (.inl false) ((spec (.inl false)).2.1.trans (he.trans (spec (.inl false)).2.2.symm))
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last, Nat.zero_ne_add_one] at he'
  have ai : Injective apex := by
    intro b c he
    cases b <;> cases c
    · rfl
    · exact (hxy he).elim
    · exact (hxy he.symm).elim
    · rfl
  have sep (w : W) (b : Bool) : tip w ≠ apex b := by
    intro he
    obtain ⟨h0, hlast⟩ := pick_interior hh (P.side w)
    cases b with
    | false => exact h0 (simple (.inr w) (he.trans (spec (.inr w)).2.1.symm))
    | true => exact hlast (simple (.inr w) (he.trans (spec (.inr w)).2.2.symm))
  have ti : Injective tip := by
    intro w w' he
    by_contra hne
    have hn : (Sum.inr w : Bool ⊕ W) ≠ .inr w' := fun e => hne (Sum.inr.inj e)
    have endpos := ((hc _ _ hn).2.2 (pick h (P.side w)) (pick h (P.side w')) he).2
    exact endpos.elim (pick_interior hh _).1 (pick_interior hh _).2
  let f : Bool ⊕ W ↪ V := {
    toFun := Sum.elim apex tip
    inj' := by
      rintro (b | w) (c | v) he
      · exact congrArg Sum.inl (ai he)
      · exact (sep v b he.symm).elim
      · exact (sep w c he).elim
      · exact congrArg Sum.inr (ti he) }
  refine ⟨f, ?_, ?_⟩
  · intro w
    change G.Adj (apex (P.side w)) ((u (.inr w)).val (pick h (P.side w)))
    cases hs : P.side w with
    | false =>
      change G.Adj x ((u (.inr w)).val 1)
      simpa only [Fin.castSucc_zero, Fin.succ_zero_eq_one, (spec (.inr w)).2.1] using
        (spec (.inr w)).1 0
    | true =>
      change G.Adj y ((u (.inr w)).val (penult h))
      have ha : G.Adj ((u (.inr w)).val (Fin.last (h+1))) ((u (.inr w)).val (penult h)) :=
        ((spec (.inr w)).1 (Fin.last h)).symm
      simpa only [(spec (.inr w)).2.2] using ha
  · intro e
    change Roomy G (h+1) (tip (P.lo e)) (tip (P.hi e)) _
    cases hlo : P.side (P.lo e) <;> cases hhi : P.side (P.hi e)
    · exact (hp e (hlo.trans hhi.symm)).elim
    · simpa [tip, pick, falseEnd, trueEnd, hlo, hhi] using hr e
    · simpa [tip, pick, falseEnd, trueEnd, hlo, hhi] using roomy_flip (hr e)
    · exact (hp e (hlo.trans hhi.symm)).elim

end LargeProof

open LargeProof in
theorem largeLayout_of_rotate (rot : TuranLift.Rotate) : TuranLift.LargeLayout := by
  classical
  intro W E _ _ P hp h hh
  let n := Fintype.card (EV W E h)
  refine ⟨Fintype.card (Bool ⊕ W)^2 + Fintype.card E * (n+2)^2, ?_⟩
  intro V _ G hd
  let a (e : E) : Bool ⊕ W := .inr (falseEnd P e)
  let b (e : E) : Bool ⊕ W := .inr (trueEnd P e)
  obtain ⟨x, y, u, hc, hr⟩ := select_bridges rot G h n a b
    (fun e he => ends_ne P hp e (Sum.inr.inj he)) hd
  exact LargeProof.layout_of_bridges P hp h hh G x y u hc hr

end TuranLift
