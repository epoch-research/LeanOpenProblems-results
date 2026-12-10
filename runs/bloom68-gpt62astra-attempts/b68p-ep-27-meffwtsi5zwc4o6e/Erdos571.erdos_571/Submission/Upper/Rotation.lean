import Submission.Upper.Goals

/-! Rotate an ordered pair of walks with common endpoints, moving one edge
across each end.  The rotation is on walks, without any simplicity condition. -/
namespace TuranLift
namespace RotationProof
open Finset

variable {V : Type} {G : SimpleGraph V} {h : ℕ}

private abbrev Path (V : Type) (h : ℕ) := Fin (h+2) → V
private abbrev pen (h : ℕ) := (Fin.last h).castSucc

private def slide (p q : Path V h) : Path V h := Fin.snoc (Fin.tail p) (q (pen h))
private def prepend (p q : Path V h) : Path V h := Fin.cons (p 1) (Fin.init q)

private theorem slide_zero (p q : Path V h) : slide p q 0 = p 1 := by
  simp [slide, Fin.tail]

private theorem slide_pen (p q : Path V h) : slide p q (pen h) = p (Fin.last (h+1)) := by
  simp [slide, pen, Fin.tail]

private theorem prepend_one (p q : Path V h) : prepend p q 1 = q 0 := by
  simp [prepend, Fin.init]

private theorem prepend_last (p q : Path V h) : prepend p q (Fin.last (h+1)) = q (pen h) := by
  simp [prepend, Fin.init, pen]

private theorem slide_ok {p q : Path V h} (hp : WalkOK G p) (hq : WalkOK G q)
    (hl : p (Fin.last (h+1)) = q (Fin.last (h+1))) : WalkOK G (slide p q) := by
  intro i
  cases i using Fin.lastCases with
  | last =>
    simpa only [slide, Fin.snoc_castSucc, Fin.tail, Fin.succ_last, Fin.snoc_last, hl] using
      (hq (Fin.last h)).symm
  | cast i =>
    simpa only [slide, Fin.succ_castSucc, Fin.snoc_castSucc, Fin.tail] using hp i.succ

private theorem prepend_ok {p q : Path V h} (hp : WalkOK G p) (hq : WalkOK G q)
    (hz : p 0 = q 0) : WalkOK G (prepend p q) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    simpa only [prepend, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_one, Fin.init,
      Fin.succ_zero_eq_one, hz] using (hp 0).symm
  | succ i =>
    simpa only [prepend, Fin.castSucc_succ, Fin.cons_succ, Fin.init] using hq i.castSucc

private theorem restore_head {p q : Path V h} (hz : q 0 = p 0) :
    prepend (prepend p q) (slide p q) = p := by
  change Fin.cons (prepend p q 1) (Fin.init (slide p q)) = p
  rw [prepend_one, slide, Fin.init_snoc, hz, Fin.cons_self_tail]

private theorem restore_end {p q : Path V h} (hl : p (Fin.last (h+1)) = q (Fin.last (h+1))) :
    slide (prepend p q) (slide p q) = q := by
  change Fin.snoc (Fin.tail (prepend p q)) (slide p q (pen h)) = q
  rw [slide_pen, prepend, Fin.tail_cons, hl, Fin.snoc_init_self]

@[ext] private structure Twin (G : SimpleGraph V) (h : ℕ) where
  p : Path V h
  q : Path V h
  p_ok : WalkOK G p
  q_ok : WalkOK G q
  start_eq : p 0 = q 0
  end_eq : p (Fin.last (h+1)) = q (Fin.last (h+1))

private def Twin.swap (t : Twin G h) : Twin G h :=
  ⟨t.q, t.p, t.q_ok, t.p_ok, t.start_eq.symm, t.end_eq.symm⟩

private def Twin.roll (t : Twin G h) : Twin G h :=
  ⟨slide t.p t.q, prepend t.p t.q, slide_ok t.p_ok t.q_ok t.end_eq,
   prepend_ok t.p_ok t.q_ok t.start_eq, by simp [slide_zero, prepend],
   by simp [slide, prepend_last]⟩

private abbrev Marked (G : SimpleGraph V) (h : ℕ) (i j : Fin (h+2)) (R : V → V → Prop) :=
  {t : Twin G h // R (t.p i) (t.q j)}

/-- Undo the rotation by rotating the swapped pair and swapping back. -/
private def rollEquiv (G : SimpleGraph V) (h : ℕ) (R : V → V → Prop) :
    Marked G h 1 (pen h) R ≃ Marked G h 0 (Fin.last (h+1)) R where
  toFun t := ⟨t.val.roll, by
    change R (slide t.val.p t.val.q 0) (prepend t.val.p t.val.q (Fin.last (h+1)))
    simpa only [slide_zero, prepend_last] using t.property⟩
  invFun t := ⟨t.val.swap.roll.swap, by
    change R (prepend t.val.q t.val.p 1) (slide t.val.q t.val.p (pen h))
    simpa only [prepend_one, slide_pen] using t.property⟩
  left_inv t := Subtype.ext (Twin.ext (restore_head t.val.start_eq.symm) (restore_end t.val.end_eq))
  right_inv t := Subtype.ext (Twin.ext (restore_end t.val.end_eq.symm) (restore_head t.val.start_eq))

section Count
variable [Fintype V] (G : SimpleGraph V) (h : ℕ) (i j : Fin (h+2)) (R : V → V → Prop)

private noncomputable def fiber (x y : V) : Finset (Path V h × Path V h) := by
  classical exact ((walks G (h+1) x y) ×ˢ (walks G (h+1) x y)).filter fun a => R (a.1 i) (a.2 j)

private abbrev Labeled := Σ x : V, Σ y : V, ↥(fiber G h i j R x y)

private theorem mem_fiber {x y : V} {p q : Path V h} : (p,q) ∈ fiber G h i j R x y ↔
    (WalkOK G p ∧ p 0 = x ∧ p (Fin.last (h+1)) = y) ∧
    (WalkOK G q ∧ q 0 = x ∧ q (Fin.last (h+1)) = y) ∧ R (p i) (q j) := by
  classical simp only [fiber, mem_filter, mem_product, walks, mem_univ, true_and, and_assoc]

/-- The endpoint labels in the double sum are determined by the walks. -/
private def forgetLabels : Labeled G h i j R ≃ Marked G h i j R where
  toFun
    | ⟨_, _, ⟨⟨p,q⟩, hu⟩⟩ => by
      have info := (mem_fiber G h i j R).mp hu
      exact ⟨⟨p,q,info.1.1,info.2.1.1,info.1.2.1.trans info.2.1.2.1.symm,
        info.1.2.2.trans info.2.1.2.2.symm⟩,info.2.2⟩
  invFun t := ⟨t.val.p 0, t.val.p (Fin.last (h+1)), ⟨(t.val.p,t.val.q),
    (mem_fiber G h i j R).mpr ⟨⟨t.val.p_ok,rfl,rfl⟩,
      ⟨t.val.q_ok,t.val.start_eq.symm,t.val.end_eq.symm⟩,t.property⟩⟩⟩
  left_inv := by
    rintro ⟨x,y,⟨⟨p,q⟩,hu⟩⟩
    obtain ⟨⟨_,rfl,rfl⟩,_,_⟩ := (mem_fiber G h i j R).mp hu
    rfl
  right_inv := by rintro ⟨t,ht⟩; rfl

private theorem card_labeled : Fintype.card (Labeled G h i j R) = stat G (h+1) i j R := by
  classical
  change _ = ∑ x, ∑ y, (fiber G h i j R x y).card
  calc
    _ = ∑ x, Fintype.card (Σ y : V, ↥(fiber G h i j R x y)) := Fintype.card_sigma
    _ = _ := sum_congr rfl fun x _ => Fintype.card_sigma.trans
      (sum_congr rfl fun y _ => Fintype.card_coe _)

end Count
end RotationProof

open RotationProof in
theorem rotate : TuranLift.Rotate := by
  classical
  intro V _ G h R
  let e := (forgetLabels G h 1 (pen h) R).trans ((rollEquiv G h R).trans
    (forgetLabels G h 0 (Fin.last (h+1)) R).symm)
  exact (card_labeled G h 1 (pen h) R).symm.trans
    ((Fintype.card_congr e).trans (card_labeled G h 0 (Fin.last (h+1)) R))

end TuranLift
