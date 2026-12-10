import Submission.TemplateModel
import Submission.TemplateNextPattern

/-! # The successor template at every strand count -/

noncomputable section
namespace Erdos571.Template
open Branch

namespace NextAux
variable (T : Pattern) (h : ℕ) {t : ℕ}

private abbrev Target (t : ℕ) := BV (T.LP t) (T.RP t) (T.Ed t) h

private def onOld (v : T.Vtx t) : Target T h t :=
  if hv : T.sideT v = false then .left ⟨v,hv⟩ else .right ⟨v,Bool.eq_true_of_not_eq_false hv⟩

private def onApex (t : ℕ) (b : Bool) : Target T h t := if b then .b else .a

/-- Old roots and the used apices are shared across all strands. The two
nonroot cases retain the strand, in the old vertex or in the edge label. -/
private def place : (pattern T h).Vtx t → Target T h t
  | .inl (.inl r) => onOld T h (.inl r)
  | .inl (.inr b) => onApex T h t b.val
  | .inr (s,.inl u) => onOld T h (.inr (s,u))
  | .inr (s,.inr (e,j)) => .mid (s,e) j

/-- Widen the apex coordinate to all of `Bool`. This lets us decode even a
vertex of the branch model representing an unused apex. -/
private abbrev Wide (t : ℕ) := (T.R ⊕ Bool) ⊕ Fin t × Nonroot T h

private def widen : (pattern T h).Vtx t ↪ Wide T h t :=
  ((Function.Embedding.refl T.R).sumMap (Function.Embedding.subtype _)).sumMap (.refl _)

private def oldKey : T.Vtx t → Wide T h t
  | .inl r => .inl (.inl r)
  | .inr (s,u) => .inr (s,.inl u)

private def key : Target T h t → Wide T h t
  | .left p => oldKey T h p.val
  | .right q => oldKey T h q.val
  | .a => .inl (.inr false)
  | .b => .inl (.inr true)
  | .mid (s,e) j => .inr (s,.inr (e,j))

private theorem key_old (v : T.Vtx t) : key T h (onOld T h v) = oldKey T h v := by
  unfold onOld; split <;> rfl

private theorem key_place (v : (pattern T h).Vtx t) : key T h (place T h v) = widen T h v := by
  rcases v with (r | ⟨b,hb⟩) | ⟨s, u | ⟨e,j⟩⟩
  · exact key_old T h (.inl r : T.Vtx t)
  · cases b <;> rfl
  · exact key_old T h (.inr (s,u))
  · rfl

private theorem place_injective : Function.Injective (@place T h t) := by
  intro x y he
  apply (widen T h).injective
  simpa only [key_place] using congrArg (key T h) he

private theorem onOld_side (v : T.Vtx t) : bSide (onOld T h v) = parity (oldHeight h (T.sideT v)) := by
  cases hv : T.sideT v <;> simp [onOld, hv, bSide, oldHeight, parity]

private theorem onApex_side (b : Bool) : bSide (onApex T h t b) = parity (oldHeight h b + 1) := by
  rw [parity_succ]
  cases b <;> rfl

private theorem place_side (v : (pattern T h).Vtx t) : bSide (place T h v) = (pattern T h).sideT v := by
  rcases v with (r | b) | ⟨s, u | ⟨e,j⟩⟩
  · exact onOld_side T h (.inl r : T.Vtx t)
  · exact onApex_side T h b.val
  · exact onOld_side T h (.inr (s,u))
  · rfl

private theorem onOld_L (d : T.Ed t) : onOld T h (T.L d) = .left (T.le d) := by
  simp [onOld, Pattern.le]

private theorem onOld_H (d : T.Ed t) : onOld T h (T.H d) = .right (T.re d) := by
  simp [onOld, Pattern.re]

private theorem place_old (s : Fin t) (v : T.R ⊕ T.U) :
    place T h ((pattern T h).liftV s (old T h v)) = onOld T h (T.liftV s v) := by
  cases v <;> rfl

/-- On a strand, the word of an old edge is exactly its certified route. -/
private theorem place_word (s : Fin t) (e : T.E) (i : Fin (h+2)) :
    place T h ((pattern T h).liftV s (word T h e i)) =
      route (h := h) (@T.le t) (@T.re t) (s,e) i := by
  cases i using Fin.cases with
  | zero =>
    rw [word_zero, place_old, route, Fin.cons_zero]
    exact onOld_L T h (s,e)
  | succ i =>
    cases i using Fin.lastCases with
    | last =>
      change place T h ((pattern T h).liftV s (word T h e (Fin.last (h+1)))) = _
      rw [word_last, place_old, route, Fin.cons_succ, Fin.snoc_last]
      exact onOld_H T h (s,e)
    | cast j => rw [word_mid, route, Fin.cons_succ, Fin.snoc_castSucc]; rfl

private theorem apex_adj (v : T.Vtx t) :
    BAdj (@T.le t) (@T.re t) h (onOld T h v) (onApex T h t (T.sideT v)) := by
  cases hv : T.sideT v with
  | false => simp [onOld, onApex, hv]; exact (BAdj.left _).symm
  | true => simp [onOld, onApex, hv]; exact (BAdj.right _).symm

private theorem raw_adj (s : Fin t) (d : Edge T h) : BAdj (@T.le t) (@T.re t) h
    (place T h ((pattern T h).liftV s (ends T h d).1))
    (place T h ((pattern T h).liftV s (ends T h d).2)) := by
  rcases d with u | ⟨e,i⟩
  · exact apex_adj T h (.inr (s,u))
  · simp only [ends, place_word]
    exact BAdj.step (s,e) i

theorem book_sub (t : ℕ) : BookSub (@T.le t) (@T.re t) h
    (@(pattern T h).L t) (@(pattern T h).H t) (@(pattern T h).sideT t) := by
  refine ⟨⟨place T h, place_injective T h⟩, ?_, place_side T h⟩
  rintro ⟨s,d⟩
  exact of_raw T h (P := fun x y => BAdj (@T.le t) (@T.re t) h
    (place T h ((pattern T h).liftV s x)) (place T h ((pattern T h).liftV s y)))
    BAdj.symm d (raw_adj T h s d)

end NextAux

/-- One successor pattern serves all positive strand counts. -/
theorem next_exists (T : Pattern) (h : ℕ) : ∃ N : Pattern,
    Fintype.card N.U = Fintype.card T.U + h * Fintype.card T.E ∧
    Fintype.card N.E = Fintype.card T.U + (h+1) * Fintype.card T.E ∧
    ∀ t : ℕ, 0<t → BookSub (@T.le t) (@T.re t) h (@N.L t) (@N.H t) (@N.sideT t) := by
  refine ⟨NextAux.pattern T h, ?_, ?_, fun t _ => NextAux.book_sub T h t⟩
  · change Fintype.card (T.U ⊕ (T.E × Fin h)) = _
    simp [Nat.mul_comm]
  · change Fintype.card (T.U ⊕ (T.E × Fin (h+1))) = _
    simp [Nat.mul_comm]

end Erdos571.Template
