import Submission.DisjointChoice

/-! Finite terminals on the two sides and at both apices, and pairwise internally disjoint routes
between every prescribed pair of port vertices. -/

namespace Erdos571.HighLift
open Fintype (card)
open Function SimpleGraph Finset

/-- The named terminals consist of port vertices on the left and right, and two apices. -/
def termFn {X Y V : Type*} (zL zR : V) (left : X → V) (right : Y → V) :
    (X ⊕ Y) ⊕ Bool → V
  | .inl (.inl x) => left x
  | .inl (.inr y) => right y
  | .inr true => zL
  | .inr false => zR

lemma injective_termFn {X Y V : Type*} {zL zR : V} {left : X → V} {right : Y → V}
    (hz : zL ≠ zR) (hl : Injective left) (hr : Injective right)
    (hlr : ∀ x y, left x ≠ right y) (hlZ : ∀x, left x ≠ zL ∧ left x ≠ zR)
    (hrZ : ∀y, right y ≠ zL ∧ right y ≠ zR) : Injective (termFn zL zR left right) := by
  rintro ((a|a)|a) ((b|b)|b) hab
  · exact congrArg Sum.inl (congrArg Sum.inl (hl hab))
  · exact (hlr _ _ hab).elim
  · cases b
    · exact ((hlZ a).2 hab).elim
    · exact ((hlZ a).1 hab).elim
  · exact (hlr _ _ hab.symm).elim
  · exact congrArg Sum.inl (congrArg Sum.inr (hr hab))
  · cases b
    · exact ((hrZ a).2 hab).elim
    · exact ((hrZ a).1 hab).elim
  · cases a
    · exact ((hlZ b).2 hab.symm).elim
    · exact ((hlZ b).1 hab.symm).elim
  · cases a
    · exact ((hrZ b).2 hab.symm).elim
    · exact ((hrZ b).1 hab.symm).elim
  · cases a <;> cases b
    · rfl
    · exact (hz hab.symm).elim
    · exact (hz hab).elim
    · rfl

/-- A length-`s` route on `s+1` ordered vertices. -/
abbrev Route {V : Type*} (G : SimpleGraph V) (s : ℕ) (u v : V) :=
  {p : Fin (s+1) → V // p 0 = u ∧ p (Fin.last s) = v ∧
    ∀ i : Fin s, G.Adj (p i.castSucc) (p i.succ)}

/-- If walks joining all required named-terminal pairs can avoid a bounded number of forbidden
sites, we can choose walks whose interiors are globally injective and avoid every terminal. -/
lemma chooseRoutes {W E V : Type*} [Fintype W] [Fintype E] {G : SimpleGraph V} {k M : ℕ}
    (t : W ↪ V) (u v : E → W) (hM : card W + card E * k ≤ M)
    (h : ∀ e (Z : Finset V), Z.card ≤ M →
      ∃ p : Route G (k+1) (t (u e)) (t (v e)), Injective p.val ∧
        ∀ i : Fin (k+2), 0 < i.val → i.val < k+1 → p.val i ∉ Z) :
    ∃ p : ∀ e, Route G (k+1) (t (u e)) (t (v e)),
      Injective (fun ei : E × Fin k => (p ei.1).val ei.2.castSucc.succ) ∧
      ∀ e (i : Fin k) w, (p e).val i.castSucc.succ ≠ t w := by
  classical
  let T := univ.image t
  let φ (e : E) (p : Route G (k+1) (t (u e)) (t (v e))) (i : Fin k) := p.val i.castSucc.succ
  obtain ⟨f, hfi, hT⟩ := disjointSelection φ T (by
    intro e Z hZ
    have hc : T.card = card W := by
      dsimp only [T]; rw [card_image_of_injective _ t.injective, card_univ]
    obtain ⟨p,hpi,hpZ⟩ := h e Z (hZ.trans (by simpa only [hc,Fintype.card_fin] using hM))
    refine ⟨p, hpi.comp (fun a b hab => ?_), fun i => hpZ i.castSucc.succ (by simp) (by simpa only [Fin.val_succ, Fin.val_castSucc, Nat.add_lt_add_iff_right] using i.isLt)⟩
    exact Fin.castSucc_injective _ ((Fin.succ_injective _) hab))
  refine ⟨f, hfi, fun e i w he => hT e i <| mem_image.mpr ⟨w,mem_univ _,he.symm⟩⟩

end Erdos571.HighLift
