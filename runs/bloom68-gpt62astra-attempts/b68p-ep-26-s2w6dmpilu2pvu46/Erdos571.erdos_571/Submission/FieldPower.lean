import Submission.Model

/-! Edges of a clean power are distinct labelled pairs; restricting a clean power to
any injectively enumerated tuple of copies gives a copy of the smaller power. -/

namespace E571.FieldConstruction
open Function
noncomputable section

def forgetCopy (F : Cell) {t : ℕ} : (F.pow t).V → F.R ⊕ F.U := Sum.map id Prod.snd

theorem forget_lift (F : Cell) {t : ℕ} (i : Fin t) (v : F.R ⊕ F.U) :
    forgetCopy F (F.lift i v) = v := by cases v <;> rfl

theorem power_edges_injective (F : Cell) (t : ℕ) :
    Injective (fun e : (F.pow t).E ↦ ((F.pow t).l e, (F.pow t).r e)) := by
  rintro ⟨i,e⟩ ⟨j,e'⟩ h
  change (F.lift i (F.l e), F.lift i (F.r e)) = (F.lift j (F.l e'), F.lift j (F.r e')) at h
  have hl := congrArg Prod.fst h
  have hr := congrArg Prod.snd h
  dsimp only at hl hr
  have he : e = e' := F.inj <| Prod.ext
    (by simpa only [forget_lift] using congrArg (forgetCopy F) hl)
    (by simpa only [forget_lift] using congrArg (forgetCopy F) hr)
  subst e'
  rcases F.privateEnd e with ⟨u,hu⟩ | ⟨u,hu⟩
  · have hij : i = j := by simpa [hu, Cell.lift] using hl
    rw [hij]
  · have hij : i = j := by simpa [hu, Cell.lift] using hr
    rw [hij]

def selectCopies (F : Cell) {h t : ℕ} (s : Fin h ↪ Fin t) : (F.pow h).V ↪ (F.pow t).V where
  toFun := Sum.map id (Prod.map s id)
  inj' := Sum.map_injective.mpr ⟨injective_id, s.injective.prodMap injective_id⟩

theorem select_lift (F : Cell) {h t : ℕ} (s : Fin h ↪ Fin t) (i : Fin h) (v : F.R ⊕ F.U) :
    selectCopies F s (F.lift i v) = F.lift (s i) v := by cases v <;> rfl

theorem select_adj (F : Cell) {h t : ℕ} {V : Type} (G : SimpleGraph V)
    (g : (F.pow t).V ↪ V) (hg : ∀ e, G.Adj (g ((F.pow t).l e)) (g ((F.pow t).r e)))
    (s : Fin h ↪ Fin t) (e : (F.pow h).E) :
    G.Adj (g (selectCopies F s ((F.pow h).l e))) (g (selectCopies F s ((F.pow h).r e))) := by
  rcases e with ⟨i,d⟩
  change G.Adj (g (selectCopies F s (F.lift i (F.l d)))) (g (selectCopies F s (F.lift i (F.r d))))
  rw [select_lift, select_lift]
  exact hg (s i,d)

end
end E571.FieldConstruction
