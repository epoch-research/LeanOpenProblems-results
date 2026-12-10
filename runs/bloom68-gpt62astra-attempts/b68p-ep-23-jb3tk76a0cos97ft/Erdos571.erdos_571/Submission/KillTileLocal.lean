import Submission.KillTileInsert

namespace E571.KillTile
open Filter Finset Chain Chain.Word Chain.Piece
noncomputable section

/-- Fixed-interval guarded tile elimination. The only smaller-target input
is `ready`; the loss, two request denominators, budgets and slice counts are
set before the world and its atypical vertices are chosen. -/
theorem fixed {P B K t l h : ℕ} {W : Word} {b : Bool} {out : Goal}
    (el : W.Eligible P B) (ht : 0 < t)
    (finish : ∀ {n} (H : Host n), W.Occurs H b t → out H)
    (ready : ReadyBelow P B K out W b) (ok : W.Valid l h) (L : ℕ) :
    ∀ᶠ w : World K in World.large P B K, ¬out w.H →
      ¬TileSignal W b l h w.H w.d (threshold W l h t) L := by
  classical
  let C := frameCost W ok K L
  let q := powerAt W l h C K t
  let den := denAt W l h C K t
  let sz := budget W l h C K t
  have asks (e : End) := eventual_request ok el ready e (q e) (ht.trans_le (le_powerAt ..)) (den e) sz (loss W l h K L)
  filter_upwards [asks .left,asks .right,World.eventually_degree P B K 1] with w hl hr hd
  intro no signal
  obtain ⟨EL,hL,askL⟩ := hl no
  obtain ⟨ER,hR,askR⟩ := hr no
  let E : End → Finset (Fin w.n) | .left => EL | .right => ER
  obtain ⟨F,good⟩ := find_fibre ok w.reg w.hn hd E (by rintro (_|_) <;> assumption) signal
  have hs (e : End) (ex : W.Exits l h e) : w.H.side (F.anchor ok e) = side W.k b (W.penult l h e) :=
    ((F.copy F.mem).side (pen ok e)).trans (congrArg (side W.k b) (pen_val ok e ex))
  obtain ⟨S⟩ := F.fit ok w.reg hd (t := t) (by
    intro e ex; cases e
    · exact askL ex _ (good .left) (hs _ ex)
    · exact askR ex _ (good .right) (hs _ ex))
  exact no (finish _ (S.occurs ht le_rfl))

end
end E571.KillTile
