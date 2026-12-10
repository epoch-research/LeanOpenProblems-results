import Submission.Piece17.Open
import Submission.Replica17.Grid.Topo16Global

/-! The nontrivial component link in a bounded piece window is exactly the arm graph
of the square-mesh obstruction. -/
namespace Topo16

/-- No bounded chart of pieces can satisfy the arm-forest conclusion on its square. -/
theorem squareRefuter : Piece17.SquareRefuter := by
  intro R hR J _ F G w
  have hc : sq R = Piece17.closedSquare R := Set.ext fun _ => Piece17.mem_closedSquare.symm
  have ho : sqo R = Piece17.openSquare R := Set.ext fun _ => Piece17.mem_openSquare.symm
  have obstruct := global hR F (fun v => (w.compact v).isClosed)
  rw [hc, ho] at obstruct
  obtain ⟨p, hp, hcycle⟩ := obstruct w.covers w.small G w.edgesClosed
    (fun x _ _ _ h => w.endpoints x h) (fun x hx _ _ ha hb => w.reaches x hx ha hb) w.fincyc w.safe
  exact hcycle (w.armcut p hp)

end Topo16
