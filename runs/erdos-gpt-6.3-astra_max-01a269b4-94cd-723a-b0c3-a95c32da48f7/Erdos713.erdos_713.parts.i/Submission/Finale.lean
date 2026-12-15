import Submission.Stage
import Submission.Reshoot
import Submission.Hinge
import Submission.Cross
import Submission.Wire
import Submission.Pentagon
import Submission.Echo
import Submission.Extract

/-!
# Excluding the dimension model

Combining the two wings gives 121 distinct positions. For every one of
the 30 groups of simultaneous projections the label and the four inputs
have rank six. These are exactly the conditions excluded on the canvas.
-/
namespace EP713
open scoped Classical
variable {V : Type} {F : Canvas V} {w t : Wing V}

namespace Duet

lemma separate (h : Duet F w t) (i j : Fin 5) (n m : Fin 12) :
    (w.get i).p (n.val+1) ≠ (t.get j).p (m.val+1) := by
  by_cases hi : i ≠ 4
  · exact h.different hi n m
  by_cases hj : j ≠ 4
  · exact (h.flip.different hj m n).symm
  rw [not_not.mp hi,not_not.mp hj]
  change w.e.p (n.val+1) ≠ t.e.p (m.val+1)
  rcases lt_or_eq_of_le (show n.val+1 ≤ 12 by omega) with hn|hn
  · exact h.proper_end (by omega) hn (by omega)
  rcases lt_or_eq_of_le (show m.val+1 ≤ 12 by omega) with hm|hm
  · exact (h.flip.proper_end (by omega) hm (by omega)).symm
  rw [hn,hm]
  exact h.out

lemma injective (h : Duet F w t) : Function.Injective (seen (w.a.p 0) (showWing w t)) := by
  have start (b : Bool) (i : Fin 5) (n : Fin 12) :
      w.a.p 0 ≠ (showWing w t b i).p (n.val+1) := by
    cases b
    · exact h.left.distinct.ne (show (none : Frame) ≠ some (i,n) by simp)
    · rw [← h.source]
      exact h.right.distinct.ne (show (none : Frame) ≠ some (i,n) by simp)
  rintro (_|⟨a,i,n⟩) (_|⟨b,j,m⟩) e
  · rfl
  · exact (start b j m e).elim
  · exact (start a i n e.symm).elim
  · cases a <;> cases b
    · have g : some (i,n) = some (j,m) := h.left.distinct e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj g)
      rfl
    · exact (h.separate i j n m e).elim
    · exact (h.flip.separate i j n m e).elim
    · have g : some (i,n) = some (j,m) := h.right.distinct e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj g)
      rfl

theorem impossible (h : Duet F w t) : False := by
  refine stage_block F (w.a.p 0) (showWing w t) ?_ ?_ h.injective
  · rintro (_|_) i
    · exact h.left.chain i
    · have e := h.right.chain i
      rw [h.source] at e
      exact e
  · intro i
    fin_cases i
    · exact h.left.outer
    · exact h.shared (i:=1) (by decide) (by decide)
    · exact h.shared (i:=2) (by decide) (by decide)
    · exact h.shared (i:=3) (by decide) (by decide)
    · exact h.right.outer
end Duet

theorem canvas_false (F : Canvas V) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,H⟩ := hinge F
  obtain ⟨s,hs⟩ := H.puzzle.stroke
  obtain ⟨w,hw⟩ := pentagon hs
  obtain ⟨t,ht⟩ := hw.echo
  exact ht.impossible

theorem world_false (W : World V) : False := by
  obtain ⟨F⟩ := W.canvas
  exact canvas_false F

end EP713
