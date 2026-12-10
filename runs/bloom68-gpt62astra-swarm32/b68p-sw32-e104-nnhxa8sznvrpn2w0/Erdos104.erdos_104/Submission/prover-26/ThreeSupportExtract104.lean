import Submission.ThreeSupportModel104
import Submission.CircleGridCap23
import Submission.CollisionESJoinClients104

/-! # Sampling an actual supported circle collision twice

The two projections of the first and second mark records refer to their original
roles. A shared role-three circuit gives dependence of all four input germs in
the first sample. In the class sample, the input wires and class labels are the
same as those of the retained pairs of marks.
-/

namespace Erdos104.ESCapture.ThreeSupport
open CircleThird SupportedSampling CircleCollisions8 Filter
open CircleGridCap23 CollisionRelation

noncomputable section

/-- Retain all true ordered collisions and put each pair of input roles in one
coordinate chart, still using the pool-wide projection fixed in `Initial`. -/
private abbrev stages (M : ℕ → Mark) (i : ℕ) :=
  CircleGridCap23.batch (M i) (projection M i) (pairs M i) (fun _ => ())

/-- Every fiber of the forget-prime projection on the sample is a pair of the
original marks; the four coordinates agree even before forming any quotient. -/
private theorem firstSlots (N : ℕ → ℕ) (M : ℕ → Mark) (S : Sample N (pairs M)) :
    (CollisionESJoin.array (stages M)).z S = (CircleThird.array M (pairs M) (projection M) NullLab).z S := by
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> rfl

/-- The first pass uses one forward and one reverse dependency at the actual
common third, not an arbitrary equation at crossed scalar pairs. -/
private theorem dependent {N : ℕ → ℕ} {M : ℕ → Mark} (S : Sample N (pairs M)) (h : Initial N M) :
    letI := S.baseTop ℂ
    let u := (CollisionESJoin.array (stages M)).z S
    ¬ AlgebraicIndependent (FieldAt U ℂ) (Fin.append (fun j => u (0,j)) (fun j => u (1,j))) := by
  let := S.baseTop ℂ
  dsimp only
  rw [firstSlots N M S]
  let v := (CircleThird.array M (pairs M) (projection M) NullLab).z S
  have ha := not_independent_of_collision_algebraic ((h S).third 0) ((h S).left 1)
  have he : Fin.append (fun j => v (0,j)) (fun j => v (1,j)) = ![v (0,0),v (0,1),v (1,0),v (1,1)] := by
    funext j
    fin_cases j <;> rfl
  exact he.symm ▸ ha

/-- Three genuine supported primary families supply the rank-three class sampler
on a subfamily of their original collisions, with the same two-record role order. -/
theorem extract : Extract := by
  classical
  intro D k N M F hg hr hh
  let S₀ := fullSampler hg (.of_forall hr)
  let X := fun i => alphabet (M i) (projection M i) 0
  let Y := fun i => alphabet (M i) (projection M i) 1
  obtain ⟨T,_,_,G,hsub,_,S,hgen⟩ := ESJoinClient.twoPass (stages M) S₀ hg X Y
    (.of_forall fun i => alphabet_card_le _ _ _ ((hr i).size 0))
    (.of_forall fun i => alphabet_card_le _ _ _ ((hr i).size 1))
    (.of_forall fun i _ hw => onGrid (M i) _ 0 hw)
    (.of_forall fun i _ hw => onGrid (M i) _ 1 hw)
    (.of_forall fun i => triCap (M i) _ (slope_separates _) (fun _ hw => hw) (fun _ => ()))
    (dependent S₀ hh)
  let lab : Labs G.kept := G.arr.label
  let A := CircleThird.array M G.kept (projection M) lab
  have he : A.z S = G.arr.z S := by
    funext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨{ kept := G.kept, sub := .of_forall hsub, sam := S, lab := lab, deg := T.D,
            eqn := G.arr.equation S G.polys T.D, generic := ?_ }⟩
  let := S.baseTop ℂ
  let := A.classTop S
  dsimp only
  rw [show (CircleThird.array M G.kept (projection M) lab).z S = _ from he]
  exact hgen

end
end Erdos104.ESCapture.ThreeSupport
