import Submission.RunEstimate

/-! Finite stopping before cumulative losses overshoot, irrespective of the number of
steps of the run. -/
namespace Erdos104.RunExits
open Relation
noncomputable section
variable {X : Type*}

structure Diagram (X : Type*) where
  p : X → Profile
  child : X → X → Prop
  inside : ∀ {x y}, child x y → (p x).Inside (p y)
  strict : ∀ {x y}, child x y → (p y).m < (p x).m

namespace Diagram
variable (D : Diagram X)

def Step (η : ℝ) (x y : X) := D.child x y ∧ (D.p x).loss (D.p y) ≤ η
abbrev Run (η : ℝ) := ReflTransGen (D.Step η)
def Balanced (η : ℝ) (x : X) := ∀ y, ¬ D.Step η x y

theorem inside_run {η : ℝ} {x y : X} (h : D.Run η x y) : (D.p x).Inside (D.p y) := by
  induction h with
  | refl => exact (D.p _).inside_self
  | tail hr hs ih => exact (D.p _).inside_trans ih (D.inside hs.1)

private theorem stopAux {η : ℝ} {x : X} (t : X) (h : D.Run η x t) (hlo : (D.p x).loss (D.p t) ≤ 2*η) :
    ∃ y, D.Run η x y ∧ (D.p x).loss (D.p y) ≤ 2*η ∧ (η ≤ (D.p x).loss (D.p y) ∨ D.Balanced η y) := by
  classical
  by_cases hL : η ≤ (D.p x).loss (D.p t)
  · exact ⟨t,h,hlo,Or.inl hL⟩
  by_cases he : ∃ y, D.Step η t y
  · obtain ⟨y,hy⟩ := he
    have hnew := (D.p x).loss_triangle (D.inside_run h) (D.inside hy.1)
    exact stopAux y (h.tail hy) (by linarith only [not_le.mp hL,hy.2,hnew])
  · exact ⟨t,h,hlo,Or.inr (fun y hy => he ⟨y,hy⟩)⟩
termination_by (D.p t).m
decreasing_by exact D.strict hy.1

/-- Stop at the first cumulative loss beyond `η`, or earlier if this branch has no near
child. The endpoint still retains all but a `2η` fraction of EACH actual role. -/
theorem stopping {η : ℝ} (hη : 0 ≤ η) (x : X) :
    ∃ y, D.Run η x y ∧ (D.p x).loss (D.p y) ≤ 2*η ∧ (η ≤ (D.p x).loss (D.p y) ∨ D.Balanced η y) :=
  D.stopAux x .refl (by rw [Profile.loss_self]; positivity)

end Diagram
end
end Erdos104.RunExits
