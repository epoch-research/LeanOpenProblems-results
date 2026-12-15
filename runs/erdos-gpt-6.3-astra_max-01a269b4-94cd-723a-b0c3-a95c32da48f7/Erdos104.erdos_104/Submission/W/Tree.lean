import Submission.W.Base

noncomputable section
namespace Erdos104.W
open Erdos104 D A M

/-- A tree of nested planar partitions. -/
structure Tree (J : ℕ) where
  atPt : ℕ → Pt → Set Pt
  mem : ∀ i x, x ∈ atPt i x
  part : ∀ i x y, y ∈ atPt i x → atPt i y = atPt i x
  sub : ∀ i x, atPt (i+1) x ⊆ atPt i x
  bound : ∀ i x, ∀ t : Finset Pt, (∀ y ∈ t, y ∈ atPt i x) →
    (t.image (atPt (i+1))).card ≤ J

variable {J : ℕ}
open scoped Classical in
def assigned {α : Type} (T : Tree J) (a : Finset α) (p : α → Pt) (f : α → ℕ)
    (i : ℕ) (x : Pt) : Finset α := a.filter fun e => f e = i ∧ p e ∈ T.atPt i x

/-- At radius r, a cell includes the entire Lr-ball but children are small. -/
def Fits (T : Tree J) (i : ℕ) (x : Pt) (r L : ℝ) : Prop :=
  Metric.closedBall x (L*r) ⊆ T.atPt i x ∧
    ∀ y ∈ T.atPt i x, ∀ z ∈ T.atPt (i+1) y, L * dist y z ≤ r
end Erdos104.W
