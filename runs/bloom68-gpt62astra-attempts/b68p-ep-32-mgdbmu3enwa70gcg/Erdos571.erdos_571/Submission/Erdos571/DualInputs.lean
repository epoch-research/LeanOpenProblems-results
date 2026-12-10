import Submission.Erdos571.DualPath

/-! Numerical interfaces for marked walk estimates. -/
namespace E571Work.Dual
open Matrix Finset
noncomputable section
open scoped Classical
variable {V M : Type} [Fintype V] [Fintype M]

def markM (H : Host V M) (c : M) : Matrix V V ℝ := fun x y ↦ if H.G.Adj x y ∧ c ∈ H.marks x y then 1 else 0

def WalkFormula (H : Host V M) : Prop := ∀ j x y, μ H j x y = ((adjM H)^j) x y

def MarkFormula (H : Host V M) : Prop := ∀ j (i : Fin j) x y c, μmark H j i x y c =
  ((adjM H)^i.val * markM H c * (adjM H)^(j-1-i.val)) x y

def MarkMoment (H : Host V M) (D : ℝ) (b B : ℕ) : Prop := ∀ j (i : Fin (j+1)),
  (∑ x, ∑ y, ∑ c, μmark H (j+1) i x y c ^ 2) ≤ (b:ℝ)*B*D*W H j

def TotalBad (H : Host V M) (k : ℕ) : ℝ := ∑ x, ∑ y, badPairs H k x y
end
end E571Work.Dual
