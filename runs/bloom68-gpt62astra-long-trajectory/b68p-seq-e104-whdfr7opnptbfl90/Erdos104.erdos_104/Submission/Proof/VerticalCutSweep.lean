import Submission.Proof.VerticalCutBudgets

/-! Exact conditional interface, *only* on the doubly contained residual.
The cut supplies sign windows instead of a real curve normalization. The
sweep may refine a window (e.g. into arcs); it may NOT buy a new physical
catalog for each such refinement. -/
namespace Research104.VerticalCut
noncomputable section
open Finset MesoPack
open scoped Classical
variable {T : Table} {D t : ℕ} {C : Chart T D}

structure Swept (F : BaseData C t) (n r A K : ℕ) (η : ℝ) where
  fine : ℕ
  bins : Bins T (Fin fine) F.Window
  catalog : ∀ j, bins.pool j ⊆ F.catalog j
  onlyContained : ∀ i, bins.part i ⊆ F.req (bins.coarse i).1
  mass : (∑ i,((F.req i).card:ℝ)) ≤ (∑ i,((bins.part i).card:ℝ)) + η*(n:ℝ)^2 + K*(n:ℝ)*r
  cap : ∀ i,(bins.part i).card ≤ A*t^2
  visits : ∑ i,(visitors T (bins.part i)).card ≤ K*n*r

/-- A sign-window version of the contained-trace sweep budget. Here
`n=t*s²` (harmless upward rounding), `r=s²`. The constants precede BOTH
scales and all label positions. `BaseData` supplies a prime real equation
per component, a nonzero quotient cut in its cylinder, strict lists of at
most `t` ordinary C-pins, and actual finite sublists. `F.req` tests both
rational functions at EVERY finite nonpole on the appropriate locus, not
just at the mark. Degree/cost summations are exposed explicitly. -/
def SweepBudget (D : ℕ) : Prop := ∀ η : ℝ, 0<η → ∃ A K τ : ℕ, ∀ t≥τ, 0<t → ∀ s : ℕ, 0<s →
  ∀ {T : Table} (C : Chart T D), C.regular → T.pins.card≤t*s^2 → ∀ F : BaseData C t,
    F.q.totalDegree≤16*s → F.Costs s → Nonempty (Swept F (t*s^2) (s^2) A K η)

end
end Research104.VerticalCut
