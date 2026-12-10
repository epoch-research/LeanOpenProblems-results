import Submission.Proof.NativeScreen29
import Submission.Proof.Work.PrimaryWindow7
import Submission.Proof.Work.PrimaryScreen7

/-! # Actual ordinary primary bill or the exact sector for secondary pricing -/
noncomputable section
namespace Erdos1083.NativePrimary7
open PolarClaims5 PolarForest32 SplitRoot32 SplitEndpoint32 SceneCover29 NativeScreen29 PrimarySite7
open Finset MvPolynomial
open scoped Classical
variable {d e f L δ θ D F : ℕ} {ε A : ℝ} {i : SplitInput RealCanon d e f L}
  {X Y : Finset (Space i.A.V)} {I J : Type*}
  {S : Set (SplitEndpoint32.Pt (width d (e+δ)))} {V : Set (SplitEndpoint32.Pt (width d (f+θ)))}
  {T : Charts i X Y δ θ} {E : Finset (Space i.A.V × Space i.A.V)}
  {R : Cover (RingHom.id ℝ) S I} {B : Cover (RingHom.id ℝ) V J}
  {C : Scene T E R B D F} {ij : I × J} (c : Cell C ij)
  (p : PrimaryRule (max D F) d e f L ε A) (hA : 0≤A) (hp : 0<e+f)

include p hA hp in
/-- On an occupied pair of native patches the entire high-column mask has been
paid unless it is a one-sided genuine secondary blue-query sector. -/
theorem columns : ((c.mask.highCol.card : ℝ) ≤ A*price (d-e) (d-f) i.R ε) ∨
    (e=0 ∧ 0<f ∧ c.red.h=orderSum d e f - 1 ∧ c.blue.h=orderSum d e f ∧ ∀ z ∈ c.mask.highCol,
     Strat.Block.ProjGE (R.U ij.1 ∩ {x | eval x (T.redEq z.2)=0}) (orderSum d e f - 2)) := by
  have hs : 2 ≤ orderSum d e f := by have := C.he; dsimp only [orderSum]; omega
  apply PrimaryScreen7.columns p hA hp hs T _ (fun _ hz ↦ (c.highCol hz).2.1)
    (fun _ hz ↦ (c.highCol hz).2.2.1) C.hδ _ c.red.t c.red_subRoot
  · intro hh
    refine ⟨R.b ij.1, (C.red_bounded.complexity_le _ c.slots.1).trans (le_max_left ..), ?_, hh.le⟩
    intro x hx
    have r := R.regular _ c.slots.1 x hx
    exact r.1
  · exact fun _ hz ↦ (c.highCol hz).2.2.2.1
  · exact fun _ hz ↦ (c.highCol hz).2.2.2.2.2

include p hA hp in
/-- The original red-first high-row mask, including the one-positive/red-tested
case. No charge to a reselected or doubly-rich completed rectangle. -/
theorem rows : ((c.mask.highRow.card : ℝ) ≤ A*price (d-e) (d-f) i.R ε) ∨
    (f=0 ∧ 0<e ∧ c.blue.h=orderSum d e f - 1 ∧ c.red.h=orderSum d e f ∧ ∀ z ∈ c.mask.highRow,
     Strat.Block.ProjGE (B.U ij.2 ∩ {x | eval x (T.blueEq z.1)=0}) (orderSum d e f - 2)) := by
  have hs : 2 ≤ orderSum d e f := by have := C.he; dsimp only [orderSum]; omega
  apply PrimaryScreen7.rows p hA hp hs T _ (fun _ hz ↦ (c.highRow hz).2.1)
    (fun _ hz ↦ (c.highRow hz).2.2.1) C.hθ _ c.blue.t c.blue_subRoot
  · intro hh
    refine ⟨B.b ij.2, (C.blue_bounded.complexity_le _ c.slots.2).trans (le_max_right ..), ?_, hh.le⟩
    intro x hx
    have r := B.regular _ c.slots.2 x hx
    exact r.1
  · exact fun _ hz ↦ (c.highRow hz).2.2.2.2.1
  · exact fun _ hz ↦ (c.highRow hz).2.2.2.2.2
end Erdos1083.NativePrimary7
