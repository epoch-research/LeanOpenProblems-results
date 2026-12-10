import Submission.Proof.Work.NativeRaw11
import Submission.Proof.Work.PositiveInitial22

/-! # Initial cover for the native positive-order split rank recursion -/
namespace Erdos1083.NativeInitial22
open NativeRaw11 PositiveInitial22 PositiveScreenFold11

/-- All original eligible edges start in at most four rank-kind bins. -/
theorem initial {d e f L : ℕ} {ε : ℝ} (he : 2 ≤ d - e) (hf : 2 ≤ d - f) :
    Initial (Mask d e f L) ε := by
  apply PositiveInitial22.initial he hf
  intro i E p
  have one (u : Fin 2) : u.val ≤ 1 := by omega
  exact ⟨⟨p.X,p.Y,p.δ,p.θ,one _,one _,p.T,p.T.redRoot,p.T.blueRoot,
    le_rfl,le_rfl,p.redFmt,p.blueFmt,p.ends,p.sites,p.dims⟩⟩

end Erdos1083.NativeInitial22
