import Submission.RemoteWorld6
import Submission.RollFarFamily18
import Submission.RollGraph24

/-! # Mid-family graph expectation at the canonical rate -/

namespace Erdos66.Roll.World9
open Filter Finset

/-- The midremote mean hypothesis `Stage7.MidLaw`, stated without importing tail estimates. -/
theorem enforce_mid6 (C : ℕ) (pmin : ℕ → ℕ) :
    Enforceable World9.sat (fun w : World9 C pmin => ∀ᶠ v in atTop,
      ∀ n∈Ico (w.M.N v) (w.M.N (v+1)), ∀ rs∈w.M.midFamily v (w.G.width v),
      w.M.expect24 rs.1 rs.2 (w.M.pairs n rs.1 rs.2 (w.M.midKeep n v rs.2)) w.M.rate ≤ 1) := by
  refine ⟨RemoteMass.stageGood,RemoteMass.admissible_stageGood,?_⟩
  intro w hw
  filter_upwards [w.mid_mean6 hw] with v hmean
  rintro n hn ⟨r,s⟩ hrs
  obtain ⟨hr,hs,_⟩ := w.M.mem_midFamily.mp hrs
  exact hmean n (mem_Ico.mp hn).1 (mem_Ico.mp hn).2 r (by omega) s (by omega) (by omega)
    (w.M.pairs n r s (w.M.midKeep n v s)) (fun _ h => h)

end Erdos66.Roll.World9
