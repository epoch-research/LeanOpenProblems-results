import Submission.CycleMatrix
import Submission.LatticeGlue
/-! Check the rational finite block has the two hypotheses of the gluing theorem. -/
namespace Erdos1.LatticeGlue
open OddCycleGadget
lemma cycle_onePort (k : ℕ) : OnePort (cyc (2*k+3) (1/2)) := by
  intro a z h
  have he : Fin.cons a (fun j => (z j:ℚ)) = (Fin.cases a (fun j => (z j:ℚ)) : Fin (2*k+3) → ℚ) := by
    funext j; refine Fin.cases ?_ (fun i => ?_) j <;> rfl
  have hd := cyc_decode k a z (by rwa [he])
  simpa using hd.1
lemma cycle_cubeFree (k : ℕ) : CubeFree (cyc (2*k+3) (1/2)) := by
  intro z hz i
  have he : Fin.cons (z 0 : ℚ) (fun j => (z j.succ : ℚ)) = (fun j => (z j : ℚ)) := by
    funext j; refine Fin.cases ?_ (fun l => ?_) j <;> rfl
  obtain ⟨h0,hs⟩ := (cyc_decode k (z 0 : ℚ) (fun j => z j.succ) (by rwa [he])).2 ⟨z 0,rfl⟩
  refine Fin.cases (by exact_mod_cast h0) (fun j => ?_) i
  exact congrFun hs j
end Erdos1.LatticeGlue
