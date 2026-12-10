import Submission.SeqCount
import Submission.GoodMass

/-! Either some short heavy path occurs frequently, or two endpoints share a large useful family
of long paths. -/
namespace Erdos571.Seq
open Finset

/-- Quantitative path dichotomy for a host of bounded degree ratio. -/
theorem regular_path_dichotomy {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : ℕ → ℕ) (k K d : ℕ)
    (zeroPos : 1 ≤ f 0) (onePos : 1 ≤ f 1) (hK : 1 ≤ K) (hd : 2*(k+2) ≤ d)
    (hmin : ∀ v, d ≤ G.degree v) (hmax : ∀ v, G.degree v ≤ K*d) :
    (∃ j, 2 ≤ j ∧ j ≤ k ∧ Fintype.card V * d^j ≤ weight k * K^(k+2)*(heavy G f j).card) ∨
    ∃ v w : V, v ≠ w ∧ d^(k+2) ≤ (2*2^(k+2))*Fintype.card V * (fibers (good G f k (k+2)) v w).card := by
  classical
  refine path_dichotomy hK hd (fun j hj => ?_) (le_card_paths d hmin _) (fun j o hj => ?_)
  · interval_cases j <;> assumption
  · have eq : extSet G f (k+2) o j = (paths G (k+2)).filter (fun p => sub p o j hj ∈ heavy G f j) := by
      ext p; simp only [extSet, mem_filter]; exact and_congr_right (fun _ => ⟨fun ⟨_,h⟩ => h,fun h => ⟨hj,h⟩⟩)
    rw [eq]; exact card_paths_segment_le (K*d) hmax o j hj (heavy G f j)

end Erdos571.Seq
