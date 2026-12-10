import Submission.P773GateCount
import Submission.P773Moments

/-! # Native gate count from the chart signal alone -/

namespace P773Gate
open Finset P773Native
open scoped BigOperators

/-- A power-flat family with the four-slot chart signal has at least `N/K^12`
raw joint-high records at cutoff `K^(-96)`. The low moments are theorems, not inputs. -/
theorem count {α : Type*} {E : Finset α} {c : α → Dirs} {P N K : ℕ}
    (H : Family E c P N K) (f a g w : ℤ → ℂ) (hf : slot N f) (ha : slot N a)
    (hg : slot N g) (hw : slot N w)
    (signal : (E.card:ℝ) ≤ (K:ℝ) * ∑ i ∈ E, ‖chart N (c i) f a g w‖) :
    N ≤ K^12 * (goodRecords E c N f g w (1/(K:ℝ)^96)).card :=
  count_of_moments H f a g w hf ha hg hw signal (moment_q H f hf) (moment_u H g hg) (moment_v H w hw)

end P773Gate
