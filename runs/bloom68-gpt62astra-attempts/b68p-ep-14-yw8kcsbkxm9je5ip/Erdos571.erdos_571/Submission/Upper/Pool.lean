import Submission.Upper.PoolLong
import Submission.Upper.PoolShort

/-! # The two-path and long-subdivision three-path estimates

Both estimates are for the **single clean power** of the given path-of-hubs
template, with no restrictions on terminal-arm counts or sheet count. -/

namespace Erdos571.Local
open Hub

/-- Adjustable two-path estimate for every subdivision length at least two. -/
theorem pool_two {h k t : ℕ} (a : Hubs h → ℕ) (hk : 2 ≤ k) :
    Few (Alg.cleanPower (template a k) t) 2 := by
  by_cases long : 4 ≤ k
  · exact Pool.few_long a (m := 1) (by decide) long (fun d hd hm ↦ by omega)
  · exact Pool.few_short a (by omega)

/-- After filtering heavy proper two-paths, the common-pool construction
works for *either* parity of `k ≥ 6`. -/
theorem pool_three_of_two {h k t : ℕ} (a : Hubs h → ℕ) (hk : 6 ≤ k)
    (two : Few (Alg.cleanPower (template a k) t) 2) :
    Few (Alg.cleanPower (template a k) t) 3 := by
  apply Pool.few_long a (m := 2) (by decide) hk
  intro d h₂ hm
  rwa [show d = 2 by omega]

/-- Unconditional three-path estimate, in particular for even `k ≥ 6`. -/
theorem pool_three {h k t : ℕ} (a : Hubs h → ℕ) (hk : 6 ≤ k) :
    Few (Alg.cleanPower (template a k) t) 3 :=
  pool_three_of_two a hk (pool_two a (by omega))

end Erdos571.Local
