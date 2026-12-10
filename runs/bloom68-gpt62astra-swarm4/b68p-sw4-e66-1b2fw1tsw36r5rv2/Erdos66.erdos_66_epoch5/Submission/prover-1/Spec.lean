import FormalConjecturesUtil
import Submission.Exit
import Submission.FarControl

/-!
# Erdős Problem 66

*Reference:* [erdosproblems.com/66](https://www.erdosproblems.com/66)
-/

namespace Erdos66

open Filter AdditiveCombinatorics
open scoped Topology

/--
Is there and $A \subset \mathbb{N}$ is such that
$$\lim_{n\to \infty}\frac{1_A\ast 1_A(n)}{\log n}$$
exists and is $\ne 0$?
-/
theorem erdos_66 : ∃ (A : Set ℕ) (c : ℝ), c ≠ 0 ∧
    Tendsto (fun n ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c) := by
  obtain ⟨A, hA⟩ := Assembly.exists_set_of_far_supplier Far.budget fun W h =>
    W.remoteControl h (Pools.remote W.lay) (Pools.remote_spec W.lay)
  exact ⟨A, 1, one_ne_zero, hA⟩

-- TODO(firsching): add the theorems/conjectures for the comments on the page

end Erdos66

theorem Erdos66.erdos_66.disproof : ¬ (type_of% @Erdos66.erdos_66) := sorry
