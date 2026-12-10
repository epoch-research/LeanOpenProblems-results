import Submission.Proof713.Terminal713
import Submission.Proof713.AliasThin
import Submission.Proof713.AliasMidpoint

/-!
# The obstruction to a single power-law equivalent

The binary construction supplies peak orders for the explicit graph `Alias.HFin`.
A power law would then supply free graphs at the critical density at the intermediate
orders `4 * 4^k`. The rigidity theorem `Terminal.no_free_four_pow` rules these out.
-/

namespace Erdos713
open Filter SimpleGraph

theorem no_equivalent_alias {α c : ℝ} (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop
      (fun n : ℕ ↦ (extremalNumber n Alias.HFin : ℝ)) (fun n : ℕ ↦ c * (n:ℝ)^α)) : False := by
  have hn : Tendsto (fun k : ℕ ↦ 4 * 4^k : ℕ → ℕ) atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (4 : ℝ))).const_mul_atTop
        (by norm_num : 0 < (4 : ℝ))
  obtain ⟨G, hf, hd⟩ := AliasThin.exists_critical hn (AliasMidpoint.lower_of_equivalent hc heq)
  exact Terminal.no_free_four_pow G hd (.of_forall hf)

end Erdos713
