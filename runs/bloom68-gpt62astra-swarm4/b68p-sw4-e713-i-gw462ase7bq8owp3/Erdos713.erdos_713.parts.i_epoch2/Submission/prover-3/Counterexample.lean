import Submission.AliasPower
import Submission.AliasTwinBridge
import Submission.Rich713.BackHigh

/-! # The counterexample to the power-law conjecture

`AliasPower` uses the explicit binary-field constructions to force a critical
sequence if a power-law equivalent exists. At the intervening orders, sharp
clipping, twin extraction and the partial Latin-square obstruction rule out
precisely such a sequence.
-/

open SimpleGraph Filter
open scoped Topology Classical

namespace Erdos713

/-- No positive multiple of a real power is a pure asymptotic equivalent for
the extremal number of the fixed 86-vertex bipartite graph `Alias.HFin`. -/
theorem counterexample (α c : ℝ) (hc : 0 < c) :
    ¬ Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n Alias.HFin : ℝ))
      (fun n : ℕ => c * (n : ℝ)^α) := by
  intro he
  obtain ⟨G, hf, hd⟩ := AliasPower.midpoint_critical hc he
  have hn : Tendsto (fun k : ℕ => 4 * 4^k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (r := (4:ℕ)) (by decide)).const_mul_atTop' (by decide)
  obtain ⟨_, C, _, _, hfC, _, hdC, heC, hΔC, hcapC⟩ :=
    BackHigh.critical_clip G hn (.of_forall hf) hd
  apply AliasTwinBridge.midpoint_absurd_trimmed (t := id) C hn (.of_forall hfC) hdC heC hΔC hcapC
  have h (k : ℕ) : ((4 * 4^k : ℕ) : ℝ) / (4 * (4:ℝ)^k) = 1 := by
    push_cast
    exact div_self (by positivity)
  simpa only [id_eq, h] using (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ)))

end Erdos713
