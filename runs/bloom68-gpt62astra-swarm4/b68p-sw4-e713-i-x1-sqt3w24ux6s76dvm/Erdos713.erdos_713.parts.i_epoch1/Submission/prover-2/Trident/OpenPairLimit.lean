import Submission.Trident.OpenBase
import Submission.Trident.PencilError
import Submission.Trident.RefineDegree

/-!
# Pair errors at the `5 √n` degree scale

`OpenTriple.badPairs` and `Descent.wrongPairs` are the same finset of ordered
pairs. In particular the unweighted estimate includes distinct pairs with no
common neighbor. We transfer the volume normalization to `Descent.peakDegree`
and apply its pair-error theorem to the original graph sequence.
-/

namespace Trident.OpenTriple
open Filter Descent
open scoped Topology

/-- Every wrong distinct pair contributes at least one unit of deficit or excess. -/
theorem card_badPairs_le_deficit_excess {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    (badPairs G k).card ≤ codegDeficit G k + excess k G :=
  card_wrongPairs_le G k

/-- Both the count of wrong distinct pairs and the total pencil error (including
repeats) are `o(n²)`. No maximum-degree hypothesis on `D` is needed. -/
theorem tendsto_badPairs_card_and_sum_badN (n D : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (n i)))
    (hn : Tendsto n atTop atTop)
    (h5 : Tendsto (fun i => (D i : ℝ) / Real.sqrt (n i)) atTop (𝓝 5))
    (hvol : Tendsto (fun i => (vol (G i) : ℝ) / ((n i : ℝ) * D i)) atTop (𝓝 1))
    (hex : Tendsto (fun i => (excess 25 (G i) : ℝ) / (n i : ℝ) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun i => ((badPairs (G i) 25).card : ℝ) / (n i : ℝ) ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun i => ((∑ l, badN (G i) 25 l : ℕ) : ℝ) / (n i : ℝ) ^ 2) atTop (𝓝 0) := by
  have hpeak (m : ℕ) : peakDegree 25 m = Real.sqrt m * 5 := by
    change Real.sqrt ((25 : ℝ) * m) = _
    rw [Real.sqrt_mul (by norm_num)]
    norm_num [mul_comm]
  have hscale : Tendsto (fun i => (D i : ℝ) / peakDegree 25 (n i)) atTop (𝓝 1) := by
    simpa only [hpeak, div_div, div_self (by norm_num : (5 : ℝ) ≠ 0)] using h5.div_const 5
  have hv := hvol.mul hscale
  rw [mul_one] at hv
  have hvPeak : Tendsto (fun i => (vol (G i) : ℝ) / ((n i : ℝ) * peakDegree 25 (n i)))
      atTop (𝓝 1) := by
    apply hv.congr'
    -- The limit one ensures that the factor `D i` can be cancelled eventually.
    filter_upwards [hscale.eventually_ne one_ne_zero] with i hi
    rw [← div_div, div_mul_div_cancel₀ (div_ne_zero_iff.mp hi).1, div_div]
  obtain ⟨hb, hc, _⟩ := tendsto_pair_errors_peak n G hn (by decide : 0 < 25) hvPeak hex
  exact ⟨hc, hb⟩

end Trident.OpenTriple
