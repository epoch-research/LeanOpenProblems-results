import Submission.NonFano.BinaryPlane
import Submission.NonFano.FrameChart
import Submission.NonFano.FrameCount
import Submission.NonFano.Snap

/-! # The arithmetic obstruction for an almost linear (small codegree excess) host -/
namespace NonFano.Geo
open Filter SimpleGraph
open scoped Classical Topology

theorem snap_finite : ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ G : SimpleGraph (Fin n),
    pattern.Free G → (1 - δ) * (n : ℝ)^(3/2:ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) →
    (excess G : ℝ) ≤ δ * (n : ℝ)^2 → ∃ k : ℕ, 7*n ≤ 10*4^k ∧ 7*4^k ≤ 10*n :=
  snap_of_counts_finite frameCount_lower (@frames_pow)

theorem snap {n : ℕ → ℕ} (G : ∀ i, SimpleGraph (Fin (n i))) (hn : Tendsto n atTop atTop)
    (hf : ∀ i, pattern.Free (G i))
    (he : Tendsto (fun i => 2*((G i).edgeFinset.card:ℝ)/(n i:ℝ)^(3/2:ℝ)) atTop (𝓝 1))
    (hx : Tendsto (fun i => (excess (G i):ℝ)/(n i:ℝ)^2) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, ∃ k : ℕ, 7*n i ≤ 10*4^k ∧ 7*4^k ≤ 10*n i :=
  snap_of_counts frameCount_lower (@frames_pow) G hn hf he hx

end NonFano.Geo
