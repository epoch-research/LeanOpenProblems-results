import Submission.E713.FanCap
import Submission.E713.FanRounding
import Submission.E713.FanLinear
import Submission.E713.FanMarked

/-! # Stability for the nine-arm rung prism in ordinary simple graphs

At ordered-edge coefficient `√5`, the host contains an asymptotically
spanning full five-fold blowup of a linear base of rate tending to one.
The copy and linearity assertions hold at every index, not just eventually.
-/
namespace E713
open SimpleGraph Filter
open scoped Topology
open Fan
universe u

/-- Free-case twin stability at `s = 9`, `t = 5`. No degree, bipartiteness,
codegree, or initial approximate-regularity assumption on the hosts is needed. -/
theorem fan_stability (V : ℕ → Type u) [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i))
    (hn : Tendsto (fun i => Fintype.card (V i)) atTop atTop)
    (hf : ∀ i, FanFree (G i) 9)
    (hr : Tendsto (fun i => rate (G i)) atTop (𝓝 (Real.sqrt 5))) :
    ∃ (W : ℕ → Type u) (_ : ∀ i, Fintype (W i)) (B : ∀ i, SimpleGraph (W i)),
      (∀ i, Linear (B i)) ∧ (∀ i, blow (B i) 5 ⊑ G i) ∧
      Tendsto (fun i => 5 * (Fintype.card (W i) : ℝ) / (Fintype.card (V i) : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun i => rate (B i)) atTop (𝓝 1) := by
  obtain ⟨H,sub,cap,free,retained⟩ := capped_sequence G hn hf hr
  obtain ⟨k,hk,hu⟩ := block_tolerance H hn free retained
  let W i := Base (H i) (height (V i)) (k i)
  let B i := baseGraph (H i) (height (V i)) (k i)
  have emb (i) : blow (B i) 5 ⊑ G i :=
    ((Copy.ofLE _ _ (sub i)).comp (blockCopy (k:=k i) (H i) (cap i))).isContained
  exact ⟨W,fun i => inferInstanceAs (Fintype (Base (H i) (height (V i)) (k i))),B,
    fun i => linear_of_blow_contained (hf i) (emb i),emb,quotient_limits H hn cap k hk hu⟩
end E713
