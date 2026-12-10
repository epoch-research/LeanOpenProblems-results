import Submission.FarBounds
import Submission.FringeChart

/-! # From physical fringe moments to the chart's far tail

The actual mask uses the clipped key probabilities. Consequently the graph's
marginal and `FarBounds.w` are definitionally equal, including at holes. The
probability callback below specializes `Chart.farBad_le_of_moments`; it does
not assume an independent mask on the two sides of the graph. The sparse
moment bounds are also exposed for callers of the lower-level graph API.
-/

namespace Erdos66.Roll.FarBounds

open Finset FarKeyGraph

/-- The unit-interval version of the clipped model probability on a key. -/
noncomputable abbrev modelQ (c : Chart) (u : Key) : unitInterval :=
  ⟨Activity.prob c Kernel.model u, Activity.prob_mem_Icc c Kernel.model u⟩

theorem model_marginal (c : Chart) (a : ℕ) :
    marginal c.key (fun u => (modelQ c u : ℝ)) a = w c a := rfl

private theorem sites_in_range (c : Chart) (k n : ℕ) :
    c.smallSites k n ⊆ range (c.place (k-1)) := fun _ ha => (mem_eligible.mp ha).1

/-- Exact sparse graph inputs: the *unweighted* matching mean, each of the two
*multiplicity-weighted* opposing star means, and the vertex-union logarithm.
Even `n ∈ c.window k` is unnecessary for these deterministic bounds. -/
theorem Moments.graph_fields {c : Chart} {k n : ℕ} {z s : ℝ}
    (M : Moments c k n z s) (hk : 1 ≤ k) :
    let h := c.smallSites_supported k n
    let p := Activity.prob c Kernel.model
    (∑ e ∈ h.graph.E, p e.1.val * p e.2.val) ≤ z ∧
    (∀ u : h.Left, (∑ e ∈ h.graph.E with e.1 = u, (h.graph.w e : ℝ) * p e.2.val) ≤ s) ∧
    (∀ v : h.Right, (∑ e ∈ h.graph.E with e.2 = v, (h.graph.w e : ℝ) * p e.1.val) ≤ s) ∧
    Real.log ((h.graph.E.image Prod.fst).card + (h.graph.E.image Prod.snd).card : ℕ) ≤ 2*c.scale k := by
  let h := c.smallSites_supported k n
  let p := Activity.prob c Kernel.model
  have hS := sites_in_range c k n
  refine ⟨(h.support_mean_le p (fun u => (modelQ c u).property.1)).trans (M.mean _ hS),
    fun u => (h.left_star p u).trans_le (M.old _ hS u.val),
    fun v => (h.right_star p v).trans_le (M.new _ hS v.val), ?_⟩
  let N := (h.graph.E.image Prod.fst).card + (h.graph.E.image Prod.snd).card
  have hc : N ≤ 2*(c.smallSites k n).card := by
    simpa only [N, Assignment.image_fst_E, Assignment.image_snd_E,
      Assignment.onSides_L, Assignment.onSides_R, card_univ] using h.card_vertices_le
  have hs := c.scale_nonneg k
  change Real.log (N : ℝ) ≤ _
  rcases Nat.eq_zero_or_pos N with hz | hp
  · simp [hz, hs]
  · exact (Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hc)).trans
      ((c.smallSites_log_card hk n).trans (by linarith))

/-- One-target callback for the actual Bernoulli chart. `hw` is exactly the
real-valued cap on realized key-pair multiplicities (the conclusion of
`FarWeightCap.eligible_cap` for `W = 2^d`). All star, matching, vertex,
measurability and disjointness obligations have already been discharged. -/
theorem Moments.farBad_le {c : Chart} {k n : ℕ} {η γ g W t : ℝ} {D r : ℕ}
    (M : Moments c k n (Real.exp (-γ*c.scale k/g)) ((c.scale k)^(3/5:ℝ)))
    (hk : 1 ≤ k) (hn : n ∈ c.window k) (hη : 0 < η)
    (B : FarThreshold.Bounds (η/2) γ (c.scale k) g W D r t)
    (hL : 1 ≤ c.scale k) (hW : 0 < W)
    (hw : ∀ e ∈ (c.smallSites_supported k n).graph.E, ((c.smallSites_supported k n).graph.w e : ℝ) ≤ W) :
    (Chart.maskLaw (modelQ c)).real (c.farBad η k n) ≤ Real.exp (-7*c.scale k) := by
  have hS := sites_in_range c k n
  exact c.farBad_le_of_moments (modelQ c) hk hn hη B hL hW hw
    (M.old _ hS) (M.new _ hS) (M.mean _ hS)

end Erdos66.Roll.FarBounds
