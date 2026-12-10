import Submission.ChartLimit
import Submission.FarTail14

/-!
# The far representation graph in the physical radix chart

Only supported small-first summands `a < P_(k-1)` enter.  Their keys never
coincide with a possible large-side key, even in different representations
of the *same* target. This allows both sides of the finite bipartite graph to
be pulled back to the original independent Bernoulli key mask.
-/

namespace Erdos66.Roll.Chart
open Finset MeasureTheory ProbabilityTheory
set_option linter.style.openClassical false
open scoped Classical
open Erdos66.FarKeyGraph

variable (c : Chart)

/-- All eligible oriented positions of the physical (small-first) fringe. -/
noncomputable def smallSites (k n : ℕ) : Finset ℕ :=
  eligible c.key n (range (c.place (k-1)))

theorem smallSites_supported (k n : ℕ) : Supported c.key n (c.smallSites k n) :=
  eligible_supported c.key n _

theorem smallSites_halves {k n : ℕ} (hk : 1 ≤ k) (hn : n ∈ c.window k) :
    2*c.place (k-1) ≤ n := by
  have h := Nat.mul_le_mul_left (c.place (k-1)) (c.slot (k-1)).hr
  rw [← c.place_succ, Nat.sub_add_cancel hk, Nat.mul_comm] at h
  exact h.trans (mem_Ico.mp hn).1

theorem smallSites_subset (k n : ℕ) : c.smallSites k n ⊆ Ico 1 (c.place (k-1)) := by
  intro a ha
  obtain ⟨hr,_,hpos,_⟩ := mem_eligible.mp ha
  obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp hpos
  exact mem_Ico.mpr ⟨(c.key_eq_some.mp hu).1.1, mem_range.mp hr⟩

theorem smallSites_card_le (k n : ℕ) : (c.smallSites k n).card ≤ c.place (k-1) := by
  calc
    _ ≤ (range (c.place (k-1))).card := card_le_card (fun a ha ↦ (mem_eligible.mp ha).1)
    _ = _ := card_range _

/-- Old and recent key ranges are *disjoint*, not merely different at the two
ends of each individual representation. -/
theorem smallSites_disjoint {k n : ℕ} (hk : 1 ≤ k) (hn : n ∈ c.window k) :
    Disjoint (c.smallSites_supported k n).assignment.L (c.smallSites_supported k n).assignment.R := by
  apply Supported.disjoint_of_stage_lt _ Key.i
  intro a ha b hb u v hu hv
  rw [← c.stage_of_mem_fiber hu, ← c.stage_of_mem_fiber hv]
  have ha' := mem_Ico.mp (c.smallSites_subset k n ha)
  have hb' := mem_Ico.mp (c.smallSites_subset k n hb)
  have h2 := c.smallSites_halves hk hn
  have hl : c.stage a < k - 1 := by
    by_contra! hc
    exact (not_le_of_gt ha'.2) ((c.strictMono_place.monotone hc).trans (c.place_stage_le ha'.1))
  have hr : k-1 ≤ c.stage (n-b) := by
    by_contra! hc
    have h' := (c.lt_place_succ_stage (n-b)).trans_le (c.strictMono_place.monotone hc)
    omega
  exact hl.trans_le hr

/-- For `k≥1` the number of vertices in the small-first graph is at most `P_k`,
so the logarithmic bound needed for the star union uses just `scale k`. -/
theorem smallSites_log_card {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    Real.log ((2*(c.smallSites k n).card : ℕ):ℝ) ≤ c.scale k := by
  by_cases hz : (c.smallSites k n).card = 0
  · simpa only [hz, mul_zero, Nat.cast_zero, Real.log_zero] using c.scale_nonneg k
  apply Real.log_le_log (by positivity)
  have h := Nat.mul_le_mul_left (c.place (k-1)) (c.slot (k-1)).hr
  rw [← c.place_succ, Nat.sub_add_cancel hk, Nat.mul_comm] at h
  exact_mod_cast (Nat.mul_le_mul_left 2 (c.smallSites_card_le k n)).trans h

/-- The chart-specific picked set matches the general keyed-graph convention. -/
theorem picked_eq (ω : Key → Bool) : picked c.key bitEvent ω = c.pick ω := rfl

theorem smallSites_fringe_eq {k n : ℕ} (hk : 1 ≤ k) (hn : n ∈ c.window k) (ω : Key → Bool) :
    c.fringe k n ω = (((c.smallSites k n).filter (fun a ↦ a ∈ picked c.key bitEvent ω ∧ n-a ∈ picked c.key bitEvent ω)).card:ℝ) := by
  have hbound := c.smallSites_halves hk hn
  unfold smallSites fringe slice
  rw [filter_eligible_picked]
  simp only [hit, c.picked_eq]
  rw [Finset.sum_boole]
  congr 2
  apply filter_congr; intro a ha
  have hle : a ≤ n := by have := mem_range.mp ha; omega
  simp [hle]

/-- Non-strict error tests in `ChartLimit` can use a strict graph tail, at half
the target precision. -/
theorem farBad_subset_smallSites {k n : ℕ} {η : ℝ} (hk : 1 ≤ k) (hn : n ∈ c.window k)
    (hη : 0 < η) (hL : 0 < c.scale k) : c.farBad η k n ⊆
      {ω | (η/2)*c.scale k < (((c.smallSites k n).filter (fun a ↦ a ∈ picked c.key bitEvent ω ∧ n-a ∈ picked c.key bitEvent ω)).card:ℝ)} := by
  intro ω hω
  change η*c.scale k ≤ c.fringe k n ω at hω
  simp only [Set.mem_ofPred_eq]
  rw [← c.smallSites_fringe_eq hk hn ω]
  nlinarith [mul_pos hη hL]

/-- Both endpoints have actual chart support. In particular `smallSites` itself
and its restrictions to either realized key meet the slab-count hypotheses. -/
theorem smallSites_support {k n a : ℕ} (ha : a ∈ c.smallSites k n) :
    c.support a ∧ c.support (n-a) := by
  obtain ⟨h, h'⟩ := c.smallSites_supported _ _ _ ha
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h'
  exact ⟨(c.key_eq_some.mp hu).1, (c.key_eq_some.mp hv).1⟩

/-- The physical chart-level, single-target far inequality. No finiteness of
`Key` is assumed. The three hypotheses after `hw` are deterministic physical
sums over first summands in the eligible fringe (stars omit the focal point's
own probability). -/
theorem farBad_le_of_moments (q : Key → unitInterval) {k n : ℕ} (hk : 1 ≤ k)
    (hn : n ∈ c.window k) {η γ g W t : ℝ} {D r : ℕ} (hη : 0 < η)
    (B : FarThreshold.Bounds (η/2) γ (c.scale k) g W D r t)
    (hL : 1 ≤ c.scale k) (hW : 0 < W)
    (hw : ∀ e ∈ (c.smallSites_supported k n).graph.E, ((c.smallSites_supported k n).graph.w e : ℝ) ≤ W)
    (hrow : ∀ u : Key, (∑ a ∈ c.smallSites k n with c.key a = some u,
      marginal c.key (fun z ↦ (q z : ℝ)) (n-a)) ≤ (c.scale k)^(3/5:ℝ))
    (hcol : ∀ v : Key, (∑ a ∈ c.smallSites k n with c.key (n-a) = some v,
      marginal c.key (fun z ↦ (q z : ℝ)) a) ≤ (c.scale k)^(3/5:ℝ))
    (htotal : (∑ a ∈ c.smallSites k n, marginal c.key (fun z ↦ (q z : ℝ)) a *
      marginal c.key (fun z ↦ (q z : ℝ)) (n-a)) ≤ Real.exp (-γ*c.scale k/g)) :
    (maskLaw q).real (c.farBad η k n) ≤ Real.exp (-7*c.scale k) := by
  have hlog : Real.log (2*(c.smallSites k n).card : ℕ) ≤ 2*c.scale k :=
    (c.smallSites_log_card hk n).trans (by linarith)
  refine (measureReal_mono (μ := maskLaw q) (c.farBad_subset_smallSites hk hn hη (by linarith))).trans ?_
  exact FarTail.supported_le (c.smallSites_supported k n) (maskLaw_bits_indep q) measurable_bitEvent
    (measureReal_bitEvent q) (c.smallSites_disjoint hk hn) B hL hW hlog hw
    (fun u ↦ hrow u.val) (fun v ↦ hcol v.val) htotal

end Erdos66.Roll.Chart
