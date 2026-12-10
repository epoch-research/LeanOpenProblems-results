import Submission.RunMediumCost
import Submission.RunFrames
import Submission.WorldFarTail
import Submission.MediumCap
import Submission.NearScale
import Submission.RunTiny
import Submission.E66Core

/-! # The uniform FAR error for the canonical scheduled run -/
namespace Erdos66.RunFarBackup

open Filter MeasureTheory Finset AdditiveCombinatorics
open scoped Erdos66.Sampler Topology

variable {extra : ℕ → ℕ} (R : RunBudgets.Scheduled extra)

private noncomputable abbrev upper (b : ℕ) :=
  NearScale.A R.G (2 ^ b) + 2 * NearScale.Q R.world.layout (2 ^ b)

/-- The padded medium cutoff still fits into the support interval of the graph. -/
private theorem upper_le : ∀ᶠ b : ℕ in atTop,
    (upper R b : ℝ) ≤ FarScales.cap R.G (2 ^ b) := by
  have ha : NearScale.Aligned R.G R.world.layout := ⟨R.world_P, R.world_hi⟩
  have hc := NearScale.cutoff_div_target R.G R.world.layout ha R.geometry_budget 2
  filter_upwards [NearScale.dyadic_atTop.eventually
    (hc.eventually_le_const (by norm_num : (1 : ℝ) < 4))] with b hb
  have hN : 0 < ((2 ^ b : ℕ) : ℝ) := by positivity
  have ht : 0 < NearScale.target R.G (2 ^ b) := Real.rpow_pos_of_pos hN _
  have h := (div_le_iff₀ ht).mp hb
  simpa only [upper, NearScale.target, Real.rpow_def_of_pos hN,
    mul_comm (Real.log ((2 ^ b : ℕ) : ℝ))] using h

private noncomputable abbrev medium (b n : ℕ) (ω : R.world.Ω) :=
  (World.leftMedium (R.world.A ω) n (RunTiny.cutoff R b) (upper R b)).card

/-- The oriented medium count is pointwise bounded by the cap times the number
of live edges. No independence of pairs that share a vertex is assumed. -/
private theorem medium_live : ∀ᶠ b : ℕ in atTop, ∀ n : ℕ,
    2 ^ b ≤ n → n < 2 ^ (b + 1) → ∀ ω : R.world.Ω,
      medium R b n ω ≤ FarRank.cap R b *
        (R.world.liveEdges (FarMedium.edges R.world R.G (2 ^ b) n) ω).card := by
  filter_upwards [upper_le R, RunTiny.cutoff_ge R, RunFrames.edge_le_cap_dyadic_of_le R]
    with b hhi hlo hcap n _ hn ω
  apply R.world.leftMedium_card_le_of_edge_cover ω
  · intro x hX hY hx hxn hp hq
    apply mem_image_of_mem (FarMedium.pair R.world n)
    apply (FarMedium.mem_inputs R.world R.G).mpr
    exact ⟨FarSupport.mem_candidates.mpr ⟨hx, hxn, hp, hq⟩,
      hlo.trans (Nat.cast_le.mpr hX), (Nat.cast_le.mpr hY.le).trans hhi⟩
  · intro e _ hv hw
    exact hcap n hn.le e.1 e.2 hv hw _ _

private theorem ae_medium : ∀ᵐ ω ∂ R.world.μ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ b : ℕ in atTop, ∀ n : ℕ, 2 ^ b ≤ n → n < 2 ^ (b+1) →
      (medium R b n ω : ℝ) ≤ ε * b :=
  R.world.ae_medium_of_small (fun b n ↦ FarMedium.edges R.world R.G (2 ^ b) n)
    (medium R) (FarRank.cap R) (FarRank.delta R) (FinalFar.hgraph R)
    (medium_live R) (FarRank.delta_unit R) (FarRank.growth R)

/-- On a single full-measure event the actual representations removed by the
whole-tile cutoff are uniformly `o(b)` on the dyadic band, for every tolerance. -/
theorem ae_far_estimate : ∀ᵐ ω ∂ R.world.μ, ∀ d : ℝ, 0 < d →
    ∀ᶠ b : ℕ in atTop, ∀ n : ℕ, (2 ^ b ≤ n ∧ n < 2 ^ (b + 1)) →
      |(sumRep (R.world.A ω) n : ℝ) - (R.world.coreCount (2 ^ b)
        (NearScale.A R.G (2 ^ b) + NearScale.Q R.world.layout (2 ^ b)) n ω : ℝ)| ≤ d * b := by
  filter_upwards [RunTiny.ae_small R, ae_medium R] with ω ht hm d hd
  have hpos : 0 < d / 3 := by positivity
  filter_upwards [ht _ hpos, hm _ hpos] with b hb hc n hn
  have h := R.world.abs_sumRep_sub_coreCount_le (X := RunTiny.cutoff R b)
    (A := NearScale.A R.G (2 ^ b)) (Q := NearScale.Q R.world.layout (2 ^ b)) ω
    (by simpa only [pow_succ'] using hn.2.le) (fun _ hi ↦ Finset.le_sup hi)
  apply h.trans
  have h1 := hb n hn.1 hn.2
  have h2 := hc n hn.1 hn.2
  dsimp only [medium, upper] at h2
  linarith only [h1, h2]

end Erdos66.RunFarBackup
