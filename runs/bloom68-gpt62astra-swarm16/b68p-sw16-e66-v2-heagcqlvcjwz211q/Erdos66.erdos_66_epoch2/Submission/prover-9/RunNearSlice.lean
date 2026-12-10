import Submission.NearArticle
import Submission.RunNearCap
import Submission.RunNearNet
import Submission.RunProfile
import Submission.NearWorldClip

/-! # Near counts in a scheduled world

The cutoff, pool, frame cap, and representative targets all come from the same run.
Only two deterministic estimates on the independent-copy sums remain as inputs.
-/

noncomputable section
namespace Erdos66.RunNearSlice
open Filter MeasureTheory Window
open scoped Erdos66.Sampler

variable {extra : ℕ → ℕ} (R : RunBudgets.Scheduled extra)

/-- Inclusive lower cutoff on whole tiles for the slab starting at `2^b`. -/
def cut (b : ℕ) : ℕ := NearScale.A R.G (2^b) + NearScale.Q R.world.layout (2^b)

/-- The target-independent pool of near vertices on that slab. -/
def pool (b : ℕ) : Finset Raw := NearArticle.V R.G R.world (2^b)

private abbrev hasNet := RunNearNet.exists_net R (pool R) (NearArticle.pool R.G R.world)

/-- Only the representatives are chosen; pool, modulus and cap are explicit. -/
def slice (b : ℕ) : WorldNear.Slice where
  V := pool R b
  M := ScheduleNear.D R.G (2^b)
  M_pos := NearWorldClip.modulus_pos R.G _
  T := (hasNet R).choose b
  W := RunNearCap.ncap R b

theorem entropy : NearTailGate.NoEntropy (fun b ↦ (slice R b).T) :=
  (hasNet R).choose_spec.1

/-- The run pays for clipping on the very same cutoff used by `pool`. -/
theorem dyadic : NearWorldClip.Dyadic R.G R.world (cut R) :=
  NearWorldClip.dyadic_of_slotBudget R.G R.world ⟨R.world_P, R.world_lo, R.world_hi⟩
    (by norm_num) R.geometry_budget (RunProfile.slotBudget R)
    (fun b ↦ NearScale.Q R.world.layout (2^b))

theorem geometric : ∀ᶠ b : ℕ in atTop, (slice R b).Geometric R.world b := by
  have hV : ∀ᶠ b : ℕ in atTop, ∀ v ∈ pool R b, RunNearCap.NearTile R (2^b) v := by
    refine .of_forall fun b v hv ↦ ?_
    obtain ⟨hh, hl, hu⟩ := NearArticle.bounds R.G R.world (N := 2^b) hv
    exact RunNearCap.nearTile_of_floor R hh hl hu
  filter_upwards [(dyadic R).slabs, RunNearCap.pool_bounds R (pool R) hV] with b s hcap
  have ht := (hasNet R).choose_spec.2 b
  exact {
    valid := fun _ hv ↦ (R.world.layout.mem_nearContexts.mp hv).1
    divisor := fun _ hv ↦ s.divisor hv
    targets := ht.1
    W_pos := RunNearCap.ncap_pos R b
    bounded := fun n _ ↦ hcap.2 n
    reps := ht.2 }

/-- Flatness of the full fake mean and rarity of its heavy part imply almost-sure
uniform near counts. There is no additional geometric or probabilistic premise. -/
theorem ae_core_of_flat_rare
    (flat : NearTailGate.SmallBand (fun b n ↦
      WorldNear.fake R.world (pool R b) n WorldNear.all - Real.log n))
    (rare : ∀ d : ℝ, 0 < d → ∀ᶠ b in atTop, ∀ n, NearTailGate.band b n →
      Real.exp (RunNearCap.ncap R b) * WorldNear.fake R.world (pool R b) n WorldNear.hvy ≤ d*b) :
    ∀ᵐ ω ∂ R.world.μ, NearTailGate.SmallBand (fun b n ↦
      (WorldNear.core R.world (pool R b) n ω : ℝ) - Real.log n) := by
  have d := dyadic R
  exact WorldNear.ae_core R.world (slice R) (geometric R) (entropy R)
    d.summable d.loss (RunNearCap.ncap_small R) flat rare

end Erdos66.RunNearSlice
