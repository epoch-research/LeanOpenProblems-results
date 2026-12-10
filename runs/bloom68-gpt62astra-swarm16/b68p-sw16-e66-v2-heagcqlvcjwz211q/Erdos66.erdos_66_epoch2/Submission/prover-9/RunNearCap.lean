import Submission.RunBudgets
import Submission.RunWorld
import Submission.ScheduleLocate
import Submission.ScheduleRates
import Submission.E66WorldLaw
import Submission.WorldBranch

/-! # Multiplicity cap for all near tiles of a scheduled world

The era of a valid tile is already determined by its left endpoint. Localizing that
endpoint puts the tile's entire active window above the half-site threshold for `Good`.
No occupancy, palette, or target restriction enters the multiplicity estimate. -/

noncomputable section
namespace Erdos66.RunNearCap
open Filter Finset Window RunBudgets

variable {extra : ℕ → ℕ} (R : Scheduled extra)

/-- Natural-valued cap in the dyadic slab indexed by `b`. -/
def ncap (b : ℕ) : ℕ := cap (R.G.e (dyadicSite R.G b))

lemma ncap_pos (b : ℕ) : 0 < ncap R b := cap_pos _

/-- The scheduled overhead even pays the square of the cap. -/
lemma ncap_sq_le : ∀ᶠ b : ℕ in atTop, (ncap R b)^2 ≤ b := by
  filter_upwards [dyadic_overhead R] with b hb
  let m := R.G.e (dyadicSite R.G b)
  calc
    (ncap R b)^2 ≤ (cap m + 1)^2 := Nat.pow_le_pow_left (Nat.le_succ _) _
    _ ≤ (m+1)^8 * (cap m + 1)^2 := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ H extra m := Nat.le_add_left ..
    _ ≤ b := hb

/-- The real smallness bound with the quantifiers used by `WorldNear.ae_core`. -/
theorem ncap_small (d : ℝ) (hd : 0 < d) : ∀ᶠ b : ℕ in atTop, (ncap R b : ℝ) ≤ d*b := by
  have hb : ∀ᶠ b : ℕ in atTop, 1/d^2 ≤ (b:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [ncap_sq_le R, hb] with b hsq hlarge
  have hs : (ncap R b : ℝ)^2 ≤ b := by exact_mod_cast hsq
  have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos hd)).mp hlarge) (Nat.cast_nonneg b)
  apply (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity : 0 ≤ d*b)).mp
  nlinarith only [hs, h]

/-- Membership conditions on the entire tile, not on a selected point of a representation. -/
def NearTile (N : ℕ) (v : Raw) : Prop :=
  R.world.layout.valid v ∧ (N:ℝ) ^ (1 - R.G.κ (R.G.site (2*N))) ≤ R.world.tileBase v ∧
    R.world.tileBase v ≤ 2*N

lemma nearTile_of_floor {N : ℕ} {v : Raw} (hv : R.world.layout.valid v)
    (hlo : ⌊(N:ℝ) ^ (1 - R.G.κ (R.G.site (2*N)))⌋₊ + 1 ≤ R.world.tileBase v)
    (hhi : R.world.tileBase v ≤ 2*N) : NearTile R N v :=
  ⟨hv, (Nat.lt_of_floor_lt hlo).le, hhi⟩

lemma site_tileBase {v : Raw} (hv : R.world.layout.valid v) :
    R.G.site (R.world.tileBase v) = v.era := by
  rw [← R.world_era]
  apply R.world.radix.era_eq_of_mem R.world.layout.big hv.2.1
  have hu : 0 < R.world.U v.era := R.world.radix.width_pos ..
  exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self v.top) hu).trans_le hv.2.2

/-- Every near tile has an era at most `J = site (2*N)` and a lower cut strictly
above `J/2`, simultaneously over all valid raw vertices. -/
theorem near_location : ∀ᶠ N : ℕ in atTop, ∀ v, NearTile R N v →
    v.era ≤ R.G.site (2*N) ∧ R.G.site (2*N)/2 < R.G.lo v.era := by
  filter_upwards [R.G.dyadic_site_locate (by norm_num) R.geometry_budget,
    R.G.dyadic_site_tendsto.eventually (R.G.nearby_of_log_close (by norm_num) R.geometry_budget)]
    with N hloc hclose v hv
  have h := hloc (R.world.tileBase v) hv.2.2 hv.2.1
  dsimp only at h
  rw [site_tileBase R hv.1] at h
  exact ⟨h.1, (hclose v.era h.1 h.2).1⟩

/-- `Good` for *all* active slots of each near tile, not only the shared slots
of a single pair. Each field keeps its own stage precision. -/
theorem near_slots_good : ∀ᶠ N : ℕ in atTop, ∀ v, NearTile R N v →
    ∀ j ∈ R.world.activeSlots v.era, (R.D j).Good (eps (R.G.e j)) (eps (R.G.e j)) := by
  filter_upwards [near_location R, R.G.dyadic_site_tendsto.eventually (mixed_good R)]
    with N hl hg v hv j hj
  rw [R.world_activeSlots] at hj
  exact hg j ((hl v hv).2.le.trans (mem_Ico.mp hj).1)

/-- Only the first tile actually needs to be near: its window bounds the shared
length, and every shared slot belongs to it. This includes equal raw vertices
with arbitrary, potentially different palettes. -/
theorem near_frameWeight : ∀ᶠ N : ℕ in atTop, ∀ v, NearTile R N v →
    ∀ w, R.world.layout.valid w → ∀ (n : ℕ) k l,
      R.world.frameWeight n v w k l ≤ cap (R.G.e (R.G.site (2*N))) := by
  filter_upwards [near_location R, near_slots_good R, R.G.dyadic_site_tendsto.eventually (all_caps R)]
    with N hloc hg hcap v hv w hw n k l
  calc
    _ ≤ 2 ^ min (R.world.len v.era) (R.world.len w.era) :=
      R.world.frameWeight_le_pow hv.1 hw (err := fun j ↦ eps (R.G.e j)) (rare := fun j ↦ eps (R.G.e j))
        (fun j hj ↦ hg v hv j (mem_inter.mp hj).1) n k l
    _ ≤ 2 ^ R.world.len v.era := Nat.pow_le_pow_right (by decide) (min_le_left ..)
    _ ≤ _ := hcap v.era (hloc v hv).1

/-- Whole-pool form on dyads, for any family made of valid tiles in the indicated
range. In particular the second conclusion entails the `Slice.Geometric.bounded`
field, since it does not even restrict `n` to the target band. -/
theorem pool_bounds (V : ℕ → Finset Raw)
    (hV : ∀ᶠ b : ℕ in atTop, ∀ v ∈ V b, NearTile R (2^b) v) :
    ∀ᶠ b : ℕ in atTop,
      (∀ v ∈ V b, ∀ j ∈ R.world.activeSlots v.era, (R.D j).Good (eps (R.G.e j)) (eps (R.G.e j))) ∧
      (∀ n, ∀ v ∈ V b, ∀ w ∈ V b, ∀ k l, R.world.frameWeight n v w k l ≤ ncap R b) := by
  have hp := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))
  filter_upwards [hV, hp.eventually (near_slots_good R), hp.eventually (near_frameWeight R)]
    with b hv hg hw
  refine ⟨fun v h j hj ↦ hg v (hv v h) j hj, ?_⟩
  intro n v h w h' k l
  simpa only [ncap, dyadicSite, pow_succ, Nat.mul_comm (2^b) 2] using
    hw v (hv v h) w (hv w h').1 n k l

end Erdos66.RunNearCap
