import Submission.ProfileGate
import Submission.RunBudgets
import Submission.RunWorld
import Submission.NearTailGate

/-! # Representative targets for the near counts of a scheduled run -/

namespace Erdos66.RunNearNet
open Filter Finset Window NearTailGate RunBudgets

variable {extra : ℕ → ℕ} (R : Scheduled extra)

/-- The actual world's layers pay an arbitrarily small fraction of the local log-prime
for their tags and palettes; no entropy assumption is required of the vertex pool. -/
lemma slotCharge : ScheduleProfile.SlotCharge R.G R.world := by
  intro η hη
  have hdecay : ∀ᶠ k : ℕ in atTop, 1 / ((R.G.e k : ℝ) + 1) ≤ η :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp R.G.grow_e).eventually_le_const hη
  filter_upwards [slot_charges R, hdecay] with k hc hk
  have hε : eps (R.G.e k) ≤ η := by
    have h := eps_normalized (Nat.le_add_right (R.G.e k) 2)
    linarith [eps_pos (R.G.e k)]
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ R.G.p k by exact_mod_cast (R.G.prime k).one_le)
  change ((R.D k).t : ℝ) * (1 + Real.log (R.D k).K) ≤ _
  exact le_trans (by linarith only [hc.1]) (mul_le_mul_of_nonneg_right hε hl)

/-- One representative works simultaneously for every pair of vertices and palettes.
Both membership and coverage hold on *every* band, even though `Pool` is eventual. -/
theorem exists_net (V : ℕ → Finset Raw) (hV : ProfileGate.Pool R.G R.world V) :
    ∃ T : ℕ → Finset ℕ, NoEntropy T ∧ ∀ b,
      (∀ r ∈ T b, band b r) ∧ ∀ n, band b n → ∃ r ∈ T b,
        ∀ v ∈ V b, ∀ w ∈ V b, ∀ k l,
          R.world.frameWeight n v w k l = R.world.frameWeight r v w k l := by
  have align : ScheduleProfile.Agrees R.G R.world := ⟨R.world_p, R.world_lo, R.world_hi⟩
  let err := fun k ↦ eps (R.G.e k)
  obtain ⟨T, hsub, hent, hcover⟩ := ProfileGate.exists_net R.G R.world (by norm_num)
    R.geometry_budget align err err R.local_good (slotCharge R) V hV
  refine ⟨T, hent, ?_⟩
  intro b
  refine ⟨fun _ hr ↦ mem_Ico.mp (hsub b hr), ?_⟩
  intro n hn
  obtain ⟨r, hr, _, he⟩ := hcover b n (mem_Ico.mpr hn)
  exact ⟨r, hr, fun v hv w hw k l ↦ he v hv w hw (some k) (some l)⟩

end Erdos66.RunNearNet
