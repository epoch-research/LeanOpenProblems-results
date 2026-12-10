import Submission.E713.PortCoarseCap
import Submission.E713.PortCoarseRecord
import Submission.E713.PortFDRC
import Submission.E713.PortAssemble
import Submission.E713.PortMoment
import Submission.E713.PortProjection
import Submission.E713.PortPlane
import Submission.E713.PortWrap

/-!
# The 367-vertex counterexample

For the bipartite graph `F`, the elementary binary constructions give frequent
lower peaks of coefficient one on the edge scale `n * √n`. The panel estimates
bound the dart coefficient by two, and recover a linear support of order about
`n/4` at any peak. Its order has to be asymptotic to a power of four, so the
intermediate orders `8 * 4^i` rule out a pure power law.
-/

namespace E713.Port
open Filter SimpleGraph
open scoped Topology

/-- Unconditional reduction for every sequence of ordinary `F`-free graphs. -/
theorem free_reduction {n : ℕ → ℕ} (G : ∀ i, SimpleGraph (Fin (n i)))
    (hn : Tendsto n atTop atTop) (hf : ∀ i, F.Free (G i)) : Nonempty (Reduction G) := by
  have hArc {m : ℕ} (H : SimpleGraph (Fin m)) (h : F.Free H) :
      (arcCount H : ℝ) ≤ 16 * (m : ℝ) ^ (5 / 3 : ℝ) := by
    simpa only [Fintype.card_fin] using arcCount_le_of_free H h
  exact reduction_of_global_free_bounds G hn hf (coarseRecord F 16 (coarseCap 16) hArc) ⟨16, hArc⟩

/-- For the fixed port graph, a peak can occur only at an order near four times
an integral power of four. All freeness and containment here are non-induced. -/
theorem free_peak_scale {n : ℕ → ℕ} (G : ∀ i, SimpleGraph (Fin (n i)))
    (hn : Tendsto n atTop atTop) (hf : ∀ i, F.Free (G i))
    (hp : Tendsto (fun i => (Darts (G i) : ℝ) / (n i * Real.sqrt (n i))) atTop (𝓝 2)) :
    ∃ k : ℕ → ℕ, Tendsto (fun i => (n i : ℝ) / (4 * (4 : ℝ) ^ k i)) atTop (𝓝 1) := by
  obtain ⟨r⟩ := free_reduction G hn hf
  obtain ⟨B⟩ := Moments.base_at_peak hn r hp
  have hm : Tendsto B.m atTop atTop := (tendsto_natCast_atTop_iff (R := ℝ)).mp
    (Tendsto.num (g := fun i => (n i : ℝ)) (tendsto_natCast_atTop_atTop.comp hn)
      (by norm_num : (0 : ℝ) < 1 / 4) B.ratio)
  obtain ⟨k, hk⟩ := supportOrderOfJFree B.U hm B.dense B.linear
    (fun i h => hf i (h.trans (B.lifts i)))
  refine ⟨k, ?_⟩
  have h := hk.div (B.ratio.const_mul 4) (by norm_num : 4 * (1 / 4 : ℝ) ≠ 0)
  rw [show (1 : ℝ) / (4 * (1 / 4)) = 1 by norm_num] at h
  apply h.congr'
  filter_upwards [hm.eventually_gt_atTop 0, hn.eventually_gt_atTop 0] with i hmi hni
  have hm0 := (Nat.cast_pos.mpr hmi : (0 : ℝ) < B.m i).ne'
  have hn0 := (Nat.cast_pos.mpr hni : (0 : ℝ) < n i).ne'
  dsimp
  field_simp

open scoped Classical in
theorem not_universal_power_law :
    ¬ ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
      ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧ Asymptotics.IsEquivalent atTop
        (fun n : ℕ => (extremalNumber n G : ℝ)) (fun n : ℕ => c * (n : ℝ) ^ α) := by
  apply disproof_of_peaks F F_isBipartite F_two_le_card_edgeFinset
    (fun c _ hc => (frequently_high_iff_div _ c).mpr (F_frequently_high hc)) _ free_peak_scale
  intro n G hn hf ε hε
  obtain ⟨r⟩ := free_reduction G hn hf
  exact Moments.sparse_upper r hn ε hε

end E713.Port
