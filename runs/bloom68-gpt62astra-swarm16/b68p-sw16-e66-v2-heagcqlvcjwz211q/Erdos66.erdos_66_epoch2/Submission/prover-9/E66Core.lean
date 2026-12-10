import Submission.RawNearBox
import Submission.NearFarPartition
import Submission.NearBands
import Submission.UltraTiny

/-! # The ordered near count and its pointwise error -/

namespace Erdos66.World

open Finset AdditiveCombinatorics

/-- Count ordered representations of `n` for which both raw contexts lie in the
slab's whole-tile near set. -/
noncomputable def coreCount (G : World) (N t n : ℕ) (ω : G.Ω) : ℕ :=
  ∑ v ∈ G.layout.nearContexts N t, ∑ w ∈ G.layout.nearContexts N t,
    G.edge n v w (ω v) (ω w)

theorem coreCount_eq_sum (G : World) (N t n : ℕ) (ω : G.Ω) :
    G.coreCount N t n ω =
      ∑ v ∈ G.layout.nearContexts N t, ∑ w ∈ G.layout.nearContexts N t,
        G.edge n v w (ω v) (ω w) := rfl

/-- At cutoff `A + Q`, every positive summand at least `A + 2*Q` is near.
Missed representations therefore cost at most the ordered tiny count and twice
the count with first summand in `[X, A + 2*Q)`. -/
theorem coreCount_bounds (G : World) (ω : G.Ω) {N n X A Q : ℕ} (hn : n ≤ 2 * N)
    (hb : ∀ i ∈ NearBands.eras G.layout (2 * N), G.U i ≤ Q) :
    G.coreCount N (A + Q) n ω ≤ sumRep (G.A ω) n ∧
      sumRep (G.A ω) n ≤ G.coreCount N (A + Q) n ω + (Tiny.pairs (G.A ω) n X).card +
        2 * (leftMedium (G.A ω) n X (A + 2 * Q)).card := by
  refine G.sumRep_near_far (G.layout.nearContexts N (A + Q)) ω (X := X) (Y := A + 2 * Q)
    hn (G.layout.nearContexts_subset_frames N (A + Q)) ?_
  intro x hx hY hxn
  have hM := hxn.trans hn
  apply (G.layout.ctx_mem_nearContexts_iff hM).mpr
  refine ⟨hx, ?_⟩
  let i := (G.ctx x).era
  have hi : i ∈ NearBands.eras G.layout (2 * N) :=
    mem_range.mpr (Nat.lt_succ_of_le (NearBands.era_mono G.layout hx hM))
  have hq := hb i hi
  have hp : 0 < G.U i := G.radix.width_pos ..
  have ht : x < x / G.U i * G.U i + G.U i := Nat.lt_div_mul_add (a := x) hp
  change A + Q ≤ x / G.U i * G.U i
  omega

/-- Real-valued error bound, with the subtraction taken in `ℝ`. -/
theorem abs_sumRep_sub_coreCount_le (G : World) (ω : G.Ω) {N n X A Q : ℕ} (hn : n ≤ 2 * N)
    (hb : ∀ i ∈ NearBands.eras G.layout (2 * N), G.U i ≤ Q) :
    |(sumRep (G.A ω) n : ℝ) - (G.coreCount N (A + Q) n ω : ℝ)| ≤
      ((Tiny.pairs (G.A ω) n X).card : ℝ) +
        2 * ((leftMedium (G.A ω) n X (A + 2 * Q)).card : ℝ) := by
  obtain ⟨hlo, hhi⟩ := G.coreCount_bounds (X := X) (A := A) ω hn hb
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hlo)), sub_le_iff_le_add', ← add_assoc]
  exact_mod_cast hhi

end Erdos66.World
