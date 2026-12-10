import Submission.Proof.Work10.GridBounds
import Submission.Proof.Work8.GridSelect
import Submission.Proof.Work8.PrimeDyad

/-! # Decoder size and height on the actual selected full dyads -/

namespace GridGeometry10
open Finset Real Filter Grid15 Grid15.Box

/-- All bounds here apply to the whole selected Cartesian box. In particular
`height_le` does not require a nonzero weight, primality or distinctness. -/
structure DecoderGeometry (L B : ℝ) (H M j : ℕ) (g : Tuple) : Prop where
  sample_pos : 0 < ⌊√L⌋₊
  target_le : g.target.card ≤ ⌊√L⌋₊^g.n
  axis_size (i : Fin g.n) : ⌊√L⌋₊ ≤ (g.axes i).card
  cofactor_le : j ≤ M^2
  height_le (t : Fin g.n → ℕ) (ht : t ∈ Fintype.piFinset g.axes) :
    shiftStep j t ≤ M^(H+2)
  log_height_le : (Nat.log 2 (2*M^(H+2)) : ℝ) ≤ logCost B H * (1+Real.log L)

/-- The only inputs that vary after the onset are the actual physical length,
arity cap, box and tag, with the two bounds on the length and the cofactor scale. -/
theorem eventually_decoderGeometry (k : ℕ) (hk : 1 ≤ k) (B : ℝ) (hB : (k:ℝ)+1 ≤ B) :
    ∀ᶠ L : ℝ in atTop, ∀ {Hmin H M j : ℕ} {g : Tuple}, 120*k+4 ≤ Hmin →
      L^B/2 ≤ (M:ℝ) → (M:ℝ) ≤ 2*L^(1.1*B) →
      Box8.BoxShape L (100*(k:ℝ)) Hmin H M g → (j:ℝ)*g.scale ≤ (M:ℝ)*L^k →
      DecoderGeometry L B H M j g := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hu : (1:ℝ) < 0.40*(100*(k:ℝ)) := by linarith
  filter_upwards [eventually_ge_atTop (2:ℝ), eventually_target_capacity (60*k),
    Box8.eventually_primeDyad_sqrt_sample hu] with L hL hcap haxis
  intro Hmin H M j g hloN hlo hhi hs hj
  have hL' : 0 < L := by linarith
  have hM : 0 < M := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < L^B/2) hlo)
  have ht : (g.target.card:ℝ) ≤ L^(60*k : ℕ) := by
    have hsub : g.target ⊆ range (2^(g.last+1)) := by
      intro p hp
      change p ∈ (Ico (2^g.last) (2^(g.last+1))).filter Nat.Prime at hp
      exact mem_range.mpr (mem_Ico.mp (mem_filter.mp hp).1).2
    have hcard : g.target.card ≤ 2^(g.last+1) := by simpa only [card_range] using card_le_card hsub
    have hexp : (0.60:ℝ)*(100*(k:ℝ)) = (↑(60*k : ℕ):ℝ) := by push_cast; ring
    have hh := hs.last_hi
    rw [hexp, Real.rpow_natCast] at hh
    exact (show (g.target.card:ℝ) ≤ (2:ℝ)^(g.last+1) by exact_mod_cast hcard).trans hh
  have hscale : (1:ℝ) ≤ g.scale := by exact_mod_cast (Nat.succ_le_of_lt g.scale_pos)
  have hjsq := cofactor_sq hL hB hlo ((le_mul_of_one_le_right (Nat.cast_nonneg _) hscale).trans hj)
  refine ⟨hcap.1, hcap.2 (by have := hs.arity_lo; omega) ht, ?_, hjsq, ?_,
    log_full_height (by linarith only [hL]) (by linarith only [hk',hB]) hM hhi⟩
  · intro i
    exact (haxis (g.axis i) (hs.axis_lo i)).2
  · intro t ht
    exact full_product_height hM (by have := hs.arity_hi; omega) hjsq hs.axis_cap ht

end GridGeometry10
