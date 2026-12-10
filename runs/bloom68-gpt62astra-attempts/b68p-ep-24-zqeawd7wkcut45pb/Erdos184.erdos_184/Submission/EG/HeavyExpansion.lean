import Submission.EG.HeavyCut
import Submission.EG.HeavyScale

/-! # Expansion of the actual induced residual graph of each block -/

namespace EG.Heavy
open Cores

variable {S D : VSet} {E U : Edges} {C : Finset VSet} {h : ℝ}

/-- Scale the cut certificates. Only quarter-strength remaining interiors are
needed here; no other edges are assumed to expand. -/
theorem residual_expands_quarter (hn : 1 ≤ S.card) (hc : Family S E h C) (hU : U ⊆ interiors E C)
    (he : ∀ B ∈ C, Expands (inside E B \ U) B (coreRate S.card / 4))
    (hd : D ∈ blocks E C (threshold S.card)) :
    Expands (inside (residual E C (threshold S.card) U) D) D (blockRate S.card) := by
  suffices hr : Expands (residual E C (threshold S.card) U) D (blockRate S.card) from
    expands_of_local_edges hr (fun _ hx _ hy hxy => mem_inside_mk.mpr ⟨hxy, hx, hy⟩)
  have hD := block_subset hc hd
  obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hd
  intro X hx
  have cut := cut_estimates hc hU he hx
  apply cut_scale hn (Nat.cast_nonneg _) _ cut.1 (fun hw => cut.2 (by exact_mod_cast hw))
  exact_mod_cast (min_le_left _ _).trans (Finset.card_le_card (hx.trans hD))

/-- Routing-facing interface: `U` can be the union of multiple batches. There
is no condition on how it was chosen or on its maximum degree. -/
theorem residual_expands (hn : 1 ≤ S.card) (hc : Family S E h C) (hU : U ⊆ interiors E C)
    (he : ∀ B ∈ C, Expands (inside E B \ U) B (coreRate S.card / 2))
    (hd : D ∈ blocks E C (threshold S.card)) :
    Expands (inside (residual E C (threshold S.card) U) D) D (blockRate S.card) := by
  have hh : 0 ≤ coreRate S.card := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact residual_expands_quarter hn hc hU (fun B hb => expands_mono (he B hb) (by linarith)) hd

end EG.Heavy
