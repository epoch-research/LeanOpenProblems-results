import Submission.Finite
import Submission.Geometry
import Submission.SpeedProof
import Submission.Stock
import Submission.Tune
import Submission.Window
import Submission.Staircase
import Submission.Archive

/-! # Choice of the global sequence of residue systems -/
namespace Erdos66
open Filter Clock

theorem schedule : Schedule := by
  intro T
  obtain ⟨S⟩ := make_stock finite_supply scales
  obtain ⟨m, hm, hT⟩ := staircase S.H (fun u ↦ T (S.f u))
  obtain ⟨B, hB⟩ := make_book S hm
  have hm' := hm.2.2.1.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨B, fun b ↦ S.f (m b), S.tend.comp hm', ?_⟩
  filter_upwards [hT, windows (geometry has_speed) hm hB, hm'.eventually S.shape,
      geometry has_speed hm hB.toTimed] with b ht hw hs hg
  have hloc := (hg (S.f (m b)) hs b ((S.f (m b)).refl b)).2
  exact ⟨ht, hw, hloc.2.2.1.mono (B.live_sub b)⟩

end Erdos66
