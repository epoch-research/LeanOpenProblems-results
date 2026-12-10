import Submission.SnapshotCore
import Submission.MarkedPocket

/-! # Robust selection on a clean mask of an ordinary snapshot -/

namespace Erdos104.SnapshotCore.Shot
open Finset

/-- Select a robust pocket of original row and site labels. The pair cap is inherited
from the unit hits in the shot, so the density cost is `3 * 2 * d = 6 * d`. -/
theorem select {E I : Type*} [Fintype E] [Fintype I] [DecidableEq I] (s : Shot E I)
    (U₀ : Finset I) (H : Finset E) (hs : H ⊆ induced s.cleanRows s.sites U₀)
    {n d : ℕ} (hn : 0 < n) (hv : Fintype.card I ≤ n) (hden : n ^ 2 ≤ d * H.card) :
    Nonempty (MarkedPocket.Selection (MarkedPocket.slots s.idx) H U₀ n (6 * d)) := by
  classical
  apply MarkedPocket.indexed_core s.idx H U₀ n d 2 hn hv hden (fun e _ => s.ii e)
  · intro e he k
    exact (mem_filter.mp (hs he)).2 (s.mem_sites.mpr ⟨k, rfl⟩)
  · intro i j hij
    refine (card_le_card (t := s.fan i ∩ s.fan j) ?_).trans (s.codegree hij)
    intro e he
    obtain ⟨hi, hj⟩ := (mem_filter.mp he).2
    exact mem_inter.mpr ⟨s.mem_fan.mpr (s.mem_sites.mpr hi), s.mem_fan.mpr (s.mem_sites.mpr hj)⟩

end Erdos104.SnapshotCore.Shot
