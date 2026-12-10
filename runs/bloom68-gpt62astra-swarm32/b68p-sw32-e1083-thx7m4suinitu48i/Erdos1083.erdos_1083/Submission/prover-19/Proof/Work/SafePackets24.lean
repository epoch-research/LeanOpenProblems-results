import Submission.Proof.Work.SafePacket26
import Submission.Proof.PolarScheduled24
import Submission.Proof.PolarToForest24

/-! # The real scheduled endpoint supplies the Safe26 packet contract

The single numerical envelope is chosen before the index, mask or chart maps.
Only the comparison constant of the original strict leaves is widened: their
radii, endpoint lists and selected pairs are unchanged. No wall-return rule,
price on a geometric sector, or recursive cut hypothesis is used here.
-/
namespace Erdos1083.Safe26

open PolarForest32 Polar24 Finset

/-- Unconditional provider for positive budgets and positive price slack. -/
theorem provider_of_schedule {a b : ℕ} {ε : ℝ} (F : Family a b)
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) : Provider F ε := by
  intro h j cx cy DX DY hcx hcy σ η hη
  obtain ⟨z, run⟩ := Endpoint.available_of_schedule.{0} (DX := DX) (DY := DY) σ ha hb hcx hcy hε η hη
  let N := max (max z.Rmin z.M) (max z.fan z.degree)
  have hR : z.Rmin ≤ N := (le_max_left ..).trans (le_max_left ..)
  have hM : z.M ≤ N := (le_max_right ..).trans (le_max_left ..)
  have hfan : z.fan ≤ N := (le_max_left ..).trans (le_max_right ..)
  have hdeg : z.degree ≤ N := (le_max_right ..).trans (le_max_right ..)
  refine ⟨N, ?_⟩
  intro i hi E hE p q dx dy
  let I := Actual.Instance.ofPairs (F.X i) (F.Y i) E (hE.trans (F.flags_sub i))
  obtain ⟨res⟩ := run (F.R i) (hR.trans hi) I p q (F.X_size i) (F.Y_size i) dx dy
  exact ⟨{ rx := res.rx, ry := res.byPoly, rx_ne := res.rx_ne, ry_ne := res.by_ne,
           rx_deg := res.rx_deg.trans hdeg, ry_deg := res.by_deg.trans hdeg,
           ns := res.ns, fan := res.fan.trans hfan,
           strict := fun k => ToForest.widenLeaf (ToForest.strictLeaf res Subset.rfl Subset.rfl hE k) hM,
           cover := res.cover, pack := res.pack }⟩

end Erdos1083.Safe26
