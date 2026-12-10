import Submission.Proof.Affine128End
import Submission.Proof.Coherent128

/-! # Conditional endgame on full covered squares -/
namespace Erdos970.Research.Affine128
open Filter Finset Real Coherent128 Owners128
open scoped Classical

/-- Combine the proved uniform chart selector and endgame on the same parent.
No other analytic or extraction premise; no changes to the official declaration. -/
theorem no_large_full (sw : SW) : ∀ᶠ x : ℕ in atTop, ∀ n a, ¬Full x n a := by
  obtain ⟨K,_,d,dp,J,F,chart⟩ := full_squares
  obtain ⟨C,_,thin⟩ := chart.cofactor tolerance (by norm_num [tolerance])
  have impossible : ∀ᶠ z : Square in large, False := by
    filter_upwards [chart.dense,chart.height,thin,side_grows.eventually (not_sharp_of_distribution sw J C K),
      area_grows.eventually_gt_atTop 1] with z ⟨P,O,_,pl,ph,ct,own⟩ ⟨den,h⟩ miss veto big
    have pn := (rpow_pos_of_pos (zero_lt_one.trans big) _).trans_le pl
    have lb : 0<d*P/logs z.x := div_pos (mul_pos dp pn) (log_pos big)
    obtain ⟨p,hp⟩ := card_pos.mp (Nat.cast_pos.mp (lb.trans_le ct))
    obtain ⟨_,left,right,sharp,hit⟩ := own p hp
    have hi : (p:ℝ)≤(area z.x)^w₀ := (by exact_mod_cast right.le : (p:ℝ)≤2*P).trans ph
    exact veto z.n z.a (F z) p z.full.installed (pl.trans (Nat.cast_le.mpr left)) hi hit den h miss.le sharp
  exact large_iff.mp impossible

/-- Conditional research corollary, using the type (not the value) of the official theorem. -/
theorem erdos970_of_SW (sw : SiegelWalfisz) : Erdos970.Research.QuadraticBound := by
  by_contra hneg
  obtain ⟨_,_,none,n,a,full⟩ := exists_full_with hneg (no_large_full (sw_of_endpoints sw)) 0
  exact none n a full

end Erdos970.Research.Affine128
