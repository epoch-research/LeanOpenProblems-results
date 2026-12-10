import Submission.BipCost
import Submission.MonoCost
import Submission.DensePrep
import Submission.ClusterColors
import Submission.ColoredSupply
import Submission.BridgeAllocation
import Submission.Spokes
import Submission.VisitLoads
import Submission.VisitRouting
import Submission.VisitNetworks
import Submission.NetworkCycles
import Submission.RoutingParams

/-! # Linear-cost cycle packing in clustered graphs

Close a bounded-load partition of the monochromatic edges through the opposite
color reservoir. The unconsumed edges of the six-color graph are paid for by
the bipartite bound. -/

namespace Erdos184
open Finset SimpleGraph
universe u

theorem prepared_bound_eight : PreparedBound.{u} 8 := by
  classical
  intro V K _ _ G cl link n q hq h1 h2 hv hk ap
  obtain ⟨c,hnbr,hsame,hdiff,hrouter⟩ := Dense.cluster_colors G cl link n q hq h1 h2 hv hk ap
  obtain ⟨P,F,hP,hend,hcover⟩ := mono_packing G c
  have hn : P ≤ 2*n := hP.trans (Nat.mul_le_mul_left 2 hv)
  obtain ⟨S,hs,hcap,hsup⟩ := make_supplies G cl c F link ap
    (fun i j b ↦ Dense.routing_bridge_budget hn (hdiff i j b) (.inr (hsame i j (!b))))
    (fun i j b h ↦ by have := hdiff i j b; change _ ≤ ((link i j).filter (fun z ↦
      (c z.1).1 = b ∧ (c z.2).1 = b ∧ (c z.1).2 ≠ (c z.2).2)).card; omega)
  obtain ⟨W,B,hmem,hinj⟩ := allocate_bridges G cl c F S hs hcap
  obtain ⟨proxy,hadj,hcl,hcol,hproxy,hfresh⟩ := allocate_spokes G cl c F 6 (q^40)
    (Nat.succ_le_of_lt (pow_pos (by omega) _)) hend
    (fun v ↦ (Dense.routing_spoke_budget hq h2 hn).trans_le (hnbr v _))
  obtain ⟨hκ,hh,hcard,hload⟩ := visit_bounds G cl c F W B proxy S hcl hcol hproxy hmem hinj hsup
  have hL : q^40 + Fintype.card K*q^30 ≤ q^42 := by
    simpa only [one_mul] using Dense.routing_terminal_budget hq hk (by decide : 1 ≤ 4)
  obtain ⟨T,hTle,hTdisj,hTtype,hTreach⟩ := route_visits G cl c F W B proxy n q hq h2 hk hrouter
    hκ hh (hcard.trans (Nat.mul_le_mul_right _ hn)) (fun v ↦ (hload v).trans hL)
  obtain ⟨R,hRle,hRdisj,hRtype,hRreach⟩ := visit_networks G cl c F W B proxy hinj T hTle hTdisj hTtype hTreach
  obtain ⟨C,hC,hD,hContains⟩ := close_networks G c F proxy hadj hcol hfresh R hRle hRdisj hRtype hRreach
  have hCost := cost_le_of_mono_coverage bipartite_bound_two G c C hC hD
    (fun x y hxy hc ↦ (hcover x y hxy hc).imp (fun i hi ↦ hContains i hi))
  omega

end Erdos184
