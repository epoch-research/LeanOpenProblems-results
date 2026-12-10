import Submission.DensePrep
import Submission.ClusterColors
import Submission.ColoredSupply
import Submission.Spokes
import Submission.BridgeAllocation
import Submission.VisitLoads
import Submission.VisitRouting
import Submission.VisitNetworks
import Submission.NetworkCycles
import Submission.MonoCost
import Submission.BipCost
import Submission.RoutingParams
import Submission.Global

/-! # Assembling the bounded path closures inside the active graph -/

open SimpleGraph
namespace Erdos184
universe u

/-- Cover every monochromatic edge by a cycle using the calibrated complementary reservoir,
then pay for the remaining edges via three bipartite layers. -/
theorem prepared_decomp : PreparedBound.{u} 8 := by
  classical
  intro V K _ _ A cl link n q hq h1 h2 hv hk ap
  obtain ⟨c, hNbr, hSame, hDiff, hRouter⟩ := Dense.cluster_colors A cl link n q hq h1 h2 hv hk ap
  obtain ⟨P, F, hP, hend, hcov⟩ := mono_packing A c
  have hp : P ≤ 2*n := hP.trans (Nat.mul_le_mul_left _ hv)
  have qpos : 0 < q := lt_of_lt_of_le (by decide : 0 < 10 ^ 8) hq
  obtain ⟨p, hadj, hcl, hcol, hload, hip⟩ := allocate_spokes A cl c F 6 (q^40)
    (pow_pos qpos _) hend (fun v => (Dense.routing_spoke_budget hq h2 hp).trans_le (hNbr v _))
  obtain ⟨S, hvalid, hcap, hdeg⟩ := make_supplies A cl c F link ap (by
    intro i j h
    apply (min_le_right _ _).trans
    have h₁ := hSame i j (!h); have h₂ := hDiff i j h
    simp only [MonoLinkColor, BridgeLinkColor]
    omega) (by
    intro i j h hh; have h₂ := hDiff i j h
    simp only [BridgeLinkColor]; omega)
  obtain ⟨W, B, hmem, hinj⟩ := allocate_bridges A cl c F S hvalid hcap
  obtain ⟨hκ, hh, hcard, hcount⟩ := visit_bounds A cl c F W B p S hcl hcol hload hmem hinj hdeg
  have hb : q^40 + Fintype.card K * q^30 ≤ q^42 := by
    simpa only [one_mul] using Dense.routing_terminal_budget hq hk (by decide : 1 ≤ 4)
  obtain ⟨T, hTle, hTdisj, hTtype, hTreach⟩ := route_visits A cl c F W B p n q hq h2 hk hRouter
    hκ hh (hcard.trans (Nat.mul_le_mul_right _ hp)) (fun v => (hcount v).trans hb)
  obtain ⟨R, hRle, hRdisj, hRtype, hRreach⟩ := visit_networks A cl c F W B p hinj T
    hTle hTdisj hTtype hTreach
  obtain ⟨C, hgood, hdisj, hcontains⟩ := close_networks A c F p hadj hcol hip R
    hRle hRdisj hRtype hRreach
  have hcost := cost_le_of_mono_coverage bipartite_bound_two A c C hgood hdisj (by
    intro x y h he
    obtain ⟨i, hi⟩ := hcov x y h he
    exact ⟨i, hcontains i hi⟩)
  omega

/-- Uniform real linear bound for finite simple graphs in any given universe. -/
theorem uniform_decomp : ∃ C : ℝ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    (cost G : ℝ) ≤ C * Fintype.card V := by
  obtain ⟨D, hd⟩ := dense_bound_of_clustered bipartite_bound_two prepared_decomp.{u}
  exact arbitrary_bound bipartite_bound_two (D := D) (hd := hd)

end Erdos184
