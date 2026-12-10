import Submission.BallCover
import Submission.JoinCuts
import Submission.LayerGlue
import Submission.Proximity
import Submission.RootLevel
import Submission.SmallSet

/-! # Bounded transversals at all scales give uniformly bounded chromatic number -/

open SimpleGraph
namespace Erdos74
variable {V : Type*}

theorem colorable_of_oddHitters (G : SimpleGraph V)
    (hit : ∀ r : ℕ, ∃ D : Finset (Sym2 V), D.card ≤ r / 4 ∧
      ∀ v (p : (G.deleteEdges (D : Set _)).Walk v v),
      p.length ≤ 100 * (r + 1)^2 → ¬Odd p.length) : G.Colorable 12 := by
  classical
  apply colorable_of_layer_mod_three G (rootLevel G) 4 (fun a ↦ rootLevel_le_of_adj a)
  intro r
  let S := {v | rootLevel G v = r}
  change (G.induce S).Colorable 4
  by_cases hr : r = 0
  · refine Colorable.mono (show 2 ≤ 4 by decide) <| bipartite_induce_of_no_odd_root G S ?_
    exact fun v hv ↦ rootLevel_eq_zero_iff.mp ((show rootLevel G v = r from hv).trans hr)
  obtain ⟨D, hD, htail⟩ := hit r
  let C := endpointFinset D
  have hC : C.card ≤ 2 * D.card := card_endpointFinset D
  have hshort {v : V} (hv : v ∈ S) (p : G.Walk v v) (hp : p.length < r) : ¬ Odd p.length := by
    intro ho
    have h := rootLevel_le_length p ho
    have hx : rootLevel G v = r := hv
    omega
  apply colorable_four_of_endpoint_subgraph G S C D (fun e he x hx ↦ mem_endpointFinset.mpr ⟨e,he,hx⟩)
    (bipartite_small_stratum G S C r (fun _ ↦ hshort) (by omega))
  apply bipartite_of_ballCover _ S C r _ ?_ htail
  · intro v hv
    have hv' : rootLevel G v = r := hv
    obtain ⟨p, hp, hl⟩ := exists_loop_of_rootLevel_ne_zero (hv' ▸ hr)
    rw [hv'] at hl
    have hlen : p.length ≤ 100 * (r + 1)^2 := by rw [hl]; nlinarith
    simpa only [hl] using near_deletedEndpoint_of_odd D p hp hlen htail
  · calc
      2 * ((2*r+1)*C.card + r) + 1 ≤ 2 * ((2*r+1)*r + r) + 1 := by gcongr; omega
      _ ≤ 100*(r+1)^2 := by nlinarith
end Erdos74
