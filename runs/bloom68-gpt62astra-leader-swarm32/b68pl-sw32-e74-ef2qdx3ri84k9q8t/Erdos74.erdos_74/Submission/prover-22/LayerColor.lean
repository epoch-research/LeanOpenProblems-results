import Submission.Layers
import Submission.EdgeGeometry
import Submission.BallGeometry

/-! A sparse transversal of short odd walks at each scale gives finite chromatic number. -/

open SimpleGraph
namespace Erdos74
variable {V : Type*}

theorem colorable_from_hitters (G : SimpleGraph V)
    (H : ∀ r : ℕ, ∃ E : Finset (Sym2 V), E.card ≤ r / 4 ∧
      ∀ v (p : (G.deleteEdges (E : Set _)).Walk v v), p.length ≤ 100*(r+1)^2 → ¬Odd p.length) :
    G.Colorable 12 := by
  apply colorable_of_layer_mod_three G (rootLevel G) 4 (fun h => rootLevel_le_of_adj h)
  intro r
  by_cases hr : r = 0
  · subst r
    exact Colorable.mono (by decide : 2 ≤ 4) (bipartite_of_no_odd_root G _ (fun _ hx => rootLevel_eq_zero_iff.mp hx))
  let S := {v | rootLevel G v = r}
  obtain ⟨E,hE,hn⟩ := H r
  let C := endpointFinset E
  have he : C.card ≤ 2*E.card := card_endpointFinset E
  have hcr : C.card ≤ r := by omega
  refine colorable_four_of_endpoint_subgraph G S C E (fun e he v hve => mem_endpointFinset.mpr ⟨e,he,hve⟩) ?_ ?_
  · refine bipartite_small_stratum G S C r ?_ (by omega)
    intro v hv p hlt ho
    have hl := rootLevel_le_length p ho
    change rootLevel G v = r at hv
    omega
  · apply bipartite_of_ballCover (G.deleteEdges E) S C r (100*(r+1)^2) _ hn
    · nlinarith [Nat.mul_le_mul_left (2*r+1) hcr]
    · intro v hv
      change rootLevel G v = r at hv
      obtain ⟨p,ho,hp⟩ := exists_loop_of_rootLevel_ne_zero (hv ▸ hr)
      rw [hv] at hp
      have hlen : p.length ≤ 100*(r+1)^2 := by rw [hp]; nlinarith
      exact hp ▸ near_deletedEndpoint_of_odd E p ho hlen hn
end Erdos74
