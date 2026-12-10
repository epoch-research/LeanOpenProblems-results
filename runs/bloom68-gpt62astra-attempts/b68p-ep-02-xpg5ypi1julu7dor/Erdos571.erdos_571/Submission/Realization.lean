import Submission.Iteration
import Submission.Lower
import Submission.LowerAsymptotic

/-! # Selecting a single forbidden graph

The number of strands is chosen using the coefficient specialization in the lower
bound. At that fixed number of strands the upper construction supplies a single
bipartite graph. Neither its order nor its edge set varies with the order `n`
of the extremal problem.
-/

namespace E571
open SimpleGraph Filter Asymptotics

private theorem contained_of_model {F : Pattern} {V : Type} {G : SimpleGraph V}
    (h : Models F G) : F.graph ⊑ G := by
  obtain ⟨f,hf⟩ := h
  refine ⟨⟨⟨f,?_⟩,f.injective⟩⟩
  rintro _ _ ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact hf e
  · exact (hf e).symm

private theorem bipartite (F : Pattern) : F.graph.IsBipartite := by
  refine ⟨Coloring.mk (finTwoEquiv.symm ∘ F.side) ?_⟩
  rintro _ _ ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact fun h ↦ F.opposite e (finTwoEquiv.symm.injective h)
  · exact fun h ↦ F.opposite e (finTwoEquiv.symm.injective h.symm)

private theorem upper_bound {F : Pattern} {x : ℝ} (hu : Upper F x) :
    ∃ C : ℝ, ∀ n : ℕ, (extremalNumber n F.graph : ℝ) ≤ C * (n : ℝ) ^ (1+x) := by
  obtain ⟨C,hC,h⟩ := hu
  refine ⟨C, fun n ↦ ?_⟩
  rw [← Fintype.card_fin n]
  apply (extremalNumber_le_iff_of_nonneg F.graph (by positivity)).mpr
  intro G _ hfree
  exact le_of_not_gt fun he ↦ hfree (contained_of_model (h G he))

theorem realize_generated {x : ℝ} (hx : Generated x) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ ↦ (extremalNumber n G : ℝ)) (fun n : ℕ ↦ (n : ℝ)^(1+x)) := by
  classical
  obtain ⟨r,a,b,ha,hab,hexp,hbuild⟩ := hx
  obtain ⟨t,P,ht,hhost⟩ := lower_host r a b ha hab
  obtain ⟨F,hS,hF,-,-⟩ := hbuild t ht
  obtain ⟨c,hc,hlo⟩ := prime_hosts_lower F r a b ha hab P (by
    intro p hp hp'
    obtain ⟨G,hG,havoid⟩ := hhost p hp hp'
    exact ⟨G,hG,havoid F hS⟩)
  rw [show 2 - (a : ℝ) / b = 1 + x by linarith] at hlo
  obtain ⟨C,hhi⟩ := upper_bound hF
  let e := Fintype.equivFin F.V
  let J := F.graph.map e.toEmbedding
  let iso : F.graph ≃g J := SimpleGraph.Iso.map e F.graph
  refine ⟨_, J, (bipartite F).map e.toEmbedding, ?_⟩
  have hu (n : ℕ) := extremalNumber_congr_right (n := n) iso
  constructor
  · refine IsBigO.of_bound C <| Eventually.of_forall fun n ↦ ?_
    simpa only [← hu, Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
      using hhi n
  · refine IsBigO.of_bound c⁻¹ ?_
    filter_upwards [hlo] with n hn
    simpa only [← hu, Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
      using (le_inv_mul_iff₀ hc).mpr hn

end E571
