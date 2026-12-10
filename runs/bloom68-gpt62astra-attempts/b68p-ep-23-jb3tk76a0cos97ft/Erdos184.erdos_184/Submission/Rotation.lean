import FormalConjecturesUtil
import Submission.Rotation.Cycle

/-!
# A cycle containing a set with small closed neighborhood

`ErdosGallaiRotation.exists_cycle_small_neighborhood` is the Pósa-rotation ingredient:
choose a longest path and take all its ends reachable with the first vertex fixed.
-/

namespace ErdosGallaiRotation

variable {V : Type*} [DecidableEq V]

/-- On the original path there are at most two shifted positions per member of `B`. -/
lemma Path.envelope_card_le {G : SimpleGraph V} {n : ℕ} (P : Path G n) (B : Finset V) :
    (P.envelope B).card ≤ 3 * B.card := by
  let prev := fun x ↦ P.v (P.position x - 1)
  let next := fun x ↦ P.v (P.position x + 1)
  change (B ∪ B.image prev ∪ B.image next).card ≤ 3 * B.card
  have h₁ := Finset.card_union_le B (B.image prev)
  have h₂ := Finset.card_union_le (B ∪ B.image prev) (B.image next)
  have hp : (B.image prev).card ≤ B.card := Finset.card_image_le
  have hn : (B.image next).card ≤ B.card := Finset.card_image_le
  omega

variable [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Pointwise-degree form of the rotation lemma. The neighborhood is taken in `G`,
not just along the cycle or in the induced graph on its vertices. -/
theorem exists_cycle_small_neighborhood_of_degree (hd : ∀ v, 2 ≤ G.degree v) :
    ∃ B : Finset V, B.Nonempty ∧
      (∃ z, ∃ c : G.Walk z z, c.IsCycle ∧ B ⊆ c.support.toFinset) ∧
      (B ∪ B.biUnion (fun b ↦ G.neighborFinset b)).card ≤ 3 * B.card := by
  obtain ⟨n, ⟨P⟩, hm⟩ := Path.exists_longest G
  obtain ⟨z, c, hc, hs⟩ := P.ends_on_cycle hm (hd _)
  refine ⟨P.ends, P.ends_nonempty, ⟨z, c, hc, fun b hb ↦ List.mem_toFinset.mpr (hs b hb)⟩, ?_⟩
  refine (Finset.card_le_card ?_).trans (P.envelope_card_le P.ends)
  apply Finset.union_subset (P.subset_envelope P.ends)
  intro x hx
  obtain ⟨b, hb, hbx⟩ := Finset.mem_biUnion.mp hx
  exact P.neighbor_mem_envelope hm hb ((G.mem_neighborFinset b x).mp hbx)

/-- In a finite nonempty simple graph of minimum degree at least two, some nonempty
subset of a simple cycle has closed neighborhood of size at most three times its size. -/
theorem exists_cycle_small_neighborhood (hδ : 2 ≤ G.minDegree) :
    ∃ B : Finset V, B.Nonempty ∧
      (∃ z, ∃ c : G.Walk z z, c.IsCycle ∧ B ⊆ c.support.toFinset) ∧
      (B ∪ B.biUnion (fun b ↦ G.neighborFinset b)).card ≤ 3 * B.card :=
  exists_cycle_small_neighborhood_of_degree G fun v ↦ hδ.trans (G.minDegree_le_degree v)

end ErdosGallaiRotation
