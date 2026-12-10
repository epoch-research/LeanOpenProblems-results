import Submission.PDRichHeavy
import Submission.PDLift

/-! # Heavy paths are scarce in a host free of a fixed path densification -/

namespace Erdos571

open SimpleGraph Function PDRich

/-- A finite labeled pattern uses distinct old roles in the tagged biclique.
Its false→true oriented edges then select a subfamily of the disjoint paths. -/
theorem pd_isContained_of_rich_witness {V W : Type*} (F : SimpleGraph V) (χ : V → Bool)
    {G : SimpleGraph W} {t L : ℕ} (ι : V ↪ Fin t) (w : Witness G L t) :
    pathDens F χ L ⊑ G := by
  let vertex (v : V) := (χ v, ι v)
  let edge (e : PDEdge F χ) := (ι e.val.1, ι e.val.2)
  have vi : Injective vertex := fun _ _ h ↦ ι.injective (congrArg Prod.snd h)
  have ei : Injective edge := fun _ _ h ↦ Subtype.ext (ι.injective.prodMap ι.injective h)
  refine pd_isContained_of_lift (w.old ∘ vertex) w.anchor (w.old_inj.comp vi) w.anchor_inj
    (fun v b ↦ w.old_ne _ b) (fun v ↦ w.tag (vertex v)) (w.path ∘ edge) ?_ ?_
    (fun e ↦ w.step (edge e)) ?_ (fun e k v ↦ w.inner_old _ k (vertex v))
    (fun e k b ↦ w.inner_anchor _ k b)
  · intro e; simpa only [comp_apply, vertex, e.property.2.1] using w.start (edge e)
  · intro e; simpa only [comp_apply, vertex, e.property.2.2] using w.finish (edge e)
  · exact w.inner_inj.comp (ei.prodMap injective_id)

/-- Uniform bound for *all* lengths `2 ≤ j ≤ L` and arbitrary properly bounded
families of ordered simple paths. No connectedness hypothesis is needed at this
stage; the proof uses the original colors stored in `PDEdge`. -/
theorem pd_heavy_bound {V : Type*} [Fintype V] (F : SimpleGraph V) (χ : V → Bool) (K L : ℕ) :
    PDHeavyBound (fun _ G ↦ (pathDens F χ L).Free G) K L := by
  let t := Fintype.card V + 1
  let ι : V ↪ Fin t := (Fintype.equivFin V).toEmbedding.trans Fin.castSuccEmb
  exact pd_heavy_of_forbid_witness (Nat.zero_lt_succ _) (fun hg w ↦
    hg (pd_isContained_of_rich_witness F χ ι w))

end Erdos571
