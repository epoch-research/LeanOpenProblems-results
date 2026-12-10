import Submission.RouteClasses

/-! # Routing the batch

The payload bodies lie outside the entire reserve by the two strip
inclusions. Thus the individual lift certificates can be added: the bodies
are disjoint by batching and the spokes by the fresh-list induction.
-/
namespace EG184
open Finset Routing

/-- Route all colors, retaining only the reserve edges actually used by a
class lift. Both scale separation and the single-class lift are inputs. -/
theorem routeBatch_of_inputs : ScaleSep → LiftClass → RouteBatch := by
  classical
  intro sep lift l b s m a d E A C K hb hm park batch
  obtain ⟨L,hL,hsp⟩ := route_family sep lift hb hm batch univ
  let T (u : ColorIX s) := spokeE (L u)
  have reserved (u) : T u ⊆ m.allRes := Listed.reserved hm batch (hL u (mem_univ _)).toListed
  have payload (u) : d.body u ⊆ E \ m.allRes := by
    intro e he
    have hB : e ∈ d.allBody := mem_biUnion.mpr ⟨u,mem_univ _,he⟩
    exact park.strip.1 (batch.strip.1 (mem_union_left _ hB))
  have cross (u v) : Disjoint (d.body u) (T v) := sdiff_disjoint.mono (payload u) (reserved v)
  have paid : Pay (univ.biUnion fun u => d.body u ∪ T u) (∑ u, fee m d u) := by
    apply Pay.biUnion (fun u hu => (hL u hu).paid)
    intro u hu v hv huv
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr
      ⟨batch.disB (Set.mem_univ u) (Set.mem_univ v) huv, cross u v⟩,
      disjoint_union_right.mpr ⟨(cross v u).symm, hsp hu hv huv⟩⟩
  rw [biUnion_union] at paid
  refine ⟨univ.biUnion T, biUnion_subset.mpr (fun u _ => reserved u), paid.mono ?_⟩
  calc
    _ ≤ 12*((C+1)*A.card) := total_fee sep hb hm batch
    _ ≤ 64*((C+1)*A.card) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := (Nat.mul_assoc ..).symm

end EG184
