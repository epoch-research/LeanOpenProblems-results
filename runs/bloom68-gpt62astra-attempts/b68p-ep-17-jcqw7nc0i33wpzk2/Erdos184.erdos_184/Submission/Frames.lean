import Submission.FramesAssembly
import Submission.FramesExpansion

/-!
# Finite assembly of routed cycles (§§3–4)

Import this module for the complete API in `EG184.Frame`. It depends on `GraphCost`, not on
`Routing`. Indices, not endpoint pairs or undirected edges, distinguish the gaps.

* **Exterior triples, oriented matchings, path-plus-links:** put the oriented vertex lists
  in `P : Fragments`. `ofFragments P` has `P.paths.flatten` as its prescribed word.
  Use `P.gapEquiv` to index requests by the fragments. `Fragments.gap_src` and
  `Fragments.gap_dst` give last-to-next-first ports. `ofFragments_fixedEdges` returns the
  list sum of the fragments' `pathEdges` as multisets. No bound on a fragment's length is needed.
* **Child-cycle lift:** give `V : Visits child.length`, using real arrival/departure vertices
  in child order (or `Visits.ofLists` on one/two-vertex words). `ofVisits V h₂` prescribes
  both ports, but only once when they coincide. Its `V.gapEquiv h₂` corresponds to unequal
  port pairs. `ofVisits_fixedEdges_map` transports the child edge multiset. Use
  `ofVisits_card_gaps_le` and `ofVisits_prescribed_bound` for request and forbidden-set budgets.
* **After routing:** for `F : Frame` give `I : F.Gap → List ℕ` of **interiors only**, in path
  order. `F.connector I g` puts the two ports back on. `F.Fresh I` requires internal `Nodup`,
  disjointness from *all* of `F.verts`, and pairwise disjointness among these interiors.
  `Fresh.ofFinsets` accepts the latter two facts as finset disjointness.
  `F.assemble I hf h₃` gives `Piece (F.fixedEdges + F.routedEdges I)`; the second summand
  is `∑ g, ↑(pathEdges (F.connector I g))`. The size guard is `3 ≤ F.verts.length` **or**
  `∃ g, I g ≠ []`. In particular a single two-vertex path with a nonempty return connector
  is fine, but the two copies of a direct undirected edge are not a simple cycle.
* **Many labels:** `assemble_family` gives one cost unit per frame. Its equality concerns
  multisets, so to partition a target simple graph it suffices to identify the total with
  that graph's edge finset value; cross-label vertex-disjointness is never required.
-/

namespace EG184.Frame

/-- One piece per label. Multiplicities are retained across labels as well as within them. -/
theorem assemble_family {ι : Type*} (labels : Finset ι) (F : ι → Frame)
    (I : (l : ι) → (F l).Gap → List ℕ)
    (hf : ∀ l ∈ labels, (F l).Fresh (I l))
    (hs : ∀ l ∈ labels, 3 ≤ (F l).verts.length ∨ ∃ g, I l g ≠ []) :
    Cost ((∑ l ∈ labels, (F l).fixedEdges) + ∑ l ∈ labels, (F l).routedEdges (I l)) labels.card := by
  classical
  rw [← Finset.sum_add_distrib]
  induction labels using Finset.induction_on with
  | empty => simpa using cost_nil
  | @insert l labels hl ih =>
    rw [Finset.sum_insert hl, Finset.card_insert_of_notMem hl, Nat.add_comm _ 1]
    exact (cost_piece ((F l).assemble _ (hf _ (Finset.mem_insert_self ..)) (hs _ (Finset.mem_insert_self ..)))).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)) (fun j hj => hs j (Finset.mem_insert_of_mem hj)))

end EG184.Frame
