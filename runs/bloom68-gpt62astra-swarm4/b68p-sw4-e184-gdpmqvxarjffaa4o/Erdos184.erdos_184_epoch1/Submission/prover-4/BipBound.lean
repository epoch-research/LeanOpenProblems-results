import Submission.EvenForest
import Submission.Orient
import Submission.BipDesc
import Submission.OrbitGraph

/-!
# A cycle-or-edge decomposition for finite bipartite graphs

There are at most `Fintype.card V` leftover edges outside an even subgraph. Within
it, the initial descents inject into `V`. After splitting, the bipartite lower bound
of two descents per orbit pays for the descents introduced by splitting.
-/

namespace EG184

open SimpleGraph
open scoped Classical

/-- The exact body of `Erdos184.IsCycleOrEdge`, independent of the problem file.
Elaborating it on a generic graph keeps the same `Fintype` instances as in the spec. -/
abbrev IsCycleOrEdge {U : Type*} [Fintype U] (H : SimpleGraph U) : Prop :=
  (H.Connected ∧ H.IsRegularOfDegree 2) ∨ H.edgeFinset.card = 1

/-- The Erdős 184 decomposition for a graph admitting a Boolean two-coloring. -/
theorem exists_bip_decomposition {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hbip : ∃ c : V → Bool, ∀ {u v : V}, G.Adj u v → c u ≠ c v) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
      IsDecomposition G D ∧ D.card ≤ 2 * Fintype.card V := by
  classical
  let : LinearOrder V := (Fintype.equivFin V).linearOrder
  obtain ⟨c, hc⟩ := hbip
  obtain ⟨G', hle, heven, hleft⟩ := exists_even_subgraph_card_sdiff_le G
  obtain ⟨src, dst, f, hedge, hflow, hinj⟩ := exists_ordered_transition G' heven
  have adj (e : G'.edgeSet) : G.Adj (src e) (dst e) := by
    apply hle
    rw [← G'.mem_edgeSet, hedge]
    exact e.property
  have distinct : Function.Injective (fun e => s(src e, dst e)) := by
    intro x y h
    exact Subtype.ext ((hedge x).symm.trans (h.trans (hedge y)))

  have hdesc : desc f src dst ≤ Fintype.card V := by
    unfold desc
    change _ ≤ (Finset.univ : Finset V).card
    apply Finset.card_le_card_of_injOn dst (fun _ _ => Finset.mem_univ _)
    intro x hx y hy hxy
    exact hinj (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy
  obtain ⟨g, hflow', hsimple, hsplit⟩ := exists_split_perm src dst f hflow
  have hnoBack (e : G'.edgeSet) : src e ≠ dst (g e) := by
    intro h
    have he : e = g e := distinct (Sym2.eq_iff.mpr (Or.inr ⟨h, (hflow' e).symm⟩))
    exact (adj e).ne ((congrArg src he).trans (hflow' e))
  have htwo := two_mul_numOrbs_le_desc g src dst hflow' c (fun e => hc (adj e)) hnoBack
  have horbits : numOrbs g ≤ Fintype.card V := by omega

  let F := G.edgeFinset \ G'.edgeFinset
  have himage : Finset.univ.image (fun e => s(src e, dst e)) = G'.edgeFinset := by
    ext z
    constructor
    · intro hz
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hz
      rw [hedge]
      exact mem_edgeFinset.mpr e.property
    · intro hz
      let e : G'.edgeSet := ⟨z, mem_edgeFinset.mp hz⟩
      exact Finset.mem_image.mpr ⟨e, Finset.mem_univ _, hedge e⟩
  obtain ⟨D, hpieces, hdec, hcard⟩ :=
    exists_decomposition_of_perm G src dst g adj distinct hflow' hsimple F
      (by rw [himage]; exact Finset.sdiff_disjoint)
      (by rw [himage]; exact Finset.sdiff_union_of_subset (edgeFinset_mono hle))
  change D.card ≤ F.card + numOrbs g at hcard
  have hF : F.card ≤ Fintype.card V := hleft
  refine ⟨D, ?_, hdec, by omega⟩
  intro H hH
  -- `OrbitGraph` elaborates its predicate directly on a subgraph's vertex type.
  unfold IsCycleOrEdge
  convert! hpieces H hH

end EG184
