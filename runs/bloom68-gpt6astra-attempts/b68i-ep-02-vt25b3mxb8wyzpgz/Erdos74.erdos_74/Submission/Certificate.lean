import Submission.Finite
import Submission.ShortWalk
import Submission.Branching

/-!
# Finite certificates from a bounded-radius cover

The short odd closed-walk oracle and the bounded branching argument give a
small induced subgraph that witnesses `s < tau G`.  Consequently, for a graph
covered by at most `k` radius-`r` centers, its profile at the explicit size
`certificateBound k s r` already detects whether `tau G ≤ s`.
-/

namespace E74

open SimpleGraph
open scoped BigOperators

universe u
variable {V : Type u}

/-- Vertex bound for the union of the short walks in a branching certificate. -/
def certificateBound (k s r : ℕ) : ℕ :=
  shortWalkBound k s r * branchNodes (shortWalkBound k s r) s

/-- A closed walk supported on an induced subgraph and avoiding the image of
one of its bipartizing deletions has even length. -/
private lemma certificate_even_of_induced_deletion [DecidableEq V]
    (G : SimpleGraph V) (S : Set V) (D : Finset (Sym2 S))
    (hc : ((G.induce S).deleteEdges (↑D : Set (Sym2 S))).Colorable 2)
    {v : V} (p : G.Walk v v) (hs : ∀ x ∈ p.support, x ∈ S)
    (hd : Disjoint p.edges.toFinset
      (D.image (Sym2.map (Subtype.val : S → V)))) : Even p.length := by
  classical
  let q := p.induce S hs
  have hmap : q.map (Embedding.induce S).toHom = p := p.map_induce hs
  have hlen : q.length = p.length :=
    (Walk.length_map (Embedding.induce S).toHom q).symm.trans
      (congrArg (fun w : G.Walk v v => w.length) hmap)
  have hedges : q.edges.map (Sym2.map (Subtype.val : S → V)) = p.edges :=
    (Walk.edges_map (Embedding.induce S).toHom q).symm.trans
      (congrArg (fun w : G.Walk v v => w.edges) hmap)
  have havoid : ∀ e, e ∈ q.edges → e ∉ (↑D : Set (Sym2 S)) := by
    intro e he heD
    have hemap : Sym2.map (Subtype.val : S → V) e ∈ p.edges := by
      rw [← hedges]
      exact List.mem_map.mpr ⟨e, he, rfl⟩
    exact Finset.disjoint_left.mp hd (List.mem_toFinset.mpr hemap)
      (Finset.mem_image_of_mem _ heD)
  have heven := two_colorable_iff_forall_loop_even.mp hc _
    (q.toDeleteEdges (↑D : Set (Sym2 S)) havoid)
  simpa only [Walk.length_transfer, hlen] using heven

/-- If `G` has a finite radius cover and needs more than `s` edge deletions to
become bipartite, a bounded-size induced subgraph already needs more than `s`.
The bound depends only on the number of centers, the radius, and `s`. -/
theorem exists_small_induced_tau_gt_of_radius_cover [Finite V]
    (G : SimpleGraph V) (U : Finset V) (k s r : ℕ)
    (hU : U.card ≤ k)
    (hcover : ∀ v, ∃ u ∈ U, ∃ p : G.Walk v u, p.length ≤ r)
    (htau : s < tau G) :
    ∃ S : Finset V, S.card ≤ certificateBound k s r ∧
      s < tau (G.induce (↑S : Set V)) := by
  classical
  let L := shortWalkBound k s r
  let B := Σ v : V, G.Walk v v
  let edges : B → Finset (Sym2 V) := fun b => b.2.edges.toFinset
  let C : Set B := {b | Odd b.2.length ∧ b.2.length ≤ L}
  have hsize : ∀ b ∈ C, (edges b).card ≤ L := by
    intro b hb
    exact (List.toFinset_card_le b.2.edges).trans
      (by simpa only [Walk.length_edges] using hb.2)
  have horacle : ∀ E : Finset (Sym2 V), E.card ≤ s →
      ∃ b ∈ C, Disjoint (edges b) E := by
    intro E hE
    have hnot : ¬ (G.deleteEdges (↑E : Set (Sym2 V))).Colorable 2 := by
      rintro ⟨c⟩
      have hbad : (badEdges G c).card ≤ E.card :=
        Finset.card_le_card (badEdges_subset_of_coloring_deleteEdges G E c)
      exact (not_le_of_gt htau) ((tau_le_of_cut G c).trans (hbad.trans hE))
    obtain ⟨v, p, hp, hlen⟩ :=
      bounded_odd_closedWalk_deleteEdges G U E k s r hU hE hcover hnot
    let q : G.Walk v v := p.mapLe (G.deleteEdges_le E)
    refine ⟨⟨v, q⟩, ?_, ?_⟩
    · change Odd q.length ∧ q.length ≤ L
      simpa only [q, Walk.length_mapLe] using And.intro hp hlen
    · apply Finset.disjoint_left.mpr
      intro e he heE
      have heq : e ∈ q.edges := List.mem_toFinset.mp he
      have hep : e ∈ p.edges := by
        simpa only [q, Walk.edges_mapLe_eq_edges] using heq
      exact deleted_walk_avoids G E p hep heE
  obtain ⟨F, hFC, hF, hhit⟩ := exists_small_certificate edges C L s hsize horacle
  let support : B → Finset V := fun b => b.2.support.toFinset
  let S : Finset V := F.biUnion support
  refine ⟨S, ?_, ?_⟩
  · have hsupp : ∀ b ∈ F, (support b).card ≤ L := by
      intro b hb
      exact (shortWalk_support_card_le b.2 (hFC hb).1.pos).trans (hFC hb).2
    calc
      S.card ≤ L * ∑ i ∈ Finset.range (s + 1), L ^ i :=
        certificate_union_card_le F support L s L hF hsupp
      _ = certificateBound k s r := by rw [← branchNodes_eq_sum]; rfl
  · by_contra hsmall
    have hle : tau (G.induce (↑S : Set V)) ≤ s := Nat.le_of_not_gt hsmall
    obtain ⟨D, _, hD, hc⟩ := (tau_le_iff_deleteEdges (G.induce (↑S : Set V)) s).mp hle
    let E : Finset (Sym2 V) := D.image (Sym2.map (Subtype.val : (↑S : Set V) → V))
    have hE : E.card ≤ s := Finset.card_image_le.trans hD
    obtain ⟨b, hb, hd⟩ := hhit E hE
    have hsupp : ∀ x ∈ b.2.support, x ∈ (↑S : Set V) := by
      intro x hx
      exact Finset.mem_biUnion.mpr ⟨b, hb, List.mem_toFinset.mpr hx⟩
    have heven := certificate_even_of_induced_deletion G (↑S : Set V) D hc b.2 hsupp hd
    exact (Nat.not_even_iff_odd.mpr (hFC hb).1) heven

/-- For a finite graph with a radius cover by at most `k` centers, controlling
its induced-subgraph profile at `certificateBound k s r` controls its total
edge-bipartization number. -/
theorem tau_le_of_profile_radius_cover [Finite V]
    (G : SimpleGraph V) (U : Finset V) (k s r : ℕ)
    (hU : U.card ≤ k)
    (hcover : ∀ v, ∃ u ∈ U, ∃ p : G.Walk v u, p.length ≤ r)
    (hprofile : profile G (certificateBound k s r) ≤ s) : tau G ≤ s := by
  by_contra h
  obtain ⟨S, hS, hgt⟩ := exists_small_induced_tau_gt_of_radius_cover G U k s r hU hcover
    (Nat.lt_of_not_ge h)
  exact (not_le_of_gt hgt) ((tau_induce_le_profile_of_card_le G S hS).trans hprofile)

end E74
