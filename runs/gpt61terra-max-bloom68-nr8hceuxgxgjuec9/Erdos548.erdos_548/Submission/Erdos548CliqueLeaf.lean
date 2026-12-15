import Submission.Erdos548LeafExtension

/-!
An elementary but useful universal embedding lemma: a clique on k vertices
with one additional vertex adjacent to it contains every k-edge tree.  The
argument deletes a leaf, maps the other k vertices bijectively into the clique
with the leaf's parent at the attachment point, and restores the leaf.
-/

open SimpleGraph
open Erdos548LeafExtension

namespace Erdos548CliqueLeaf

/-- A clique plus one attached vertex is universal for k-edge trees. -/
theorem clique_plus_attached_vertex_contains_every_tree
    {W : Type*} [DecidableEq W] (G : SimpleGraph W) (k : ℕ) (hk : 1 ≤ k)
    (B : Finset W) (hB : B.card = k)
    (hclique : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y)
    (u v : W) (hu : u ∉ B) (hv : v ∈ B) (huv : G.Adj u v)
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) : T.IsContained G := by
  classical
  haveI : Nontrivial (Fin (k + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨leaf, hleaf⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨parent, hparent, hunique⟩ := degree_eq_one_iff_existsUnique_adj.mp hleaf
  let parent' : {x : Fin (k + 1) // x ≠ leaf} := ⟨parent, hparent.ne'⟩
  have hdom : Fintype.card {x : Fin (k + 1) // x ≠ leaf} = k := by
    rw [Fintype.card_subtype_compl (fun x : Fin (k + 1) => x = leaf),
      Fintype.card_fin, Fintype.card_subtype_eq]
    omega
  have hcod : Fintype.card ↥B = k := by rw [Fintype.card_coe, hB]
  let e0 : {x : Fin (k + 1) // x ≠ leaf} ≃ ↥B :=
    Fintype.equivOfCardEq (hdom.trans hcod.symm)
  let e : {x : Fin (k + 1) // x ≠ leaf} ≃ ↥B :=
    e0.trans (Equiv.swap (e0 parent') ⟨v, hv⟩)
  have hanchor : e parent' = ⟨v, hv⟩ := by simp [e]
  let f : (withoutVertex T leaf).Copy G := {
    toHom := ⟨fun x => (e x).1, by
      intro a b hab
      have hne : (e a).1 ≠ (e b).1 := by
        intro heq
        have heq' : e a = e b := Subtype.ext heq
        exact hab.ne (e.injective heq')
      exact hclique (e a).1 (e a).2 (e b).1 (e b).2 hne⟩
    injective' := by
      intro a b hab
      exact e.injective (Subtype.ext hab) }
  have hparentMap : f parent' = v := congrArg Subtype.val hanchor
  have hattach : G.Adj (f parent') u := by
    rw [hparentMap]
    exact huv.symm
  have hfree : ∀ z, f z ≠ u := by
    intro z hzu
    have hm : f z ∈ B := (e z).2
    rw [hzu] at hm
    exact hu hm
  exact ⟨extendCopy T G leaf parent hparent hunique f u hattach hfree⟩

#print axioms clique_plus_attached_vertex_contains_every_tree

end Erdos548CliqueLeaf
