import Submission.Upper.Paths.RootedTree

/-!
# Vertex-deleted hosts and collision avoidance

These interfaces transport the rooted-tree theorem from an induced subgraph
back to the original host, with an explicit avoidance guarantee. The final
corollary combines manuscript Lemma 2 with the deletion estimate (1.1).
-/

open Finset
open Classical

set_option backward.isDefEq.respectTransparency false

namespace Erdos571Proof.Paths

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- Regard a path as a path in an induced host containing all of its vertices. -/
def Path.induce (p : Path G k) (S : Set V) (h : ∀ i, p i ∈ S) : Path (G.induce S) k where
  vertex i := ⟨p i, h i⟩
  consecutive i := p.consecutive i
  injective := by
    intro i j hij
    exact p.injective (congrArg Subtype.val hij)

@[simp] theorem Path.induce_apply (p : Path G k) (S : Set V) (h : ∀ i, p i ∈ S) (i) :
    (p.induce S h i).val = p i := rfl

variable [Fintype V] [DecidableRel G.Adj]

/-- Inducing on a vertex set cannot increase any degree. -/
theorem degree_induce_le (S : Set V) (v : S) : (G.induce S).degree v ≤ G.degree v.val := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  apply Fintype.card_le_of_injective
    (fun w : (G.induce S).neighborSet v => (⟨w.val.val, w.property⟩ : G.neighborSet v.val))
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun w : G.neighborSet v.val => w.val) h

omit [DecidableRel G.Adj] in
/-- A family avoiding `Z` injects into the corresponding path fibre of `G-Z`. -/
theorem card_family_le_induced (P : Finset (Path G k)) (z : V) (Y : Set V) (Z : Set V)
    (hz : z ∉ Z) (hstart : ∀ p ∈ P, p.start = z) (hfinish : ∀ p ∈ P, p.finish ∈ Y)
    (havoid : ∀ p ∈ P, ∀ i, p i ∉ Z) :
    P.card ≤ Fintype.card
      (PathFromTo (G.induce Zᶜ) k (⟨z, hz⟩ : ↥(Zᶜ)) {v | v.val ∈ Y}) := by
  let f : P → PathFromTo (G.induce Zᶜ) k (⟨z, hz⟩ : ↥(Zᶜ)) {v | v.val ∈ Y} := fun p =>
    ⟨p.val.induce Zᶜ (havoid p.val p.property),
      Subtype.ext (hstart p.val p.property), hfinish p.val p.property⟩
  have hf : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    apply Path.ext
    intro i
    exact congrArg
      (fun r : PathFromTo (G.induce Zᶜ) k (⟨z, hz⟩ : ↥(Zᶜ)) {v | v.val ∈ Y} => (r.val i).val) h
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf

/-- Lemma 2 inside a vertex-deleted host, with the embedding returned in `G`. -/
theorem rootedTreeEmbedding_of_many_paths_induced {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ)
    (Y : Set V) (Z : Set V) (Q ell : ℕ) (z : V) (hz : z ∉ Z)
    (hpaths : ell * (treeSize Q ell + 1) * Δ ^ (ell - 1) <
      Fintype.card (PathFromTo (G.induce Zᶜ) ell (⟨z, hz⟩ : ↥(Zᶜ)) {v | v.val ∈ Y})) :
    ∃ e : RootedTreeEmbedding G Q ell z Y, ∀ w, e.vertex w ∉ Z := by
  have hd (v : ↥(Zᶜ)) : (G.induce Zᶜ).degree v ≤ Δ := by
    convert (degree_induce_le (G := G) (Zᶜ : Set V) v).trans (hΔ v.val) using 1 <;> congr!
  obtain ⟨e⟩ := rootedTreeEmbedding_of_many_paths hd {v : ↥(Zᶜ) | v.val ∈ Y} Q ell ⟨z, hz⟩ hpaths
  refine ⟨{
    vertex := fun w => (e.vertex w).val
    injective := Subtype.val_injective.comp e.injective
    root_eq := congrArg Subtype.val e.root_eq
    child_adj := fun w a h => e.child_adj w a h
    leaves_mem := fun w hw => e.leaves_mem w hw }, ?_⟩
  exact fun w => (e.vertex w).property

/-- Deleting `Z` costs at most `|Z| ell Δ^(ell-1)` paths. Consequently this
slightly larger initial path count gives a rooted tree completely avoiding `Z`. -/
theorem rootedTreeEmbedding_avoiding_of_many_paths {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ)
    (Y : Set V) (Z : Finset V) (Q ell : ℕ) (z : V) (hz : z ∉ Z)
    (hpaths : ell * (treeSize Q ell + Z.card + 1) * Δ ^ (ell - 1) <
      Fintype.card (PathFromTo G ell z Y)) :
    ∃ e : RootedTreeEmbedding G Q ell z Y, ∀ w, e.vertex w ∉ Z := by
  let P : Finset (Path G ell) := Finset.univ.filter fun p => p.start = z ∧ p.finish ∈ Y
  let good : Finset (Path G ell) := P.filter fun p => Disjoint p.vertices Z
  have hPcard : P.card = Fintype.card (PathFromTo G ell z Y) :=
    (Fintype.card_subtype _).symm
  have hPstart (p : Path G ell) (hp : p ∈ P) : p.start = z := (Finset.mem_filter.mp hp).2.1
  have hPfinish (p : Path G ell) (hp : p ∈ P) : p.finish ∈ Y := (Finset.mem_filter.mp hp).2.2
  have hbad := card_meeting_set_le hΔ P z hPstart Z hz
  have hpartition : good.card + (P.filter fun p => ¬ Disjoint p.vertices Z).card = P.card :=
    Finset.card_filter_add_card_filter_not (s := P) _
  have hgood : ell * (treeSize Q ell + 1) * Δ ^ (ell - 1) < good.card := by
    have harith : ell * (treeSize Q ell + Z.card + 1) * Δ ^ (ell - 1) =
        ell * (treeSize Q ell + 1) * Δ ^ (ell - 1) + Z.card * ell * Δ ^ (ell - 1) := by ring
    rw [harith, ← hPcard] at hpaths
    omega
  have hinduce := card_family_le_induced good z Y (Z : Set V) hz
    (fun p hp => hPstart p (Finset.mem_filter.mp hp).1)
    (fun p hp => hPfinish p (Finset.mem_filter.mp hp).1)
    (by
      intro p hp i
      apply Finset.disjoint_left.mp (Finset.mem_filter.mp hp).2
      exact (Path.mem_vertices p (p i)).mpr ⟨i, rfl⟩)
  exact rootedTreeEmbedding_of_many_paths_induced hΔ Y (Z : Set V) Q ell z hz (hgood.trans_le hinduce)

end Erdos571Proof.Paths
