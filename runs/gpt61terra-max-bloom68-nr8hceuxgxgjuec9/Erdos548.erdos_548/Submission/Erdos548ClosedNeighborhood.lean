import Submission.Erdos548SimultaneousLeaves
import Submission.Erdos548LeafBundle

/-!
Reformulate the complement-codegree hypothesis as a closed-neighborhood
union condition, and combine the three-distinct-leaf and cherry branches.
This remains a restricted-host theorem, not unrestricted Erdős--Sós.
-/

open SimpleGraph Erdos548SimultaneousLeaves Erdos548LeafBundle
open scoped Classical

namespace Erdos548ClosedNeighborhood

set_option linter.unusedSectionVars false

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- The closed neighborhood of a host vertex. -/
def closedNeighbors (G : SimpleGraph W) [DecidableRel G.Adj] (x : W) : Finset W :=
  insert x (G.neighborFinset x)

/-- Common complement-neighbors are exactly the vertices outside the union
of the two closed host neighborhoods. -/
theorem common_complement_neighbors_eq_sdiff (G : SimpleGraph W) [DecidableRel G.Adj]
    (a b : W) :
    (Gᶜ.neighborFinset a ∩ Gᶜ.neighborFinset b) =
      Finset.univ \ (closedNeighbors G a ∪ closedNeighbors G b) := by
  classical
  ext z
  simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_union, closedNeighbors, Finset.mem_insert, G.mem_neighborFinset,
    Gᶜ.mem_neighborFinset, G.compl_adj]
  tauto

/-- Closed-neighborhood union and common complement-neighborhood partition
the host vertex set. -/
theorem closed_union_add_codegree (G : SimpleGraph W) [DecidableRel G.Adj]
    (a b : W) :
    (closedNeighbors G a ∪ closedNeighbors G b).card +
      (Gᶜ.neighborFinset a ∩ Gᶜ.neighborFinset b).card = Fintype.card W := by
  classical
  rw [common_complement_neighbors_eq_sdiff]
  have hh := Finset.card_sdiff_add_card_eq_card
    (show closedNeighbors G a ∪ closedNeighbors G b ⊆ (Finset.univ : Finset W) from
      Finset.subset_univ _)
  simpa [Nat.add_comm] using hh

/-- A minimum degree of `t−3` and closed-neighborhood unions of size at
least `t` embed any `t`-vertex tree having three chosen pendant vertices
with distinct parents. -/
theorem three_pendant_leaves_of_closed_union
    (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj] (hT : T.IsTree)
    (L : Finset V) (hL : 3 ≤ L.card)
    (parent : ↥L → {v : V // v ∉ L}) (hp : Function.Injective parent)
    (hleaf : ∀ x : ↥L, T.Adj x.val (parent x).val ∧
      ∀ y, T.Adj x.val y → y = (parent x).val)
    (horder : Fintype.card V ≤ Fintype.card W)
    (hmin : ∀ w, Fintype.card V - 3 ≤ G.degree w)
    (hunion : ∀ a b, a ≠ b → Fintype.card V ≤
      (closedNeighbors G a ∪ closedNeighbors G b).card) :
    T.IsContained G := by
  classical
  let t := Fintype.card V
  let n := Fintype.card W
  let spare := n-t
  have hdeg : ∀ w, Gᶜ.degree w ≤ spare+2 := by
    intro w
    have hh := G.degree_compl w
    have hb := hmin w
    have hlt := G.degree_lt_card_verts w
    change t - 3 ≤ G.degree w at hb
    change t ≤ n at horder
    change Gᶜ.degree w = n - 1 - G.degree w at hh
    change G.degree w < n at hlt
    dsimp [spare]
    omega
  have hcodeg : ∀ a b, a ≠ b →
      (Gᶜ.neighborFinset a ∩ Gᶜ.neighborFinset b).card ≤ spare := by
    intro a b hab
    have hh := closed_union_add_codegree G a b
    have hu := hunion a b hab
    change t ≤ (closedNeighbors G a ∪ closedNeighbors G b).card at hu
    change (closedNeighbors G a ∪ closedNeighbors G b).card +
      (Gᶜ.neighborFinset a ∩ Gᶜ.neighborFinset b).card = n at hh
    change t ≤ n at horder
    dsimp [spare]
    omega
  apply tree_with_distinct_pendant_leaves_of_sparse_complement T G hT L parent hp hleaf
    (spare+2) spare hdeg hcodeg
  · dsimp [spare,t,n]
    omega
  · dsimp [spare,t,n]
    omega

/-- A pair of leaf neighbors of one target vertex embeds under minimum degree
`t−3` and a host vertex of degree at least `t−1`. -/
theorem cherry_of_min_high
    (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj] (hT : T.IsTree)
    (a b p : V) (hab : a ≠ b) (hap : T.Adj a p) (hbp : T.Adj b p)
    (ha : T.degree a = 1) (hb : T.degree b = 1)
    (hmin : ∀ w, Fintype.card V - 3 ≤ G.degree w)
    (high : W) (hhigh : Fintype.card V - 1 ≤ G.degree high) :
    T.IsContained G := by
  classical
  let L : Finset V := {a,b}
  have hcard : L.card = 2 := Finset.card_pair hab
  have hleaf : ∀ x ∈ L, T.Adj x p ∧ ∀ y, T.Adj x y → y = p := by
    intro x hx
    simp only [L,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · refine ⟨hap,?_⟩
      intro y hy
      obtain ⟨q,hq,hunique⟩ := degree_eq_one_iff_existsUnique_adj.mp ha
      exact (hunique y hy).trans (hunique p hap).symm
    · refine ⟨hbp,?_⟩
      intro y hy
      obtain ⟨q,hq,hunique⟩ := degree_eq_one_iff_existsUnique_adj.mp hb
      exact (hunique y hy).trans (hunique p hbp).symm
  have htpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨p⟩
  have hsize : Fintype.card V = (Fintype.card V - 1)+1 := by omega
  have hmin' : ∀ w, (Fintype.card V-1)-2 ≤ G.degree w := by
    intro w
    have h := hmin w
    omega
  obtain ⟨f,_⟩ := leaf_bundle_rooted_embedding 2 T G (Fintype.card V-1) hsize hT
    p L hcard hleaf high hmin' hhigh
  exact ⟨f⟩

#print axioms common_complement_neighbors_eq_sdiff
#print axioms closed_union_add_codegree
#print axioms three_pendant_leaves_of_closed_union
#print axioms cherry_of_min_high

end Erdos548ClosedNeighborhood
