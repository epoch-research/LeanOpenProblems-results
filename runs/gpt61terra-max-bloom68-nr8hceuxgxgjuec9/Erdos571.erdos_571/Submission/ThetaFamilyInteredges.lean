import Submission.ThetaFamilyStarLayer
import Submission.ThetaFamilyLayerDispersed
import Mathlib.Combinatorics.SimpleGraph.Density

/-!
# Oriented edge counts between disjoint vertex sets

The layer lemmas are stated for an arbitrary crossing subgraph.  This
module packages them for Mathlib's `SimpleGraph.interedges` interface.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ThetaFamily

/-- The spanning subgraph of `G` consisting of all edges between `A` and
`B`, in either orientation. -/
noncomputable def betweenGraph {V : Type*} (G : SimpleGraph V) (A B : Finset V) :
    SimpleGraph V where
  Adj x y := G.Adj x y ∧ ((x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A))
  symm := ⟨by
    intro x y h
    exact ⟨h.1.symm, h.2.elim (fun h => Or.inr ⟨h.2,h.1⟩)
      (fun h => Or.inl ⟨h.2,h.1⟩)⟩⟩
  loopless := ⟨fun x h => G.irrefl h.1⟩

theorem betweenGraph_le {V : Type*} (G : SimpleGraph V) (A B : Finset V) :
    betweenGraph G A B ≤ G := fun _ _ h => h.1

theorem betweenGraph_cross {V : Type*} (G : SimpleGraph V) (A B : Finset V) :
    ∀ u v, (betweenGraph G A B).Adj u v →
      (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) := fun _ _ h => h.2

/-- For disjoint sets, orienting each between-edge from `A` to `B` is
injective, so the oriented count is at most the crossing graph's edge count. -/
theorem interedges_le_betweenGraph_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (hdisj : Disjoint A B) :
    (G.interedges A B).card ≤ (betweenGraph G A B).edgeFinset.card := by
  classical
  apply Finset.card_le_card_of_injOn (fun q : V × V => s(q.1,q.2))
  · intro q hq
    obtain ⟨hA,hB,hG⟩ := G.mem_interedges_iff.mp hq
    apply SimpleGraph.mem_edgeFinset.mpr
    exact (betweenGraph G A B).mem_edgeSet.mpr ⟨hG, Or.inl ⟨hA,hB⟩⟩
  · intro x hx y hy heq
    obtain ⟨hxA,hxB,_⟩ := G.mem_interedges_iff.mp hx
    obtain ⟨hyA,hyB,_⟩ := G.mem_interedges_iff.mp hy
    rcases Sym2.eq_iff.mp heq with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Prod.ext h₁ h₂
    · have hxB' : x.1 ∈ B := h₁ ▸ hyB
      exact False.elim (Finset.disjoint_left.mp hdisj hxA hxB')

/-- First-layer sparsity, expressed as the number of `A`-to-`B` edges. -/
theorem star_interedges_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk : 2 ≤ k)
    (p : ℕ) (hp : 0 < p) (hfree : (theta k hk p).Free G)
    (root : V) (A B : Finset V) (hrootA : root ∉ A) (hrootB : root ∉ B)
    (hdisj : Disjoint A B) (hstar : ∀ a ∈ A, G.Adj root a) :
    (G.interedges A B).card ≤ (p*k-1)*(A.card+B.card) := by
  classical
  have hbound := E571ThetaFamilyStarLayer.star_layer_edges_le G k hk p hp hfree root A B
    hrootA hrootB hdisj hstar (betweenGraph G A B) (betweenGraph_le G A B)
    (betweenGraph_cross G A B)
  exact (interedges_le_betweenGraph_edges G A B hdisj).trans hbound

/-- Dispersed-layer sparsity in the same oriented-edge interface. -/
theorem dispersed_interedges_le {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t s p : ℕ) (hk : 2 ≤ t+1+s) (hp : 0 < p)
    (hfree : (theta (t+1+s) hk p).Free G)
    (A B : Finset V) (hdisj : Disjoint A B) (label : V → L) (root : V)
    (P : V → Fin (t+1) → V)
    (hroot : ∀ w ∈ A, P w ⟨0, by omega⟩ = root)
    (htip : ∀ w ∈ A, P w ⟨t, by omega⟩ = w)
    (hP_adj : ∀ w ∈ A, ∀ u v, (pathGraph (t+1)).Adj u v → G.Adj (P w u) (P w v))
    (hP_meet : ∀ w ∈ A, ∀ w' ∈ A, ∀ u v, P w u = P w' v →
      u = v ∧ (u.val = 0 ∨ label w = label w'))
    (hinterior : ∀ w ∈ A, ∀ u, u.val < t → P w u ∉ A ∧ P w u ∉ B)
    (hdisp : ∀ b ∈ B, ∀ I : Finset L, I.card < p → p*(s+1) <
      (((A.filter fun w => G.Adj w b).filter fun w => label w ∉ I).card)) :
    (G.interedges A B).card ≤ (p*s-1)*(A.card+B.card) := by
  classical
  have hbound := dispersed_layer_edges_le G t s p hk hp hfree A B hdisj label root P
    hroot htip hP_adj hP_meet hinterior hdisp (betweenGraph G A B) (betweenGraph_le G A B)
    (betweenGraph_cross G A B)
  exact (interedges_le_betweenGraph_edges G A B hdisj).trans hbound

end E571ThetaFamily
