import Submission.PatchGrid
import Submission.LightAux

/-!
# A bipartite copy in the endpoint graph of a rich patch

`patch_grid` supplies a packed route for every pair in a balanced grid. Its
endpoint graph therefore contains the entire biclique, not just the edges
needed for the chosen bipartite graph.
-/

open SimpleGraph

namespace Erdos571.Anchor

universe u v

/-- Tag each vertex by its color; forgetting the tag recovers the vertex. -/
private theorem bipartiteCopy {U : Type u} {Q : SimpleGraph U} (hQ : Q.IsBipartite) :
    Q ⊑ completeBipartiteGraph U U := by
  obtain ⟨c⟩ := hQ
  let f (x : U) : U ⊕ U := if c x = 0 then .inl x else .inr x
  have hf : Function.LeftInverse (Sum.elim id id) f := by
    intro x
    dsimp [f]
    split <;> rfl
  refine ⟨⟨⟨f, ?_⟩, hf.injective⟩⟩
  intro x y hxy
  have hc := c.valid hxy
  by_cases hx : c x = 0 <;> by_cases hy : c y = 0 <;> simp [f, hx, hy] <;> omega

/-- If both classes are inhabited, each grid vertex occurs on a route, and
including the two classes in the tagged endpoint supports preserves every grid edge. -/
private theorem gridCopy {V : Type v} {k : ℕ} {A B : Finset V} {P : Finset (Seq V (k + 2))}
    (a₀ : A) (b₀ : B) (grid : ∀ x ∈ A, ∀ y ∈ B,
      ∃ p ∈ P, p (leftIx k) = x ∧ p (rightIx k) = y) :
    completeBipartiteGraph A B ⊑ auxGraph P := by
  have hL : A ⊆ srcs P := by
    intro x hx
    obtain ⟨p, hp, hl, _⟩ := grid x hx b₀ b₀.property
    exact mem_srcs.mpr ⟨p, hp, hl⟩
  have hR : B ⊆ tgts P := by
    intro y hy
    obtain ⟨p, hp, _, hr⟩ := grid a₀ a₀.property y hy
    exact mem_tgts.mpr ⟨p, hp, hr⟩
  let L : A ↪ srcs P := (Function.Embedding.refl V).subtypeMap hL
  let R : B ↪ tgts P := (Function.Embedding.refl V).subtypeMap hR
  have cross (a : A) (b : B) : (auxGraph P).Adj (.inl (L a)) (.inr (R b)) :=
    (auxGraph_adj_inl_inr P _ _).mpr (grid a a.property b b.property)
  refine ⟨⟨⟨L.sumMap R, ?_⟩, (L.sumMap R).injective⟩⟩
  rintro (a | b) (a' | b') hab
  · simp at hab
  · exact cross a b'
  · exact (cross a' b).symm
  · simp at hab

/-- A sufficiently rich patch yields packed routes whose endpoint graph contains `Q`. -/
theorem patch_aux_copy {U : Type u} [Fintype U] (Q : SimpleGraph U) (hQ : Q.IsBipartite)
    (k : ℕ) (hk : 0 < k) :
    ∃ M : ℕ, ∀ {V : Type v} (G : SimpleGraph V), Patch G k (Fintype.card U) M →
      ∃ (z w : V) (P : Finset (Seq V (k + 2))), PackedRoutes G k z w P ∧ Q ⊑ auxGraph P := by
  obtain ⟨M, hM⟩ := patch_grid.{v} k (Fintype.card U) hk
  refine ⟨M, ?_⟩
  intro V G hpatch
  obtain ⟨z, w, A, B, P, _, hA, hB, _, _, _, hpacked, grid⟩ := hM G hpatch
  refine ⟨z, w, P, hpacked, ?_⟩
  rcases isEmpty_or_nonempty U with hU | ⟨⟨x⟩⟩
  · exact IsContained.of_isEmpty
  · let eA : U ≃ A := Fintype.equivOfCardEq (by simpa using hA)
    let eB : U ≃ B := Fintype.equivOfCardEq (by simpa using hB)
    exact (bipartiteCopy hQ).trans ((completeBipartiteGraphCongr eA eB).isContained.trans
      (gridCopy (eA x) (eB x) grid))

end Erdos571.Anchor
