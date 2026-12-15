import Submission.FamilyThetaBipartite

/-!
# Concrete checks on the overlap family

For the canonical tree with `a = 2` and `b = 3`, three root-preserving
copies can overlap so that their core edges form a triangle.  This example
shows why the theorem about *all* bipartite members must use the bipartite
subfamily, not assert that arbitrary overlap unions are bipartite.
-/

open Finset Filter Asymptotics
open E571CanonicalGraph E571CanonicalTree E571TreeCount

namespace E571FamilyThetaExamples

abbrev W := Vertex 2 1

noncomputable def T : SimpleGraph W := tree 2 3 (by decide) (by decide)

/-- The copies use the same roots `3,4` and core pairs `01`, `12`, `20`. -/
def copyMap (i : Fin 3) : W → Fin 5
  | .inl j => ![![0, 1], ![1, 2], ![2, 0]] i j
  | .inr (.inl _) => 3
  | .inr (.inr _) => 4

theorem copyMap_injective (i : Fin 3) : Function.Injective (copyMap i) := by
  revert i
  decide

def copies (i : Fin 3) : W ↪ Fin 5 := ⟨copyMap i, copyMap_injective i⟩

/-- Distinct indices have different vertex images, not merely different
parametrisations. -/
theorem copies_vertexImages_injective :
    Function.Injective (fun i => vertexImage (copies i)) := by
  classical
  have hdiff : ∀ i j : Fin 3, i ≠ j → ∃ w : W, ∀ v : W, copyMap i w ≠ copyMap j v := by
    decide
  intro i j hij
  change vertexImage (copies i) = vertexImage (copies j) at hij
  by_contra hne
  obtain ⟨w, hw⟩ := hdiff i j hne
  have hm : copies i w ∈ vertexImage (copies i) :=
    Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩
  rw [hij] at hm
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hm
  exact hw v hv.symm

noncomputable def triangleUnion : PackedGraphs (3 * Fintype.card W) :=
  ⟨⟨5, by decide⟩, overlapGraph T copies⟩

/-- This is an exact union of three genuinely graph-distinct copies of the
canonical rooted tree; all vertices are used and the roots coincide. -/
theorem triangleUnion_mem : triangleUnion ∈ graphDistinctFamily T (roots 2 1) 3 := by
  classical
  change IsGraphDistinctOverlapUnion T (roots 2 1) 3 (overlapGraph T copies)
  refine ⟨copies, ?_, ?_, ?_, rfl⟩
  · intro i j hij
    apply copies_vertexImages_injective
    exact congrArg Prod.fst hij
  · intro i j w hw
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hw
    cases r with
    | inl r => rfl
    | inr r => rfl
  · intro x
    fin_cases x
    · exact ⟨0, Sum.inl 0, by decide⟩
    · exact ⟨0, Sum.inl 1, by decide⟩
    · exact ⟨1, Sum.inl 1, by decide⟩
    · exact ⟨0, Sum.inr (Sum.inl 0), by decide⟩
    · exact ⟨0, Sum.inr (Sum.inr ()), by decide⟩

/-- The three core edges form a triangle, so this union is not bipartite. -/
theorem triangleUnion_not_bipartite : ¬ triangleUnion.2.IsBipartite := by
  have hcore : T.Adj (Sum.inl 0) (Sum.inl 1) := by
    apply (tree_core_adjacency 2 3 (by decide) (by decide) 0 1).mpr
    decide
  have h01 : (overlapGraph T copies).Adj 0 1 :=
    ⟨0, Sum.inl 0, Sum.inl 1, hcore, by decide, by decide⟩
  have h12 : (overlapGraph T copies).Adj 1 2 :=
    ⟨1, Sum.inl 0, Sum.inl 1, hcore, by decide, by decide⟩
  have h20 : (overlapGraph T copies).Adj 2 0 :=
    ⟨2, Sum.inl 0, Sum.inl 1, hcore, by decide, by decide⟩
  change ¬ (overlapGraph T copies).IsBipartite
  intro hbip
  obtain ⟨colour⟩ := hbip
  have hcol : ∀ x y z : Fin 2, x ≠ y → y ≠ z → z ≠ x → False := by decide
  exact hcol (colour 0) (colour 1) (colour 2)
    (colour.valid h01) (colour.valid h12) (colour.valid h20)

/-- A concrete member of a canonical graph-distinct overlap family is
non-bipartite, despite each copied tree being bipartite. -/
theorem canonical_overlap_can_destroy_bipartiteness :
    ∃ K ∈ graphDistinctFamily (tree 2 3 (by decide) (by decide)) (roots 2 1) 3,
      ¬ K.2.IsBipartite :=
  ⟨triangleUnion, triangleUnion_mem, triangleUnion_not_bipartite⟩

/-- The canonical `(2,3)` family has exponent `4/3` for some fixed `p`. -/
theorem four_thirds_family_theta :
    ∃ p : ℕ, 0 < p ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (graphDistinctExtremalNumber
          (tree 2 3 (by decide) (by decide)) (roots 2 1) p n : ℝ))
        (fun n : ℕ => (n : ℝ)^((4 : ℝ)/3)) := by
  obtain ⟨p, _, hp, _, _, _, htheta⟩ := E571FamilyTheta.canonical_family_theta 2 3
    (by decide) (by decide)
  have he : (2 : ℝ) - 2 / 3 = 4 / 3 := by norm_num
  refine ⟨p, hp, ?_⟩
  simpa only [Nat.cast_ofNat, he, show 3-2 = 1 by decide] using htheta

end E571FamilyThetaExamples
