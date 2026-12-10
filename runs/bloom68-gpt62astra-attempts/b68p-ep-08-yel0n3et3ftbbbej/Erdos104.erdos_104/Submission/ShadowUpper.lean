import Submission.Shadow

/-! # An upper bound on the number of triangles in the ordinary-circle shadow -/

open scoped EuclideanGeometry

namespace Erdos104

open EuclideanGeometry

/-- A shadow triangle can be specified by an ordinary circle, two of its three
vertices, and one further vertex of `P`. -/
theorem shadowTriangleCount_upper (P : Finset ℝ²) :
    shadowTriangleCount P ≤ 3 * P.card * (ordinaryUnitCircles P).ncard := by
  classical
  let hfin := ordinaryUnitCircles_finite P
  let candidates (c : Sphere ℝ²) :=
    Finset.image₂ insert P.attach ((circleVertices P c).powersetCard 2)
  have cover : (ordinaryShadow P).cliqueFinset 3 ⊆ hfin.toFinset.biUnion candidates := by
    intro t ht
    obtain ⟨x, y, z, _, _, hyz, rfl⟩ :=
      SimpleGraph.is3Clique_iff.mp (SimpleGraph.mem_cliqueFinset_iff.mp ht)
    obtain ⟨hne, c, hc, hy, hz⟩ := hyz
    refine Finset.mem_biUnion.mpr ⟨c, hfin.mem_toFinset.mpr hc, ?_⟩
    refine Finset.mem_image₂.mpr ⟨x, P.mem_attach x, {y, z}, ?_, rfl⟩
    exact Finset.mem_powersetCard.mpr ⟨by simp [Finset.insert_subset_iff, hy, hz],
      Finset.card_pair hne⟩
  calc
    shadowTriangleCount P ≤ (hfin.toFinset.biUnion candidates).card := Finset.card_le_card cover
    _ ≤ hfin.toFinset.card * (P.card * 3) := by
      apply Finset.card_biUnion_le_card_mul
      intro c hc
      have hn : (circleVertices P c).card = 3 :=
        (card_circleVertices P c).trans (hfin.mem_toFinset.mp hc).2
      simpa only [candidates, Finset.card_attach, Finset.card_powersetCard, hn,
        show Nat.choose 3 2 = 3 by decide] using
        Finset.card_image₂_le insert P.attach ((circleVertices P c).powersetCard 2)
    _ = 3 * P.card * (ordinaryUnitCircles P).ncard := by
      rw [Set.ncard_eq_toFinset_card _ hfin]
      ac_rfl

end Erdos104
