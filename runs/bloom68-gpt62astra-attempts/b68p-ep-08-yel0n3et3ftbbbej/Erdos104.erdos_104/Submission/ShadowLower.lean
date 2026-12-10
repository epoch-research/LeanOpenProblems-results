import Submission.Shadow

/-! # A lower bound on the number of triangles in the ordinary-circle shadow -/

open scoped EuclideanGeometry

namespace Erdos104

open EuclideanGeometry

open scoped Classical in
/-- Each ordinary circle accounts for a missing edge of a triangle-free graph, and
an unordered missing edge can account for at most two such circles. -/
private theorem ordinaryCount_le_twice_missing (P : Finset ℝ²) (H : SimpleGraph P)
    [DecidableRel H.Adj] (hH : H.CliqueFree 3) :
    (ordinaryUnitCircles P).ncard ≤ ((ordinaryShadow P).edgeFinset \ H.edgeFinset).card * 2 := by
  classical
  let hfin := ordinaryUnitCircles_finite P
  let r (c : Sphere ℝ²) (e : Sym2 P) := e ∈ (circleVertices P c).sym2
  rw [Set.ncard_eq_toFinset_card _ hfin, ← Nat.mul_one hfin.toFinset.card]
  apply Finset.card_mul_le_card_mul r
  · intro c hc
    have hoc : c ∈ ordinaryUnitCircles P := hfin.mem_toFinset.mp hc
    have hn : ¬ H.IsClique (circleVertices P c) := fun hcl =>
      hH _ ⟨hcl, (card_circleVertices P c).trans hoc.2⟩
    obtain ⟨x, y, hxy, hmiss⟩ := H.not_isClique_iff.mp hn
    have hadj : (ordinaryShadow P).Adj x.val y.val :=
      ⟨Subtype.val_injective.ne hxy, c, hoc, mem_circleVertices.mp x.property,
        mem_circleVertices.mp y.property⟩
    apply Finset.card_pos.mpr
    refine ⟨s(x.val, y.val), (Finset.mem_bipartiteAbove r).mpr ⟨?_, ?_⟩⟩
    · simpa only [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        using And.intro hadj hmiss
    · exact Finset.mk_mem_sym2_iff.mpr ⟨x.property, y.property⟩
  · refine Sym2.ind ?_
    intro x y he
    have hadj : (ordinaryShadow P).Adj x y := by simpa using (Finset.mem_sdiff.mp he).1
    obtain ⟨hpair, htwo⟩ := unitCirclesThroughPair_finite_ncard_le_two
      (Subtype.val_injective.ne hadj.ne)
    rw [← Set.ncard_coe_finset]
    refine (Set.ncard_le_ncard ?_ hpair).trans htwo
    intro c hc
    obtain ⟨hcs, hce⟩ := (Finset.mem_bipartiteBelow r).mp hc
    obtain ⟨hx, hy⟩ := Finset.mk_mem_sym2_iff.mp hce
    exact ⟨(hfin.mem_toFinset.mp hcs).1, mem_circleVertices.mp hx, mem_circleVertices.mp hy⟩

/-- A quadratic number of ordinary unit circles forces a cubic number of shadow triangles. -/
theorem shadowTriangleCount_lower (P : Finset ℝ²) {ε : ℝ}
    (h : 2 * ε * (P.card : ℝ)^2 ≤ ((ordinaryUnitCircles P).ncard : ℝ)) :
    SimpleGraph.triangleRemovalBound ε * (P.card : ℝ)^3 ≤ (shadowTriangleCount P : ℝ) := by
  classical
  have hfar : (ordinaryShadow P).FarFromTriangleFree ε := by
    apply SimpleGraph.farFromTriangleFree_iff.mpr
    intro H _ hsub hH
    have hcount : ((ordinaryUnitCircles P).ncard : ℝ) ≤
        (((ordinaryShadow P).edgeFinset \ H.edgeFinset).card : ℝ) * 2 := by
      exact_mod_cast ordinaryCount_le_twice_missing P H hH
    rw [Finset.cast_card_sdiff (SimpleGraph.edgeFinset_mono hsub)] at hcount
    rw [Fintype.card_coe, Nat.cast_pow]
    linarith only [h, hcount]
  simpa only [shadowTriangleCount, Fintype.card_coe] using hfar.le_card_cliqueFinset

end Erdos104
