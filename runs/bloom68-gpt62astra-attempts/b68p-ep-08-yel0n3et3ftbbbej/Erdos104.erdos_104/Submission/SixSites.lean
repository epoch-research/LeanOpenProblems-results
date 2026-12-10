import Submission.Collision

/-! # Shadow triangles supported by six different input points -/

open scoped EuclideanGeometry
namespace Erdos104
open EuclideanGeometry

open scoped Classical in
/-- Each pair of the triangle has its own ordinary-circle witness, and the union
of their three-point sets has the maximum possible size, six. -/
def HasSixSites (P : Finset ℝ²) (t : Finset P) : Prop :=
  ∃ x y z : P, t = {x, y, z} ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    ∃ a ∈ ordinaryUnitCircles P, ∃ b ∈ ordinaryUnitCircles P, ∃ c ∈ ordinaryUnitCircles P,
      (x : ℝ²) ∈ a ∧ (y : ℝ²) ∈ a ∧ (y : ℝ²) ∈ b ∧ (z : ℝ²) ∈ b ∧
      (x : ℝ²) ∈ c ∧ (z : ℝ²) ∈ c ∧
      (circleVertices P a ∪ circleVertices P b ∪ circleVertices P c).card = 6

open scoped Classical in
theorem hasSixSites_of_not_collision {P : Finset ℝ²} {t : Finset P}
    (ht : t ∈ (ordinaryShadow P).cliqueFinset 3) (h : t ∉ collisionTriples P) :
    HasSixSites P t := by
  classical
  have ht3 := (SimpleGraph.mem_cliqueFinset_iff.mp ht).card_eq
  have meet (c d : Sphere ℝ²) (hc : c ∈ ordinaryUnitCircles P) (hd : d ∈ ordinaryUnitCircles P)
      (htcd : t ⊆ circleVertices P c ∪ circleVertices P d) (x : P)
      (hx : (x : ℝ²) ∈ c) (hx' : (x : ℝ²) ∈ d) :
      circleVertices P c ∩ circleVertices P d = {x} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · simpa using And.intro hx hx'
    rw [Finset.card_singleton]
    by_contra! hn
    obtain ⟨s, hs, hs2⟩ := Finset.exists_subset_card_eq hn
    exact h (mem_collisionTriples.mpr ⟨c, hc, s, hs.trans Finset.inter_subset_left, hs2,
      d, hd, hs.trans Finset.inter_subset_right, htcd, ht3⟩)
  obtain ⟨x, y, z, hxy, hxz, hyz, heq⟩ :=
    SimpleGraph.is3Clique_iff.mp (SimpleGraph.mem_cliqueFinset_iff.mp ht)
  obtain ⟨hxy', a, ha, hxa, hya⟩ := hxy
  obtain ⟨hyz', b, hb, hyb, hzb⟩ := hyz
  obtain ⟨hxz', c, hc, hxc, hzc⟩ := hxz
  refine ⟨x, y, z, heq, hxy', hxz', hyz', a, ha, b, hb, c, hc, hxa, hya, hyb, hzb,
    hxc, hzc, ?_⟩
  have hab := meet a b ha hb (by simp [heq, Finset.insert_subset_iff, hxa, hya, hzb]) y hya hyb
  have hac := meet a c ha hc (by simp [heq, Finset.insert_subset_iff, hxa, hya, hzc]) x hxa hxc
  have hbc := meet b c hb hc (by simp [heq, Finset.insert_subset_iff, hxc, hyb, hzb]) z hzb hzc
  have h₁ := Finset.card_union_add_card_inter (circleVertices P a) (circleVertices P b)
  have h₂ := Finset.card_union_add_card_inter (circleVertices P a ∪ circleVertices P b)
      (circleVertices P c)
  rw [hab, Finset.card_singleton, card_circleVertices, ha.2, card_circleVertices, hb.2] at h₁
  rw [Finset.union_inter_distrib_right, hac, hbc, Finset.singleton_union, Finset.card_pair hxz',
    card_circleVertices, hc.2] at h₂
  omega

/-- Number of distinct site triples that can be supported in the six-site pattern. -/
noncomputable def sixSiteCount (P : Finset ℝ²) : ℕ := by
  classical exact (((ordinaryShadow P).cliqueFinset 3).filter (HasSixSites P)).card

theorem sixSiteCount_le_shadow (P : Finset ℝ²) : sixSiteCount P ≤ shadowTriangleCount P := by
  classical exact Finset.card_filter_le _ _

theorem shadow_le_sixSiteCount_add (P : Finset ℝ²) :
    shadowTriangleCount P ≤ sixSiteCount P + (ordinaryUnitCircles P).ncard * 24 := by
  classical
  let T := (ordinaryShadow P).cliqueFinset 3
  have hsub : T ⊆ T.filter (HasSixSites P) ∪ collisionTriples P := by
    intro t ht
    by_cases h : t ∈ collisionTriples P
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, hasSixSites_of_not_collision ht h⟩)
  exact (Finset.card_le_card hsub).trans <| (Finset.card_union_le _ _).trans <|
    Nat.add_le_add_left (card_collisionTriples P) _

end Erdos104
