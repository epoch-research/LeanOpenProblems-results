import Submission.Shadow

/-! # Removing repeated sites in shadow triangles

A triple covered by two ordinary circles that have a pair in common is counted as a
collision (also allowing the two circles to be the same). These triples together cost
only quadratically many, instead of the cubic scale of the triangle-removal bound.
-/

open scoped EuclideanGeometry
namespace Erdos104
open EuclideanGeometry

noncomputable def collisionTriples (P : Finset ℝ²) : Finset (Finset P) := by
  classical
  let H := (ordinaryUnitCircles_finite P).toFinset
  exact H.biUnion fun c => ((circleVertices P c).powersetCard 2).biUnion fun s =>
    (H.filter (s ⊆ circleVertices P ·)).biUnion fun d =>
      (circleVertices P c ∪ circleVertices P d).powersetCard 3

theorem mem_collisionTriples {P : Finset ℝ²} {t : Finset P} : t ∈ collisionTriples P ↔
    ∃ c ∈ ordinaryUnitCircles P, ∃ s ⊆ circleVertices P c, s.card = 2 ∧
      ∃ d ∈ ordinaryUnitCircles P, s ⊆ circleVertices P d ∧
        t ⊆ circleVertices P c ∪ circleVertices P d ∧ t.card = 3 := by
  classical
  simp [collisionTriples, Finset.mem_powersetCard, and_assoc]

/-- A fixed ordinary circle has three vertex pairs; each has at most two circles on it;
and their joint vertex set has at most four triples. -/
theorem card_collisionTriples (P : Finset ℝ²) :
    (collisionTriples P).card ≤ (ordinaryUnitCircles P).ncard * 24 := by
  classical
  let hfin := ordinaryUnitCircles_finite P
  let H := hfin.toFinset
  let sH (s : Finset P) := H.filter (s ⊆ circleVertices P ·)
  have hpair {s : Finset P} (hs : s.card = 2) : (sH s).card ≤ 2 := by
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs
    obtain ⟨hf, hn⟩ := unitCirclesThroughPair_finite_ncard_le_two (Subtype.val_injective.ne hxy)
    rw [← Set.ncard_coe_finset]
    refine (Set.ncard_le_ncard ?_ hf).trans hn
    intro c hc
    obtain ⟨hcH, hsub⟩ := Finset.mem_filter.mp hc
    exact ⟨(hfin.mem_toFinset.mp hcH).1, mem_circleVertices.mp (hsub (by simp)),
      mem_circleVertices.mp (hsub (by simp))⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  apply Finset.card_biUnion_le_card_mul
  intro c hc
  have hc3 : (circleVertices P c).card = 3 :=
    (card_circleVertices P c).trans (hfin.mem_toFinset.mp hc).2
  have hthree : ((circleVertices P c).powersetCard 2).card = 3 := by
    rw [Finset.card_powersetCard, hc3]; decide
  change _ ≤ 3 * 8
  conv_rhs => rw [← hthree]
  apply Finset.card_biUnion_le_card_mul
  intro s hs
  obtain ⟨hsc, hs2⟩ := Finset.mem_powersetCard.mp hs
  calc
    _ ≤ (sH s).card * 4 := by
      apply Finset.card_biUnion_le_card_mul
      intro d hd
      obtain ⟨hdH, hsd⟩ := Finset.mem_filter.mp hd
      have hd3 := (card_circleVertices P d).trans (hfin.mem_toFinset.mp hdH).2
      have hinter := Finset.card_le_card (Finset.subset_inter hsc hsd)
      have hu := Finset.card_union_add_card_inter (circleVertices P c) (circleVertices P d)
      have h4 : (circleVertices P c ∪ circleVertices P d).card ≤ 4 := by omega
      rw [Finset.card_powersetCard]
      exact (Nat.choose_le_choose 3 h4).trans_eq (by decide : Nat.choose 4 3 = 4)
    _ ≤ 2 * 4 := Nat.mul_le_mul_right _ (hpair hs2)

end Erdos104
