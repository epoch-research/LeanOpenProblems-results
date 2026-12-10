import Submission.ESLowerBase

/-! Bounds on cups, caps, and convex subsets under a high join. -/

open EuclideanGeometry

namespace ES107Lower

private theorem distinctX_mono {P A : Finset ℝ²} (h : DistinctX P) (hA : A ⊆ P) : DistinctX A :=
  fun _ ha _ hb => h (hA ha) (hA hb)

private theorem distinctX_union {L R : Finset ℝ²} (h : HighJoin L R) (hL : DistinctX L)
    (hR : DistinctX R) : DistinctX (L ∪ R) := by
  intro a ha b hb he
  rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
  · exact hL ha hb he
  · exact ((h.lr ha hb).ne he).elim
  · exact ((h.lr hb ha).ne he.symm).elim
  · exact hR ha hb he

private theorem general_union {L R : Finset ℝ²} (h : HighJoin L R)
    (hL : OrderedTriples (· ≠ 0) L) (hR : OrderedTriples (· ≠ 0) R) :
    OrderedTriples (· ≠ 0) (L ∪ R) := by
  intro a b c ha hb hc hab hbc
  rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb <;>
    rcases Finset.mem_union.mp hc with hc | hc
  · exact hL ha hb hc hab hbc
  · exact (h.twoL ha hb hc hab).ne'
  · exact (lt_asymm hbc (h.lr hc hb)).elim
  · exact (h.twoR ha hb hc hbc).ne
  · exact (lt_asymm hab (h.lr hb ha)).elim
  · exact (lt_asymm hab (h.lr hb ha)).elim
  · exact (lt_asymm hbc (h.lr hc hb)).elim
  · exact hR ha hb hc hab hbc

private theorem card_le_one_of_no_increase {S : Finset ℝ²} (hx : DistinctX S)
    (h : ∀ ⦃a b : ℝ²⦄, a ∈ S → b ∈ S → ¬ a 0 < b 0) : S.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  exact hx ha hb (le_antisymm (le_of_not_gt (h hb ha)) (le_of_not_gt (h ha hb)))

/-- A crossing cup has at most one point on the right. -/
private theorem cup_right_card {A B : Finset ℝ²} (j : HighJoin A B) (hx : DistinctX B)
    (hA : A.Nonempty) (ht : Cup (A ∪ B)) : B.card ≤ 1 := by
  obtain ⟨a,ha⟩ := hA
  apply card_le_one_of_no_increase hx
  intro b c hb hc hbc
  exact lt_asymm (j.twoR ha hb hc hbc) (ht (Finset.mem_union_left _ ha)
    (Finset.mem_union_right _ hb) (Finset.mem_union_right _ hc) (j.lr ha hb) hbc)

/-- A crossing cap has at most one point on the left. -/
private theorem cap_left_card {A B : Finset ℝ²} (j : HighJoin A B) (hx : DistinctX A)
    (hB : B.Nonempty) (ht : Cap (A ∪ B)) : A.card ≤ 1 := by
  obtain ⟨c,hc⟩ := hB
  apply card_le_one_of_no_increase hx
  intro a b ha hb hab
  exact lt_asymm (j.twoL ha hb hc hab) (ht (Finset.mem_union_left _ ha)
    (Finset.mem_union_left _ hb) (Finset.mem_union_right _ hc) hab (j.lr hb hc))

/-- If a polygon crosses the join, its left part must be a cup: any left cap
triple would lose its middle vertex inside a triangle with the right point. -/
theorem HighJoin.cup_left {A B : Finset ℝ²} (j : HighJoin A B) (hB : B.Nonempty)
    (ht : Admissible (A ∪ B)) : Cup A := by
  obtain ⟨d,hd⟩ := hB
  intro a b c ha hb hc hab hbc
  exact ht (Finset.mem_union_left _ ha) (Finset.mem_union_left _ hb) (Finset.mem_union_left _ hc)
    (Finset.mem_union_right _ hd) (j.twoL ha hb hd hab) (j.twoL ha hc hd (hab.trans hbc))
    (j.twoL hb hc hd hbc)

/-- The corresponding right part must be a cap (read the quadruple backwards). -/
theorem HighJoin.cap_right {A B : Finset ℝ²} (j : HighJoin A B) (hA : A.Nonempty)
    (ht : Admissible (A ∪ B)) : Cap B := by
  obtain ⟨w,hw⟩ := hA
  intro a b c ha hb hc hab hbc
  have hr {p q : ℝ²} (hp : p ∈ B) (hq : q ∈ B) (hpq : p 0 < q 0) : 0 < turn q p w := by
    rw [turn_rev w p q]; exact neg_pos.mpr (j.twoR hw hp hq hpq)
  have h := ht (Finset.mem_union_right _ hc) (Finset.mem_union_right _ hb)
    (Finset.mem_union_right _ ha) (Finset.mem_union_left _ hw) (hr hb hc hbc)
    (hr ha hc (hab.trans hbc)) (hr ha hb hab)
  rwa [turn_rev a b c, neg_pos] at h

/-- It suffices to check the two pure cases and the case in which both
intersections are nonempty. -/
private theorem bound_union {L R : Finset ℝ²} {test : Finset ℝ² → Prop} {k : ℕ}
    (hL : Bound L test k) (hR : Bound R test k)
    (mix : ∀ A ⊆ L, ∀ B ⊆ R, A.Nonempty → B.Nonempty → test (A ∪ B) → A.card+B.card ≤ k) :
    Bound (L ∪ R) test k := by
  intro S hS ht
  let A := S ∩ L
  let B := S ∩ R
  have hA : A ⊆ L := Finset.inter_subset_right
  have hB : B ⊆ R := Finset.inter_subset_right
  have he : A ∪ B = S := by
    dsimp [A,B]; rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hS]
  rw [← he] at ht ⊢
  rcases A.eq_empty_or_nonempty with ea | na
  · rw [ea, Finset.empty_union] at ht ⊢; exact hR B hB ht
  rcases B.eq_empty_or_nonempty with eb | nb
  · rw [eb, Finset.union_empty] at ht ⊢; exact hL A hA ht
  exact (Finset.card_union_le ..).trans (mix A hA B hB na nb ht)

/-- Bounds for a high join. In particular the only new term in the polygon
bound is `ul + vr`, the left cup and right cap budgets. -/
theorem HighJoin.profile {L R : Finset ℝ²} {ul vl ml ur vr mr u v m : ℕ} (j : HighJoin L R)
    (hL : Profile L ul vl ml) (hR : Profile R ur vr mr)
    (huL : ul+1 ≤ u) (huR : ur ≤ u) (hvL : vl ≤ v) (hvR : vr+1 ≤ v)
    (hmL : ml ≤ m) (hmR : mr ≤ m) (hmix : ul+vr ≤ m) : Profile (L ∪ R) u v m where
  distinctX := distinctX_union j hL.distinctX hR.distinctX
  general := general_union j hL.general hR.general
  cups := by
    apply bound_union (hL.cups.weaken (by omega)) (hR.cups.weaken huR)
    intro A hA B hB na _ ht
    have ha := hL.cups A hA (ht.mono Finset.subset_union_left)
    have hb := cup_right_card (j.mono hA hB) (distinctX_mono hR.distinctX hB) na ht
    omega
  caps := by
    apply bound_union (hL.caps.weaken hvL) (hR.caps.weaken (by omega))
    intro A hA B hB _ nb ht
    have hb := hR.caps B hB (ht.mono Finset.subset_union_right)
    have ha := cap_left_card (j.mono hA hB) (distinctX_mono hL.distinctX hA) nb ht
    omega
  polys := by
    apply bound_union (hL.polys.weaken hmL) (hR.polys.weaken hmR)
    intro A hA B hB na nb ht
    have jj := j.mono hA hB
    exact (Nat.add_le_add (hL.cups A hA (jj.cup_left nb ht))
      (hR.caps B hB (jj.cap_right na ht))).trans hmix

end ES107Lower
