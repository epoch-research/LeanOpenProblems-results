import Submission.LowerProfiles

/-!
# Profile bounds for high joins

Crossing cups use at most one right point, and crossing caps at most one left
point. In a crossing convex-independent subset, the left part is a cup and the
right part is a cap: a wrong-way triple gives a point in a triangle.
-/

open EuclideanGeometry
namespace ESLower

lemma HighJoin.cup_right_card {L R T : Finset ℝ²} (h : HighJoin L R)
    (hinj : Set.InjOn (fun p : ℝ² => p 0) R) (hC : Cup T)
    (hne : (T ∩ L).Nonempty) : (T ∩ R).card ≤ 1 := by
  classical
  obtain ⟨p, hp⟩ := hne
  obtain ⟨hpT, hpL⟩ := Finset.mem_inter.mp hp
  apply Finset.card_le_one.mpr
  intro q hq t ht
  obtain ⟨hqT, hqR⟩ := Finset.mem_inter.mp hq
  obtain ⟨htT, htR⟩ := Finset.mem_inter.mp ht
  by_contra hqt
  rcases lt_or_gt_of_ne (hinj.ne hqR htR hqt) with hqt | htq
  · exact (hC p hpT q hqT t htT (h.left_right p hpL q hqR) hqt).not_gt
      (h.lrr p hpL q hqR t htR hqt)
  · exact (hC p hpT t htT q hqT (h.left_right p hpL t htR) htq).not_gt
      (h.lrr p hpL t htR q hqR htq)

lemma HighJoin.cap_left_card {L R T : Finset ℝ²} (h : HighJoin L R)
    (hinj : Set.InjOn (fun p : ℝ² => p 0) L) (hC : Cap T)
    (hne : (T ∩ R).Nonempty) : (T ∩ L).card ≤ 1 := by
  classical
  obtain ⟨t, ht⟩ := hne
  obtain ⟨htT, htR⟩ := Finset.mem_inter.mp ht
  apply Finset.card_le_one.mpr
  intro p hp q hq
  obtain ⟨hpT, hpL⟩ := Finset.mem_inter.mp hp
  obtain ⟨hqT, hqL⟩ := Finset.mem_inter.mp hq
  by_contra hpq
  rcases lt_or_gt_of_ne (hinj.ne hpL hqL hpq) with hpq | hqp
  · exact (hC p hpT q hqT t htT hpq (h.left_right q hqL t htR)).not_gt
      (h.llr p hpL q hqL t htR hpq)
  · exact (hC q hqT p hpT t htT hqp (h.left_right p hpL t htR)).not_gt
      (h.llr q hqL p hpL t htR hqp)

lemma HighJoin.convex_left_cup {L R T : Finset ℝ²} (h : HighJoin L R)
    (hC : ConvexIndep (T : Set ℝ²)) (hne : (T ∩ R).Nonempty) : Cup (T ∩ L) := by
  classical
  obtain ⟨d, hd⟩ := hne
  obtain ⟨hdT, hdR⟩ := Finset.mem_inter.mp hd
  intro a ha b hb c hc hab hbc
  obtain ⟨haT, haL⟩ := Finset.mem_inter.mp ha
  obtain ⟨hbT, hbL⟩ := Finset.mem_inter.mp hb
  obtain ⟨hcT, hcL⟩ := Finset.mem_inter.mp hc
  by_contra hn
  apply not_convexIndep_quad haT hbT hcT hdT
    (ne_of_apply_ne (fun p : ℝ² => p 0) hab.ne)
    (ne_of_apply_ne (fun p : ℝ² => p 0) hbc.ne.symm)
    (ne_of_apply_ne (fun p : ℝ² => p 0) (h.left_right b hbL d hdR).ne.symm)
    (h.llr a haL c hcL d hdR (hab.trans hbc))
    (h.llr b hbL c hcL d hdR hbc).le
    (h.llr a haL b hbL d hdR hab).le (le_of_not_gt hn) hC

lemma orient_reverse (a b c : ℝ²) : orient c b a = -orient a b c := by
  simp only [orient, ESExistence.turn]
  ring

lemma HighJoin.convex_right_cap {L R T : Finset ℝ²} (h : HighJoin L R)
    (hC : ConvexIndep (T : Set ℝ²)) (hne : (T ∩ L).Nonempty) : Cap (T ∩ R) := by
  classical
  obtain ⟨a, ha⟩ := hne
  obtain ⟨haT, haL⟩ := Finset.mem_inter.mp ha
  intro b hb c hc d hd hbc hcd
  obtain ⟨hbT, hbR⟩ := Finset.mem_inter.mp hb
  obtain ⟨hcT, hcR⟩ := Finset.mem_inter.mp hc
  obtain ⟨hdT, hdR⟩ := Finset.mem_inter.mp hd
  by_contra hn
  apply not_convexIndep_quad hdT hcT hbT haT
    (ne_of_apply_ne (fun p : ℝ² => p 0) hcd.ne.symm)
    (ne_of_apply_ne (fun p : ℝ² => p 0) hbc.ne)
    (ne_of_apply_ne (fun p : ℝ² => p 0) (h.left_right a haL c hcR).ne)
    ?_ ?_ ?_ ?_ hC
  · rw [orient_reverse]
    exact neg_pos.mpr (h.lrr a haL b hbR d hdR (hbc.trans hcd))
  · rw [orient_reverse]
    exact neg_nonneg.mpr (h.lrr a haL b hbR c hcR hbc).le
  · rw [orient_reverse]
    exact neg_nonneg.mpr (h.lrr a haL c hcR d hdR hcd).le
  · rw [orient_reverse]
    exact neg_nonpos.mpr (le_of_not_gt hn)

/-- The three high-join profile inequalities, including singleton children. -/
lemma Profile.join {L R : Finset ℝ²} {a b r c d s : ℕ}
    (hL : Profile L a b r) (hR : Profile R c d s) (h : HighJoin L R) :
    Profile (L ∪ R) (max (a + 1) c) (max b (d + 1)) (max (max r s) (a + d)) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp q hq he
    rcases Finset.mem_union.mp hp with hp | hp <;>
      rcases Finset.mem_union.mp hq with hq | hq
    · exact hL.x_inj hp hq he
    · exact ((h.left_right p hp q hq).ne he).elim
    · exact ((h.left_right q hq p hp).ne he.symm).elim
    · exact hR.x_inj hp hq he
  · intro p hp q hq t ht hpq hqt
    rcases Finset.mem_union.mp hp with hp | hp <;>
      rcases Finset.mem_union.mp hq with hq | hq <;>
      rcases Finset.mem_union.mp ht with ht | ht
    · exact hL.general p hp q hq t ht hpq hqt
    · exact (h.llr p hp q hq t ht hpq).ne'
    · exact (hqt.not_gt (h.left_right t ht q hq)).elim
    · exact (h.lrr p hp q hq t ht hqt).ne
    · exact (hpq.not_gt (h.left_right q hq p hp)).elim
    · exact (hpq.not_gt (h.left_right q hq p hp)).elim
    · exact (hqt.not_gt (h.left_right t ht q hq)).elim
    · exact hR.general p hp q hq t ht hpq hqt
  · intro T hT hC
    by_cases hne : (T ∩ L).Nonempty
    · have hleft := hL.cup (T ∩ L) Finset.inter_subset_right
        (hC.mono Finset.inter_subset_left)
      have hright := h.cup_right_card hR.x_inj hC hne
      have hcard := h.split_card hT
      exact (show T.card ≤ a + 1 by omega).trans (le_max_left _ _)
    · apply (hR.cup T ?_ hC).trans (le_max_right _ _)
      intro p hp
      rcases Finset.mem_union.mp (hT hp) with hpL | hpR
      · exact (hne ⟨p, Finset.mem_inter.mpr ⟨hp, hpL⟩⟩).elim
      · exact hpR
  · intro T hT hC
    by_cases hne : (T ∩ R).Nonempty
    · have hright := hR.cap (T ∩ R) Finset.inter_subset_right
        (hC.mono Finset.inter_subset_left)
      have hleft := h.cap_left_card hL.x_inj hC hne
      have hcard := h.split_card hT
      exact (show T.card ≤ d + 1 by omega).trans (le_max_right _ _)
    · apply (hL.cap T ?_ hC).trans (le_max_left _ _)
      intro p hp
      rcases Finset.mem_union.mp (hT hp) with hpL | hpR
      · exact hpL
      · exact (hne ⟨p, Finset.mem_inter.mpr ⟨hp, hpR⟩⟩).elim
  · intro T hT hC
    by_cases hneL : (T ∩ L).Nonempty
    · by_cases hneR : (T ∩ R).Nonempty
      · have hleft := hL.cup (T ∩ L) Finset.inter_subset_right (h.convex_left_cup hC hneR)
        have hright := hR.cap (T ∩ R) Finset.inter_subset_right (h.convex_right_cap hC hneL)
        have hcard := h.split_card hT
        exact (show T.card ≤ a + d by omega).trans (le_max_right _ _)
      · apply (hL.convex T ?_ hC).trans ((le_max_left _ _).trans (le_max_left _ _))
        intro p hp
        rcases Finset.mem_union.mp (hT hp) with hpL | hpR
        · exact hpL
        · exact (hneR ⟨p, Finset.mem_inter.mpr ⟨hp, hpR⟩⟩).elim
    · apply (hR.convex T ?_ hC).trans ((le_max_right _ _).trans (le_max_left _ _))
      intro p hp
      rcases Finset.mem_union.mp (hT hp) with hpL | hpR
      · exact (hneL ⟨p, Finset.mem_inter.mpr ⟨hp, hpL⟩⟩).elim
      · exact hpR

end ESLower
