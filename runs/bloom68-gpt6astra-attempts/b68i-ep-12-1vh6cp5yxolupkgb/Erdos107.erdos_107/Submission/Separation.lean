import Submission.Geometry

/-! Separation of a monotone planar chain with consistently oriented triples. -/

open EuclideanGeometry
namespace ESExistence

lemma convexIndep_of_separating {S : Set ℝ²}
    (h : ∀ a ∈ S, ∃ L : ℝ² → ℝ, IsLinearMap ℝ L ∧
      ∀ b ∈ S, b ≠ a → L a < L b) : ConvexIndep S := by
  intro a ha hmem
  obtain ⟨L, hL, hsep⟩ := h a ha
  have hsub : S \ {a} ⊆ {b | L a < L b} := by
    intro b hb
    exact hsep b hb.1 hb.2
  exact (lt_irrefl (L a)) (convexHull_min hsub (convex_halfSpace_gt hL (L a)) hmem)

lemma convexIndep_range_of_turn {m : ℕ} (p : Fin m → ℝ²) (x y : ℝ² → ℝ)
    (hxlin : IsLinearMap ℝ x) (hylin : IsLinearMap ℝ y)
    (hx : StrictMono (fun i => x (p i)))
    (ht : ∀ i j k, i < j → j < k → 0 < turn x y (p i) (p j) (p k)) :
    ConvexIndep (Set.range p) := by
  apply convexIndep_of_separating
  rintro _ ⟨i, rfl⟩
  by_cases hi0 : i.val = 0
  · refine ⟨x, hxlin, ?_⟩
    rintro _ ⟨j, rfl⟩ hne
    apply hx
    have : j ≠ i := fun h => hne (congrArg p h)
    apply Fin.mk_lt_mk.mpr
    have hij : j.val ≠ i.val := fun h => this (Fin.ext h)
    omega
  by_cases hil : i.val + 1 = m
  · refine ⟨fun q => -x q, ?_, ?_⟩
    · constructor
      · intro a b
        rw [hxlin.map_add]
        ring
      · intro r a
        rw [hxlin.map_smul]
        simp [smul_eq_mul]
    · rintro _ ⟨j, rfl⟩ hne
      apply neg_lt_neg
      apply hx
      have : j ≠ i := fun h => hne (congrArg p h)
      have hij : j.val ≠ i.val := fun h => this (Fin.ext h)
      apply Fin.mk_lt_mk.mpr
      omega
  let a : Fin m := ⟨i.val - 1, by omega⟩
  let b : Fin m := ⟨i.val + 1, by omega⟩
  have hai : a < i := by change i.val - 1 < i.val; omega
  have hib : i < b := by change i.val < i.val + 1; omega
  let L : ℝ² → ℝ := fun q => (x (p b) - x (p a)) * y q - (y (p b) - y (p a)) * x q
  refine ⟨L, ?_, ?_⟩
  · constructor
    · intro u v
      dsimp [L]
      rw [hxlin.map_add, hylin.map_add]
      ring
    · intro r u
      dsimp [L]
      rw [hxlin.map_smul, hylin.map_smul]
      simp only [smul_eq_mul]
      ring
  · rintro _ ⟨j, rfl⟩ hne
    have hij : j ≠ i := fun h => hne (congrArg p h)
    have hneg : turn x y (p a) (p b) (p i) < 0 := by
      rw [turn_swap]
      linarith [ht a i b hai hib]
    have hnonneg : 0 ≤ turn x y (p a) (p b) (p j) := by
      by_cases hja : j = a
      · subst j
        dsimp [turn]
        nlinarith
      by_cases hjb : j = b
      · subst j
        simp [turn]
      have hj : j < a ∨ b < j := by
        have h1 : j.val ≠ i.val := fun h => hij (Fin.ext h)
        have h2 : j.val ≠ a.val := fun h => hja (Fin.ext h)
        have h3 : j.val ≠ b.val := fun h => hjb (Fin.ext h)
        change j.val ≠ i.val - 1 at h2
        change j.val ≠ i.val + 1 at h3
        change j.val < i.val - 1 ∨ i.val + 1 < j.val
        omega
      rcases hj with hj | hj
      · rw [← turn_cyclic x y (p j) (p a) (p b)]
        exact (ht j a b hj (hai.trans hib)).le
      · exact (ht a b j (hai.trans hib) hj).le
    have hid : L (p i) - L (p a) = turn x y (p a) (p b) (p i) := by
      dsimp [L, turn]
      ring
    have hjd : L (p j) - L (p a) = turn x y (p a) (p b) (p j) := by
      dsimp [L, turn]
      ring
    linarith

end ESExistence
