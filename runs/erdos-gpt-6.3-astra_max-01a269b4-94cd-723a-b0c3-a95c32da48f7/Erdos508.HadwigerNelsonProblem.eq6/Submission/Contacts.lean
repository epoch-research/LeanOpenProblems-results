import Submission.Hybrid

namespace Near508

/-- At least three colors have a unit-distance pair in the closure of their
color class restricted to the closed ball of radius 21 about the origin. -/
theorem three_contacts (f : EuclideanSpace ℝ (Fin 2) → Fin 6)
    (h : ∀ x y, dist x y = 1 → f x ≠ f y) :
    ∃ I : Finset (Fin 6), I.card = 3 ∧ ∀ i ∈ I,
      ∃ x ∈ closure {z | ‖z‖ ≤ 21 ∧ f z = i},
      ∃ y ∈ closure {z | ‖z‖ ≤ 21 ∧ f z = i}, dist x y = 1 := by
  classical
  let S (i : Fin 6) := closure {z | ‖z‖ ≤ 21 ∧ f z = i}
  have compact (i) : IsCompact (S i) := by
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 21).of_isClosed_subset
      isClosed_closure (closure_minimal ?_ Metric.isClosed_closedBall)
    intro z hz
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz.1
  let D (i : Fin 6) := (fun p => dist p.1 p.2) '' (S i ×ˢ S i)
  let contacts := Finset.univ.filter fun i => (1 : ℝ) ∈ D i
  -- The finite union of compact distance sets contains its limit point 1.
  have hit (A : Finset (Fin 6)) (ha : A.card = 4) : ∃ i ∈ A, i ∈ contacts := by
    have hd : IsCompact (⋃ i ∈ A, D i) := A.isCompact_biUnion fun i _ =>
      ((compact i).prod (compact i)).image (continuous_fst.dist continuous_snd)
    have h1 : (1 : ℝ) ∈ closure (⋃ i ∈ A, D i) := by
      refine Metric.mem_closure_iff.mpr ?_
      intro ε hε
      obtain ⟨x, y, hx, heq, hdxy, bx, by'⟩ := mixed f h A ha hε
      refine ⟨dist x y, Set.mem_iUnion₂.mpr ⟨f x, hx, (x, y), ?_, rfl⟩, ?_⟩
      · exact ⟨subset_closure ⟨bx, rfl⟩, subset_closure ⟨by', heq.symm⟩⟩
      · rwa [dist_comm, Real.dist_eq]
    rw [hd.isClosed.closure_eq] at h1
    obtain ⟨i, hi, hi'⟩ := Set.mem_iUnion₂.mp h1
    exact ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩⟩
  have hc : 3 ≤ contacts.card := by
    by_contra! hlt
    have hfour : 4 ≤ (Finset.univ \ contacts).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨A, hA, ha⟩ := Finset.exists_subset_card_eq hfour
    obtain ⟨i, hi, hi'⟩ := hit A ha
    exact (Finset.mem_sdiff.mp (hA hi)).2 hi'
  obtain ⟨I, hI, hi⟩ := Finset.exists_subset_card_eq hc
  refine ⟨I, hi, fun i hi' => ?_⟩
  obtain ⟨⟨x, y⟩, hxy, hd⟩ := (Finset.mem_filter.mp (hI hi')).2
  exact ⟨x, hxy.1, y, hxy.2, hd⟩

end Near508
