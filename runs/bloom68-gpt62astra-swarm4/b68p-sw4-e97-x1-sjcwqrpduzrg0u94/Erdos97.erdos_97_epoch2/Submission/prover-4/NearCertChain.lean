import Submission.CoreOrbit

/-! A convenient elementary supporting-line lemma for a finite ordered chain. -/
namespace E97Core.Near

/-- Increasing normal slopes and the two strict supporting comparisons on
adjacent pairs imply strict support for every point against every other point.
No assumption on nonadjacent pairs or on distinctness of the points is needed. -/
theorem chain_support {n : ℕ} (p : Fin (n+1) → ℂ) (m : Fin (n+1) → ℝ)
    (hm : StrictMono m)
    (h : ∀ i : Fin n,
      (p i.succ).re + m i.castSucc*(p i.succ).im <
          (p i.castSucc).re + m i.castSucc*(p i.castSucc).im ∧
      (p i.castSucc).re + m i.succ*(p i.castSucc).im <
          (p i.succ).re + m i.succ*(p i.succ).im)
    (i j : Fin (n+1)) (hji : j ≠ i) :
    (p j).re + m i*(p j).im < (p i).re + m i*(p i).im := by
  let f := fun t : Fin (n+1) => (p t).re + m i*(p t).im
  change f j < f i
  have yinc (a : Fin n) : (p a.castSucc).im ≤ (p a.succ).im := by
    by_contra! hh
    have d := mul_nonneg (sub_nonneg.mpr (hm a.castSucc_lt_succ).le) (sub_nonneg.mpr hh.le)
    linarith only [d, (h a).1, (h a).2]
  rcases lt_or_gt_of_ne hji with hj|hj
  · have mono : StrictMonoOn f (Set.Iic i) := by
      apply strictMonoOn_of_lt_succ Set.ordConnected_Iic
      intro a hamax _ htop
      obtain ⟨a,rfl⟩ := Fin.eq_castSucc_of_ne_last (show a ≠ Fin.last n from
        fun e => hamax (isMax_iff_eq_top.mpr e))
      rw [Fin.orderSucc_castSucc] at htop ⊢
      have d := mul_nonneg (sub_nonneg.mpr (hm.monotone htop)) (sub_nonneg.mpr (yinc a))
      dsimp [f]; linarith only [d, (h a).2]
    exact mono hj.le (Set.mem_Iic.mpr (le_refl i)) hj
  · have anti : StrictAntiOn f (Set.Ici i) := by
      apply strictAntiOn_of_succ_lt Set.ordConnected_Ici
      intro a hamax hbot _
      obtain ⟨a,rfl⟩ := Fin.eq_castSucc_of_ne_last (show a ≠ Fin.last n from
        fun e => hamax (isMax_iff_eq_top.mpr e))
      rw [Fin.orderSucc_castSucc]
      have d := mul_nonneg (sub_nonneg.mpr (hm.monotone hbot)) (sub_nonneg.mpr (yinc a))
      dsimp [f]; linarith only [d, (h a).1]
    exact anti (Set.mem_Ici.mpr (le_refl i)) hj.le hj

end E97Core.Near
