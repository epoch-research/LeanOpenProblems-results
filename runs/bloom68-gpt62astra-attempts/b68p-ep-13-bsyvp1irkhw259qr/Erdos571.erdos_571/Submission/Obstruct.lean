import Submission.ObstructChart

namespace T571.Alg

-- The interface includes `ha` and `hab`; the chart argument only needs `ht`.
set_option linter.unusedVariables false in
/-- A fixed wiring with distinct edge inputs satisfies a nontrivial uniform
polynomial obstruction in the coefficients and the selected scalar values. -/
theorem obstruct (a b r T : ℕ) (ha : 0 < a) (hab : a ≤ b) (ht : r*b < T)
    (w : Wiring a b r T) : ∃ P : Poly a b T, P ≠ 0 ∧ Constraint a b r T w P := by
  classical
  choose P hP hchart using
    (fun s : Obstruction.Chart (Mon a b (b*T)) (b*T) ↦ Obstruction.chart_relation ht w s)
  refine ⟨∏ s, P s, Finset.prod_ne_zero_iff.mpr (fun s _ ↦ hP s), ?_⟩
  intro K _ _ v c hinj hev
  obtain ⟨s, hs⟩ := Obstruction.exists_chart (fun e j ↦ v (w.inp e j)) hinj
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ s) (hchart s K v c hs hev)

end T571.Alg
