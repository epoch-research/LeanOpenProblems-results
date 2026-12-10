import Submission.PhysicalMixedPathLaw

/-!
# Minimal uniform-row HP adapter for local star windows

The existing mixed physical law, with ALL terminals high, already gives the
supported chain cap needed by LSMW. No new rank-profile theorem, reweighting,
separation theorem, or concentration is needed for this part. The count and
all marginals belong to the SAME law, with no postselection.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false

open scoped BigOperators Classical

namespace StarWindow

open PhysicalPathCover PhysicalPathCover.Mixed

variable {T U : Type*} [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U]

/-- All-high specialization turns the existing certified endpoint count into a path count. -/
lemma uniform_certificate_pathCount_le {M : Matching T} {B : T → U → Prop}
    {q : Outcome M B} {κ a : ℝ} (h : Certificate q.1 Finset.univ κ q.2)
    (hκ : κ < 1 / 2) (ha : 0 < a)
    (hrow : ∀ t, a ≤ (terminalDegree B t : ℝ)) :
    (q.1.pathCount : ℝ) ≤ (Fintype.card U : ℝ) / ((1 / 2 - κ) * a) := by
  have he := h.high_endpoint_count_le hκ ha (fun t _ => hrow t)
  simp only [Finset.mem_univ, Finset.filter_true] at he
  rw [q.1.endpoints_card] at he
  change ((2 * q.1.pathCount : ℕ) : ℝ) ≤ _ at he
  norm_num only [Nat.cast_mul, Nat.cast_ofNat] at he
  have hid : (2 * (Fintype.card U : ℝ)) / ((1 / 2 - κ) * a) =
      2 * ((Fintype.card U : ℝ) / ((1 / 2 - κ) * a)) := by ring
  rw [hid] at he
  linarith

/-- One finite law simultaneously bounds every physical spoke and every supported path count. -/
theorem exists_uniform_physical_law (M : Matching T) (B : T → U → Prop)
    {κ a : ℝ} (hκ₀ : 0 ≤ κ) (hκ : κ < 1 / 2) (ha : 0 < a)
    (hrow : ∀ t, a ≤ (terminalDegree B t : ℝ))
    (hcol : ∀ u, (∑ t, rowProbability B t u) ≤ κ) :
    ∃ μ : FiniteLaw.Distribution (Outcome M B),
      (∀ q, 0 < μ.weight q → Certificate q.1 Finset.univ κ q.2 ∧
        (q.1.pathCount : ℝ) ≤ (Fintype.card U : ℝ) / ((1 / 2 - κ) * a)) ∧
      ∀ t u, μ.prob (fun q => t ∈ q.1.val u) ≤ 2 * rowProbability B t u := by
  have hpos : ∀ t ∈ (Finset.univ : Finset T), 0 < terminalDegree B t := by
    intro t _
    exact Nat.cast_pos.mp (ha.trans_le (hrow t))
  obtain ⟨μ, hs, hm⟩ := exists_physical_law M B Finset.univ
    (fun _ _ _ => Finset.mem_univ _) hpos hκ₀ hcol
  exact ⟨μ, fun q hq => ⟨hs q hq, uniform_certificate_pathCount_le (hs q hq) hκ ha hrow⟩, hm⟩

/-- Numerical S* adapter. This is stronger than the required `32 N / d` cap
once the actual helper order is at most `N`. It includes the empty-terminal case. -/
theorem exists_lsmw_physical_law (M : Matching T) (B : T → U → Prop)
    {d : ℝ} (hd : 0 < d) (hrow : ∀ t, d / 8 ≤ (terminalDegree B t : ℝ))
    (hcol : ∀ u, (∑ t, rowProbability B t u) ≤ (1 / 32 : ℝ)) :
    ∃ μ : FiniteLaw.Distribution (Outcome M B),
      (∀ q, 0 < μ.weight q →
        (q.1.pathCount : ℝ) ≤ (256 / 15 : ℝ) * (Fintype.card U : ℝ) / d) ∧
      ∀ t u, μ.prob (fun q => t ∈ q.1.val u) ≤ 2 * rowProbability B t u := by
  obtain ⟨μ, hs, hm⟩ := exists_uniform_physical_law M B
    (by norm_num : (0 : ℝ) ≤ 1 / 32) (by norm_num : (1 / 32 : ℝ) < 1 / 2)
    (by positivity : 0 < d / 8) hrow hcol
  refine ⟨μ, fun q hq => ?_, hm⟩
  have he : (Fintype.card U : ℝ) / ((1 / 2 - (1 / 32 : ℝ)) * (d / 8)) =
      (256 / 15 : ℝ) * (Fintype.card U : ℝ) / d := by ring
  simpa only [he] using (hs q hq).2

end StarWindow
