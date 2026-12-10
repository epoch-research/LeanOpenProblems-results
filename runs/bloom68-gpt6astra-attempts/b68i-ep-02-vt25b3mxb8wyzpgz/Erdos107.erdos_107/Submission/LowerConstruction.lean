import Submission.LowerConstructionProfiles

/-!
# The classical Erdős–Szekeres lower construction

For every `n ≥ 3`, there are `2^(n-2)` points in the actual Euclidean plane,
with no three collinear and without a convex `n`-gon in the audited
`EuclideanGeometry.HasConvexNGon` sense.

The construction first realizes the binomial cups/caps blocks. A right-associated
sequence of separated high joins then combines the blocks of one binomial row.
All realizations and the convex-hull obstruction are proved in the imported
`LowerConstruction` helper files. No Erdős–Szekeres upper-bound assertion is used.
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace ESLower

/-- The usual binomial cups/caps configuration. Its convex subsets have size at
most `max 1 (a+b)`; the maximum only handles the one-point boundary case. -/
theorem exists_cups_caps (a b : ℕ) :
    ∃ P : Finset ℝ², P.card = (a + b).choose a ∧
      Profile P (a + 1) (b + 1) (max 1 (a + b)) := by
  classical
  induction a generalizing b with
  | zero =>
      refine ⟨{0}, by simp, (profile_singleton 0).mono ?_ ?_ ?_⟩ <;> omega
  | succ a iha =>
      induction b with
      | zero =>
          refine ⟨{0}, by simp, (profile_singleton 0).mono ?_ ?_ ?_⟩ <;> omega
      | succ b ihb =>
          obtain ⟨A, hA, pA⟩ := iha (b + 1)
          obtain ⟨B, hB, pB⟩ := ihb
          obtain ⟨P, hP, pP⟩ := exists_profile_join pA pB
          refine ⟨P, ?_, pP.mono (by omega) (by omega) (by omega)⟩
          rw [hP, hA, hB]
          simpa [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
            using (Nat.choose_succ_succ (a + b + 1) a).symm

/-- A terminal string of binomial scaffold blocks. The convex-subset bound
stays `h` while the cap bound and the binomial partial sum increase together. -/
theorem exists_scaffold (h d : ℕ) (hh : 1 ≤ h) (hd : 1 ≤ d) (hdh : d ≤ h) :
    ∃ P : Finset ℝ², P.card = ∑ j ∈ Finset.range d, (h - 1).choose j ∧
      Profile P h d h := by
  classical
  induction d with
  | zero => omega
  | succ d ih =>
      by_cases hd0 : d = 0
      · subst d
        refine ⟨{0}, by simp, (profile_singleton 0).mono hh (by omega) hh⟩
      · have hdpos : 1 ≤ d := by omega
        obtain ⟨B, hB, pB⟩ := ih hdpos (by omega)
        obtain ⟨A, hA, pA⟩ := exists_cups_caps (h - d - 1) d
        obtain ⟨P, hP, pP⟩ := exists_profile_join pA pB
        refine ⟨P, ?_, pP.mono (by omega) (by omega) (by omega)⟩
        have hsum : h - d - 1 + d = h - 1 := by omega
        have hidx : h - d - 1 = h - 1 - d := by omega
        have hchoose : (h - d - 1 + d).choose (h - d - 1) = (h - 1).choose d := by
          rw [hsum, hidx, Nat.choose_symm (by omega : d ≤ h - 1)]
        rw [hP, hA, hB, hchoose, Finset.sum_range_succ]
        exact Nat.add_comm _ _

/-- A `2^(h-1)`-point configuration with every convex-independent subset of
cardinality at most `h`. This includes general position in the audited sense. -/
theorem exists_power_configuration (h : ℕ) (hh : 1 ≤ h) :
    ∃ P : Finset ℝ², P.card = 2 ^ (h - 1) ∧
      NonTrilinear (P : Set ℝ²) ∧ ¬ HasConvexNGon (h + 1) (P : Set ℝ²) := by
  obtain ⟨P, hP, pP⟩ := exists_scaffold h h hh hh le_rfl
  refine ⟨P, ?_, pP.regular.nonTrilinear, ?_⟩
  · have he : h - 1 + 1 = h := by omega
    rw [hP, ← he]
    exact Nat.sum_range_choose (h - 1)
  · rintro ⟨T, hT, hTP, hC⟩
    have hb := pP.convex_bound T hTP hC
    omega

/-- **Classical Erdős–Szekeres lower construction**, for the actual geometric
definitions used in the problem statement. -/
theorem exists_lower_construction (n : ℕ) (hn : 3 ≤ n) :
    ∃ P : Finset ℝ², P.card = 2 ^ (n - 2) ∧
      NonTrilinear (P : Set ℝ²) ∧ ¬ HasConvexNGon n (P : Set ℝ²) := by
  obtain ⟨P, hP, hreg, hno⟩ := exists_power_configuration (n - 1) (by omega)
  refine ⟨P, ?_, hreg, ?_⟩
  · simpa only [Nat.sub_sub, Nat.reduceAdd] using hP
  · have he : n - 1 + 1 = n := by omega
    simpa only [he] using hno

end ESLower
