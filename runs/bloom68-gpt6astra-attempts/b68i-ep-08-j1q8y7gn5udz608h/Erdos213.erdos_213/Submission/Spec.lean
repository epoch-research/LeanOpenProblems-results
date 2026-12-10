import FormalConjecturesUtil
import Submission.FiniteConfigurations
import Submission.CommonScale

/-!
# Erdős Problem 213

*Reference:* [erdosproblems.com/213](https://www.erdosproblems.com/213)
-/

open EuclideanGeometry

namespace Erdos213

/--
The predicate (on $n$) that there exist $n$ points in $\mathbb{R}^2$,
no three on a line and no four on a circle,
such that all pairwise distances are integers.
-/
def Erdos213For (n : ℕ) : Prop := ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧
    NonTrilinear S ∧
    (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ EuclideanGeometry.Cospherical Q) ∧
    (S.Pairwise fun p₁ p₂ => dist p₁ p₂ ∈ Set.range Int.cast)

/-- The known cases through seven points, certified by an explicit integral configuration. -/
theorem erdos213For_of_le_seven (n : ℕ) (hn : n ≤ 7) : Erdos213For n :=
  FiniteConfigurations.exists_configuration_of_le_seven n hn

/-- Feasibility is downward closed under taking subsets. -/
theorem erdos213For_mono {m n : ℕ} (hmn : m ≤ n)
    (hn : Erdos213For n) : Erdos213For m := by
  obtain ⟨S, hfin, hcard, hline, hcircle, hdist⟩ := hn
  obtain ⟨T, _, hTfin, hTcard, hTline, hTcircle, hTdist⟩ :=
    FiniteConfigurations.exists_subset_configuration hfin hline hcircle hdist
      (hcard ▸ hmn)
  exact ⟨T, hTfin, hTcard, hTline, hTcircle, hTdist⟩

/-- The lower cutoff in the question does not affect the all-size assertion. -/
theorem erdos213_all_sizes_iff :
    (∀ n : ℕ, n ≥ 4 → Erdos213For n) ↔ ∀ n : ℕ, Erdos213For n := by
  constructor
  · intro h n
    by_cases hn : 4 ≤ n
    · exact h n hn
    · exact erdos213For_of_le_seven n (by omega)
  · exact fun h n _ => h n

/-- Unbounded finite cardinalities suffice, without constructing an infinite set. -/
theorem erdos213_unbounded_iff :
    (∀ n : ℕ, n ≥ 4 → Erdos213For n) ↔
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ Erdos213For n := by
  constructor
  · intro h N
    exact ⟨N, le_rfl, erdos213_all_sizes_iff.mp h N⟩
  · intro h n _
    obtain ⟨m, hnm, hm⟩ := h n
    exact erdos213For_mono hnm hm

/-- A disproof is equivalent to a finite maximum, which must be at least seven. -/
theorem erdos213_neg_iff_finite_maximum :
    (¬ (∀ n : ℕ, n ≥ 4 → Erdos213For n)) ↔
      ∃ N : ℕ, 7 ≤ N ∧ ∀ n : ℕ, Erdos213For n ↔ n ≤ N := by
  classical
  constructor
  · intro h
    have hex : ∃ n : ℕ, ¬ Erdos213For n := by
      by_contra hnone
      apply h
      intro n _
      by_contra hn
      exact hnone ⟨n, hn⟩
    let k := Nat.find hex
    have hkbad : ¬ Erdos213For k := Nat.find_spec hex
    have hk : 8 ≤ k := by
      by_contra hk
      exact hkbad (erdos213For_of_le_seven k (by omega))
    refine ⟨k - 1, by omega, fun n => ⟨?_, ?_⟩⟩
    · intro hn
      by_contra hbound
      exact hkbad (erdos213For_mono (by omega) hn)
    · intro hn
      by_contra hbad
      exact Nat.find_min hex (show n < k by omega) hbad
  · rintro ⟨N, hN, hmax⟩ h
    have hcontra := (hmax (N + 1)).mp (h (N + 1) (by omega))
    omega


/--
Let $n \geq 4$. Are there $n$ points in $\mathbb{R}^2$, no three on a line and no four on a circle,
such that all pairwise distances are integers?
-/
theorem erdos_213 : ∀ n : ℕ, n ≥ 4 → Erdos213For n := by sorry

end Erdos213

theorem Erdos213.erdos_213.disproof : ¬ (type_of% @Erdos213.erdos_213) := sorry
