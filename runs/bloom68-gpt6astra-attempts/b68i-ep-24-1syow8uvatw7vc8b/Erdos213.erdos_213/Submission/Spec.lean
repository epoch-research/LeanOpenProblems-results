import FormalConjecturesUtil
import Submission.FiniteCases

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

/-- Taking a subset preserves all the requirements of an integral point set in
  general position. -/
theorem Erdos213For.of_le {m n : ℕ} (hn : Erdos213For n) (hmn : m ≤ n) :
    Erdos213For m := by
  rcases hn with ⟨S, hfin, hcard, htri, hcircle, hint⟩
  obtain ⟨T, hsub, hT⟩ := Set.exists_subset_card_eq (hcard ▸ hmn)
  refine ⟨T, hfin.subset hsub, hT, htri.mono hsub, ?_, hint.mono hsub⟩
  intro Q hQ
  exact hcircle Q ⟨hQ.1.trans hsub, hQ.2⟩

/-- The known seven-point example, verified by finite integer certificates. -/
theorem erdos213For_seven : Erdos213For 7 := Seven213.seven

/-- Unconditional finite cases only; this is not the arbitrary-cardinality claim. -/
theorem erdos213For_le_seven {n : ℕ} (hn : n ≤ 7) : Erdos213For n :=
  erdos213For_seven.of_le hn

/-- The verified finite cases reduce the open existence assertion to n ≥ 8. -/
theorem all_cases_iff_from_eight :
    (∀ n : ℕ, n ≥ 4 → Erdos213For n) ↔ (∀ n : ℕ, n ≥ 8 → Erdos213For n) := by
  constructor
  · intro h n hn
    exact h n (by omega)
  · intro h n _
    by_cases hn : n ≤ 7
    · exact erdos213For_le_seven hn
    · exact h n (by omega)

/-- A disproof requires an absolute bound; finiteness for fixed anchors alone
  is not sufficient. This equivalence does not assert such a bound. -/
theorem negation_iff_uniform_bound :
    (¬ ∀ n : ℕ, n ≥ 4 → Erdos213For n) ↔
      ∃ N : ℕ, 8 ≤ N ∧ ∀ m : ℕ, N ≤ m → ¬ Erdos213For m := by
  rw [all_cases_iff_from_eight]
  simp only [not_forall, exists_prop]
  constructor
  · rintro ⟨N, hN, hbad⟩
    exact ⟨N, hN, fun m hm h => hbad (h.of_le hm)⟩
  · rintro ⟨N, hN, hbad⟩
    exact ⟨N, hN, hbad N le_rfl⟩

/--
Let $n \geq 4$. Are there $n$ points in $\mathbb{R}^2$, no three on a line and no four on a circle,
such that all pairwise distances are integers?
-/
theorem erdos_213 : ∀ n : ℕ, n ≥ 4 → Erdos213For n := by sorry

end Erdos213

theorem Erdos213.erdos_213.disproof : ¬ (type_of% @Erdos213.erdos_213) := sorry
