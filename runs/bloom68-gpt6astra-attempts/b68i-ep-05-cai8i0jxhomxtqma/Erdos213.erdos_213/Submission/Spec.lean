import FormalConjecturesUtil
import Submission.Heptagon
import Submission.TwistedHyperbola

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

/-- Taking a subset preserves all three geometric and arithmetic conditions. -/
theorem Erdos213For.mono {m n : ℕ} (h : Erdos213For n) (hmn : m ≤ n) :
    Erdos213For m := by
  obtain ⟨S, hS, hcard, h3, h4, hd⟩ := h
  obtain ⟨T, hTS, hTcard⟩ := Set.exists_subset_card_eq (s := S)
    (show m ≤ S.ncard by omega)
  refine ⟨T, hS.subset hTS, hTcard, ?_, ?_, ?_⟩
  · exact Set.Triplewise.mono hTS h3
  · intro Q hQ
    exact h4 Q ⟨hQ.1.trans hTS, hQ.2⟩
  · exact hd.mono hTS

/-- A disproof is equivalent to a cardinality bound independent of the coordinates. -/
theorem negation_iff_uniform_bound :
    (¬ ∀ n : ℕ, n ≥ 4 → Erdos213For n) ↔
      ∃ B : ℕ, ∀ n : ℕ, Erdos213For n → n ≤ B := by
  classical
  constructor
  · intro h
    simp only [not_forall] at h
    obtain ⟨N, _, hN⟩ := h
    refine ⟨N, fun n hn => ?_⟩
    by_contra hle
    exact hN (hn.mono (by omega))
  · rintro ⟨B, hB⟩ h
    have := hB (B + 4) (h (B + 4) (by omega))
    omega

/-- The explicit heptagon certifies every cardinality at most seven. -/
theorem erdos213For_le_seven (n : ℕ) (hn : n ≤ 7) : Erdos213For n :=
  Heptagon.exists_le_seven n hn

/-- The remaining part of the conjecture starts at cardinality eight. -/
theorem conjecture_iff_from_eight :
    (∀ n : ℕ, n ≥ 4 → Erdos213For n) ↔
      (∀ n : ℕ, n ≥ 8 → Erdos213For n) := by
  constructor
  · intro h n hn
    exact h n (by omega)
  · intro h n _
    by_cases hn : n ≤ 7
    · exact erdos213For_le_seven n hn
    · exact h n (by omega)

/-- A common-squareclass hyperbola tuple supplies the desired configuration.
This implication does not assert the existence of the arithmetic tuple. -/
theorem Erdos213For.of_common_squareclass_hyperbola {n : ℕ} {lam delta : ℚ}
    (hlam : 0 < lam) (hdelta : 0 < delta)
    (hns : ¬ ∃ q : ℚ, q ^ 2 = lam) (t : Fin n → ℚ)
    (ht : Function.Injective t) (ht0 : ∀ i, t i ≠ 0)
    (hsq : ∀ i j, i ≠ j → ∃ r : ℚ, (t i * t j) ^ 2 + lam = delta * r ^ 2) :
    Erdos213For n :=
  TwistedHyperbola.exists_integer_configuration hlam hdelta hns t ht ht0 hsq

/--
Let $n \geq 4$. Are there $n$ points in $\mathbb{R}^2$, no three on a line and no four on a circle,
such that all pairwise distances are integers?
-/
theorem erdos_213 : ∀ n : ℕ, n ≥ 4 → Erdos213For n := by sorry

end Erdos213

theorem Erdos213.erdos_213.disproof : ¬ (type_of% @Erdos213.erdos_213) := sorry
