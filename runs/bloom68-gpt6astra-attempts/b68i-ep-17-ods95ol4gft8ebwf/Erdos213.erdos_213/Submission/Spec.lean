import FormalConjecturesUtil
import Submission.Seven
import Submission.Scaling
import Submission.Certificate
import Submission.OrderedReduction
import Submission.OrderedSix
import Submission.OrderedEquivalence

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

/-- Exact arithmetic reformulation, with unrestricted positive quadratic characteristic. -/
theorem erdos213For_iff_integerCertificate (n : ℕ) :
    Erdos213For n ↔ Support.IntegerCertificate n :=
  Support.exists_configuration_iff_integerCertificate n

/-- Clearing finitely many denominators preserves all general-position conditions. -/
theorem erdos213For_iff_rational (n : ℕ) :
    Erdos213For n ↔ ∃ S : Set ℝ², Support.RationalConfiguration S n :=
  (Support.exists_rationalConfiguration_iff_exists_configuration n).symm

/-- Every subset of the prescribed cardinality is again a configuration. -/
theorem erdos213For_mono {m n : ℕ} (hn : Erdos213For n) (hm : m ≤ n) :
    Erdos213For m :=
  Support.exists_configuration_mono hn hm

/-- Explicit, kernel-checked integer coordinates establish all cases up to seven. -/
theorem erdos213For_le_seven {n : ℕ} (hn : n ≤ 7) : Erdos213For n :=
  Support.Seven.exists_configuration_le_seven hn

/-- Consequently any obstruction to the conjecture must start at eight or later. -/
theorem eight_le_of_not_erdos213For {n : ℕ} (hn : ¬ Erdos213For n) : 8 ≤ n := by
  by_contra h
  exact hn (erdos213For_le_seven (by omega))

/-- The universal conjecture is equivalent to unbounded finite cardinalities. -/
theorem conjecture_iff_unbounded :
    (∀ n : ℕ, n ≥ 4 → Erdos213For n) ↔
      ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧ Erdos213For n := by
  constructor
  · intro h m
    exact ⟨max m 4, le_max_left _ _, h _ (le_max_right _ _)⟩
  · intro h n _
    obtain ⟨m, hnm, hm⟩ := h n
    exact erdos213For_mono hm hnm

/-- A disproof would give a single uniform bound for all such finite sets. -/
theorem negation_iff_uniform_bound :
    (¬ (∀ n : ℕ, n ≥ 4 → Erdos213For n)) ↔
      ∃ B : ℕ, ∀ n : ℕ, Erdos213For n → n ≤ B := by
  classical
  constructor
  · intro h
    push Not at h
    obtain ⟨n, _, hn⟩ := h
    refine ⟨n, fun m hm => ?_⟩
    by_contra hmn
    exact hn (erdos213For_mono hm (by omega))
  · rintro ⟨B, hB⟩ h
    have := hB (B + 4) (h (B + 4) (by omega))
    omega

/-- The full conjecture is exactly the existence of these arithmetic certificates. -/
theorem conjecture_iff_integerCertificates :
    (∀ n : ℕ, n ≥ 4 → Erdos213For n) ↔ ∀ n : ℕ, Support.IntegerCertificate n := by
  constructor
  · intro h n
    apply (erdos213For_iff_integerCertificate n).mp
    by_cases hn : 4 ≤ n
    · exact h n hn
    · exact erdos213For_le_seven (by omega)
  · intro h n _
    exact (erdos213For_iff_integerCertificate n).mpr (h n)

/-- The conjecture would supply positive ordered certificates at every finite size.
The finite Ramsey-and-inversion reduction is unconditional. -/
theorem orderedCertificates_of_conjecture
    (h : ∀ n : ℕ, n ≥ 4 → Erdos213For n) :
    ∀ m, Support.Inversive.PositiveOrderedCertificate m :=
  Support.Inversive.positiveOrderedCertificates_of_integerCertificates
    (conjecture_iff_integerCertificates.mp h)

/-- The ordered formulation is an exact reformulation at arbitrary cardinality. -/
theorem conjecture_iff_positiveOrderedCertificates :
    (∀ n : ℕ, n ≥ 4 → Erdos213For n) ↔
      ∀ m, Support.Inversive.PositiveOrderedCertificate m :=
  conjecture_iff_integerCertificates.trans
    Support.Inversive.all_integerCertificates_iff_all_positiveOrderedCertificates

/-- A single ordered-chamber obstruction would disprove the conjecture.
This theorem does not assert that such an obstruction exists. -/
theorem negation_of_not_positiveOrderedCertificate {m : ℕ}
    (hm : ¬ Support.Inversive.PositiveOrderedCertificate m) :
    ¬ (∀ n : ℕ, n ≥ 4 → Erdos213For n) := by
  intro h
  exact hm (orderedCertificates_of_conjecture h m)

/-- An ordered obstruction is equivalent to a disproof and must start at seven.
No existence of an obstruction is asserted. -/
theorem negation_iff_ordered_obstruction :
    (¬ (∀ n : ℕ, n ≥ 4 → Erdos213For n)) ↔
      ∃ m, 7 ≤ m ∧ ¬ Support.Inversive.PositiveOrderedCertificate m := by
  classical
  rw [conjecture_iff_positiveOrderedCertificates]
  push Not
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, Support.Inversive.seven_le_of_not_positiveOrderedCertificate hm, hm⟩
  · rintro ⟨m, _, hm⟩
    exact ⟨m, hm⟩

/--
Let $n \geq 4$. Are there $n$ points in $\mathbb{R}^2$, no three on a line and no four on a circle,
such that all pairwise distances are integers?
-/
theorem erdos_213 : ∀ n : ℕ, n ≥ 4 → Erdos213For n := by sorry

end Erdos213

theorem Erdos213.erdos_213.disproof : ¬ (type_of% @Erdos213.erdos_213) := sorry
