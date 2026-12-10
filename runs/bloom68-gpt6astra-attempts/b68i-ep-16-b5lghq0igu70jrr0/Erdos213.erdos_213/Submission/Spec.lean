import FormalConjecturesUtil
import Submission.Certificates
import Submission.RationalReduction
import Submission.ArithmeticModel
import Submission.UnitEdge
import Submission.TwoEdge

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

/-- Clearing the finitely many distance denominators preserves the required geometry. -/
theorem erdos213For_iff_rationalConfiguration (n : ℕ) :
    Erdos213For n ↔ Erdos213Certificates.RationalConfiguration n := by
  simpa only [Erdos213For, Erdos213Certificates.Configuration, and_imp] using
    Erdos213Certificates.configuration_iff_rationalConfiguration n

/-- For the relevant cardinalities, a finite rational-arithmetic certificate is both
necessary and sufficient; no rationality of Cartesian coordinates is assumed. -/
theorem erdos213For_iff_quadraticCertificate {n : ℕ} (hn : 4 ≤ n) :
    Erdos213For n ↔ Nonempty (Erdos213Certificates.QuadraticCertificate n) := by
  simpa only [Erdos213For, Erdos213Certificates.Configuration, and_imp] using
    Erdos213Certificates.configuration_iff_quadraticCertificate hn

/-- The existence property is inherited by smaller cardinalities. -/
theorem Erdos213For.mono {m n : ℕ} (hn : Erdos213For n) (hmn : m ≤ n) : Erdos213For m := by
  have h : Erdos213Certificates.Configuration n := by
    simpa only [Erdos213For, Erdos213Certificates.Configuration, and_imp] using hn
  simpa only [Erdos213For, Erdos213Certificates.Configuration, and_imp] using h.mono hmn

/-- A kernel-checked seven-point example gives every cardinality at most seven. -/
theorem erdos213For_of_le_seven {n : ℕ} (hn : n ≤ 7) : Erdos213For n := by
  simpa only [Erdos213For, Erdos213Certificates.Configuration, and_imp] using
    Erdos213Certificates.configuration_of_le_seven hn

/-- Any obstruction to the full assertion must have at least eight points. -/
theorem not_all_iff_obstruction_ge_eight :
    (¬ ∀ n : ℕ, n ≥ 4 → Erdos213For n) ↔ ∃ n : ℕ, 8 ≤ n ∧ ¬ Erdos213For n := by
  constructor
  · intro h
    push Not at h
    obtain ⟨n, hn, hbad⟩ := h
    refine ⟨n, ?_, hbad⟩
    by_contra hlt
    exact hbad (erdos213For_of_le_seven (by omega))
  · rintro ⟨n, hn, hbad⟩ hall
    exact hbad (hall n (by omega))

/-- Disproving arbitrary cardinality is equivalent to an absolute bound on cardinality. -/
theorem not_all_iff_uniform_bound :
    (¬ ∀ n : ℕ, n ≥ 4 → Erdos213For n) ↔
      ∃ N : ℕ, ∀ n : ℕ, Erdos213For n → n ≤ N := by
  constructor
  · intro h
    obtain ⟨N, _, hN⟩ := not_all_iff_obstruction_ge_eight.mp h
    refine ⟨N, ?_⟩
    intro n hn
    by_contra hlarge
    exact hN (hn.mono (by omega))
  · rintro ⟨N, hN⟩ hall
    have hbound := hN (N + 4) (hall (N + 4) (by omega))
    omega

/--
Let $n \geq 4$. Are there $n$ points in $\mathbb{R}^2$, no three on a line and no four on a circle,
such that all pairwise distances are integers?
-/
theorem erdos_213 : ∀ n : ℕ, n ≥ 4 → Erdos213For n := by sorry

end Erdos213

theorem Erdos213.erdos_213.disproof : ¬ (type_of% @Erdos213.erdos_213) := sorry
