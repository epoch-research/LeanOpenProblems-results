import FormalConjecturesUtil
import Submission.Certificates
import Submission.HyperbolaExtraction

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

/-- The explicit seven-point certificate proves all smaller finite cases. -/
theorem erdos213For_of_le_seven {n : ℕ} (hn : n ≤ 7) : Erdos213For n :=
  Erdos213Certificates.exists_points_of_le_seven n hn

/-- Deleting points preserves all the required geometric and arithmetic properties. -/
theorem Erdos213For.mono {m n : ℕ} (h : Erdos213For m) (hnm : n ≤ m) :
    Erdos213For n :=
  Erdos213Certificates.exists_points_of_le hnm h

/-- Clearing the finitely many distance denominators preserves the exact required geometry. -/
theorem erdos213For_iff_rational (n : ℕ) : Erdos213For n ↔
    ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      (S.Pairwise fun a b => dist a b ∈ Set.range (Rat.cast : ℚ → ℝ)) :=
  (Erdos213Rational.exists_rational_iff_exists_integer n).symm

/-- A nonsquare-characteristic hyperbola certificate gives a configuration of the same size. -/
theorem erdos213For_of_hyperbola {n : ℕ} {N : ℚ}
    {t : Fin n → ℚ} {w : Fin n → Fin n → ℚ}
    (h : Erdos213Hyperbola.Certificate N t w) : Erdos213For n :=
  (erdos213For_iff_rational n).mpr h.exists_configuration

/-- At any positive characteristic, a sufficiently long square-product tuple suffices.
This is a conditional construction, not an assertion that such tuples exist. -/
theorem erdos213For_of_square_products {m n : ℕ} {N : ℚ} {t : Fin m → ℚ}
    (hcard : 2 * n + 1 ≤ m) (hN : 0 < N)
    (ht : ∀ i, 0 < t i) (hinj : Function.Injective t)
    (hsq : ∀ i j, i ≠ j → IsSquare ((t i * t j) ^ 2 + N)) : Erdos213For n :=
  Erdos213HyperbolaExtraction.exists_integer_configuration_of_squares hcard hN ht hinj hsq

/-- An explicit sufficient arithmetic existence problem for the universal assertion.
The arithmetic existence hypothesis is not established here. -/
theorem forall_erdos213For_of_square_products
    (h : ∀ m : ℕ, ∃ N : ℚ, ∃ t : Fin m → ℚ,
      0 < N ∧ (∀ i, 0 < t i) ∧ Function.Injective t ∧
        (∀ i j, i ≠ j → IsSquare ((t i * t j) ^ 2 + N))) :
    ∀ n : ℕ, n ≥ 4 → Erdos213For n := by
  intro n _
  obtain ⟨N, t, hN, ht, hinj, hsq⟩ := h (2 * n + 1)
  exact erdos213For_of_square_products le_rfl hN ht hinj hsq

/-- It suffices to construct configurations of unbounded cardinality. -/
theorem forall_erdos213For_iff_unbounded :
    (∀ n : ℕ, n ≥ 4 → Erdos213For n) ↔
      (∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ Erdos213For m) := by
  constructor
  · intro h N
    exact ⟨max N 4, le_max_left _ _, h _ (le_max_right _ _)⟩
  · intro h n _
    obtain ⟨m, hnm, hm⟩ := h n
    exact hm.mono hnm

/-- Any counterexample to the universal assertion must have at least eight points. -/
theorem not_forall_iff_exists_ge_eight :
    ¬ (∀ n : ℕ, n ≥ 4 → Erdos213For n) ↔
      ∃ n : ℕ, 8 ≤ n ∧ ¬ Erdos213For n := by
  classical
  constructor
  · intro h
    push Not at h
    obtain ⟨n, _, hn⟩ := h
    refine ⟨n, ?_, hn⟩
    by_contra hsmall
    exact hn (erdos213For_of_le_seven (by omega))
  · rintro ⟨n, hn, hnot⟩ h
    exact hnot (h n (by omega))

/-- Negating the conjecture is equivalent to an absolute bound on possible cardinalities. -/
theorem not_forall_iff_bounded :
    ¬ (∀ n : ℕ, n ≥ 4 → Erdos213For n) ↔
      ∃ N : ℕ, ∀ n : ℕ, Erdos213For n → n ≤ N := by
  constructor
  · intro h
    obtain ⟨n, hn, hnot⟩ := not_forall_iff_exists_ge_eight.mp h
    refine ⟨n - 1, fun m hm => ?_⟩
    by_contra hlarge
    exact hnot (hm.mono (by omega))
  · rintro ⟨N, hN⟩ h
    have := hN (N + 4) (h (N + 4) (by omega))
    omega

/--
Let $n \geq 4$. Are there $n$ points in $\mathbb{R}^2$, no three on a line and no four on a circle,
such that all pairwise distances are integers?
-/
theorem erdos_213 : ∀ n : ℕ, n ≥ 4 → Erdos213For n := by sorry

end Erdos213

theorem Erdos213.erdos_213.disproof : ¬ (type_of% @Erdos213.erdos_213) := sorry
