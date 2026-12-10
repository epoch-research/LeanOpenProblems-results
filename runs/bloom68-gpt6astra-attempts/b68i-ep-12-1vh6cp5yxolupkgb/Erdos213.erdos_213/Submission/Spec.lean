import FormalConjecturesUtil
import Submission.KnownFinite
import Submission.Parity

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

/-- The existence property is inherited by smaller cardinalities. -/
theorem erdos213For_mono {m n : ℕ} (hmn : m ≤ n) (hn : Erdos213For n) :
    Erdos213For m := by
  obtain ⟨S, hfinite, hcard, hline, hcircle, hdist⟩ := hn
  obtain ⟨T, hTS, hTcard⟩ := Set.exists_subset_card_eq (hcard ▸ hmn)
  exact ⟨T, hfinite.subset hTS, hTcard, Set.Triplewise.mono hTS hline,
    fun Q hQ => hcircle Q ⟨hQ.1.trans hTS, hQ.2⟩, Set.Pairwise.mono hTS hdist⟩

/-- Verified finite cases, obtained from an explicit integral heptagon. -/
theorem erdos213For_le_seven (n : ℕ) (hn : n ≤ 7) : Erdos213For n :=
  KnownFinite.certified_up_to_seven n hn

/-- The certified heptagon rules out counterexamples below eight. -/
theorem counterexample_ge_eight {n : ℕ} (hn : ¬ Erdos213For n) : 8 ≤ n := by
  by_contra h
  exact hn (erdos213For_le_seven n (by omega))

/-- A disproof is equivalent to a uniform bound on all admissible finite cardinalities. -/
theorem not_all_iff_uniform_bound :
    (¬ ∀ n : ℕ, n ≥ 4 → Erdos213For n) ↔
      ∃ N : ℕ, ∀ n : ℕ, Erdos213For n → n ≤ N := by
  classical
  constructor
  · intro h
    push Not at h
    obtain ⟨n, _, hn⟩ := h
    refine ⟨n, fun m hm => ?_⟩
    by_contra hmn
    exact hn (erdos213For_mono (by omega) hm)
  · rintro ⟨N, hN⟩ h
    have hlarge := hN (N + 4) (h (N + 4) (by omega))
    omega

/--
Let $n \geq 4$. Are there $n$ points in $\mathbb{R}^2$, no three on a line and no four on a circle,
such that all pairwise distances are integers?
-/
theorem erdos_213 : ∀ n : ℕ, n ≥ 4 → Erdos213For n := by sorry

end Erdos213

theorem Erdos213.erdos_213.disproof : ¬ (type_of% @Erdos213.erdos_213) := sorry
