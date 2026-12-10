import FormalConjecturesUtil
import Submission.PrimeApproximation
import Submission.PairDifferenceUpper
import Submission.PairTransport

/-!
# Erdős Problem 241

*References:*
- [erdosproblems.com/30](https://www.erdosproblems.com/30)
- [erdosproblems.com/241](https://www.erdosproblems.com/241)
- [BoCh62] Bose, R. C. and Chowla, S., Theorems in the additive theory of numbers. Comment. Math.
  Helv. (1962/63), 141-147.
- [Gr01] Green, Ben, The number of squares and {$B_h[g]$} sets. Acta Arith. (2001), 365-390.
- [Gu04] Guy, Richard K., Unsolved problems in number theory. (2004), xviii+437.
- [Wh24] White, Ethan Patrick, An optimal $L^2$ autoconvolution inequality. Canad. Math. Bull.
  67 (2024), 108-121. [doi:10.4153/S0008439523000565](https://doi.org/10.4153/S0008439523000565)
-/

open Filter Finset
open scoped Asymptotics

namespace Erdos241

/--
Let $f(N)$ be the maximum size of $A\subseteq \{1,\ldots,N\}$ such that the sums $a+b+c$ with
$a,b,c\in A$ are all distinct (aside from the trivial coincidences).

Formalization note: this is generalized to allow for different $r$.
-/
noncomputable def f (N r : ℕ) : ℕ :=
  open scoped Classical in
  letI candidates := (Icc 1 N).powerset.filter (fun A ↦
    ∀ m₁ m₂ : Multiset ℕ,
      m₁.card = r → m₂.card = r →
      (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
      m₁.sum = m₂.sum → m₁ = m₂)
  candidates.sup card

/-- The sharp lower bound, proved using the Bose–Chowla construction and a
proved Tauberian prime-distribution theorem. -/
theorem sharp_cubic_lower :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (1 - ε) * (N : ℝ) ≤ (f N 3 : ℝ) ^ 3 :=
  Erdos241Research.sharpCubicLower

/-- The lower limiting constant is at least one; no sharp upper bound is used. -/
theorem one_le_liminf_ratio :
    1 ≤ liminf (fun N : ℕ ↦ (f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3)) atTop :=
  Erdos241Research.one_le_liminf_root_ratio

/-- A proved, non-sharp upper bound obtained from restricted pair-sum
matchings and localized additive energy. This does not establish the
conjectural cubic constant one. -/
theorem cubic_upper_four :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (f N 3 : ℝ) ^ 3 ≤ (4 + ε) * (N : ℝ) := by
  intro ε hε
  exact Erdos241Research.eventually_f_three_cubic_le_four_add hε

/-- Unconditional two-sided estimates, retaining the unresolved gap between
cubic constants one and four. -/
theorem cubic_bounds :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (1 - ε) * (N : ℝ) ≤ (f N 3 : ℝ) ^ 3 ∧
        (f N 3 : ℝ) ^ 3 ≤ (4 + ε) * (N : ℝ) := by
  intro ε hε
  exact (sharp_cubic_lower ε hε).and (cubic_upper_four ε hε)

/-- An unconditional reduction to the still-missing sharp upper bound. -/
theorem conjecture_iff_sharp_upper :
    ((fun N : ℕ ↦ (f N 3 : ℝ)) ~[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) ↔
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (f N 3 : ℝ) ^ 3 ≤ (1 + ε) * (N : ℝ)) :=
  Erdos241Research.three_asymptotic_iff_upper

/-- Equivalently, the remaining upper bound can be stated directly for every
admissible finite set, without a maximum, root, quotient, or limit. -/
theorem conjecture_iff_cardinality_bound :
    ((fun N : ℕ ↦ (f N 3 : ℝ)) ~[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) ↔
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ A : Finset ℕ,
      A ⊆ Icc 1 N → Erdos241Research.IsBh 3 A →
      (A.card : ℝ) ^ 3 ≤ (1 + ε) * (N : ℝ)) := by
  rw [conjecture_iff_sharp_upper]
  constructor
  · intro h ε hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (h ε hε)
    refine ⟨N₀, fun N hN A hAN hA ↦ ?_⟩
    have hcard : (A.card : ℝ) ≤ (f N 3 : ℝ) := by
      exact_mod_cast Erdos241Research.card_le_f hAN hA
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 3).trans (hN₀ N hN)
  · intro h ε hε
    obtain ⟨N₀, hN₀⟩ := h ε hε
    apply eventually_atTop.mpr
    refine ⟨N₀, fun N hN ↦ ?_⟩
    obtain ⟨A, hAN, hA, hcard⟩ := Erdos241Research.f_attained N 3
    change A.card = f N 3 at hcard
    simpa only [hcard] using hN₀ N hN A hAN hA

/-- A disproof requires a fixed positive excess along arbitrarily large
intervals, rather than only finitely many exceptions or a vanishing excess. -/
theorem not_conjecture_iff_large_counterexamples :
    (¬ ((fun N : ℕ ↦ (f N 3 : ℝ)) ~[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 3)))) ↔
    (∃ ε : ℝ, 0 < ε ∧ ∀ N₀ : ℕ, ∃ N ≥ N₀, ∃ A : Finset ℕ,
      A ⊆ Icc 1 N ∧ Erdos241Research.IsBh 3 A ∧
      (1 + ε) * (N : ℝ) < (A.card : ℝ) ^ 3) := by
  rw [conjecture_iff_cardinality_bound]
  push Not
  rfl

/--
Is it true that $f(N)\sim N^{1/3}$?

Originally asked to Erdős by Bose.

This is discussed in problem C11 of Guy's collection [Gu04].
-/
theorem erdos_241 :
    (fun N ↦ (f N 3 : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) := by
  sorry

/--
The conjecture that the size of the set $A\subseteq \{1,\ldots,N\}$ is asymptotically $N^{1/r}$.
-/
def BoseChowlaConjecture (r : ℕ) : Prop :=
  (fun N ↦ (f N r : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / r))

end Erdos241

theorem Erdos241.erdos_241.disproof : ¬ (type_of% @Erdos241.erdos_241) := sorry
