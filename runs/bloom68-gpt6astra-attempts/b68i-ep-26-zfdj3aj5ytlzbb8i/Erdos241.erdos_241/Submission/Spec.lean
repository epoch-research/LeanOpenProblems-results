import FormalConjecturesUtil
import Submission.Bounds
import Submission.Tauberian
import Submission.MixedBounds
import Submission.PairDifferences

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

/-- The finite maximum used by the auxiliary bounds is the one in this specification. -/
theorem f_eq_intervalMax (N r : ℕ) : f N r = Basic.intervalMax N r := rfl

/-- The finite Bose–Chowla construction gives this lower bound for every prime power. -/
theorem primePower_le_f {q : ℕ} (hq : IsPrimePow q) : q ≤ f (q ^ 3 - 2) 3 :=
  Bounds.primePower_le_intervalMax hq

/-- Elementary counting of unordered triples, with repetitions. -/
theorem f_cube_le (N : ℕ) : f N 3 ^ 3 ≤ 18 * N :=
  Basic.intervalMax_cube_le N

/-- Counting the noncancelling mixed sums improves the cubic upper estimate. -/
theorem f_mixed_cubic_le {N : ℕ} (hN : 1 ≤ N) :
    f N 3 ^ 3 - f N 3 ^ 2 + 2 * f N 3 ≤ 6 * N - 4 :=
  MixedSums.intervalMax_cubic_le hN

/-- A subtraction-free version of the mixed-sum estimate, valid also at zero. -/
theorem f_mixed_cube_le (N : ℕ) : f N 3 ^ 3 ≤ 6 * N + f N 3 ^ 2 :=
  MixedSums.intervalMax_cube_le N

/-- An explicit cube-root upper bound; its leading constant is not sharp. -/
theorem f_le_six_rpow_add_one (N : ℕ) :
    (f N 3 : ℝ) ≤ (6 : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3) + 1 :=
  MixedBounds.intervalMax_le_const_mul_rpow_add_one N

/-- The normalized limsup is at most the elementary mixed-sum constant. -/
theorem limsup_f_ratio_le :
    limsup (fun N : ℕ ↦ (f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3)) atTop ≤
      (6 : ℝ) ^ ((1 : ℝ) / 3) :=
  MixedBounds.limsup_ratio_le

/-- The sharp lower constant is attained along an unbounded sequence of endpoints. -/
theorem exists_ge_rpow_le_f (M : ℕ) :
    ∃ N : ℕ, M ≤ N ∧ (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (f N 3 : ℝ) :=
  Bounds.exists_ge_rpow_le_intervalMax M

/-- Powers of two give an unconditional uniform lower constant of one half. -/
theorem half_rpow_le_f {N : ℕ} (hN : 8 ≤ N) :
    (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (f N 3 : ℝ) :=
  Bounds.half_rpow_le_intervalMax hN

/-- A reduction to the two sharp eventual estimates; both remain explicit hypotheses. -/
theorem f_isEquivalent_of_eventual_bounds
    (hLower : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (1 - ε) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (f N 3 : ℝ))
    (hUpper : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (f N 3 : ℝ) ≤ (1 + ε) * (N : ℝ) ^ ((1 : ℝ) / 3)) :
    (fun N ↦ (f N 3 : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) :=
  Bounds.intervalMax_isEquivalent_of_eventual_lower_upper hLower hUpper

/-- The sharp lower asymptotic follows unconditionally from the finite-field
construction and the prime-power density theorem. -/
theorem eventual_lower_bound_f (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (1 - ε) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (f N 3 : ℝ) :=
  Tauberian.eventual_lower_bound ε hε

/-- Only the sharp upper estimate is needed after the unconditional lower estimate. -/
theorem f_isEquivalent_iff_eventual_upper :
    ((fun N ↦ (f N 3 : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        (f N 3 : ℝ) ≤ (1 + ε) * (N : ℝ) ^ ((1 : ℝ) / 3) := by
  constructor
  · intro h ε hε
    exact ((Bounds.intervalMax_isEquivalent_iff_eventually_bounds.mp h) ε hε).mono
      fun _ hN ↦ hN.2
  · intro hUpper
    exact f_isEquivalent_of_eventual_bounds eventual_lower_bound_f hUpper

/-- A disproof requires a fixed positive relative gain at arbitrarily large endpoints,
not merely an additive improvement or a finite exceptional example. -/
theorem f_not_isEquivalent_iff :
    (¬ ((fun N ↦ (f N 3 : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3)))) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧
        (1 + ε) * (N : ℝ) ^ ((1 : ℝ) / 3) < (f N 3 : ℝ) := by
  rw [f_isEquivalent_iff_eventual_upper]
  simp only [Filter.eventually_atTop]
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
