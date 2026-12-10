import FormalConjecturesUtil
import Submission.CubicLimit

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

/-- The support module uses the same finite maximum, definitionally. -/
theorem f_eq_maxSize (N r : ℕ) : f N r = B3.maxSize N r := rfl

/-- Monotonicity in the length of the ambient interval. -/
theorem f_monotone (r : ℕ) : Monotone (fun N ↦ f N r) := B3.maxSize_mono r

/-- The classical Bose–Chowla lower bound, including repeated summands. -/
theorem primePower_le_f_cube {q : ℕ} (hq : IsPrimePow q) : q ≤ f (q ^ 3) 3 :=
  B3.primePower_le_maxSize_cube hq

/-- An elementary counting upper bound; it does not give the conjectured constant. -/
theorem f_cube_le (N : ℕ) : f N 3 ^ 3 ≤ 18 * N := B3.maxSize_cube_le N

/-- The stronger exact reduced-mixed-sum bound, still short of the sharp constant. -/
theorem f_cube_add_le {N : ℕ} (hN : 1 ≤ N) :
    f N 3 ^ 3 + 2 * f N 3 + 4 ≤ 6 * N + f N 3 ^ 2 :=
  B3.maxSize_cube_add_le hN

/-- The established order of growth is weaker than the conjectured equivalence. -/
theorem f_isTheta_cuberoot :
    (fun N ↦ (f N 3 : ℝ)) =Θ[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) :=
  B3.maxSize_isTheta_cuberoot

/-- The requested asymptotic is equivalent to convergence of the cubic density.
This reformulates the target without asserting either side. -/
theorem f_equiv_iff_cubic_limit :
    ((fun N ↦ (f N 3 : ℝ)) ~[atTop]
      (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) ↔
      Tendsto (fun N ↦ (f N 3 : ℝ) ^ 3 / (N : ℝ)) atTop (nhds 1) :=
  B3.maxSize_equiv_iff_cubic_limit

/-- Conditional disproof criterion: a fixed cubic gain on unbounded intervals
would refute the claimed leading constant. No such gain is assumed elsewhere. -/
theorem not_equiv_of_cube_witnesses {C : ℝ} (hC : 1 < C)
    (hw : ∀ M : ℕ, ∃ N ≥ M, ∃ A : Finset ℕ,
      A ⊆ Icc 1 N ∧ B3.IsB3 A ∧ C * (N : ℝ) ≤ (A.card : ℝ) ^ 3) :
    ¬ ((fun N ↦ (f N 3 : ℝ)) ~[atTop]
      (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) :=
  B3.not_maxSize_equiv_cuberoot_of_cube_witnesses hC hw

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
