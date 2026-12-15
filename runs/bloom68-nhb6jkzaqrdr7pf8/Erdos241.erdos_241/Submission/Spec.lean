import FormalConjecturesUtil
import Submission.BoseChowla
import Submission.Bounds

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

lemma f_eq_maxBSetCard (N r : ℕ) : f N r = maxBSetCard N r := rfl

theorem bose_chowla_le_f {p N : ℕ} (hp : p.Prime) (hN : p ^ 3 - 1 ≤ N) :
    p ≤ f N 3 :=
  bose_chowla_le_maxBSetCard hp hN

theorem choose_three_add_f_le (N : ℕ) :
    (f N 3).choose 3 + f N 3 ≤ N :=
  choose_three_add_maxBSetCard_le N

theorem four_mul_choose_four_add_f_mul_choose_two_le (N : ℕ) :
    4 * (f N 3).choose 4 + f N 3 * (f N 3).choose 2 ≤ f N 3 * (N - 1) :=
  four_mul_choose_four_add_maxBSetCard_mul_choose_two_le N

theorem weighted_four_mul_choose_four_add_four_f_le (N : ℕ) :
    let k := f N 3
    (4 * (N - 1) + 4) * k.choose 4 + k * k.choose 2 * (N - 1) ≤
      k * (N - 1) * (N - 1) :=
  weighted_four_mul_choose_four_add_four_maxBSetCard_le N

theorem four_mul_f_sub_two_choose_four_le (N : ℕ) :
    let k := f N 3
    (4 * k - 2) * k.choose 4 + k * (k - 1) * k.choose 2 ≤
      k * (k - 1) * (N - 1) :=
  four_mul_maxBSetCard_sub_two_choose_four_le N

theorem f_mul_choose_three_add_choose_four_le (N : ℕ) :
    f N 3 * (f N 3).choose 3 + (f N 3).choose 4 + f N 3 * f N 3 ≤ f N 3 * N :=
  maxBSetCard_mul_choose_three_add_choose_four_le N

theorem f_mul_choose_three_add_choose_four_add_choose_three_le (N : ℕ) :
    f N 3 * (f N 3).choose 3 + (f N 3).choose 4 + (f N 3).choose 3 + f N 3 * f N 3 ≤
      f N 3 * N :=
  maxBSetCard_mul_choose_three_add_choose_four_add_choose_three_le N

theorem f_split_choose_four_le (N r : ℕ) (hr : r ≤ f N 3) :
    let k := f N 3
    let m := max r (k - r)
    k.choose 4 + m * k.choose 3 + m * k ≤
      r.choose 4 + (k - r).choose 4 + m * N :=
  maxBSetCard_split_choose_four_le N r hr

theorem f_half_split_choose_four_le (N : ℕ) :
    let k := f N 3
    let r := k / 2
    let m := k - r
    k.choose 4 + m * k.choose 3 + m * k ≤
      r.choose 4 + m.choose 4 + m * N :=
  maxBSetCard_half_split_choose_four_le N

theorem f_asym_split_choose_four_le (N r : ℕ) (hr : r ≤ f N 3) :
    let k := f N 3
    let m := k - r
    k.choose 4 + (m + 1) * k.choose 3 + m * k ≤
      2 * r.choose 4 + 2 * r.choose 3 + m * N :=
  maxBSetCard_asym_split_choose_four_le N r hr

theorem f_cubic_le (N : ℕ) :
    f N 3 * (f N 3 - 1) * (f N 3 - 2) + 6 * f N 3 ≤ 6 * N :=
  maxBSetCard_cubic_le N

theorem two_mul_f_sub_one_cubic_le (N : ℕ) :
    let k := f N 3
    (2 * k - 1) * (k - 2) * (k - 3) + 6 * k * (k - 1) ≤ 12 * (N - 1) :=
  two_mul_maxBSetCard_sub_one_cubic_le N

theorem five_mul_f_cubic_le (N : ℕ) :
    5 * (f N 3 - 1) * (f N 3 - 2) * (f N 3 - 3) +
      12 * (f N 3 - 1) * (f N 3 - 2) +
      24 * f N 3 ≤ 24 * N :=
  five_mul_maxBSetCard_cubic_le N

theorem twenty_three_mul_f_cubic_le (N : ℕ) :
    7 * (f N 3 - 2) * (f N 3 - 2) * (f N 3 - 3) +
      16 * f N 3 * (f N 3 - 1) * (f N 3 - 2) +
      96 * f N 3 ≤ 96 * N :=
  twenty_three_mul_maxBSetCard_cubic_le N

theorem thousand_four_hundred_sixty_three_mul_f_cubic_le (N : ℕ) :
    463 * (f N 3 - 2) * (f N 3 - 3) * (f N 3 - 3) +
      1000 * f N 3 * (f N 3 - 1) * (f N 3 - 2) +
      6000 * f N 3 ≤ 6000 * N :=
  thousand_four_hundred_sixty_three_mul_maxBSetCard_cubic_le N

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
