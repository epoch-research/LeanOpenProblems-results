import FormalConjecturesUtil
import Submission.Cascade

/-!
# Erdős Problem 1206

*References:*
- [erdosproblems.com/1206](https://www.erdosproblems.com/1206)
- [Er80] Erdős, Paul, *A survey of problems in combinatorial number theory*. Ann. Discrete Math.
  (1980), 89-115.
- [GGK26] M. Garaev, F. Garayev, and S. Konyagin, *On Sidon sets with squares, cubes, and quartics
  in short intervals*. arXiv:2602.08807 (2026).
- [GaKo24] Gabdullin, M. R. and Konyagin, S. V., *Trigonometric polynomials with frequencies in the
  set of cubes*. Math. Notes (2024), 336--340.
-/

namespace Erdos1206

/--
Does $\{1,2^3,\ldots,N^3\}$ contain a Sidon set of size $\gg N$?
-/
theorem erdos_1206.parts.i : 
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in Filter.atTop, ∃ S : Finset ℕ,
      S ⊆ (Finset.Icc 1 N).image (fun n => n ^ 3) ∧
      IsSidon (S : Set ℕ) ∧ c * (N : ℝ) ≤ (S.card : ℝ) := by
  sorry

end Erdos1206

theorem Erdos1206.erdos_1206.parts.i.disproof : ¬ (type_of% @Erdos1206.erdos_1206.parts.i) := sorry
