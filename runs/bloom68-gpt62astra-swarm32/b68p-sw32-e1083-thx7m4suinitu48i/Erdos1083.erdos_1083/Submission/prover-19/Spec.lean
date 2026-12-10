import FormalConjecturesUtil
import Submission.Proof.Work.JointBare19
import Submission.Proof.Work.WittBare5
import Submission.Proof.Work3.NegField3
import Submission.Proof.Work.PositiveField11

/-!
# Erdős Problem 1083

*References:*
- [erdosproblems.com/1083](https://www.erdosproblems.com/1083)
- [APST04] Aronov, Boris and Pach, János and Sharir, Micha and Tardos, Gábor, *Distinct distances in
  three and higher dimensions*. Combin. Probab. Comput. (2004), 283--293.
- [CEGSW90] Clarkson, Kenneth L. and Edelsbrunner, Herbert and Guibas, Leonidas J. and Sharir, Micha
  and Welzl, Emo, *Combinatorial complexity bounds for arrangements of curves and spheres*. Discrete
  Comput. Geom. (1990), 99--160.
- [Er46b] Erdős, P., *On sets of distances of {$n$} points*. Amer. Math. Monthly (1946), 248--250.
- [SoVu08] Solymosi, József and Vu, Van H., *Near optimal bounds for the {E}rdős distinct distances
  problem in high dimensions*. Combinatorica (2008), 113--125.
-/

open Filter
open scoped EuclideanGeometry

namespace Erdos1083

/--
Let $d\geq 3$, and let $f_d(n)$ be the minimal $m$ such that every set of $n$ points in $\mathbb{R}^d$ determines at least $m$ distinct distances. Estimate $f_d(n)$ - in particular, is it true that $$f_d(n)=n^{\frac{2}{d}-o(1)}?$$
-/
theorem erdos_1083 : 
    ∀ d : ℕ, 3 ≤ d → ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop,
        (minimalDistinctDistances (ℝ^d) n : ℝ) = (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - o n) := by
  exact PolarJoint19.conjecture_of_three_branches WittBare5.branch NegField3.neg
    PositiveField11.positiveSplit

end Erdos1083

theorem Erdos1083.erdos_1083.disproof : ¬ (type_of% @Erdos1083.erdos_1083) := sorry
