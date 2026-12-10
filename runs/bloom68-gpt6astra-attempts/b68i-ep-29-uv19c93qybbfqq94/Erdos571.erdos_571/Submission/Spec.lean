import FormalConjecturesUtil
import Submission.Density
import Submission.Upper.Construction
import Submission.Lower.LowerBound.Construction

/-!
# Erdős Problem 571

*References:*
- [erdosproblems.com/571](https://www.erdosproblems.com/571)
- [BuCo18] Bukh, Boris and Conlon, David, *Rational exponents in extremal graph theory*. J. Eur.
  Math. Soc. (JEMS) (2018), 1747-1757.
- [CJL21] Conlon, David and Janzer, Oliver and Lee, Joonkyung, *More on the extremal number of
  subdivisions*. Combinatorica (2021), 465-494.
- [CoJa22] Conlon, David and Janzer, Oliver, *Rational exponents near two*. Adv. Comb. (2022), Paper
  No. 9, 10.
- [Er78] Erdős, Paul, *Problems and results in combinatorial analysis and combinatorial number
  theory*. Proceedings of the Ninth Southeastern Conference on Combinatorics, Graph Theory, and
  Computing (Florida Atlantic Univ., Boca Raton, Fla., 1978) (1978), 29-40.
- [JJM20] Jiang, Tao and Jiang, Zilin and Ma, Jie, *Negligible obstructions and Turán exponents*.
  arXiv:2007.02975 (2020).
- [JMY22] Jiang, Tao and Ma, Jie and Yepremyan, Liana, *On Turán exponents of bipartite graphs*.
  Combin. Probab. Comput. (2022), 333-344.
- [JiQi20] Jiang, Tao and Qiu, Yu, *Turán numbers of bipartite subdivisions*. SIAM J. Discrete Math.
  (2020), 556-570.
- [JiQi23] Jiang, Tao and Qiu, Yu, *Many Turán exponents via subdivisions*. Combin. Probab. Comput.
  (2023), 134-150.
- [KKL21] Kang, Dong Yeap and Kim, Jaehoon and Liu, Hong, *On the rational Turán exponents
  conjecture*. J. Combin. Theory Ser. B (2021), 149-172.
-/

open Filter SimpleGraph

namespace Erdos571

/--
Show that for any rational $\alpha \in [1,2)$ there exists a bipartite graph $G$ such that $$\mathrm{ex}(n;G)\asymp n^{\alpha}.$$
-/
theorem erdos_571 :
    ∀ α : ℚ, 1 ≤ α → α < 2 →
      ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
        Asymptotics.IsTheta atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  intro α hα₁ hα₂
  obtain ⟨w, _, hw⟩ := Rooted.BalancedModel.exists_wordDensity_exponent α hα₁ hα₂
  have hwℝ : 2 - (Rooted.BalancedModel.wordDensity w : ℝ)⁻¹ = (α : ℝ) := by
    exact_mod_cast hw
  obtain ⟨t, ht, c, hc, N, hlow⟩ := Submission.Lower.ofWord_finGraph_lower w
  obtain ⟨C, hC, hupp⟩ := Upper.ofWord_finGraph_upper w t ht
  let M := Rooted.BalancedModel.ofWord w
  let F := M.graph.power t
  refine ⟨F.r + F.a, F.finGraph,
    F.finGraph_bipartite (M.graph.power_bipartite t M.admissible.bipartite), ?_⟩
  constructor
  · apply Asymptotics.isBigO_iff'.mpr
    refine ⟨C, hC, Filter.Eventually.of_forall fun n => ?_⟩
    simpa only [hwℝ, Real.norm_of_nonneg (Nat.cast_nonneg (extremalNumber n F.finGraph)),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (α : ℝ))] using hupp n
  · apply Asymptotics.isBigO_iff''.mpr
    refine ⟨c, hc, Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩⟩
    simpa only [hwℝ, Real.norm_of_nonneg (Nat.cast_nonneg (extremalNumber n F.finGraph)),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (α : ℝ))] using
      hlow t le_rfl n hn

end Erdos571

theorem Erdos571.erdos_571.disproof : ¬ (type_of% @Erdos571.erdos_571) := sorry
