import FormalConjecturesUtil
import Submission.RootedUpper
import Submission.AlgebraicLower.LowerBound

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
  classical
  intro α hα1 hα2
  obtain ⟨F, he, _, _, hupper⟩ :=
    RootedGraph.Witness.exists_rational_upper (α - 1) (by linarith) (by linarith)
  obtain ⟨t, ht, hlower⟩ := F.exists_power_lower_bound
  have hu := hupper t ht
  have hα : 1 + ((α - 1 : ℚ) : ℝ) = (α : ℝ) := by push_cast; ring
  rw [he, hα] at hu
  have heR : 1 - (F.a : ℝ) / F.b = (α : ℝ) - 1 := by
    change 1 - (F.a : ℚ) / F.b = α - 1 at he
    have hh := congrArg (fun q : ℚ => (q : ℝ)) he
    simpa only [Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_natCast] using hh
  have hα' : 2 - (F.a : ℝ) / F.b = (α : ℝ) := by linarith
  rw [hα'] at hlower
  let H := (F.power t).graph
  have htheta : Asymptotics.IsTheta atTop
      (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := ⟨hu, hlower⟩
  let e := Fintype.equivFin (F.frame.PowerVertex t)
  let G := H.map e
  let ei : H ≃g G := SimpleGraph.Iso.map e H
  refine ⟨Fintype.card (F.frame.PowerVertex t), G, ?_, ?_⟩
  · exact ⟨(F.power t).coloring.comp ei.symm.toHom⟩
  · have hex (n : ℕ) : extremalNumber n G = extremalNumber n H :=
      (extremalNumber_congr_right (n := n) ei).symm
    simpa only [hex] using htheta

end Erdos571

theorem Erdos571.erdos_571.disproof : ¬ (type_of% @Erdos571.erdos_571) := sorry
