import FormalConjecturesUtil
import Submission.Bounds
import Submission.RationalSteps
import Submission.StartingEdge
import Submission.UpperBridge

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
  intro α hα₀ hα₁
  have base : E571.Realized 0 :=
    ⟨E571.startingEdge, by simp, by simp, by simp, E571.startingEdge_upper⟩
  have hr := E571.rational_steps E571.Realized base E571.realized_step (α - 1)
    (by linarith) (by linarith)
  obtain ⟨P, ha, hae, hratio, hup⟩ := hr
  obtain ⟨p, hp, hlo⟩ := P.power_lower ha hae
  let H := P.power p
  have hu := H.extremal_upper (hup p hp)
  have hu_exp : 1 + ((α - 1 : ℚ) : ℝ) = (α : ℝ) := by push_cast; ring
  have hl_exp : 2 - (Fintype.card P.F : ℝ) / Fintype.card P.E = (α : ℝ) := by
    linarith only [hu_exp, hratio]
  rw [hu_exp] at hu
  rw [hl_exp] at hlo
  let G := H.graph
  let q := Fintype.card H.V
  refine ⟨q, G.overFin rfl, Colorable.of_hom (G.overFinIso rfl).symm.toHom H.bipartite, ?_⟩
  have hcongr (n : ℕ) : extremalNumber n (G.overFin rfl) = extremalNumber n G :=
    (extremalNumber_congr_right (G.overFinIso rfl)).symm
  simpa only [hcongr] using (show Asymptotics.IsTheta atTop
    (fun n : ℕ => (extremalNumber n G : ℝ)) (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) from ⟨hu, hlo⟩)

end Erdos571

theorem Erdos571.erdos_571.disproof : ¬ (type_of% @Erdos571.erdos_571) := sorry
