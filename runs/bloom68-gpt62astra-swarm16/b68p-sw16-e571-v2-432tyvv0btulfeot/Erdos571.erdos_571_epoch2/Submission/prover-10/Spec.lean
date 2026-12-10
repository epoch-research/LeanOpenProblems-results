import FormalConjecturesUtil
import Submission.RationalDescent
import Submission.BlockFamily
import Submission.StepProperties
import Submission.StepUpper
import Submission.BlockLower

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
  have family {x : ℚ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) : RealizableUpper x := by
    refine negativeCF_induction RealizableUpper realizableUpper_zero ?_ hx₀ hx₁
    intro s hs y hy₀ hy₁ ih
    cases s with
    | zero => omega
    | succ k =>
      rw [Nat.cast_succ, show (k : ℚ) + 1 + 1 = k + 2 by ring]
      apply ih.step k
      intro X Y _ _ R hedge hconn hu
      refine ⟨Step.connected_of_edge R k hedge, Step.bipartite R k, ?_⟩
      simpa [PowerUpper] using
        Step.upper R k hconn (x := (y : ℝ)) (by exact_mod_cast hy₀) (by exact_mod_cast hy₁) hu
  intro α hα₀ hα₁
  obtain ⟨A,B,C,_,_,_,hB,_,hBC,hx,graphs⟩ := family (x := α-1) (by linarith) (by linarith)
  obtain ⟨Q,hQ⟩ := LBGraph.lower_bound A B C hBC
  obtain ⟨X,Y,_,_,R,_,hconn,⟨b⟩,hub⟩ := graphs (Q+1) (by omega)
  have hlb := hQ (p := Q+1) (by omega) (incidenceGraph R) hconn b
  have hα : (α : ℝ) = 2 - (Fintype.card B : ℝ) / Fintype.card C := by
    have hq : α = 2 - (Fintype.card B : ℚ) / Fintype.card C := by linarith
    rw [hq]
    push_cast
    rfl
  let e := Iso.map (Fintype.equivFin (X ⊕ Y)) (incidenceGraph R)
  refine ⟨_,_,Colorable.of_hom e.symm.toHom (incidenceGraph.bipartite R), ?_, ?_⟩
  · simpa only [PowerUpper, extremalNumber_congr_right e, Rat.cast_sub, Rat.cast_one,
      show 1 + ((α : ℝ) - 1) = (α : ℝ) by ring] using hub
  · simpa only [← hα, extremalNumber_congr_right e] using hlb

end Erdos571

theorem Erdos571.erdos_571.disproof : ¬ (type_of% @Erdos571.erdos_571) := sorry
