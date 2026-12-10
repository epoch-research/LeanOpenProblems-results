import FormalConjecturesUtil
import Submission.Parts.Spectrum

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
  intro α h₁ h₂
  let r := α - 1
  let p := r.num.toNat
  let q := r.den
  have hr₀ : 0 ≤ r := sub_nonneg.mpr h₁
  have hr₁ : r < 1 := by dsimp [r]; linarith
  have hp : (p : ℤ) = r.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr₀)
  have hfrac : (r : ℝ) = (p : ℝ)/q := by
    rw [Rat.cast_def]; congr 1; exact_mod_cast hp.symm
  have hq : 0 < (q : ℝ) := by exact_mod_cast r.den_pos
  have hpq : p < q := by
    have hh : (p : ℝ)/q < 1 := by rw [← hfrac]; exact_mod_cast hr₁
    exact_mod_cast (div_lt_one hq).mp hh
  obtain ⟨P,t,h⟩ := ET.spectrum p q hpq
  have hexp : 1 + (p : ℝ)/q = (α : ℝ) := by rw [← hfrac]; simp [r]
  rw [hexp] at h
  have hbi : (P.graph t).IsBipartite := by
    let color (v : P.PV t) : Fin 2 := ⟨(P.col (P.orig v)).toNat, Bool.toNat_lt _⟩
    refine ⟨Coloring.mk color ?_⟩
    intro u v huv
    rcases huv.2 with ⟨i,e,rfl,rfl⟩ | ⟨i,e,rfl,rfl⟩ <;> simp [color,P.ec]
  let e := Fintype.equivFin (P.PV t)
  let G := (P.graph t).map e
  let iso : (P.graph t) ≃g G := Iso.map e (P.graph t)
  refine ⟨_, G, Colorable.of_hom iso.symm.toHom hbi, ?_⟩
  simpa only [extremalNumber_congr_right iso] using h

end Erdos571

theorem Erdos571.erdos_571.disproof : ¬ (type_of% @Erdos571.erdos_571) := sorry
