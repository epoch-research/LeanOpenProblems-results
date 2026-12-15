import FormalConjecturesUtil
import Submission.RootedGraph
import Submission.BukhConlon
import Submission.PsiKUpper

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

private lemma extremalNumber_eq_of_copy {V₁ V₂ : Type*}
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (c₁₂ : Copy H₁ H₂) (c₂₁ : Copy H₂ H₁) (n : ℕ) :
    extremalNumber n H₁ = extremalNumber n H₂ :=
  le_antisymm
    (by
      conv_lhs => rw [← Fintype.card_fin n]
      rw [SimpleGraph.extremalNumber_le_iff]
      intro H _ hfree
      have hle := SimpleGraph.card_edgeFinset_le_extremalNumber (H := H₂) (fun ⟨c⟩ => hfree ⟨c.comp c₁₂⟩)
      simpa [Fintype.card_fin] using hle)
    (by
      conv_lhs => rw [← Fintype.card_fin n]
      rw [SimpleGraph.extremalNumber_le_iff]
      intro H _ hfree
      have hle := SimpleGraph.card_edgeFinset_le_extremalNumber (H := H₁) (fun ⟨c⟩ => hfree ⟨c.comp c₂₁⟩)
      simpa [Fintype.card_fin] using hle)

/--
Show that for any rational $\alpha \in [1,2)$ there exists a bipartite graph $G$ such that $$\mathrm{ex}(n;G)\asymp n^{\alpha}.$$
-/
theorem erdos_571 :
    ∀ α : ℚ, 1 ≤ α → α < 2 →
      ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
        Asymptotics.IsTheta atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  intro α hα1 hα2
  -- Write `2 - α = a / b` with `0 < a ≤ b`.
  let r : ℚ := 2 - α
  have hr_pos : 0 < r := sub_pos.mpr hα2
  have hr_le : r ≤ 1 := by dsimp only [r]; linarith
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
  have hden_pos : 0 < r.den := r.den_pos
  let a : ℕ := r.num.toNat
  let b : ℕ := r.den
  have ha_cast : (a : ℤ) = r.num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
  have ha : 0 < a := by omega
  have hab : a ≤ b := by
    have h1 : (r.num : ℚ) ≤ (r.den : ℚ) := by
      have hden_q : (0 : ℚ) < (r.den : ℚ) := Nat.cast_pos.mpr hden_pos
      have hdiv : (r.num : ℚ) / (r.den : ℚ) ≤ 1 := by
        rw [Rat.num_div_den]; exact hr_le
      exact (div_le_one hden_q).mp hdiv
    have h2 : r.num ≤ (r.den : ℤ) := by exact_mod_cast h1
    omega
  have hα_eq : (α : ℝ) = 2 - (a : ℝ) / (b : ℝ) := by
    have hrR : (r : ℝ) = (a : ℝ) / (b : ℝ) := by
      have hq : r = (a : ℚ) / (b : ℚ) := by
        calc r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
          _ = (a : ℚ) / (b : ℚ) := by
              congr 1
              exact_mod_cast ha_cast.symm
      rw [hq]; push_cast; rfl
    have hsub : (r : ℝ) = 2 - (α : ℝ) := by
      dsimp only [r]; push_cast; rfl
    linarith
  -- Construct the balanced rooted bipartite graph `F` of density `b / a`.
  let F := rootedForRat a b ha hab
  obtain ⟨hbal, hden, hrat⟩ := rootedForRat_props a b ha hab
  -- Bukh–Conlon lower bound yields `t ≥ 1` and `ex(n, F.blowup t) = Ω(n ^ (2 - a / b))`.
  obtain ⟨t, ht, c, hc_pos, n₀, hlow⟩ := bukh_conlon_lower_bound F hbal hden
  -- Universal upper bound yields `ex(n, F.blowup t) = O(n ^ (2 - a / b))`.
  obtain ⟨C, hC_pos, hupp⟩ := rootedForRat_upper a b ha hab t ht
  -- Density equality `F.nonroots.card / F.edgeCount = a / b`.
  have hdens_eq : (F.nonroots.card : ℝ) / (F.edgeCount : ℝ) = (a : ℝ) / (b : ℝ) := by
    have hbF_pos : (0 : ℝ) < (F.edgeCount : ℝ) := Nat.cast_pos.mpr F.edgeCount_pos
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_eq_div_iff hbF_pos.ne' hb_pos.ne']
    have hratR : (F.edgeCount : ℝ) * (a : ℝ) = (F.nonroots.card : ℝ) * (b : ℝ) := by
      exact_mod_cast hrat
    linarith
  -- Transport `F.blowup t` to `Fin q`.
  let e : RootedBipartiteGraph.BlowupVert F t ≃ Fin (Fintype.card (RootedBipartiteGraph.BlowupVert F t)) :=
    Fintype.equivFin _
  let q : ℕ := Fintype.card (RootedBipartiteGraph.BlowupVert F t)
  let G : SimpleGraph (Fin q) := SimpleGraph.comap e.symm (F.blowup t)
  have hG_bip : G.IsBipartite := by
    obtain ⟨col⟩ := F.blowup_isBipartite t ht
    refine ⟨SimpleGraph.Coloring.mk (fun v => col (e.symm v)) ?_⟩
    intro u v huv
    exact col.valid huv
  have hcopy1 : Copy G (F.blowup t) :=
    ⟨⟨e.symm, fun {_ _} h => h⟩, e.symm.injective⟩
  have hcopy2 : Copy (F.blowup t) G :=
    ⟨⟨e, fun {u v} h => by
      change (F.blowup t).Adj (e.symm (e u)) (e.symm (e v))
      simpa using h⟩, e.injective⟩
  have hex_eq : ∀ n : ℕ, extremalNumber n G = extremalNumber n (F.blowup t) :=
    extremalNumber_eq_of_copy hcopy1 hcopy2
  refine ⟨q, G, hG_bip, ?_, ?_⟩
  · -- Big-O upper bound: `ex(n, G) = O(n ^ α)`.
    rw [Asymptotics.isBigO_iff]
    refine ⟨C, Filter.Eventually.of_forall fun n => ?_⟩
    rw [hex_eq n, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), hα_eq]
    exact hupp n
  · -- Big-Omega lower bound: `n ^ α = O(ex(n, G))`.
    rw [Asymptotics.isBigO_iff]
    refine ⟨c⁻¹, Filter.eventually_atTop.mpr ⟨n₀, fun n hn => ?_⟩⟩
    rw [hex_eq n, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      Real.norm_of_nonneg (Nat.cast_nonneg _), hα_eq, ← hdens_eq]
    have hlow_n := hlow n hn
    have hmul := mul_le_mul_of_nonneg_left hlow_n (inv_nonneg.mpr hc_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at hmul

end Erdos571

theorem Erdos571.erdos_571.disproof : ¬ (type_of% @Erdos571.erdos_571) := sorry
