import FormalConjecturesUtil
import Submission.AlphaOne
import Submission.LowerBound
import Submission.UpperBound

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

/-- Combines the Bukh–Conlon algebraic lower bound (`exists_blowup_extremalNumber_lower_bound`)
with the upper bound (`extremalNumber_upper_bound_of_hasExponentUpperBound`) for a balanced
rooted bipartite graph `F` to produce a finite bipartite graph `F.blowupFin t` with
`ex(n; F.blowupFin t) = Θ(n ^ α)`. -/
lemma exists_isBipartite_isTheta_of_rooted {r a : ℕ} (F : RootedBipartiteGraph r a)
    {α : ℚ} (hBal : F.IsBalanced) (ha : 0 < a) (hb : 0 < F.numEdges)
    (ha_le : a ≤ F.numEdges + F.numEdges)
    (hα : (α : ℝ) = (2 : ℝ) - (a : ℝ) / (F.numEdges : ℝ))
    (hUpper : ∀ t : ℕ, 0 < t →
      F.HasExponentUpperBound t ((2 : ℝ) - (a : ℝ) / (F.numEdges : ℝ))) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  rcases F.exists_blowup_extremalNumber_lower_bound hBal ha hb ha_le with
    ⟨t, c₁, N₀, ht_pos, hc₁_pos, hlower⟩
  rcases F.extremalNumber_upper_bound_of_hasExponentUpperBound (hUpper t ht_pos) with
    ⟨C', hC'_pos, hupper⟩
  refine ⟨r + t * a, F.blowupFin t, F.blowupFin_isBipartite t, ?_⟩
  rw [hα]
  set β : ℝ := (2 : ℝ) - (a : ℝ) / (F.numEdges : ℝ)
  refine ⟨?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨C', Filter.Eventually.of_forall fun n => ?_⟩
    rw [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) β)]
    exact hupper n
  · rw [Asymptotics.isBigO_iff]
    refine ⟨c₁⁻¹, ?_⟩
    rw [Filter.eventually_atTop]
    refine ⟨N₀, fun n hn => ?_⟩
    rw [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) β)]
    have h1 := hlower n hn
    calc (n : ℝ) ^ β
      _ = c₁⁻¹ * (c₁ * (n : ℝ) ^ β) := by
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hc₁_pos), one_mul]
      _ ≤ c₁⁻¹ * (extremalNumber n (F.blowupFin t) : ℝ) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hc₁_pos))

/--
Show that for any rational $\alpha \in [1,2)$ there exists a bipartite graph $G$ such that $$\mathrm{ex}(n;G)\asymp n^{\alpha}.$$
-/
theorem erdos_571 :
    ∀ α : ℚ, 1 ≤ α → α < 2 →
      ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
        Asymptotics.IsTheta atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  intro α h1 h2
  rcases eq_or_lt_of_le h1 with rfl | h1_lt
  · exact erdos_571_alpha_eq_one
  · have hα_pos : (0 : ℚ) < α := lt_trans zero_lt_one h1_lt
    have hnum_pos : 0 < α.num := Rat.num_pos.mpr hα_pos
    let p : ℕ := α.num.toNat
    let q : ℕ := α.den
    have hq_pos : 0 < q := α.den_pos
    have hp_cast_int : (p : ℤ) = α.num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
    have hα_real : (α : ℝ) = (p : ℝ) / (q : ℝ) := by
      rw [Rat.cast_def, ← hp_cast_int]
      simp [q]
    have hq_real_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
    have h1_real : (1 : ℝ) < (p : ℝ) / (q : ℝ) := by
      rw [← hα_real]
      exact_mod_cast h1_lt
    have h2_real : (p : ℝ) / (q : ℝ) < (2 : ℝ) := by
      rw [← hα_real]
      exact_mod_cast h2
    have hqp_real : (q : ℝ) < (p : ℝ) := ( one_lt_div hq_real_pos ).mp h1_real
    have hp2q_real : (p : ℝ) < 2 * (q : ℝ) := ( div_lt_iff₀ hq_real_pos ).mp h2_real
    have hqp : q < p := by exact_mod_cast hqp_real
    have hp2q : p < 2 * q := by
      have : (p : ℝ) < ((2 * q : ℕ) : ℝ) := by push_cast; exact hp2q_real
      exact_mod_cast this
    set A : ℕ := 2 * q - p
    have hA_pos : 0 < A := by omega
    have hAq : A < q := by omega
    have hpA : p + A = 2 * q := by omega
    have hα_eq_A : (α : ℝ) = (2 : ℝ) - (A : ℝ) / (q : ℝ) := by
      rw [hα_real]
      have hpA_real : (p : ℝ) + (A : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hpA
      have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_real_pos
      field_simp [hq_ne]
      linarith
    set c : ℕ := q % A
    have hc_lt : c < A := Nat.mod_lt q hA_pos
    have hdiv_mod : A * (q / A) + c = q := Nat.div_add_mod q A
    rcases Nat.eq_zero_or_pos c with hc0 | hc_pos
    · -- Case `c = 0`: `q = A * (2 + d)`
      have hdiv_ge2 : 2 ≤ q / A := by nlinarith
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hdiv_ge2
      have hq_eq : q = A * (2 + d) := by rw [← hd]; omega
      let F := starRooted.densifyIter d
      have hF_edges : F.numEdges = 2 + d * 1 := by
        rw [RootedBipartiteGraph.numEdges, starRooted.card_densifyIter_edgeFinset,
          card_starRooted_edgeFinset]
      have hBal : F.IsBalanced :=
        starRooted.isBalanced_densifyIter isBalanced_starRooted d
      have hb : 0 < F.numEdges := by rw [hF_edges]; omega
      have ha_le : 1 ≤ F.numEdges + F.numEdges := by rw [hF_edges]; omega
      have hα_F : (α : ℝ) = (2 : ℝ) - ((1 : ℕ) : ℝ) / (F.numEdges : ℝ) := by
        rw [hα_eq_A, hF_edges]
        have hq_real : (q : ℝ) = (A : ℝ) * ((2 : ℝ) + (d : ℝ)) := by
          have : (q : ℝ) = ((A * (2 + d) : ℕ) : ℝ) := by exact_mod_cast hq_eq
          push_cast at this
          exact this
        have hA_ne : (A : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hA_pos)
        have hd_ne : (2 : ℝ) + (d : ℝ) ≠ 0 := by positivity
        rw [hq_real]
        push_cast
        field_simp [hA_ne, hd_ne]
      refine exists_isBipartite_isTheta_of_rooted F hBal Nat.one_pos hb ha_le hα_F ?_
      intro t ht
      rw [hF_edges]
      have hcast : ((2 + d * 1 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) + (d : ℝ) * ((1 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hcast]
      exact hasExponentUpperBound_starRooted_densifyIter ht d
    · -- Case `0 < c`: `q = A * (1 + d) + c`
      have hdiv_ge1 : 1 ≤ q / A := by nlinarith
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hdiv_ge1
      have hq_eq : q = A * (1 + d) + c := by rw [← hd]; omega
      obtain ⟨Ac, hAc⟩ := Nat.exists_eq_add_of_lt hc_lt
      have hAc_eq : A - c = Ac + 1 := by omega
      have hAc_pos : 0 < A - c := by omega
      set g : ℕ := Nat.gcd (A - c) (2 * c)
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (2 * c) hAc_pos
      set a₀ : ℕ := (A - c) / g
      set k : ℕ := (2 * c) / g
      have ha₀_mul : a₀ * g = A - c := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
      have hk_mul : k * g = 2 * c := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
      have ha₀ : 0 < a₀ := by
        by_contra! h0
        have : a₀ = 0 := Nat.eq_zero_of_le_zero h0
        rw [this, zero_mul] at ha₀_mul
        omega
      have hk : 0 < k := by
        by_contra! h0
        have : k = 0 := Nat.eq_zero_of_le_zero h0
        rw [this, zero_mul] at hk_mul
        omega
      have hcop_ak : Nat.Coprime a₀ k := Nat.coprime_div_gcd_div_gcd hg_pos
      have hcop : Nat.Coprime a₀ (a₀ + k) := Nat.coprime_self_add_right.mpr hcop_ak
      let B := baseTree a₀ k ha₀ hk
      let F := (B.subdivide).densifyIter d
      have hF_edges : F.numEdges = 2 * (a₀ + k) + d * (a₀ + (a₀ + k)) := by
        rw [RootedBipartiteGraph.numEdges, (B.subdivide).card_densifyIter_edgeFinset,
          B.card_subdivide_edgeFinset]
      have hBal : F.IsBalanced :=
        (isStrictlyBalanced_baseTree_subdivide_densifyIter ha₀ hk hcop).1
      have ha : 0 < a₀ + (a₀ + k) := by omega
      have hb : 0 < F.numEdges := by rw [hF_edges]; omega
      have ha_le : a₀ + (a₀ + k) ≤ F.numEdges + F.numEdges := by rw [hF_edges]; omega
      have hag : (a₀ + (a₀ + k)) * g = 2 * A := by
        calc (a₀ + (a₀ + k)) * g
          _ = 2 * (a₀ * g) + k * g := by ring
          _ = 2 * (A - c) + 2 * c := by rw [ha₀_mul, hk_mul]
          _ = 2 * A := by omega
      have hbg : F.numEdges * g = 2 * q := by
        rw [hF_edges]
        calc (2 * (a₀ + k) + d * (a₀ + (a₀ + k))) * g
          _ = 2 * (a₀ * g + k * g) + d * ((a₀ + (a₀ + k)) * g) := by ring
          _ = 2 * (A - c + 2 * c) + d * (2 * A) := by rw [ha₀_mul, hk_mul, hag]
          _ = 2 * (A - c + c) + 2 * c + 2 * (A * d) := by ring
          _ = 2 * (A * (1 + d) + c) := by rw [Nat.sub_add_cancel (le_of_lt hc_lt)]; ring
          _ = 2 * q := by rw [← hq_eq]
      have hα_F : (α : ℝ) = (2 : ℝ) - ((a₀ + (a₀ + k) : ℕ) : ℝ) / (F.numEdges : ℝ) := by
        rw [hα_eq_A]
        have hag_real : ((a₀ + (a₀ + k) : ℕ) : ℝ) * (g : ℝ) = 2 * (A : ℝ) := by
          exact_mod_cast hag
        have hbg_real : (F.numEdges : ℝ) * (g : ℝ) = 2 * (q : ℝ) := by
          exact_mod_cast hbg
        have hg_ne : (g : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hg_pos)
        have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_real_pos
        have hb_ne : (F.numEdges : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hb)
        congr 1
        rw [div_eq_div_iff hq_ne hb_ne]
        apply mul_right_cancel₀ hg_ne
        calc (A : ℝ) * (F.numEdges : ℝ) * (g : ℝ)
          _ = (A : ℝ) * ((F.numEdges : ℝ) * (g : ℝ)) := by ring
          _ = (A : ℝ) * (2 * (q : ℝ)) := by rw [hbg_real]
          _ = (2 * (A : ℝ)) * (q : ℝ) := by ring
          _ = (((a₀ + (a₀ + k) : ℕ) : ℝ) * (g : ℝ)) * (q : ℝ) := by rw [← hag_real]
          _ = ((a₀ + (a₀ + k) : ℕ) : ℝ) * (q : ℝ) * (g : ℝ) := by ring
      refine exists_isBipartite_isTheta_of_rooted F hBal ha hb ha_le hα_F ?_
      intro t ht
      rw [hF_edges]
      have hcast : ((2 * (a₀ + k) + d * (a₀ + (a₀ + k)) : ℕ) : ℝ) =
          ((2 * (a₀ + k) : ℕ) : ℝ) + (d : ℝ) * ((a₀ + (a₀ + k) : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hcast]
      exact hasExponentUpperBound_baseTree_subdivide_densifyIter ha₀ hk hcop ht d

end Erdos571

theorem Erdos571.erdos_571.disproof : ¬ (type_of% @Erdos571.erdos_571) := sorry
