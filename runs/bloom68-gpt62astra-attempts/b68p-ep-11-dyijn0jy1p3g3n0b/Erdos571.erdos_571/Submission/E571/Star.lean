import Submission.E571.Lower
import Mathlib.Analysis.MeanInequalities

/-!
# The exponents `2 - 1/b`

Double-count the pairs `(v,S)` with `S` a `b`-subset of the neighborhood of `v`.
In a `K_{b,t}`-free graph each `S` has fewer than `t` possible centers. The
resulting falling-factorial moment bound and Hölder's inequality give the
Kővári–Sós–Turán upper bound for arbitrary simple host graphs. The clean powers
of the star rooted at its leaves are exactly the graphs `K_{b,t}`, so this bound
discharges the upper-bound hypothesis of `realization_of_power_upper`.
-/

namespace Erdos571
open SimpleGraph Finset Filter Asymptotics
open scoped Asymptotics

/-- Count copies of a star, with unordered leaves and a distinguished center. -/
private theorem sum_choose_degree_le {n b t : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hfree : (completeBipartiteGraph (Fin b) (Fin t)).Free G) :
    ∑ v, (G.degree v).choose b ≤ n.choose b * (t - 1) := by
  classical
  let B := (univ : Finset (Fin n)).powersetCard b
  let R (v : Fin n) (S : Finset (Fin n)) := S ⊆ G.neighborFinset v
  have above (v : Fin n) : B.bipartiteAbove R v = (G.neighborFinset v).powersetCard b := by
    ext S
    simp [B, R, mem_powersetCard, and_comm]
  have below (S : Finset (Fin n)) (hS : S ∈ B) : (univ.bipartiteBelow R S).card ≤ t - 1 := by
    suffices h : (univ.bipartiteBelow R S).card < t by omega
    by_contra! ht
    obtain ⟨U, hU, hc⟩ := exists_subset_card_eq ht
    apply hfree (completeBipartiteGraph_isContained_iff.mpr ?_)
    refine ⟨S, U, (mem_powersetCard.mp hS).2.trans (Fintype.card_fin _).symm,
      hc.trans (Fintype.card_fin _).symm, ?_⟩
    intro x hx v hv
    have hs : S ⊆ G.neighborFinset v := ((mem_bipartiteBelow R).mp (hU hv)).2
    exact ((G.mem_neighborFinset v x).mp (hs hx)).symm
  calc
    ∑ v, (G.degree v).choose b = ∑ v, (B.bipartiteAbove R v).card := by
      simp only [above, card_powersetCard, card_neighborFinset_eq_degree]
    _ = ∑ S ∈ B, (univ.bipartiteBelow R S).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    _ ≤ B.card • (t - 1) := B.sum_le_card_nsmul _ _ below
    _ = _ := by simp [B]

/-- Finite Kővári–Sós–Turán bound (the differences inside casts are in `ℕ`). -/
theorem kst_edge_bound {n b t : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hfree : (completeBipartiteGraph (Fin b) (Fin t)).Free G) :
    2 * (G.edgeFinset.card : ℝ) ≤ (n : ℝ) * ↑(b - 1) +
      ((t - 1 : ℕ) : ℝ) ^ (1 / (b : ℝ)) * (n : ℝ) ^ (2 - 1 / (b : ℝ)) := by
  let D (v : Fin n) := G.degree v + 1 - b
  have hm : ∑ v, D v ^ b ≤ n ^ b * (t - 1) := calc
    _ ≤ ∑ v, (G.degree v).descFactorial b :=
      sum_le_sum fun v _ => Nat.pow_sub_le_descFactorial _ _
    _ = b.factorial * ∑ v, (G.degree v).choose b := by
      simp only [Nat.descFactorial_eq_factorial_mul_choose, Finset.mul_sum]
    _ ≤ b.factorial * (n.choose b * (t - 1)) := Nat.mul_le_mul_left _ (sum_choose_degree_le hfree)
    _ = n.descFactorial b * (t - 1) := by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow n b)
  have hmR : ∑ v, (D v : ℝ) ^ b ≤ (n : ℝ) ^ b * ↑(t - 1) := by exact_mod_cast hm
  have hroot : (∑ v, (D v : ℝ) ^ b) ^ (b : ℝ)⁻¹ ≤
      (n : ℝ) * ((t - 1 : ℕ) : ℝ) ^ (b : ℝ)⁻¹ := calc
    _ ≤ ((n : ℝ) ^ b * ↑(t - 1)) ^ (b : ℝ)⁻¹ :=
      Real.rpow_le_rpow (by positivity) hmR (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.pow_rpow_inv_natCast (Nat.cast_nonneg n) (by omega)]
  have holder : ∑ v, (D v : ℝ) ≤ (n : ℝ) ^ (1 - (b : ℝ)⁻¹) *
      (∑ v, (D v : ℝ) ^ b) ^ (b : ℝ)⁻¹ := by
    simpa only [one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Real.rpow_natCast] using Real.inner_le_weight_mul_Lp_of_nonneg univ (p := (b : ℝ))
        (by exact_mod_cast hb) (fun _ : Fin n => 1) (fun v => (D v : ℝ))
        (fun _ => zero_le_one) (fun _ => Nat.cast_nonneg _)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpow : (n : ℝ) ^ (1 - (b : ℝ)⁻¹) * n = (n : ℝ) ^ (2 - (b : ℝ)⁻¹) := calc
    _ = (n : ℝ) ^ (1 - (b : ℝ)⁻¹) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hnR]; congr 1; ring
  have hD : ∑ v, (D v : ℝ) ≤ ((t - 1 : ℕ) : ℝ) ^ (b : ℝ)⁻¹ * (n : ℝ) ^ (2 - (b : ℝ)⁻¹) := calc
    _ ≤ _ := holder
    _ ≤ _ := mul_le_mul_of_nonneg_left hroot (Real.rpow_nonneg hnR.le _)
    _ = _ := by rw [← mul_assoc, hpow, mul_comm]
  have hdeg : 2 * G.edgeFinset.card ≤ n * (b - 1) + ∑ v, D v := calc
    _ = ∑ v, G.degree v := G.sum_degrees_eq_twice_card_edges.symm
    _ ≤ ∑ v : Fin n, ((b - 1) + D v) := sum_le_sum fun v _ => by dsimp [D]; omega
    _ = _ := by simp [sum_add_distrib]
  have hdegR : 2 * (G.edgeFinset.card : ℝ) ≤ (n : ℝ) * ↑(b - 1) + ∑ v, (D v : ℝ) := by
    exact_mod_cast hdeg
  simpa only [one_div] using hdegR.trans (add_le_add le_rfl hD)

/-- The Kővári–Sós–Turán upper estimate, for every forbidden right-hand size `t`. -/
theorem kst_upper {b : ℕ} (hb : 1 ≤ b) (t : ℕ) :
    (fun n : ℕ => (extremalNumber n (completeBipartiteGraph (Fin b) (Fin t)) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (2 - 1 / (b : ℝ))) := by
  refine isBigO_iff.mpr ⟨((b - 1 : ℕ) : ℝ) + ((t - 1 : ℕ) : ℝ) ^ (1 / (b : ℝ)), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hpow : (n : ℝ) ≤ (n : ℝ) ^ (2 - 1 / (b : ℝ)) := calc
    _ = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hnR (by
      linarith [(div_le_one (zero_lt_one.trans_le hbR)).mpr hbR])
  conv_lhs => rw [← Fintype.card_fin n]
  apply (extremalNumber_le_iff_of_nonneg _ (by positivity)).mpr
  intro G _ hfree
  have hedge := kst_edge_bound hn hb G hfree
  have hn' := mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg (α := ℝ) (b - 1))
  nlinarith only [hedge, hn', Nat.cast_nonneg (α := ℝ) G.edgeFinset.card]

open Trees

/-- The rooted `K_{b,1}`: its `b` leaves are roots and its center is private. -/
def rootedStar (b : ℕ) : RootedGraph (Fin b) (Fin 1) where
  graph := completeBipartiteGraph (Fin b) (Fin 1)
  roots_independent := by intros; simp

theorem rootedStar_isBipartite (b : ℕ) : (rootedStar b).graph.IsBipartite := by
  simpa [rootedStar] using (CompleteBipartiteGraph.bicoloring (Fin b) (Fin 1)).colorable

/-- Label the edges by their root endpoints. -/
noncomputable def rootedStarEdges (b : ℕ) : Fin b ≃ (rootedStar b).graph.edgeSet := by
  change Fin b ≃ (completeBipartiteGraph (Fin b) (Fin 1)).edgeSet
  rw [edgeSet_completeBipartiteGraph]
  refine (Equiv.prodUnique (Fin b) (Fin 1)).symm.trans (Equiv.ofInjective _ ?_)
  rintro ⟨i, p⟩ ⟨j, q⟩ h
  simpa [Sym2.eq_iff] using h

/-- After dropping the unique private label, each petal contributes one vertex on
the right of the complete bipartite graph. This also holds for the empty power. -/
def rootedStarPowerIso (b t : ℕ) :
    (rootedStar b).power t ≃g completeBipartiteGraph (Fin b) (Fin t) := by
  have heq : (rootedStar b).power t = completeBipartiteGraph (Fin b) (Fin t × Fin 1) := by
    ext x y
    rcases x with r | ⟨i, p⟩ <;> rcases y with s | ⟨j, q⟩ <;> simp [rootedStar]
    rw [SimpleGraph.adj_comm]
    simp
  rw [heq]
  exact completeBipartiteGraphCongr (Equiv.refl _) (Equiv.prodUnique _ _)

/-- The exact single-forbidden-graph realization at `2 - 1/b`, for every `b ≥ 2`. -/
theorem realization_two_sub_one_div {b : ℕ} (hb : 2 ≤ b) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧ IsTheta atTop
      (fun n : ℕ => (extremalNumber n G : ℝ)) (fun n : ℕ => (n : ℝ) ^ (2 - 1 / (b : ℝ))) := by
  have hb' : 1 ≤ b := by omega
  simpa only [Nat.cast_one] using realization_of_power_upper (by decide : 0 < 1) hb' (rootedStar b)
    (rootedStarEdges b) (rootedStar_isBipartite b) (fun t => by
      let e := (rootedStarPowerIso b t).comp ((rootedStar b).finPowerIso t).symm
      simpa only [Nat.cast_one, extremalNumber_congr_right e] using kst_upper hb' t)

/-- The rational-exponent formulation, with exactly the realization existential of Erdős 571. -/
theorem realization_of_eq_two_sub_one_div {α : ℚ} {b : ℤ} (hb : 2 ≤ b)
    (hα : α = 2 - 1 / (b : ℚ)) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧ IsTheta atTop
      (fun n : ℕ => (extremalNumber n G : ℝ)) (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b by omega)
  simpa [hα] using realization_two_sub_one_div (b := k) (by omega)

end Erdos571
