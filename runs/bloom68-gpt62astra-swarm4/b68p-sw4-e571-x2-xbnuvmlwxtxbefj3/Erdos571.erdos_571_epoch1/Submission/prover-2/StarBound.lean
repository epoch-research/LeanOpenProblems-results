import FormalConjecturesUtil

/-! Counting stars gives the single-graph upper bound for complete bipartite graphs. -/

open Filter SimpleGraph Finset Asymptotics

namespace Erdos571

private theorem choose_degree_bound {V : Type*} [Fintype V] (s t : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : (completeBipartiteGraph (Fin s) (Fin t)).Free G) :
    ∑ v : V, (G.degree v).choose s ≤ (Fintype.card V).choose s * t := by
  classical
  let r : V → Finset V → Prop := fun v A ↦ A ⊆ G.neighborFinset v
  let L := univ.powersetCard s (α := V)
  have ha (v : V) : bipartiteAbove r L v = (G.neighborFinset v).powersetCard s := by
    ext A
    simp [bipartiteAbove, L, r, and_comm]
  have hb (A : Finset V) (hA : A ∈ L) : #(bipartiteBelow r univ A) ≤ t := by
    by_contra! hh
    obtain ⟨B, hB, hsize⟩ := exists_subset_card_eq hh.le
    apply hG
    refine completeBipartiteGraph_isContained_iff.mpr ⟨A, B, ?_, by simpa using hsize, ?_⟩
    · simpa using (mem_powersetCard.mp hA).2
    · intro a ha b hb
      have hsub : r b A := (mem_filter.mp (hB hb)).2
      exact ((G.mem_neighborFinset b a).mp (hsub ha)).symm
  calc
    _ = ∑ v ∈ (univ : Finset V), #(bipartiteAbove r L v) := by simp [ha]
    _ = ∑ A ∈ L, #(bipartiteBelow r univ A) := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    _ ≤ #L • t := sum_le_card_nsmul _ _ _ hb
    _ = _ := by simp [L, smul_eq_mul]

/-- An explicit Kővári–Sós–Turán bound, allowing arbitrary `t` and any positive `s`. -/
theorem starBound {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) (t : ℕ) :
    (extremalNumber n (completeBipartiteGraph (Fin s) (Fin t)) : ℝ) ≤
      (s + (s.factorial * t : ℝ) ^ (s : ℝ)⁻¹) * (n : ℝ) ^ (2 - (s : ℝ)⁻¹) := by
  classical
  have hs₁ : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hs₀ : 0 < (s : ℝ) := by linarith
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have ht₀ : 0 ≤ (s.factorial * t : ℝ) := by positivity
  have hpower : (n:ℝ) ≤ (n : ℝ) ^ (2 - (s : ℝ)⁻¹) := by
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    apply Real.rpow_le_rpow_of_exponent_le hn₁
    linarith [inv_le_one_of_one_le₀ hs₁]
  conv_lhs => rw [← Fintype.card_fin n]
  refine (extremalNumber_le_iff_of_nonneg _ (by positivity)).2 ?_
  intro G _ hG
  let k : Fin n → ℕ := fun v ↦ G.degree v + 1 - s
  have hk (v : Fin n) : (k v) ^ s ≤ s.factorial * (G.degree v).choose s := by
    simpa [k, Nat.descFactorial_eq_factorial_mul_choose] using (G.degree v).pow_sub_le_descFactorial s
  have hsum_nat : (∑ v, k v ^ s) ≤ s.factorial * t * n ^ s := calc
    _ ≤ ∑ v, s.factorial * (G.degree v).choose s := Finset.sum_le_sum fun v _ ↦ hk v
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ s.factorial * ((Fintype.card (Fin n)).choose s * t) := Nat.mul_le_mul_left _ (choose_degree_bound s t G hG)
    _ ≤ _ := by simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using Nat.mul_le_mul_left (s.factorial * t) (n.choose_le_pow s)
  have hsum : ∑ v, (k v : ℝ) ^ (s:ℝ) ≤ (s.factorial * t : ℝ) * (n:ℝ) ^ (s:ℝ) := by
    simp only [Real.rpow_natCast]
    exact_mod_cast hsum_nat
  have hr := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (univ : Finset (Fin n)) hs₁
      (f := fun v ↦ (k v : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
  simp only [card_univ, Fintype.card_fin] at hr
  let C := (s.factorial * t : ℝ) ^ (s : ℝ)⁻¹
  have hroot : (∑ v, (k v : ℝ)) ≤ C * (n:ℝ) ^ (2-(s:ℝ)⁻¹) := by
    apply (Real.rpow_le_rpow_iff (by positivity) (by dsimp [C]; positivity) hs₀).mp
    refine hr.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_)
    rw [Real.mul_rpow (by dsimp [C]; positivity) (by positivity),
      show C ^ (s:ℝ) = (s.factorial * t : ℝ) by
        dsimp [C]
        rw [← Real.rpow_mul ht₀, inv_mul_cancel₀ hs₀.ne', Real.rpow_one],
      ← Real.rpow_mul hn₀.le, mul_left_comm, ← Real.rpow_add hn₀]
    congr 2
    field_simp
    ring
  have hdeg : ∑ v, (G.degree v : ℝ) ≤ (n:ℝ) * s + ∑ v, (k v : ℝ) := calc
    _ ≤ ∑ v, ((s : ℝ) + k v) := Finset.sum_le_sum fun v _ ↦ by
      exact_mod_cast (show G.degree v ≤ s + k v by dsimp [k]; omega)
    _ = _ := by simp [Finset.sum_add_distrib]
  have hhand : ∑ v, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) := by exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hhand] at hdeg
  dsimp [C] at hroot
  nlinarith [mul_le_mul_of_nonneg_right hpower (Nat.cast_nonneg s), Nat.cast_nonneg (α := ℝ) #G.edgeFinset]

theorem starBound_isBigO {s : ℕ} (hs : 1 ≤ s) (t : ℕ) :
    (fun n : ℕ ↦ (extremalNumber n (completeBipartiteGraph (Fin s) (Fin t)) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (2 - (s : ℝ)⁻¹)) := by
  apply Asymptotics.IsBigO.of_bound (s + (s.factorial * t : ℝ) ^ (s : ℝ)⁻¹)
  filter_upwards [eventually_ge_atTop 1] with n hn
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using starBound hs hn t

end Erdos571
