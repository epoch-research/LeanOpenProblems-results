import Submission.Decomposition

/-!
# Erdős Problem 128 — Regime III (`4 |V| < 25 |A|` and `5 |A| < 2 |V|`)

This module formalizes the Regime III structural inequalities and candidate halves on the
`A - C - D` decomposition (`A` maximum independent set, `C = highDegSet G A`, `D = lowDegSet G A`),
together with the top/bottom degree partition `D = D_top ∪ D_bot` and the 3-level edge extraction
from `Submission.Decomposition`.
-/

set_option linter.style.openClassical false

open scoped BigOperators Classical

namespace Erdos128

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-
## Part 1: Basic Regime III Cardinality Bounds and Bath-Tub Quadratic Inequality
-/

omit [DecidableEq V] in
/-- In Regime III (`5 |A| < 2 |V|`), `2 |A| < |V|`. -/
theorem two_mul_card_lt_of_regime_mid {A : Finset V}
    (hA_high : 5 * A.card < 2 * Fintype.card V) :
    2 * A.card < Fintype.card V := by
  omega

/-- In Regime III (`5 |A| < 2 |V|`), since `C = highDegSet G A` is independent and `A` is a maximum
independent set, `|C| ≤ |A|`, so `2 |C| < |V|`. -/
theorem two_mul_card_highDegSet_lt (hG : G.CliqueFree 3)
    (A : Finset V) (hA_max : ∀ J : Finset V, IsIndepFinset G J → J.card ≤ A.card)
    (hA_high : 5 * A.card < 2 * Fintype.card V) :
    2 * (highDegSet G A).card < Fintype.card V := by
  have hC_indep : IsIndepFinset G (highDegSet G A) := isIndepFinset_high_degree G hG A
  have hC_le : (highDegSet G A).card ≤ A.card := hA_max (highDegSet G A) hC_indep
  omega

/-- Bath-tub quadratic upper bound: if `L ≤ f x ≤ U` for all `x ∈ X`, then
`∑ x ∈ X, (f x)^2 ≤ (L + U) * (∑ x ∈ X, f x) - |X| * L * U`. -/
theorem sum_sq_le_of_bdd {ι : Type*} (X : Finset ι) (f : ι → ℝ) (L U : ℝ)
    (hL : ∀ x ∈ X, L ≤ f x) (hU : ∀ x ∈ X, f x ≤ U) :
    (∑ x ∈ X, f x ^ 2) ≤ (L + U) * (∑ x ∈ X, f x) - (X.card : ℝ) * L * U := by
  have hpt : ∀ x ∈ X, f x ^ 2 ≤ (L + U) * f x - L * U := by
    intro x hx
    have h1 : 0 ≤ (f x - L) * (U - f x) :=
      mul_nonneg (sub_nonneg.mpr (hL x hx)) (sub_nonneg.mpr (hU x hx))
    nlinarith
  calc
    (∑ x ∈ X, f x ^ 2) ≤ ∑ x ∈ X, ((L + U) * f x - L * U) := Finset.sum_le_sum hpt
    _ = (L + U) * (∑ x ∈ X, f x) - (X.card : ℝ) * L * U := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring

/-- Natural-number bath-tub quadratic upper bound: if `L ≤ f x ≤ U` for all `x ∈ X`, then
`(∑ x ∈ X, (f x)^2) + |X| * L * U ≤ (L + U) * (∑ x ∈ X, f x)`. -/
theorem nat_sum_sq_le_of_bdd {ι : Type*} (X : Finset ι) (f : ι → ℕ) (L U : ℕ)
    (hL : ∀ x ∈ X, L ≤ f x) (hU : ∀ x ∈ X, f x ≤ U) :
    (∑ x ∈ X, f x ^ 2) + X.card * L * U ≤ (L + U) * ∑ x ∈ X, f x := by
  have hpt : ∀ x ∈ X, f x ^ 2 + L * U ≤ (L + U) * f x := by
    intro x hx
    have h1 : L ≤ f x := hL x hx
    have h2 : f x ≤ U := hU x hx
    have h3 : (f x - L) * (U - f x) ≥ 0 := Nat.zero_le _
    zify [h1, h2] at h3 ⊢
    nlinarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← mul_assoc, ← Finset.mul_sum] at hsum
  exact hsum

/-
## Part 2: Top/Bottom Degree Partition of `D` (`exists_top_bot_partition`)
-/

omit [Fintype V] in
/-- For any finite set `D : Finset V`, weight function `g : V → ℕ`, and target size `k ≤ D.card`,
there exists a partition `D = D_top ∪ D_bot` with `D_top.card = k`, `D_bot = D \ D_top`, and a
threshold `t0 : ℕ` such that every `u ∈ D_top` has `t0 ≤ g u` and every `v ∈ D_bot` has `g v ≤ t0`. -/
theorem exists_top_bot_partition (D : Finset V) (g : V → ℕ) {k : ℕ} (hk : k ≤ D.card) :
    ∃ D_top D_bot : Finset V,
      D_top ⊆ D ∧
      D_bot = D \ D_top ∧
      Disjoint D_top D_bot ∧
      D_top ∪ D_bot = D ∧
      D_top.card = k ∧
      D_bot.card = D.card - k ∧
      (∀ u ∈ D_top, ∀ v ∈ D_bot, g v ≤ g u) := by
  let P := D.powersetCard k
  have hP_nonempty : P.Nonempty := Finset.powersetCard_nonempty.mpr hk
  obtain ⟨D_top, hD_top_mem, hD_top_max⟩ :=
    Finset.exists_max_image P (fun S => ∑ u ∈ S, g u) hP_nonempty
  obtain ⟨hD_top_sub, hD_top_card⟩ := Finset.mem_powersetCard.mp hD_top_mem
  let D_bot := D \ D_top
  refine ⟨D_top, D_bot, hD_top_sub, rfl, Finset.disjoint_sdiff,
    Finset.union_sdiff_of_subset hD_top_sub, hD_top_card, ?_, ?_⟩
  · have h_union : (D_top ∪ (D \ D_top)).card = D_top.card + (D \ D_top).card :=
      Finset.card_union_of_disjoint Finset.disjoint_sdiff
    rw [Finset.union_sdiff_of_subset hD_top_sub, hD_top_card] at h_union
    change (D \ D_top).card = D.card - k
    omega
  intro u hu v hv
  by_contra! hlt
  have hv_D : v ∈ D := (Finset.mem_sdiff.mp hv).1
  have hv_not : v ∉ D_top := (Finset.mem_sdiff.mp hv).2
  let S' := insert v (D_top.erase u)
  have hu_erase : v ∉ D_top.erase u := fun h => hv_not (Finset.mem_of_mem_erase h)
  have hS'_sub : S' ⊆ D := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hv_D
    · exact hD_top_sub (Finset.mem_of_mem_erase hx')
  have hS'_card : S'.card = k := by
    rw [Finset.card_insert_of_notMem hu_erase, Finset.card_erase_of_mem hu, hD_top_card]
    have hk_pos : 0 < k := by
      rw [← hD_top_card]
      exact Finset.card_pos.mpr ⟨u, hu⟩
    omega
  have hS'_mem : S' ∈ P := Finset.mem_powersetCard.mpr ⟨hS'_sub, hS'_card⟩
  have hle := hD_top_max S' hS'_mem
  have hsum_erase : (∑ x ∈ D_top.erase u, g x) + g u = ∑ x ∈ D_top, g x :=
    Finset.sum_erase_add D_top g hu
  have hsum_S' : ∑ x ∈ S', g x = g v + ∑ x ∈ D_top.erase u, g x :=
    Finset.sum_insert hu_erase
  omega

/-
## Part 3: Double-Counting Identities for Averaged Neighborhoods in `B`
-/

/-- For any `B₁ B₂ S : Finset V`, summing `natCrossEdges G B₂ (S ∩ N(v₀))` over `v₀ ∈ B₁`
equals `∑ u ∈ S, d_{B₁}(u) * d_{B₂}(u)`. -/
theorem sum_natCrossEdges_inter_neighborFinset (B₁ B₂ S : Finset V) :
    (∑ v₀ ∈ B₁, natCrossEdges G B₂ (S ∩ G.neighborFinset v₀)) =
      ∑ u ∈ S, (G.neighborFinset u ∩ B₁).card * (G.neighborFinset u ∩ B₂).card := by
  have h_each : ∀ v₀ ∈ B₁,
      natCrossEdges G B₂ (S ∩ G.neighborFinset v₀) =
        ∑ u ∈ S, if G.Adj v₀ u then (G.neighborFinset u ∩ B₂).card else 0 := by
    intro v₀ _
    rw [natCrossEdges_comm, natCrossEdges]
    have h_filter : S ∩ G.neighborFinset v₀ = S.filter (fun u => G.Adj v₀ u) := by
      ext u
      simp [SimpleGraph.mem_neighborFinset]
    rw [h_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases huv : G.Adj v₀ u
    · simp only [huv, ↓reduceIte]
      rw [← Finset.card_filter]
      congr 1
      ext w
      simp [SimpleGraph.mem_neighborFinset, and_comm]
    · simp [huv]
  rw [Finset.sum_congr rfl h_each, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_filter]
  have h_card : (B₁.filter (fun v₀ => G.Adj v₀ u)).card = (G.neighborFinset u ∩ B₁).card := by
    congr 1
    ext v₀
    simp only [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩⟩
  rw [Finset.sum_const, smul_eq_mul, h_card]

/-- For any `B₁ S : Finset V`, summing `(S ∩ N(v₀)).card` over `v₀ ∈ B₁` equals
`∑ u ∈ S, (G.neighborFinset u ∩ B₁).card = natCrossEdges G B₁ S`. -/
theorem sum_card_inter_neighborFinset (B₁ S : Finset V) :
    (∑ v₀ ∈ B₁, (S ∩ G.neighborFinset v₀).card) =
      ∑ u ∈ S, (G.neighborFinset u ∩ B₁).card := by
  have h_each : ∀ v₀ ∈ B₁,
      (S ∩ G.neighborFinset v₀).card = ∑ u ∈ S, if G.Adj v₀ u then 1 else 0 := by
    intro v₀ _
    rw [← Finset.card_filter]
    congr 1
    ext u
    simp [SimpleGraph.mem_neighborFinset]
  rw [Finset.sum_congr rfl h_each, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.card_filter]
  congr 1
  ext v₀
  simp only [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩⟩

/-
## Part 4: Discrete Candidate Halves `C ∪ D_top` (`b_W_1`) and `A ∪ D_bot` (`b_Wbar`)
-/

/-- If `S : Finset V` satisfies `Fintype.card V ≤ 2 * S.card + 1` and
`25 * natTwoEdges G S ≤ Fintype.card V ^ 2`, then `V' = (S : Set V)` is a valid sparse half. -/
theorem exists_sparse_half_of_natTwoEdges (S : Finset V)
    (hcard : Fintype.card V ≤ 2 * S.card + 1)
    (hedges : 25 * natTwoEdges G S ≤ Fintype.card V ^ 2) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  refine ⟨(S : Set V), ?_, ?_⟩
  · rw [Set.ncard_coe_finset]
    omega
  · have h_eq := natTwoEdges_eq_two_mul_ncard_edgeSet G S
    omega

/-- Candidate half `W = C ∪ D_top` (`b_W_1` in Regime III) and `W_bar = A ∪ D_bot` (`b_Wbar` in Regime III):
for any independent set `I : Finset V` and disjoint `Y : Finset V` with `Fintype.card V ≤ 2 * (I.card + Y.card) + 1`,
if `25 * (2 * natCrossEdges G I Y + natTwoEdges G Y) ≤ Fintype.card V ^ 2`, then a valid sparse half exists. -/
theorem exists_sparse_half_of_indep_union {I Y : Finset V}
    (hI : IsIndepFinset G I) (hIY : Disjoint I Y)
    (hcard : Fintype.card V ≤ 2 * (I.card + Y.card) + 1)
    (hedges : 25 * (2 * natCrossEdges G I Y + natTwoEdges G Y) ≤ Fintype.card V ^ 2) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  refine exists_sparse_half_of_natTwoEdges G (I ∪ Y) ?_ ?_
  · rw [Finset.card_union_of_disjoint hIY]
    exact hcard
  · rw [natTwoEdges_union G hIY, natTwoEdges_eq_zero_of_isIndepFinset G hI]
    omega

/-
## Part 5: Degree Sum Bounds and Averaged Fractional Halves over `B_avg`
-/

/-- If every vertex `u ∈ Y` has at most `d` neighbors in `X`, then `natCrossEdges G X Y ≤ Y.card * d`. -/
theorem natCrossEdges_le_card_mul_of_deg_le (X Y : Finset V) (d : ℕ)
    (hdeg : ∀ u ∈ Y, (G.neighborFinset u ∩ X).card ≤ d) :
    natCrossEdges G X Y ≤ Y.card * d := by
  rw [natCrossEdges_comm, natCrossEdges_eq_sum_card_neighborFinset]
  calc
    (∑ u ∈ Y, (G.neighborFinset u ∩ X).card) ≤ ∑ _u ∈ Y, d := Finset.sum_le_sum hdeg
    _ = Y.card * d := by rw [Finset.sum_const, smul_eq_mul]

/-- If every vertex `u ∈ Y` has at most `d` neighbors in `Y`, then `natTwoEdges G Y ≤ Y.card * d`. -/
theorem natTwoEdges_le_card_mul_of_deg_le (Y : Finset V) (d : ℕ)
    (hdeg : ∀ u ∈ Y, (G.neighborFinset u ∩ Y).card ≤ d) :
    natTwoEdges G Y ≤ Y.card * d := by
  rw [← natCrossEdges_self]
  exact natCrossEdges_le_card_mul_of_deg_le G Y Y d hdeg

/-- Averaged fractional half lemma: if `B_avg : Finset V` is nonempty and `μ : V → V → ℝ` is a family
of valid fractional halves indexed by `v₀ ∈ B_avg` whose sum of `twoQuadWeight` satisfies
`25 * (∑ v₀ ∈ B_avg, twoQuadWeight G (μ v₀)) ≤ B_avg.card * |V|^2`, then `G` has a sparse half. -/
theorem exists_sparse_half_of_sum_twoQuadWeight {B_avg : Finset V} (hB_nonempty : B_avg.Nonempty)
    (μ : V → V → ℝ)
    (h0 : ∀ v₀ ∈ B_avg, ∀ v, 0 ≤ μ v₀ v)
    (h1 : ∀ v₀ ∈ B_avg, ∀ v, μ v₀ v ≤ 1)
    (hsum : ∀ v₀ ∈ B_avg, (Fintype.card V : ℝ) ≤ 2 * ∑ v : V, μ v₀ v)
    (hQ : 25 * (∑ v₀ ∈ B_avg, twoQuadWeight G (μ v₀)) ≤
      (B_avg.card : ℝ) * (Fintype.card V : ℝ) ^ 2) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  have h_avg :
      (∑ v₀ ∈ B_avg, 25 * twoQuadWeight G (μ v₀)) ≤
        ∑ _v₀ ∈ B_avg, (Fintype.card V : ℝ) ^ 2 := by
    rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    exact hQ
  obtain ⟨v₀, hv₀, hv₀_le⟩ := Finset.exists_le_of_sum_le hB_nonempty h_avg
  exact exists_sparse_half_of_twoQuadWeight G (μ v₀)
    (h0 v₀ hv₀) (h1 v₀ hv₀) (hsum v₀ hv₀) hv₀_le

/-
## Part 6: Edge-Degree Sum Bound via Cauchy-Schwarz (`two_mul_natTwoEdges_le_of_adj_deg_sum_le`)
-/

/-- Double counting `∑ u ∈ T, ∑ v ∈ T, (if G.Adj u v then d_T(u) else 0) = ∑ u ∈ T, d_T(u)^2`. -/
theorem sum_adj_deg_eq_sum_sq (T : Finset V) :
    (∑ u ∈ T, ∑ v ∈ T, if G.Adj u v then (G.neighborFinset u ∩ T).card else 0) =
      ∑ u ∈ T, (G.neighborFinset u ∩ T).card ^ 2 := by
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 :
      (∑ v ∈ T, if G.Adj u v then (G.neighborFinset u ∩ T).card else 0) =
        (∑ v ∈ T, if G.Adj u v then 1 else 0) * (G.neighborFinset u ∩ T).card := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  have h2 : (∑ v ∈ T, if G.Adj u v then 1 else 0) = (G.neighborFinset u ∩ T).card := by
    rw [← Finset.card_filter]
    congr 1
    ext v
    simp [SimpleGraph.mem_neighborFinset, and_comm]
  rw [h1, h2, sq]

/-- If every adjacent pair `u, v ∈ T` has `d_T(u) + d_T(v) ≤ M`, then
`2 * (∑ u ∈ T, d_T(u)^2) ≤ M * natTwoEdges G T`. -/
theorem two_mul_sum_deg_sq_le_of_adj_deg_sum_le (T : Finset V) (M : ℕ)
    (hM : ∀ u ∈ T, ∀ v ∈ T, G.Adj u v →
      (G.neighborFinset u ∩ T).card + (G.neighborFinset v ∩ T).card ≤ M) :
    2 * (∑ u ∈ T, (G.neighborFinset u ∩ T).card ^ 2) ≤ M * natTwoEdges G T := by
  have h_symm :
      (∑ u ∈ T, ∑ v ∈ T, if G.Adj u v then (G.neighborFinset v ∩ T).card else 0) =
        ∑ u ∈ T, (G.neighborFinset u ∩ T).card ^ 2 := by
    rw [Finset.sum_comm, ← sum_adj_deg_eq_sum_sq G T]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases h : G.Adj v u
    · simp [h, h.symm]
    · have h' : ¬ G.Adj u v := fun huv => h huv.symm
      simp [h, h']
  have h_lhs :
      2 * (∑ u ∈ T, (G.neighborFinset u ∩ T).card ^ 2) =
        ∑ u ∈ T, ∑ v ∈ T,
          if G.Adj u v then (G.neighborFinset u ∩ T).card + (G.neighborFinset v ∩ T).card else 0 := by
    have h_add :
        (∑ u ∈ T, ∑ v ∈ T,
          if G.Adj u v then (G.neighborFinset u ∩ T).card + (G.neighborFinset v ∩ T).card else 0) =
        (∑ u ∈ T, ∑ v ∈ T, if G.Adj u v then (G.neighborFinset u ∩ T).card else 0) +
        (∑ u ∈ T, ∑ v ∈ T, if G.Adj u v then (G.neighborFinset v ∩ T).card else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> omega
    rw [h_add, sum_adj_deg_eq_sum_sq G T, h_symm]
    omega
  have h_rhs :
      M * natTwoEdges G T = ∑ u ∈ T, ∑ v ∈ T, if G.Adj u v then M else 0 := by
    rw [natTwoEdges, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> omega
  rw [h_lhs, h_rhs]
  refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
  by_cases huv : G.Adj u v
  · simp only [huv, ↓reduceIte]
    exact hM u hu v hv huv
  · simp [huv]

/-- If every adjacent pair `u, v ∈ T` has `d_T(u) + d_T(v) ≤ M`, then by Cauchy-Schwarz
`2 * natTwoEdges G T ≤ T.card * M`. -/
theorem two_mul_natTwoEdges_le_of_adj_deg_sum_le (T : Finset V) (M : ℕ)
    (hM : ∀ u ∈ T, ∀ v ∈ T, G.Adj u v →
      (G.neighborFinset u ∩ T).card + (G.neighborFinset v ∩ T).card ≤ M) :
    2 * natTwoEdges G T ≤ T.card * M := by
  by_cases hE : natTwoEdges G T = 0
  · omega
  · have hE_pos : 0 < (natTwoEdges G T : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hE
    let f : V → ℝ := fun u => ((G.neighborFinset u ∩ T).card : ℝ)
    have h_sum_f : (∑ u ∈ T, f u) = (natTwoEdges G T : ℝ) := by
      dsimp [f]
      rw [natTwoEdges_eq_sum_card_neighborFinset G T]
      push_cast
      rfl
    have h_cs : (natTwoEdges G T : ℝ) ^ 2 ≤ (T.card : ℝ) * (∑ u ∈ T, f u ^ 2) := by
      rw [← h_sum_f]
      exact sq_sum_le_card_mul_sum_sq T f
    have h_sq_nat := two_mul_sum_deg_sq_le_of_adj_deg_sum_le G T M hM
    have h_sq_real : 2 * (∑ u ∈ T, f u ^ 2) ≤ (M : ℝ) * (natTwoEdges G T : ℝ) := by
      dsimp [f]
      exact_mod_cast h_sq_nat
    have h_mul :
        2 * (natTwoEdges G T : ℝ) ^ 2 ≤ (T.card : ℝ) * (M : ℝ) * (natTwoEdges G T : ℝ) := by
      have hT_nonneg : (0 : ℝ) ≤ (T.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h_div : 2 * (natTwoEdges G T : ℝ) ≤ (T.card : ℝ) * (M : ℝ) := by
      nlinarith
    exact_mod_cast h_div

/-- For any partition `U ∪ T = S` with `Disjoint U T`, if every `u ∈ T` has `|N(u) ∩ S| ≤ d`, then
`natCrossEdges G U T + natTwoEdges G T ≤ T.card * d`. -/
theorem natCrossEdges_add_natTwoEdges_le_of_deg_le {U T S : Finset V}
    (hUT : Disjoint U T) (h_union : U ∪ T = S) (d : ℕ)
    (hdeg : ∀ u ∈ T, (G.neighborFinset u ∩ S).card ≤ d) :
    natCrossEdges G U T + natTwoEdges G T ≤ T.card * d := by
  rw [← natCrossEdges_self G T, ← natCrossEdges_union_left G hUT, h_union]
  exact natCrossEdges_le_card_mul_of_deg_le G S T d hdeg

/-- For any nonempty `S : Finset V`, there exists `w₁ ∈ S` maximizing `(G.neighborFinset u ∩ S).card`. -/
theorem exists_max_deg_vertex {S : Finset V} (hS : S.Nonempty) :
    ∃ w₁ ∈ S, ∀ u ∈ S, (G.neighborFinset u ∩ S).card ≤ (G.neighborFinset w₁ ∩ S).card :=
  Finset.exists_max_image S (fun u => (G.neighborFinset u ∩ S).card) hS

/-
## Part 7: Complementary Halves `W = C ∪ D_top` and `W_bar = A ∪ D_bot` in Regime III
-/

/-- In Regime III (`5 |A| < 2 |V|`), `D = lowDegSet G A` admits a partition `D = D_top ∪ D_bot`
such that `W = C ∪ D_top` has size `(|V| + 1) / 2` and `W_bar = A ∪ D_bot` has size `|V| / 2`,
every `u ∈ D_top` and `v ∈ D_bot` satisfy `|N(v) ∩ A| ≤ |N(u) ∩ A|`, and if either
`25 * (2 * natCrossEdges G C D_top + natTwoEdges G D_top) ≤ |V|^2` or
`25 * (2 * natCrossEdges G A D_bot + natTwoEdges G D_bot) ≤ |V|^2`, then `G` has a sparse half. -/
theorem exists_complementary_halves_W_Wbar (hG : G.CliqueFree 3)
    (A : Finset V) (hA_indep : IsIndepFinset G A)
    (hA_max : ∀ J : Finset V, IsIndepFinset G J → J.card ≤ A.card)
    (hA_high : 5 * A.card < 2 * Fintype.card V) :
    let C := highDegSet G A
    let D := lowDegSet G A
    ∃ D_top D_bot : Finset V,
      D_top ⊆ D ∧
      D_bot = D \ D_top ∧
      Disjoint D_top D_bot ∧
      D_top ∪ D_bot = D ∧
      D_top.card = (Fintype.card V + 1) / 2 - C.card ∧
      D_bot.card = Fintype.card V / 2 - A.card ∧
      (∀ u ∈ D_top, ∀ v ∈ D_bot,
        (G.neighborFinset v ∩ A).card ≤ (G.neighborFinset u ∩ A).card) ∧
      (25 * (2 * natCrossEdges G C D_top + natTwoEdges G D_top) ≤ Fintype.card V ^ 2 →
        ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
          50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2) ∧
      (25 * (2 * natCrossEdges G A D_bot + natTwoEdges G D_bot) ≤ Fintype.card V ^ 2 →
        ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
          50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2) := by
  intro C D
  have h2A : 2 * A.card < Fintype.card V := two_mul_card_lt_of_regime_mid hA_high
  have h2C : 2 * C.card < Fintype.card V := two_mul_card_highDegSet_lt G hG A hA_max hA_high
  have hACD : A.card + C.card + D.card = Fintype.card V :=
    card_add_card_highDegSet_add_card_lowDegSet G A
  let k := (Fintype.card V + 1) / 2 - C.card
  have hk : k ≤ D.card := by omega
  obtain ⟨D_top, D_bot, hD_top_sub, hD_bot_eq, hD_disj, hD_union, hD_top_card, hD_bot_card, h_ord⟩ :=
    exists_top_bot_partition D (fun u => (G.neighborFinset u ∩ A).card) hk
  have hD_bot_card' : D_bot.card = Fintype.card V / 2 - A.card := by omega
  have hC_indep : IsIndepFinset G C := isIndepFinset_high_degree G hG A
  have hCD_disj : Disjoint C D := disjoint_lowDegSet_right G A
  have hAD_disj : Disjoint A D := disjoint_lowDegSet_left G A
  have hCD_top : Disjoint C D_top := hCD_disj.mono_right hD_top_sub
  have hAD_bot : Disjoint A D_bot := hAD_disj.mono_right (hD_bot_eq ▸ Finset.sdiff_subset)
  refine ⟨D_top, D_bot, hD_top_sub, hD_bot_eq, hD_disj, hD_union,
    hD_top_card, hD_bot_card', h_ord, ?_, ?_⟩
  · intro hW
    refine exists_sparse_half_of_indep_union G hC_indep hCD_top ?_ hW
    omega
  · intro hWbar
    refine exists_sparse_half_of_indep_union G hA_indep hAD_bot ?_ hWbar
    omega

/-
## Part 8: Bath-Tub Second-Moment Bounds on `D_top` and `D_bot`
-/

/-- If every `v ∈ D_bot` satisfies `|N(v) ∩ A| ≤ t₀`, then
`∑ v₀ ∈ A, natCrossEdges G A (D_bot ∩ N(v₀)) ≤ t₀ * natCrossEdges G A D_bot`. -/
theorem sum_natCrossEdges_bot_le (A D_bot : Finset V) (t₀ : ℕ)
    (h_bot : ∀ v ∈ D_bot, (G.neighborFinset v ∩ A).card ≤ t₀) :
    (∑ v₀ ∈ A, natCrossEdges G A (D_bot ∩ G.neighborFinset v₀)) ≤
      t₀ * natCrossEdges G A D_bot := by
  rw [sum_natCrossEdges_inter_neighborFinset G A A D_bot,
    natCrossEdges_comm G A D_bot, natCrossEdges_eq_sum_card_neighborFinset G D_bot A,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv => ?_
  exact Nat.mul_le_mul_right _ (h_bot v hv)

/-- If every `u ∈ D_top` satisfies `t₀ ≤ |N(u) ∩ A|` and `|N(u) ∩ A| ≤ U`, then
`(∑ v₀ ∈ A, natCrossEdges G A (D_top ∩ N(v₀))) + D_top.card * t₀ * U ≤
  (t₀ + U) * natCrossEdges G A D_top`. -/
theorem sum_natCrossEdges_top_le (A D_top : Finset V) (t₀ U : ℕ)
    (h_lo : ∀ u ∈ D_top, t₀ ≤ (G.neighborFinset u ∩ A).card)
    (h_hi : ∀ u ∈ D_top, (G.neighborFinset u ∩ A).card ≤ U) :
    (∑ v₀ ∈ A, natCrossEdges G A (D_top ∩ G.neighborFinset v₀)) + D_top.card * t₀ * U ≤
      (t₀ + U) * natCrossEdges G A D_top := by
  rw [sum_natCrossEdges_inter_neighborFinset G A A D_top,
    natCrossEdges_comm G A D_top, natCrossEdges_eq_sum_card_neighborFinset G D_top A]
  have h_sq :
      (∑ u ∈ D_top, (G.neighborFinset u ∩ A).card * (G.neighborFinset u ∩ A).card) =
        ∑ u ∈ D_top, (G.neighborFinset u ∩ A).card ^ 2 := by
    refine Finset.sum_congr rfl fun u _ => (sq _).symm
  rw [h_sq]
  exact nat_sum_sq_le_of_bdd D_top (fun u => (G.neighborFinset u ∩ A).card) t₀ U h_lo h_hi

/-
## Part 9: Total Degree Bounds on Subsets of `V \ A`
-/

/-- For any `S : Finset V` disjoint from an independent set `A`, if `A` is a maximum independent set,
then `natCrossEdges G A S + natTwoEdges G S ≤ S.card * A.card`. -/
theorem natCrossEdges_add_natTwoEdges_le_card_mul_max_indep (hG : G.CliqueFree 3)
    {A S : Finset V} (hA_max : ∀ J : Finset V, IsIndepFinset G J → J.card ≤ A.card)
    (hAS : Disjoint A S) :
    natCrossEdges G A S + natTwoEdges G S ≤ S.card * A.card := by
  rw [natCrossEdges_comm G A S, ← natCrossEdges_self G S, ← natCrossEdges_union_right G hAS,
    natCrossEdges_eq_sum_card_neighborFinset]
  have h_le : ∀ u ∈ S, (G.neighborFinset u ∩ (A ∪ S)).card ≤ A.card := by
    intro u _
    have h_indep : IsIndepFinset G (G.neighborFinset u ∩ (A ∪ S)) :=
      isIndepFinset_neighborFinset_inter G hG u (A ∪ S)
    exact hA_max _ h_indep
  calc
    (∑ u ∈ S, (G.neighborFinset u ∩ (A ∪ S)).card) ≤ ∑ _u ∈ S, A.card := Finset.sum_le_sum h_le
    _ = S.card * A.card := by rw [Finset.sum_const, smul_eq_mul]

/-- For any pairwise disjoint `A C S : Finset V`, if `A` is a maximum independent set, then
`natCrossEdges G A S + natCrossEdges G C S + natTwoEdges G S ≤ S.card * A.card`. -/
theorem natCrossEdges_three_add_natTwoEdges_le (hG : G.CliqueFree 3)
    {A C S : Finset V} (hA_max : ∀ J : Finset V, IsIndepFinset G J → J.card ≤ A.card)
    (hAC : Disjoint A C) (hAS : Disjoint A S) (hCS : Disjoint C S) :
    natCrossEdges G A S + natCrossEdges G C S + natTwoEdges G S ≤ S.card * A.card := by
  have hACS : Disjoint (A ∪ C) S := Finset.disjoint_union_left.mpr ⟨hAS, hCS⟩
  rw [← natCrossEdges_union_left G hAC, natCrossEdges_comm G (A ∪ C) S,
    ← natCrossEdges_self G S, ← natCrossEdges_union_right G hACS,
    natCrossEdges_eq_sum_card_neighborFinset]
  have h_le : ∀ u ∈ S, (G.neighborFinset u ∩ (A ∪ C ∪ S)).card ≤ A.card := by
    intro u _
    exact hA_max _ (isIndepFinset_neighborFinset_inter G hG u (A ∪ C ∪ S))
  calc
    (∑ u ∈ S, (G.neighborFinset u ∩ (A ∪ C ∪ S)).card) ≤ ∑ _u ∈ S, A.card := Finset.sum_le_sum h_le
    _ = S.card * A.card := by rw [Finset.sum_const, smul_eq_mul]

/-- For any pairwise disjoint `A C T S : Finset V`, if `A` is a maximum independent set, then
`natCrossEdges G A S + natCrossEdges G C S + natCrossEdges G T S + natTwoEdges G S ≤
  S.card * A.card`. -/
theorem natCrossEdges_four_add_natTwoEdges_le (hG : G.CliqueFree 3)
    {A C T S : Finset V} (hA_max : ∀ J : Finset V, IsIndepFinset G J → J.card ≤ A.card)
    (hAC : Disjoint A C) (hAT : Disjoint A T) (hCT : Disjoint C T)
    (hAS : Disjoint A S) (hCS : Disjoint C S) (hTS : Disjoint T S) :
    natCrossEdges G A S + natCrossEdges G C S + natCrossEdges G T S + natTwoEdges G S ≤
      S.card * A.card := by
  have hACT : Disjoint (A ∪ C) T := Finset.disjoint_union_left.mpr ⟨hAT, hCT⟩
  have hACTS : Disjoint (A ∪ C ∪ T) S :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hAS, hCS⟩, hTS⟩
  rw [← natCrossEdges_union_left G hAC, ← natCrossEdges_union_left G hACT,
    natCrossEdges_comm G (A ∪ C ∪ T) S, ← natCrossEdges_self G S,
    ← natCrossEdges_union_right G hACTS, natCrossEdges_eq_sum_card_neighborFinset]
  have h_le : ∀ u ∈ S, (G.neighborFinset u ∩ (A ∪ C ∪ T ∪ S)).card ≤ A.card := by
    intro u _
    exact hA_max _ (isIndepFinset_neighborFinset_inter G hG u (A ∪ C ∪ T ∪ S))
  calc
    (∑ u ∈ S, (G.neighborFinset u ∩ (A ∪ C ∪ T ∪ S)).card) ≤ ∑ _u ∈ S, A.card :=
      Finset.sum_le_sum h_le
    _ = S.card * A.card := by rw [Finset.sum_const, smul_eq_mul]

/-
## Part 10: Universal Split-`A` Cross-Edge Identities
-/

/-- Universal Split-`A` cross-edge inequality: for any `B₂ ⊆ A` and `S : Finset V`,
`4 * ∑ v₀ ∈ A \ B₂, natCrossEdges G B₂ (S ∩ N(v₀)) ≤ ∑ u ∈ S, |N(u) ∩ A| ^ 2`. -/
theorem four_mul_sum_natCrossEdges_sdiff_le_sum_sq {A B₂ : Finset V} (S : Finset V)
    (hB₂ : B₂ ⊆ A) :
    4 * (∑ v₀ ∈ A \ B₂, natCrossEdges G B₂ (S ∩ G.neighborFinset v₀)) ≤
      ∑ u ∈ S, (G.neighborFinset u ∩ A).card ^ 2 := by
  rw [sum_natCrossEdges_inter_neighborFinset G (A \ B₂) B₂ S, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  have h_union :
      (G.neighborFinset u ∩ B₂) ∪ (G.neighborFinset u ∩ (A \ B₂)) = G.neighborFinset u ∩ A := by
    rw [← Finset.inter_union_distrib_left, Finset.union_sdiff_of_subset hB₂]
  have h_disj : Disjoint (G.neighborFinset u ∩ B₂) (G.neighborFinset u ∩ (A \ B₂)) :=
    Finset.disjoint_sdiff.mono Finset.inter_subset_right Finset.inter_subset_right
  have h_add :
      (G.neighborFinset u ∩ B₂).card + (G.neighborFinset u ∩ (A \ B₂)).card =
        (G.neighborFinset u ∩ A).card := by
    rw [← Finset.card_union_of_disjoint h_disj, h_union]
  zify [← h_add]
  have h_nonneg :
      0 ≤ ((G.neighborFinset u ∩ B₂).card : ℤ) - ((G.neighborFinset u ∩ (A \ B₂)).card : ℤ) ∨
        ((G.neighborFinset u ∩ B₂).card : ℤ) - ((G.neighborFinset u ∩ (A \ B₂)).card : ℤ) ≤ 0 :=
    le_total _ _
  nlinarith [sq_nonneg (((G.neighborFinset u ∩ B₂).card : ℤ) -
    ((G.neighborFinset u ∩ (A \ B₂)).card : ℤ))]

/-- Corollary of `four_mul_sum_natCrossEdges_sdiff_le_sum_sq`: if every `u ∈ S` has
`|N(u) ∩ A| ≤ U`, then `4 * ∑ v₀ ∈ A \ B₂, natCrossEdges G B₂ (S ∩ N(v₀)) ≤ U * natCrossEdges G A S`. -/
theorem four_mul_sum_natCrossEdges_sdiff_le_mul_natCrossEdges {A B₂ S : Finset V} (U : ℕ)
    (hB₂ : B₂ ⊆ A) (hU : ∀ u ∈ S, (G.neighborFinset u ∩ A).card ≤ U) :
    4 * (∑ v₀ ∈ A \ B₂, natCrossEdges G B₂ (S ∩ G.neighborFinset v₀)) ≤
      U * natCrossEdges G A S := by
  calc
    4 * (∑ v₀ ∈ A \ B₂, natCrossEdges G B₂ (S ∩ G.neighborFinset v₀))
      ≤ ∑ u ∈ S, (G.neighborFinset u ∩ A).card ^ 2 :=
        four_mul_sum_natCrossEdges_sdiff_le_sum_sq G S hB₂
    _ ≤ ∑ u ∈ S, U * (G.neighborFinset u ∩ A).card := by
        refine Finset.sum_le_sum fun u hu => ?_
        rw [sq]
        exact Nat.mul_le_mul_right _ (hU u hu)
    _ = U * natCrossEdges G A S := by
        rw [← Finset.mul_sum, ← natCrossEdges_eq_sum_card_neighborFinset G S A,
          natCrossEdges_comm G S A]

/-
## Part 11: Reusable 3-Part Completion Identities
-/

omit [Fintype V] in
/-- If `E` and `F` are disjoint and `E` is an independent finset in `G`, then
`natTwoEdges G (E ∪ F) = 2 * natCrossEdges G E F + natTwoEdges G F`. -/
theorem natTwoEdges_union_of_isIndepFinset_left {E F : Finset V}
    (hEF : Disjoint E F) (hE : IsIndepFinset G E) :
    natTwoEdges G (E ∪ F) = 2 * natCrossEdges G E F + natTwoEdges G F := by
  rw [← natCrossEdges_self G (E ∪ F), natCrossEdges_union_left G hEF,
    natCrossEdges_union_right G hEF, natCrossEdges_union_right G hEF,
    natCrossEdges_self G E, natCrossEdges_self G F,
    natTwoEdges_eq_zero_of_isIndepFinset G hE, natCrossEdges_comm G F E]
  omega

/-- Exact quadratic weight identity for `threePartWeight U₀ E F 1 1 p` when `E` is an independent set:
the internal `E ∪ F` terms equal `p * natTwoEdges G (E ∪ F) - p * (1 - p) * natTwoEdges G F`. -/
theorem twoQuadWeight_threePartWeight_indep_mid {U₀ E F : Finset V}
    (hU₀E : Disjoint U₀ E) (hU₀F : Disjoint U₀ F) (hEF : Disjoint E F)
    (hE : IsIndepFinset G E) (p : ℝ) :
    twoQuadWeight G (threePartWeight U₀ E F 1 1 p) =
      (natTwoEdges G U₀ : ℝ) +
      2 * (natCrossEdges G U₀ E : ℝ) +
      2 * p * (natCrossEdges G U₀ F : ℝ) +
      p * (natTwoEdges G (E ∪ F) : ℝ) -
      p * (1 - p) * (natTwoEdges G F : ℝ) := by
  rw [twoQuadWeight_threePartWeight G hU₀E hU₀F hEF 1 1 p,
    natTwoEdges_eq_zero_of_isIndepFinset G hE,
    natTwoEdges_union_of_isIndepFinset_left G hEF hE]
  push_cast
  ring

/-- Degree-bounded upper bound for `threePartWeight U₀ E F 1 1 p` when `E` is an independent set,
`0 ≤ p ≤ 1`, every `u ∈ F` has at most `t` neighbors in `U₀`, and at most `d` neighbors in `E ∪ F`. -/
theorem twoQuadWeight_threePartWeight_le_of_deg_le {U₀ E F : Finset V}
    (hU₀E : Disjoint U₀ E) (hU₀F : Disjoint U₀ F) (hEF : Disjoint E F)
    (hE : IsIndepFinset G E) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (t d : ℕ)
    (ht : ∀ u ∈ F, (G.neighborFinset u ∩ U₀).card ≤ t)
    (hd : ∀ u ∈ F, (G.neighborFinset u ∩ (E ∪ F)).card ≤ d) :
    twoQuadWeight G (threePartWeight U₀ E F 1 1 p) ≤
      (natTwoEdges G U₀ : ℝ) +
      2 * (natCrossEdges G U₀ E : ℝ) +
      2 * p * (F.card : ℝ) * ((t : ℝ) + (d : ℝ)) := by
  rw [twoQuadWeight_threePartWeight G hU₀E hU₀F hEF 1 1 p,
    natTwoEdges_eq_zero_of_isIndepFinset G hE]
  push_cast
  have h_U₀F : (natCrossEdges G U₀ F : ℝ) ≤ (F.card : ℝ) * (t : ℝ) := by
    exact_mod_cast natCrossEdges_le_card_mul_of_deg_le G U₀ F t ht
  have h_EF : (natCrossEdges G E F : ℝ) + (natTwoEdges G F : ℝ) ≤ (F.card : ℝ) * (d : ℝ) := by
    exact_mod_cast natCrossEdges_add_natTwoEdges_le_of_deg_le G hEF rfl d hd
  have hFp : p ^ 2 * (natTwoEdges G F : ℝ) ≤ p * (natTwoEdges G F : ℝ) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
  nlinarith

/-
## Part 12: Candidate Half Families for Regime III
-/

/-- Max-independent-set upper bound for `threePartWeight A E F 1 1 p` when `A` and `E` are
independent sets, `A` is a maximum independent set in a triangle-free graph `G`, and `0 ≤ p ≤ 1`:
`twoQuadWeight G (threePartWeight A E F 1 1 p) ≤ 2 * natCrossEdges G A E + 2 * p * F.card * A.card`. -/
theorem twoQuadWeight_threePartWeight_le_card_max_indep (hG : G.CliqueFree 3)
    {A E F : Finset V} (hA_indep : IsIndepFinset G A)
    (hA_max : ∀ J : Finset V, IsIndepFinset G J → J.card ≤ A.card)
    (hAE : Disjoint A E) (hAF : Disjoint A F) (hEF : Disjoint E F)
    (hE : IsIndepFinset G E) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    twoQuadWeight G (threePartWeight A E F 1 1 p) ≤
      2 * (natCrossEdges G A E : ℝ) +
      2 * p * (F.card : ℝ) * (A.card : ℝ) := by
  rw [twoQuadWeight_threePartWeight G hAE hAF hEF 1 1 p,
    natTwoEdges_eq_zero_of_isIndepFinset G hA_indep,
    natTwoEdges_eq_zero_of_isIndepFinset G hE]
  push_cast
  have h_three :
      (natCrossEdges G A F : ℝ) + (natCrossEdges G E F : ℝ) + (natTwoEdges G F : ℝ) ≤
        (F.card : ℝ) * (A.card : ℝ) := by
    exact_mod_cast natCrossEdges_three_add_natTwoEdges_le G hG hA_max hAE hAF hEF
  have hFp : p ^ 2 * (natTwoEdges G F : ℝ) ≤ p * (natTwoEdges G F : ℝ) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
  have hp_mul :
      p * ((natCrossEdges G A F : ℝ) + (natCrossEdges G E F : ℝ) + (natTwoEdges G F : ℝ)) ≤
        p * ((F.card : ℝ) * (A.card : ℝ)) :=
    mul_le_mul_of_nonneg_left h_three hp0
  nlinarith

/-- Combined unsplit completion bound (`b_unsplit` in Regime III): for `v₀ ∈ A`,
`E_D ⊆ D ∩ N(v₀)`, and `F_bot ⊆ D_bot`, `twoQuadWeight G (threePartWeight A E_D F_bot 1 1 p)` is
bounded by `2 * natCrossEdges G A E_D + 2 * p * F_bot.card * min (t₀ + d₁) A.card`. -/
theorem twoQuadWeight_unsplit_threePartWeight_le (hG : G.CliqueFree 3)
    {A E_D F_bot : Finset V} (hA_indep : IsIndepFinset G A)
    (hA_max : ∀ J : Finset V, IsIndepFinset G J → J.card ≤ A.card)
    (hAE : Disjoint A E_D) (hAF : Disjoint A F_bot) (hEF : Disjoint E_D F_bot)
    (hE : IsIndepFinset G E_D) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (t₀ d₁ : ℕ)
    (ht₀ : ∀ u ∈ F_bot, (G.neighborFinset u ∩ A).card ≤ t₀)
    (hd₁ : ∀ u ∈ F_bot, (G.neighborFinset u ∩ (E_D ∪ F_bot)).card ≤ d₁) :
    twoQuadWeight G (threePartWeight A E_D F_bot 1 1 p) ≤
      2 * (natCrossEdges G A E_D : ℝ) +
      2 * p * (F_bot.card : ℝ) * min ((t₀ : ℝ) + (d₁ : ℝ)) (A.card : ℝ) := by
  have h1 := twoQuadWeight_threePartWeight_le_of_deg_le G hAE hAF hEF hE hp0 hp1 t₀ d₁ ht₀ hd₁
  rw [natTwoEdges_eq_zero_of_isIndepFinset G hA_indep, Nat.cast_zero, zero_add] at h1
  have h2 := twoQuadWeight_threePartWeight_le_card_max_indep G hG hA_indep hA_max hAE hAF hEF hE hp0 hp1
  rcases le_total ((t₀ : ℝ) + (d₁ : ℝ)) (A.card : ℝ) with hle | hle
  · rw [min_eq_left hle]
    exact h1
  · rw [min_eq_right hle]
    exact h2

/-- Swap half quadratic weight identity (`μ_swap` in Regime III): when `D_i = D_i_bot ∪ D_i_top`
is an independent set (`D_i ⊆ N_D(w_i)`), `threePartWeight (A ∪ D_00_bot) D_i_bot D_i_top 1 1 q_sw`
has zero internal edges inside `D_i_bot ∪ D_i_top`. -/
theorem twoQuadWeight_swap_threePartWeight_eq (hG : G.CliqueFree 3)
    {A D_00_bot D_i_bot D_i_top : Finset V} (w_i : V)
    (hA_indep : IsIndepFinset G A)
    (hA_D00 : Disjoint A D_00_bot)
    (hU_ib : Disjoint (A ∪ D_00_bot) D_i_bot)
    (hU_it : Disjoint (A ∪ D_00_bot) D_i_top)
    (hib_it : Disjoint D_i_bot D_i_top)
    (hDi_sub : D_i_bot ∪ D_i_top ⊆ G.neighborFinset w_i)
    (q_sw : ℝ) :
    twoQuadWeight G (threePartWeight (A ∪ D_00_bot) D_i_bot D_i_top 1 1 q_sw) =
      2 * (natCrossEdges G A D_00_bot : ℝ) +
      (natTwoEdges G D_00_bot : ℝ) +
      2 * (natCrossEdges G A D_i_bot : ℝ) +
      2 * q_sw * (natCrossEdges G A D_i_top : ℝ) +
      2 * (natCrossEdges G D_00_bot D_i_bot : ℝ) +
      2 * q_sw * (natCrossEdges G D_00_bot D_i_top : ℝ) := by
  have hDi_indep : IsIndepFinset G (D_i_bot ∪ D_i_top) :=
    fun u hu v hv => isIndepFinset_neighborFinset G hG w_i u (hDi_sub hu) v (hDi_sub hv)
  have hib_indep : IsIndepFinset G D_i_bot :=
    fun u hu v hv => hDi_indep u (Finset.mem_union_left _ hu) v (Finset.mem_union_left _ hv)
  have hit_indep : IsIndepFinset G D_i_top :=
    fun u hu v hv => hDi_indep u (Finset.mem_union_right _ hu) v (Finset.mem_union_right _ hv)
  have h_zero_Di : natTwoEdges G (D_i_bot ∪ D_i_top) = 0 :=
    natTwoEdges_eq_zero_of_isIndepFinset G hDi_indep
  rw [natTwoEdges_union G hib_it,
    natTwoEdges_eq_zero_of_isIndepFinset G hib_indep,
    natTwoEdges_eq_zero_of_isIndepFinset G hit_indep] at h_zero_Di
  have h_cross_zero : natCrossEdges G D_i_bot D_i_top = 0 := by omega
  rw [twoQuadWeight_threePartWeight G hU_ib hU_it hib_it 1 1 q_sw,
    natTwoEdges_union G hA_D00,
    natTwoEdges_eq_zero_of_isIndepFinset G hA_indep,
    natTwoEdges_eq_zero_of_isIndepFinset G hib_indep,
    natTwoEdges_eq_zero_of_isIndepFinset G hit_indep,
    h_cross_zero,
    natCrossEdges_union_left G hA_D00,
    natCrossEdges_union_left G hA_D00]
  push_cast
  ring

/-- 4-part bottom/top completion identity (`threePartWeight (A ∪ (D_1_bot ∪ D_2_bot)) D_00_bot D_00_top 1 θ q_t`):
when `A`, `D_1_bot`, and `D_2_bot` are independent sets, the internal edges of `A ∪ (D_1_bot ∪ D_2_bot)`
equal `2 * natCrossEdges G A (D_1_bot ∪ D_2_bot) + 2 * natCrossEdges G D_1_bot D_2_bot`. -/
theorem twoQuadWeight_bot_top_threePartWeight_eq
    {A D_1_bot D_2_bot D_00_bot D_00_top : Finset V}
    (hA_indep : IsIndepFinset G A)
    (hD1_indep : IsIndepFinset G D_1_bot)
    (hD2_indep : IsIndepFinset G D_2_bot)
    (hD12 : Disjoint D_1_bot D_2_bot)
    (hA_D12 : Disjoint A (D_1_bot ∪ D_2_bot))
    (hU_00b : Disjoint (A ∪ (D_1_bot ∪ D_2_bot)) D_00_bot)
    (hU_00t : Disjoint (A ∪ (D_1_bot ∪ D_2_bot)) D_00_top)
    (h00 : Disjoint D_00_bot D_00_top)
    (θ q_t : ℝ) :
    twoQuadWeight G (threePartWeight (A ∪ (D_1_bot ∪ D_2_bot)) D_00_bot D_00_top 1 θ q_t) =
      2 * (natCrossEdges G A (D_1_bot ∪ D_2_bot) : ℝ) +
      2 * (natCrossEdges G D_1_bot D_2_bot : ℝ) +
      2 * θ * (natCrossEdges G A D_00_bot : ℝ) +
      2 * q_t * (natCrossEdges G A D_00_top : ℝ) +
      2 * θ * (natCrossEdges G (D_1_bot ∪ D_2_bot) D_00_bot : ℝ) +
      2 * q_t * (natCrossEdges G (D_1_bot ∪ D_2_bot) D_00_top : ℝ) +
      θ ^ 2 * (natTwoEdges G D_00_bot : ℝ) +
      2 * θ * q_t * (natCrossEdges G D_00_bot D_00_top : ℝ) +
      q_t ^ 2 * (natTwoEdges G D_00_top : ℝ) := by
  rw [twoQuadWeight_threePartWeight G hU_00b hU_00t h00 1 θ q_t,
    natTwoEdges_union G hA_D12,
    natTwoEdges_eq_zero_of_isIndepFinset G hA_indep,
    natTwoEdges_union G hD12,
    natTwoEdges_eq_zero_of_isIndepFinset G hD1_indep,
    natTwoEdges_eq_zero_of_isIndepFinset G hD2_indep,
    natCrossEdges_union_left G hA_D12,
    natCrossEdges_union_left G hA_D12]
  push_cast
  ring

/-
## Part 13: Pointwise Neighborhood Split Identities for Cross-Edges (`b_nf` and `build_split_half`)
-/

/-- For any vertex `v₀ : V` in a triangle-free graph `G` and any `X Y : Finset V`, there are zero
cross-edges between `X ∩ N(v₀)` and `Y ∩ N(v₀)`. -/
theorem natCrossEdges_inter_neighborFinset_eq_zero (hG : G.CliqueFree 3)
    (v₀ : V) (X Y : Finset V) :
    natCrossEdges G (X ∩ G.neighborFinset v₀) (Y ∩ G.neighborFinset v₀) = 0 := by
  have h_indep := isIndepFinset_neighborFinset G hG v₀
  rw [natCrossEdges]
  refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun w hw => ?_
  have hu_N : u ∈ G.neighborFinset v₀ := (Finset.mem_inter.mp hu).2
  have hw_N : w ∈ G.neighborFinset v₀ := (Finset.mem_inter.mp hw).2
  have h_not_adj : ¬ G.Adj u w := h_indep u hu_N w hw_N
  simp [h_not_adj]

/-- Pointwise cross-edge decomposition for any `v₀ : V` in a triangle-free graph `G` and any
`X Y : Finset V`: since `N(v₀)` is independent,
`natCrossEdges G X (Y ∩ N(v₀)) = natCrossEdges G (X \ N(v₀)) (Y ∩ N(v₀))` and
`natCrossEdges G X Y = natCrossEdges G (X ∩ N(v₀)) (Y \ N(v₀)) +
  natCrossEdges G (X \ N(v₀)) (Y ∩ N(v₀)) + natCrossEdges G (X \ N(v₀)) (Y \ N(v₀))`. -/
theorem natCrossEdges_decomp_neighborFinset (hG : G.CliqueFree 3)
    (v₀ : V) (X Y : Finset V) :
    natCrossEdges G X Y =
      natCrossEdges G (X ∩ G.neighborFinset v₀) (Y \ G.neighborFinset v₀) +
      natCrossEdges G (X \ G.neighborFinset v₀) (Y ∩ G.neighborFinset v₀) +
      natCrossEdges G (X \ G.neighborFinset v₀) (Y \ G.neighborFinset v₀) := by
  have hX_disj : Disjoint (X ∩ G.neighborFinset v₀) (X \ G.neighborFinset v₀) :=
    Finset.disjoint_sdiff.mono_left Finset.inter_subset_right
  have hY_disj : Disjoint (Y ∩ G.neighborFinset v₀) (Y \ G.neighborFinset v₀) :=
    Finset.disjoint_sdiff.mono_left Finset.inter_subset_right
  have hX_union : (X ∩ G.neighborFinset v₀) ∪ (X \ G.neighborFinset v₀) = X := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hY_union : (Y ∩ G.neighborFinset v₀) ∪ (Y \ G.neighborFinset v₀) = Y := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  conv_lhs => rw [← hX_union, ← hY_union]
  rw [natCrossEdges_union_left G hX_disj,
    natCrossEdges_union_right G hY_disj,
    natCrossEdges_union_right G hY_disj,
    natCrossEdges_inter_neighborFinset_eq_zero G hG v₀ X Y]
  omega

/-- Pointwise identity: `natCrossEdges G (X \ N(v₀)) (Y ∩ N(v₀)) = natCrossEdges G X (Y ∩ N(v₀))`. -/
theorem natCrossEdges_sdiff_inter_neighborFinset (hG : G.CliqueFree 3)
    (v₀ : V) (X Y : Finset V) :
    natCrossEdges G (X \ G.neighborFinset v₀) (Y ∩ G.neighborFinset v₀) =
      natCrossEdges G X (Y ∩ G.neighborFinset v₀) := by
  have hX_disj : Disjoint (X ∩ G.neighborFinset v₀) (X \ G.neighborFinset v₀) :=
    Finset.disjoint_sdiff.mono_left Finset.inter_subset_right
  have hX_union : (X ∩ G.neighborFinset v₀) ∪ (X \ G.neighborFinset v₀) = X := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  conv_rhs => rw [← hX_union]
  rw [natCrossEdges_union_left G hX_disj,
    natCrossEdges_inter_neighborFinset_eq_zero G hG v₀ X Y, zero_add]

/-- Pointwise upper bound: for any `v₀ : V` in a triangle-free graph `G` and any `X Y : Finset V`,
`natCrossEdges G X (Y ∩ N(v₀)) + natCrossEdges G (X ∩ N(v₀)) Y ≤ natCrossEdges G X Y`. -/
theorem natCrossEdges_inter_add_inter_neighborFinset_le (hG : G.CliqueFree 3)
    (v₀ : V) (X Y : Finset V) :
    natCrossEdges G X (Y ∩ G.neighborFinset v₀) +
      natCrossEdges G (X ∩ G.neighborFinset v₀) Y ≤
      natCrossEdges G X Y := by
  have h1 := natCrossEdges_sdiff_inter_neighborFinset G hG v₀ X Y
  have h2 := natCrossEdges_sdiff_inter_neighborFinset G hG v₀ Y X
  rw [natCrossEdges_comm G (Y \ G.neighborFinset v₀), natCrossEdges_comm G Y] at h2
  have h3 := natCrossEdges_decomp_neighborFinset G hG v₀ X Y
  omega

/-- Averaged degree-sum ring inequality (`b_nf` in Regime III): for any `A X Y : Finset V` in a
triangle-free graph `G`,
`(∑ v₀ ∈ A, natCrossEdges G X (Y ∩ N(v₀))) + (∑ v₀ ∈ A, natCrossEdges G (X ∩ N(v₀)) Y) ≤
  A.card * natCrossEdges G X Y`. -/
theorem sum_natCrossEdges_inter_add_inter_neighborFinset_le (hG : G.CliqueFree 3)
    (A X Y : Finset V) :
    (∑ v₀ ∈ A, natCrossEdges G X (Y ∩ G.neighborFinset v₀)) +
      (∑ v₀ ∈ A, natCrossEdges G (X ∩ G.neighborFinset v₀) Y) ≤
      A.card * natCrossEdges G X Y := by
  rw [← Finset.sum_add_distrib]
  calc
    (∑ v₀ ∈ A, (natCrossEdges G X (Y ∩ G.neighborFinset v₀) +
        natCrossEdges G (X ∩ G.neighborFinset v₀) Y))
      ≤ ∑ _v₀ ∈ A, natCrossEdges G X Y :=
        Finset.sum_le_sum fun v₀ _ => natCrossEdges_inter_add_inter_neighborFinset_le G hG v₀ X Y
    _ = A.card * natCrossEdges G X Y := by rw [Finset.sum_const, smul_eq_mul]

/-- Exact quadratic weight identity for the neighborhood-complement completion (`b_nf` in Regime III)
`threePartWeight E₀ F₁ F₀₀ 1 q₁ q₀₀` when `E₀ ⊆ N(v₀)` and `F₁ ⊆ D_i` are independent sets. -/
theorem twoQuadWeight_nf_threePartWeight_eq
    {E₀ F₁ F₀₀ : Finset V}
    (hE₀F₁ : Disjoint E₀ F₁) (hE₀F₀₀ : Disjoint E₀ F₀₀) (hF₁F₀₀ : Disjoint F₁ F₀₀)
    (hE₀_indep : IsIndepFinset G E₀) (hF₁_indep : IsIndepFinset G F₁)
    (q₁ q₀₀ : ℝ) :
    twoQuadWeight G (threePartWeight E₀ F₁ F₀₀ 1 q₁ q₀₀) =
      2 * q₁ * (natCrossEdges G E₀ F₁ : ℝ) +
      2 * q₀₀ * (natCrossEdges G E₀ F₀₀ : ℝ) +
      2 * q₁ * q₀₀ * (natCrossEdges G F₁ F₀₀ : ℝ) +
      q₀₀ ^ 2 * (natTwoEdges G F₀₀ : ℝ) := by
  rw [twoQuadWeight_threePartWeight G hE₀F₁ hE₀F₀₀ hF₁F₀₀ 1 q₁ q₀₀,
    natTwoEdges_eq_zero_of_isIndepFinset G hE₀_indep,
    natTwoEdges_eq_zero_of_isIndepFinset G hF₁_indep]
  push_cast
  ring

/-
## Part 14: Exact Split-`A` Neighborhood Decomposition Identities (`build_split_half`)
-/

/-- For any vertex `w₁ : V` and `v₀ : V` in a triangle-free graph `G`, if `B₂ ∪ CD₁ ⊆ N(w₁)` and
`D₀₀` is disjoint from `B₂ ∪ CD₁`, then `B₂ ∪ CD₁` and `D₀₀ ∩ N(v₀)` are both independent sets, and
`natTwoEdges G ((B₂ ∪ CD₁) ∪ (D₀₀ ∩ N(v₀))) =
  2 * natCrossEdges G B₂ (D₀₀ ∩ N(v₀)) +
  2 * natCrossEdges G (CD₁ \ N(v₀)) (D₀₀ ∩ N(v₀))`. -/
theorem natTwoEdges_split_base_union_eq (hG : G.CliqueFree 3)
    (w₁ v₀ : V) {B₂ CD₁ D₀₀ : Finset V}
    (hB₂_CD₁ : Disjoint B₂ CD₁)
    (h_sub_w₁ : B₂ ∪ CD₁ ⊆ G.neighborFinset w₁)
    (h_disj_D₀₀ : Disjoint (B₂ ∪ CD₁) D₀₀) :
    natTwoEdges G ((B₂ ∪ CD₁) ∪ (D₀₀ ∩ G.neighborFinset v₀)) =
      2 * natCrossEdges G B₂ (D₀₀ ∩ G.neighborFinset v₀) +
      2 * natCrossEdges G (CD₁ \ G.neighborFinset v₀) (D₀₀ ∩ G.neighborFinset v₀) := by
  have h_indep_w₁ : IsIndepFinset G (B₂ ∪ CD₁) :=
    fun u hu v hv => isIndepFinset_neighborFinset G hG w₁ u (h_sub_w₁ hu) v (h_sub_w₁ hv)
  have h_indep_v₀ : IsIndepFinset G (D₀₀ ∩ G.neighborFinset v₀) :=
    Finset.inter_comm D₀₀ (G.neighborFinset v₀) ▸ isIndepFinset_neighborFinset_inter G hG v₀ D₀₀
  have h_disj_E : Disjoint (B₂ ∪ CD₁) (D₀₀ ∩ G.neighborFinset v₀) :=
    h_disj_D₀₀.mono_right Finset.inter_subset_left
  rw [natTwoEdges_union G h_disj_E,
    natTwoEdges_eq_zero_of_isIndepFinset G h_indep_w₁,
    natTwoEdges_eq_zero_of_isIndepFinset G h_indep_v₀,
    natCrossEdges_union_left G hB₂_CD₁,
    ← natCrossEdges_sdiff_inter_neighborFinset G hG v₀ CD₁ D₀₀]
  omega

/-- Completing `(B₂ ∪ CD₁) ∪ (C' ∩ N(v₀))` with `E₀₀ = D₀₀ ∩ N(v₀)` and `F₀₀ = D₀₀ \ N(v₀)`
using `threePartWeight U₀ E₀₀ F₀₀ 1 1 p_f`: since `E₀₀` is an independent set and `E₀₀ ∪ F₀₀ = D₀₀`,
the internal `D₀₀` contribution is `p_f * natTwoEdges G D₀₀ - p_f * (1 - p_f) * natTwoEdges G F₀₀`. -/
theorem twoQuadWeight_split_complete_F00_eq (hG : G.CliqueFree 3)
    (v₀ : V) {U₀ D₀₀ : Finset V} (hU₀_D₀₀ : Disjoint U₀ D₀₀) (p_f : ℝ) :
    let E₀₀ := D₀₀ ∩ G.neighborFinset v₀
    let F₀₀ := D₀₀ \ G.neighborFinset v₀
    twoQuadWeight G (threePartWeight U₀ E₀₀ F₀₀ 1 1 p_f) =
      (natTwoEdges G U₀ : ℝ) +
      2 * (natCrossEdges G U₀ E₀₀ : ℝ) +
      2 * p_f * (natCrossEdges G U₀ F₀₀ : ℝ) +
      p_f * (natTwoEdges G D₀₀ : ℝ) -
      p_f * (1 - p_f) * (natTwoEdges G F₀₀ : ℝ) := by
  intro E₀₀ F₀₀
  have hU₀E : Disjoint U₀ E₀₀ := hU₀_D₀₀.mono_right Finset.inter_subset_left
  have hU₀F : Disjoint U₀ F₀₀ := hU₀_D₀₀.mono_right Finset.sdiff_subset
  have hEF : Disjoint E₀₀ F₀₀ := Finset.disjoint_sdiff.mono_left Finset.inter_subset_right
  have hE_indep : IsIndepFinset G E₀₀ := by
    dsimp [E₀₀]
    rw [Finset.inter_comm]
    exact isIndepFinset_neighborFinset_inter G hG v₀ D₀₀
  have h_union : E₀₀ ∪ F₀₀ = D₀₀ := by
    ext x; simp only [E₀₀, F₀₀, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  rw [twoQuadWeight_threePartWeight_indep_mid G hU₀E hU₀F hEF hE_indep p_f, h_union]

/-
## Part 15: Variance-Improved Split-`A` Cross-Edge Inequality (`xy_1`, `xy_0`, `xy_p`)
-/

/-- By Cauchy-Schwarz on `x u - y u`, for any finite set `S` and `x y : ι → ℝ`,
`4 * |S| * (∑ u ∈ S, x u * y u) + (∑ u ∈ S, (x u + y u)) ^ 2 ≤
  4 * (∑ u ∈ S, x u) * (∑ u ∈ S, y u) + |S| * ∑ u ∈ S, (x u + y u) ^ 2`. -/
theorem four_mul_card_mul_sum_mul_le {ι : Type*} (S : Finset ι) (x y : ι → ℝ) :
    4 * (S.card : ℝ) * (∑ u ∈ S, x u * y u) + (∑ u ∈ S, (x u + y u)) ^ 2 ≤
      4 * (∑ u ∈ S, x u) * (∑ u ∈ S, y u) + (S.card : ℝ) * ∑ u ∈ S, (x u + y u) ^ 2 := by
  have h_cs := sq_sum_le_card_mul_sum_sq S (fun u => x u - y u)
  have h_diff_sum : (∑ u ∈ S, (x u - y u)) = (∑ u ∈ S, x u) - (∑ u ∈ S, y u) :=
    Finset.sum_sub_distrib _ _
  have h_add_sum : (∑ u ∈ S, (x u + y u)) = (∑ u ∈ S, x u) + (∑ u ∈ S, y u) :=
    Finset.sum_add_distrib
  have h_sq_id :
      (∑ u ∈ S, (x u + y u) ^ 2) - (∑ u ∈ S, (x u - y u) ^ 2) = 4 * ∑ u ∈ S, x u * y u := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by ring
  rw [h_diff_sum] at h_cs
  rw [h_add_sum]
  nlinarith

/-- Variance-improved Split-`A` cross-edge inequality (`xy_1`, `xy_0`, `xy_p` in Regime III):
for any `B₂ ⊆ A` and `S : Finset V`,
`4 * S.card * (∑ v₀ ∈ A \ B₂, natCrossEdges G B₂ (S ∩ N(v₀))) + (natCrossEdges G A S) ^ 2 ≤
  4 * natCrossEdges G (A \ B₂) S * natCrossEdges G B₂ S +
  S.card * ∑ u ∈ S, (G.neighborFinset u ∩ A).card ^ 2`. -/
theorem four_mul_card_mul_sum_natCrossEdges_sdiff_le {A B₂ : Finset V} (S : Finset V)
    (hB₂ : B₂ ⊆ A) :
    4 * S.card * (∑ v₀ ∈ A \ B₂, natCrossEdges G B₂ (S ∩ G.neighborFinset v₀)) +
      natCrossEdges G A S ^ 2 ≤
      4 * natCrossEdges G (A \ B₂) S * natCrossEdges G B₂ S +
      S.card * ∑ u ∈ S, (G.neighborFinset u ∩ A).card ^ 2 := by
  let x : V → ℝ := fun u => ((G.neighborFinset u ∩ (A \ B₂)).card : ℝ)
  let y : V → ℝ := fun u => ((G.neighborFinset u ∩ B₂).card : ℝ)
  have h_xy : ∀ u ∈ S, x u + y u = ((G.neighborFinset u ∩ A).card : ℝ) := by
    intro u _
    dsimp [x, y]
    have h_union :
        (G.neighborFinset u ∩ (A \ B₂)) ∪ (G.neighborFinset u ∩ B₂) = G.neighborFinset u ∩ A := by
      rw [← Finset.inter_union_distrib_left, Finset.sdiff_union_of_subset hB₂]
    have h_disj : Disjoint (G.neighborFinset u ∩ (A \ B₂)) (G.neighborFinset u ∩ B₂) :=
      Finset.disjoint_sdiff.symm.mono Finset.inter_subset_right Finset.inter_subset_right
    have h_add :
        (G.neighborFinset u ∩ (A \ B₂)).card + (G.neighborFinset u ∩ B₂).card =
          (G.neighborFinset u ∩ A).card := by
      rw [← Finset.card_union_of_disjoint h_disj, h_union]
    exact_mod_cast h_add
  have h_sum_x : (∑ u ∈ S, x u) = (natCrossEdges G (A \ B₂) S : ℝ) := by
    dsimp [x]
    rw [natCrossEdges_comm G (A \ B₂) S, natCrossEdges_eq_sum_card_neighborFinset]
    push_cast; rfl
  have h_sum_y : (∑ u ∈ S, y u) = (natCrossEdges G B₂ S : ℝ) := by
    dsimp [y]
    rw [natCrossEdges_comm G B₂ S, natCrossEdges_eq_sum_card_neighborFinset]
    push_cast; rfl
  have h_sum_xy : (∑ u ∈ S, (x u + y u)) = (natCrossEdges G A S : ℝ) := by
    rw [Finset.sum_congr rfl h_xy, natCrossEdges_comm G A S, natCrossEdges_eq_sum_card_neighborFinset]
    push_cast; rfl
  have h_sum_sq :
      (∑ u ∈ S, (x u + y u) ^ 2) = ((∑ u ∈ S, (G.neighborFinset u ∩ A).card ^ 2 : ℕ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun u hu => by rw [h_xy u hu]
  have h_sum_mul :
      (∑ u ∈ S, x u * y u) =
        ((∑ v₀ ∈ A \ B₂, natCrossEdges G B₂ (S ∩ G.neighborFinset v₀) : ℕ) : ℝ) := by
    rw [sum_natCrossEdges_inter_neighborFinset G (A \ B₂) B₂ S]
    dsimp [x, y]
    push_cast; rfl
  have h_ineq := four_mul_card_mul_sum_mul_le S x y
  rw [h_sum_x, h_sum_y, h_sum_xy, h_sum_sq, h_sum_mul] at h_ineq
  exact_mod_cast h_ineq

/-
## Part 16: Global `A - C - D` Averaging Identity and Top-Level Regime III Theorem (`regime_mid_alpha`)
-/

/-- Global degree-product averaging identity on `D = lowDegSet G A`:
combining `d_A(u) + d_C(u) + d_D(u) ≤ |A|` with `sum_natTwoEdges_sdiff_neighborFinset` yields
`2 * (∑ v₀ ∈ A, natCrossEdges G A (D ∩ N(v₀))) +
  2 * (∑ v₀ ∈ A, natCrossEdges G C (D ∩ N(v₀))) + A.card * natTwoEdges G D ≤
  2 * A.card * natCrossEdges G A D + ∑ v₀ ∈ A, natTwoEdges G (D \ N(v₀))`. -/
theorem sum_natCrossEdges_add_natTwoEdges_sdiff_le (hG : G.CliqueFree 3)
    (A : Finset V) (hA_max : ∀ J : Finset V, IsIndepFinset G J → J.card ≤ A.card) :
    let C := highDegSet G A
    let D := lowDegSet G A
    2 * (∑ v₀ ∈ A, natCrossEdges G A (D ∩ G.neighborFinset v₀)) +
      2 * (∑ v₀ ∈ A, natCrossEdges G C (D ∩ G.neighborFinset v₀)) +
      A.card * natTwoEdges G D ≤
      2 * A.card * natCrossEdges G A D +
      ∑ v₀ ∈ A, natTwoEdges G (D \ G.neighborFinset v₀) := by
  intro C D
  have hAC : Disjoint A C := disjoint_highDegSet G A
  have hAD : Disjoint A D := disjoint_lowDegSet_left G A
  have hCD : Disjoint C D := disjoint_lowDegSet_right G A
  have h_sum_AA := sum_natCrossEdges_inter_neighborFinset G A A D
  have h_sum_AC := sum_natCrossEdges_inter_neighborFinset G A C D
  have h_sdiff := sum_natTwoEdges_sdiff_neighborFinset G hG A D
  have h_pt : ∀ u ∈ D,
      (G.neighborFinset u ∩ A).card * (G.neighborFinset u ∩ A).card +
        (G.neighborFinset u ∩ A).card * (G.neighborFinset u ∩ C).card +
        (G.neighborFinset u ∩ A).card * (G.neighborFinset u ∩ D).card ≤
        (G.neighborFinset u ∩ A).card * A.card := by
    intro u _
    have h_deg := card_neighborFinset_inter_add_three_le G hG hA_max hAC hAD hCD u
    have h_mul := Nat.mul_le_mul_left (G.neighborFinset u ∩ A).card h_deg
    linarith
  have h_sum_le := Finset.sum_le_sum h_pt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← natCrossEdges_eq_sum_card_neighborFinset G D A, natCrossEdges_comm G D A] at h_sum_le
  rw [h_sum_AA, h_sum_AC]
  linarith

/-- Global degree sum bound on `D = lowDegSet G A`:
`natCrossEdges G A D + natCrossEdges G C D + natTwoEdges G D ≤ D.card * A.card`. -/
theorem natCrossEdges_add_natTwoEdges_lowDegSet_le (hG : G.CliqueFree 3)
    (A : Finset V) (hA_max : ∀ J : Finset V, IsIndepFinset G J → J.card ≤ A.card) :
    let C := highDegSet G A
    let D := lowDegSet G A
    natCrossEdges G A D + natCrossEdges G C D + natTwoEdges G D ≤ D.card * A.card := by
  intro C D
  have hAC : Disjoint A C := disjoint_highDegSet G A
  have hAD : Disjoint A D := disjoint_lowDegSet_left G A
  have hCD : Disjoint C D := disjoint_lowDegSet_right G A
  have h_pt : ∀ u ∈ D,
      (G.neighborFinset u ∩ A).card + (G.neighborFinset u ∩ C).card +
        (G.neighborFinset u ∩ D).card ≤ A.card :=
    fun u _ => card_neighborFinset_inter_add_three_le G hG hA_max hAC hAD hCD u
  have h_sum := Finset.sum_le_sum h_pt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    ← natCrossEdges_eq_sum_card_neighborFinset G D A, natCrossEdges_comm G D A,
    ← natCrossEdges_eq_sum_card_neighborFinset G D C, natCrossEdges_comm G D C,
    ← natTwoEdges_eq_sum_card_neighborFinset G D] at h_sum
  exact h_sum

/-- Every vertex in `C = highDegSet G A` has `2 * |N(z) ∩ D| ≤ |A|`, so
`2 * natCrossEdges G C D ≤ C.card * A.card`. -/
theorem two_mul_natCrossEdges_highDegSet_lowDegSet_le (hG : G.CliqueFree 3)
    (A : Finset V) (hA_max : ∀ J : Finset V, IsIndepFinset G J → J.card ≤ A.card) :
    let C := highDegSet G A
    let D := lowDegSet G A
    2 * natCrossEdges G C D ≤ C.card * A.card := by
  intro C D
  have hAD : Disjoint A D := disjoint_lowDegSet_left G A
  have h_pt : ∀ z ∈ C, 2 * (G.neighborFinset z ∩ D).card ≤ A.card := by
    intro z hz
    have hz' : A.card < 2 * (G.neighborFinset z ∩ A).card := by
      simp only [C, highDegSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      exact hz.2
    have h_add := card_neighborFinset_inter_add_two_le G hG hA_max hAD z
    omega
  have h_sum := Finset.sum_le_sum h_pt
  rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul,
    ← natCrossEdges_eq_sum_card_neighborFinset G C D] at h_sum
  exact h_sum

/-- Coupling inequality between `W = C ∪ D_top` and `W_bar = A ∪ D_bot`:
since every `u ∈ D_top` and `v ∈ D_bot` satisfy `d_A(v) ≤ d_A(u)` and
`d_A(u) + d_C(u) + d_{D_top}(u) ≤ |A|`, summing over `u ∈ D_top` and `v ∈ D_bot` yields
`D_top.card * natCrossEdges G A D_bot +
  D_bot.card * (natCrossEdges G C D_top + natTwoEdges G D_top) ≤
  D_top.card * D_bot.card * A.card`. -/
theorem mul_natCrossEdges_bot_add_top_le (hG : G.CliqueFree 3)
    (A : Finset V) (hA_max : ∀ J : Finset V, IsIndepFinset G J → J.card ≤ A.card)
    {D_top D_bot : Finset V} (hD_top_sub : D_top ⊆ lowDegSet G A)
    (h_ord : ∀ u ∈ D_top, ∀ v ∈ D_bot,
      (G.neighborFinset v ∩ A).card ≤ (G.neighborFinset u ∩ A).card) :
    let C := highDegSet G A
    D_top.card * natCrossEdges G A D_bot +
      D_bot.card * (natCrossEdges G C D_top + natTwoEdges G D_top) ≤
      D_top.card * D_bot.card * A.card := by
  intro C
  have hAC : Disjoint A C := disjoint_highDegSet G A
  have hAD : Disjoint A (lowDegSet G A) := disjoint_lowDegSet_left G A
  have hCD : Disjoint C (lowDegSet G A) := disjoint_lowDegSet_right G A
  have h_top_pt : ∀ u ∈ D_top,
      (G.neighborFinset u ∩ A).card + (G.neighborFinset u ∩ C).card +
        (G.neighborFinset u ∩ D_top).card ≤ A.card := by
    intro u hu
    have h_deg := card_neighborFinset_inter_add_three_le G hG hA_max hAC hAD hCD u
    have h_sub : (G.neighborFinset u ∩ D_top).card ≤ (G.neighborFinset u ∩ lowDegSet G A).card :=
      Finset.card_le_card (Finset.inter_subset_inter_left hD_top_sub)
    omega
  have h_sum_top := Finset.sum_le_sum h_top_pt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    ← natCrossEdges_eq_sum_card_neighborFinset G D_top A, natCrossEdges_comm G D_top A,
    ← natCrossEdges_eq_sum_card_neighborFinset G D_top C, natCrossEdges_comm G D_top C,
    ← natTwoEdges_eq_sum_card_neighborFinset G D_top] at h_sum_top
  have h_ord_sum :
      D_top.card * natCrossEdges G A D_bot ≤ D_bot.card * natCrossEdges G A D_top := by
    have h_v : ∀ v ∈ D_bot,
        D_top.card * (G.neighborFinset v ∩ A).card ≤ natCrossEdges G A D_top := by
      intro v hv
      have h_u : ∀ u ∈ D_top, (G.neighborFinset v ∩ A).card ≤ (G.neighborFinset u ∩ A).card :=
        fun u hu => h_ord u hu v hv
      have h_s := Finset.sum_le_sum h_u
      rw [Finset.sum_const, smul_eq_mul,
        ← natCrossEdges_eq_sum_card_neighborFinset G D_top A, natCrossEdges_comm G D_top A] at h_s
      exact h_s
    have h_sv := Finset.sum_le_sum h_v
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul,
      ← natCrossEdges_eq_sum_card_neighborFinset G D_bot A, natCrossEdges_comm G D_bot A] at h_sv
    exact h_sv
  have h_mul := Nat.mul_le_mul_left D_bot.card h_sum_top
  linarith

/-- Degree bound on `W_bar = A ∪ D_bot`: for any `D_bot : Finset V`, since every `v ∈ D_bot` has
`d_A(v) + d_{D_bot}(v) ≤ |A|`, summing over `v ∈ D_bot` yields
`natCrossEdges G A D_bot + natTwoEdges G D_bot ≤ D_bot.card * A.card`. -/
theorem natCrossEdges_add_natTwoEdges_bot_le (hG : G.CliqueFree 3)
    (A : Finset V) (hA_max : ∀ J : Finset V, IsIndepFinset G J → J.card ≤ A.card)
    {D_bot : Finset V} (hAD_bot : Disjoint A D_bot) :
    natCrossEdges G A D_bot + natTwoEdges G D_bot ≤ D_bot.card * A.card := by
  have h_pt : ∀ v ∈ D_bot,
      (G.neighborFinset v ∩ A).card + (G.neighborFinset v ∩ D_bot).card ≤ A.card :=
    fun v _ => card_neighborFinset_inter_add_two_le G hG hA_max hAD_bot v
  have h_sum := Finset.sum_le_sum h_pt
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    ← natCrossEdges_eq_sum_card_neighborFinset G D_bot A, natCrossEdges_comm G D_bot A,
    ← natTwoEdges_eq_sum_card_neighborFinset G D_bot] at h_sum
  exact h_sum

/-- Maximum-degree upper bound on `W = C ∪ D_top` (`b_W_1` in Regime III):
for any nonempty `D_top : Finset V`, there exists `w_top ∈ D_top` such that
`2 * natCrossEdges G C D_top + natTwoEdges G D_top ≤
  D_top.card * (2 * (G.neighborFinset w_top ∩ C).card + (G.neighborFinset w_top ∩ D_top).card)`. -/
theorem exists_max_deg_W_top (C : Finset V) {D_top : Finset V} (hD_top : D_top.Nonempty) :
    ∃ w_top ∈ D_top,
      2 * natCrossEdges G C D_top + natTwoEdges G D_top ≤
        D_top.card *
          (2 * (G.neighborFinset w_top ∩ C).card + (G.neighborFinset w_top ∩ D_top).card) := by
  obtain ⟨w_top, hw_top, h_max⟩ :=
    Finset.exists_max_image D_top
      (fun u => 2 * (G.neighborFinset u ∩ C).card + (G.neighborFinset u ∩ D_top).card) hD_top
  refine ⟨w_top, hw_top, ?_⟩
  have h_sum := Finset.sum_le_sum h_max
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul,
    ← natCrossEdges_eq_sum_card_neighborFinset G D_top C, natCrossEdges_comm G D_top C,
    ← natTwoEdges_eq_sum_card_neighborFinset G D_top] at h_sum
  exact h_sum

/-- For any subset `S ⊆ D`, if every adjacent pair `u, v ∈ D` satisfies `d_D(u) + d_D(v) ≤ M`,
then `2 * natTwoEdges G S ≤ S.card * M`. -/
theorem two_mul_natTwoEdges_sub_le_of_adj_deg_sum_le {S D : Finset V} (hSD : S ⊆ D) (M : ℕ)
    (hM : ∀ u ∈ D, ∀ v ∈ D, G.Adj u v →
      (G.neighborFinset u ∩ D).card + (G.neighborFinset v ∩ D).card ≤ M) :
    2 * natTwoEdges G S ≤ S.card * M := by
  refine two_mul_natTwoEdges_le_of_adj_deg_sum_le G S M fun u hu v hv huv => ?_
  have hu_le : (G.neighborFinset u ∩ S).card ≤ (G.neighborFinset u ∩ D).card :=
    Finset.card_le_card (Finset.inter_subset_inter_left hSD)
  have hv_le : (G.neighborFinset v ∩ S).card ≤ (G.neighborFinset v ∩ D).card :=
    Finset.card_le_card (Finset.inter_subset_inter_left hSD)
  have h_uv := hM u (hSD hu) v (hSD hv) huv
  omega

/-- For any subset `B_sub ⊆ A`, since `C` and `D` are disjoint and `D = D₁ ∪ D₂ ∪ D₀₀` is a partition
into pairwise disjoint sets, summing `d_C(v₀) + d_D(v₀) ≤ |A|` over `v₀ ∈ B_sub` yields
`natCrossEdges G B_sub C + natCrossEdges G B_sub D₁ +
  natCrossEdges G B_sub D₂ + natCrossEdges G B_sub D₀₀ ≤ B_sub.card * A.card`. -/
theorem natCrossEdges_split_sub_add_le (hG : G.CliqueFree 3)
    (A : Finset V) (hA_max : ∀ J : Finset V, IsIndepFinset G J → J.card ≤ A.card)
    {B_sub C D D₁ D₂ D₀₀ : Finset V}
    (hCD : Disjoint C D) (hD₁₂ : Disjoint D₁ D₂)
    (hD₁₀₀ : Disjoint D₁ D₀₀) (hD₂₀₀ : Disjoint D₂ D₀₀)
    (hD_union : D₁ ∪ D₂ ∪ D₀₀ = D) :
    natCrossEdges G B_sub C + natCrossEdges G B_sub D₁ +
      natCrossEdges G B_sub D₂ + natCrossEdges G B_sub D₀₀ ≤
      B_sub.card * A.card := by
  have hD₁₂_₀₀ : Disjoint (D₁ ∪ D₂) D₀₀ := Finset.disjoint_union_left.mpr ⟨hD₁₀₀, hD₂₀₀⟩
  have hD_decomp :
      natCrossEdges G B_sub D₁ + natCrossEdges G B_sub D₂ + natCrossEdges G B_sub D₀₀ =
        natCrossEdges G B_sub D := by
    rw [← natCrossEdges_union_right G hD₁₂, ← natCrossEdges_union_right G hD₁₂_₀₀, hD_union]
  have h_pt : ∀ v₀ ∈ B_sub,
      (G.neighborFinset v₀ ∩ C).card + (G.neighborFinset v₀ ∩ D).card ≤ A.card :=
    fun v₀ _ => card_neighborFinset_inter_add_two_le G hG hA_max hCD v₀
  have h_sum := Finset.sum_le_sum h_pt
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    ← natCrossEdges_eq_sum_card_neighborFinset G B_sub C,
    ← natCrossEdges_eq_sum_card_neighborFinset G B_sub D] at h_sum
  omega

/-- For any `B_sub ⊆ A`, `X : Finset V`, and `S ⊆ lowDegSet G A`, since every `u ∈ S` has
`2 * |N(u) ∩ B_sub| ≤ 2 * |N(u) ∩ A| ≤ |A|`, double-counting yields
`2 * ∑ v₀ ∈ B_sub, natCrossEdges G X (S ∩ N(v₀)) ≤ A.card * natCrossEdges G X S`. -/
theorem two_mul_sum_natCrossEdges_inter_lowDegSet_le
    {A B_sub X S : Finset V} (hB_sub : B_sub ⊆ A) (hS : S ⊆ lowDegSet G A) :
    2 * (∑ v₀ ∈ B_sub, natCrossEdges G X (S ∩ G.neighborFinset v₀)) ≤
      A.card * natCrossEdges G X S := by
  rw [sum_natCrossEdges_inter_neighborFinset G B_sub X S, Finset.mul_sum,
    natCrossEdges_comm G X S, natCrossEdges_eq_sum_card_neighborFinset G S X, Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  have h_le1 : (G.neighborFinset u ∩ B_sub).card ≤ (G.neighborFinset u ∩ A).card :=
    Finset.card_le_card (Finset.inter_subset_inter_left hB_sub)
  have h_le2 : 2 * (G.neighborFinset u ∩ A).card ≤ A.card :=
    two_mul_deg_le_of_mem_lowDegSet G (hS hu)
  have h_2 : 2 * (G.neighborFinset u ∩ B_sub).card ≤ A.card := by omega
  have h_mul := Nat.mul_le_mul_right (G.neighborFinset u ∩ X).card h_2
  linarith

/-- Non-adjacency capacity bound (`d1^2 * (b_avg - x_D1_avg)` and `e_NC_F00` in Regime III):
for any `B_sub X S : Finset V` in a triangle-free graph `G`, since `X ∩ N(v₀)` has no edges to
`S ∩ N(v₀)`, `natCrossEdges G X (S ∩ N(v₀)) ≤ (X \ N(v₀)).card * S.card`, so summing over `v₀ ∈ B_sub`
gives `(∑ v₀ ∈ B_sub, natCrossEdges G X (S ∩ N(v₀))) + natCrossEdges G B_sub X * S.card ≤
  B_sub.card * X.card * S.card`. -/
theorem sum_natCrossEdges_inter_add_card_mul_le (hG : G.CliqueFree 3)
    (B_sub X S : Finset V) :
    (∑ v₀ ∈ B_sub, natCrossEdges G X (S ∩ G.neighborFinset v₀)) +
      natCrossEdges G B_sub X * S.card ≤
      B_sub.card * X.card * S.card := by
  have h_pt : ∀ v₀ ∈ B_sub,
      natCrossEdges G X (S ∩ G.neighborFinset v₀) +
        (G.neighborFinset v₀ ∩ X).card * S.card ≤ X.card * S.card := by
    intro v₀ _
    rw [← natCrossEdges_sdiff_inter_neighborFinset G hG v₀ X S]
    have h_le1 :
        natCrossEdges G (X \ G.neighborFinset v₀) (S ∩ G.neighborFinset v₀) ≤
          (X \ G.neighborFinset v₀).card * (S ∩ G.neighborFinset v₀).card :=
      natCrossEdges_le_card_mul_card G _ _
    have h_le2 : (S ∩ G.neighborFinset v₀).card ≤ S.card :=
      Finset.card_le_card Finset.inter_subset_left
    have h_mul :
        (X \ G.neighborFinset v₀).card * (S ∩ G.neighborFinset v₀).card ≤
          (X \ G.neighborFinset v₀).card * S.card :=
      Nat.mul_le_mul_left _ h_le2
    have h_card :
        (X \ G.neighborFinset v₀).card + (G.neighborFinset v₀ ∩ X).card = X.card := by
      rw [Finset.inter_comm, Finset.card_sdiff_add_card_inter]
    nlinarith
  have h_sum := Finset.sum_le_sum h_pt
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, smul_eq_mul, ← mul_assoc,
    ← natCrossEdges_eq_sum_card_neighborFinset G B_sub X] at h_sum
  exact h_sum

/-- Complement-neighborhood cross-edge capacity bound (`e_NC_F00` and `e_NCl_F1` in `b_nf`):
for any `B_sub X S : Finset V`, since `natCrossEdges G (X ∩ N(v₀)) (S \ N(v₀)) ≤ X.card * (S \ N(v₀)).card`,
summing over `v₀ ∈ B_sub` yields
`(∑ v₀ ∈ B_sub, natCrossEdges G (X ∩ N(v₀)) (S \ N(v₀))) + X.card * natCrossEdges G B_sub S ≤
  B_sub.card * X.card * S.card`. -/
theorem sum_natCrossEdges_inter_sdiff_add_card_mul_le
    (B_sub X S : Finset V) :
    (∑ v₀ ∈ B_sub, natCrossEdges G (X ∩ G.neighborFinset v₀) (S \ G.neighborFinset v₀)) +
      X.card * natCrossEdges G B_sub S ≤
      B_sub.card * X.card * S.card := by
  have h_pt : ∀ v₀ ∈ B_sub,
      natCrossEdges G (X ∩ G.neighborFinset v₀) (S \ G.neighborFinset v₀) +
        X.card * (G.neighborFinset v₀ ∩ S).card ≤ X.card * S.card := by
    intro v₀ _
    have h_le1 :
        natCrossEdges G (X ∩ G.neighborFinset v₀) (S \ G.neighborFinset v₀) ≤
          (X ∩ G.neighborFinset v₀).card * (S \ G.neighborFinset v₀).card :=
      natCrossEdges_le_card_mul_card G _ _
    have h_le2 : (X ∩ G.neighborFinset v₀).card ≤ X.card :=
      Finset.card_le_card Finset.inter_subset_left
    have h_mul :
        (X ∩ G.neighborFinset v₀).card * (S \ G.neighborFinset v₀).card ≤
          X.card * (S \ G.neighborFinset v₀).card :=
      Nat.mul_le_mul_right _ h_le2
    have h_card :
        (S \ G.neighborFinset v₀).card + (G.neighborFinset v₀ ∩ S).card = S.card := by
      rw [Finset.inter_comm, Finset.card_sdiff_add_card_inter]
    nlinarith
  have h_sum := Finset.sum_le_sum h_pt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, ← mul_assoc,
    ← natCrossEdges_eq_sum_card_neighborFinset G B_sub S] at h_sum
  exact h_sum

/-- High-degree cross-edge bound (`c1 * (0.5 * alpha) * (b_avg - 0.5 * alpha)` in `bsh`):
for any `B_sub : Finset V`, `C₁ ⊆ highDegSet G A`, and `S ⊆ lowDegSet G A`, since every `z ∈ C₁`
has `2 * |N(z) ∩ S| ≤ 2 * |N(z) ∩ lowDegSet G A| ≤ |A|`,
`2 * (∑ v₀ ∈ B_sub, natCrossEdges G C₁ (S ∩ N(v₀))) + natCrossEdges G B_sub C₁ * A.card ≤
  B_sub.card * C₁.card * A.card`. -/
theorem two_mul_sum_natCrossEdges_highDegSet_sdiff_le (hG : G.CliqueFree 3)
    (A : Finset V) (hA_max : ∀ J : Finset V, IsIndepFinset G J → J.card ≤ A.card)
    {B_sub C₁ S : Finset V} (hC₁ : C₁ ⊆ highDegSet G A) (hS : S ⊆ lowDegSet G A) :
    2 * (∑ v₀ ∈ B_sub, natCrossEdges G C₁ (S ∩ G.neighborFinset v₀)) +
      natCrossEdges G B_sub C₁ * A.card ≤
      B_sub.card * C₁.card * A.card := by
  have hAD : Disjoint A (lowDegSet G A) := disjoint_lowDegSet_left G A
  have h_z_deg : ∀ z ∈ C₁, 2 * (G.neighborFinset z ∩ S).card ≤ A.card := by
    intro z hz
    have hzC := hC₁ hz
    simp only [highDegSet, Finset.mem_filter, Finset.mem_univ, true_and] at hzC
    have h_add := card_neighborFinset_inter_add_two_le G hG hA_max hAD z
    have h_sub : (G.neighborFinset z ∩ S).card ≤ (G.neighborFinset z ∩ lowDegSet G A).card :=
      Finset.card_le_card (Finset.inter_subset_inter_left hS)
    omega
  have h_pt : ∀ v₀ ∈ B_sub,
      2 * natCrossEdges G C₁ (S ∩ G.neighborFinset v₀) +
        (G.neighborFinset v₀ ∩ C₁).card * A.card ≤ C₁.card * A.card := by
    intro v₀ _
    rw [← natCrossEdges_sdiff_inter_neighborFinset G hG v₀ C₁ S]
    have h_sdiff_le :
        2 * natCrossEdges G (C₁ \ G.neighborFinset v₀) (S ∩ G.neighborFinset v₀) ≤
          (C₁ \ G.neighborFinset v₀).card * A.card := by
      rw [natCrossEdges_eq_sum_card_neighborFinset G (C₁ \ G.neighborFinset v₀), Finset.mul_sum]
      calc
        (∑ z ∈ C₁ \ G.neighborFinset v₀, 2 * (G.neighborFinset z ∩ (S ∩ G.neighborFinset v₀)).card)
          ≤ ∑ _z ∈ C₁ \ G.neighborFinset v₀, A.card := by
            refine Finset.sum_le_sum fun z hz => ?_
            have h_inter :
                (G.neighborFinset z ∩ (S ∩ G.neighborFinset v₀)).card ≤
                  (G.neighborFinset z ∩ S).card :=
              Finset.card_le_card (Finset.inter_subset_inter_left Finset.inter_subset_left)
            have hz_le := h_z_deg z (Finset.sdiff_subset hz)
            omega
        _ = (C₁ \ G.neighborFinset v₀).card * A.card := by rw [Finset.sum_const, smul_eq_mul]
    have h_card :
        (C₁ \ G.neighborFinset v₀).card + (G.neighborFinset v₀ ∩ C₁).card = C₁.card := by
      rw [Finset.inter_comm, Finset.card_sdiff_add_card_inter]
    nlinarith
  have h_sum := Finset.sum_le_sum h_pt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, smul_eq_mul,
    ← mul_assoc, ← natCrossEdges_eq_sum_card_neighborFinset G B_sub C₁] at h_sum
  exact h_sum

/-- For any `C₁ ⊆ highDegSet G A`, since every `z ∈ C₁` has `|A| < 2 * |N(z) ∩ A|`,
`C₁.card * A.card ≤ 2 * natCrossEdges G A C₁`. -/
theorem card_mul_le_two_mul_natCrossEdges_highDegSet
    {A C₁ : Finset V} (hC₁ : C₁ ⊆ highDegSet G A) :
    C₁.card * A.card ≤ 2 * natCrossEdges G A C₁ := by
  have h_pt : ∀ z ∈ C₁, A.card ≤ 2 * (G.neighborFinset z ∩ A).card := by
    intro z hz
    have hzC := hC₁ hz
    simp only [highDegSet, Finset.mem_filter, Finset.mem_univ, true_and] at hzC
    omega
  have h_sum := Finset.sum_le_sum h_pt
  rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum,
    ← natCrossEdges_eq_sum_card_neighborFinset G C₁ A, natCrossEdges_comm G C₁ A] at h_sum
  exact h_sum

/-- When `B₂ ⊆ A`, `B₁ = A \ B₂`, and `natCrossEdges G B₂ C₁ = 0`, we have
`natCrossEdges G A C₁ = natCrossEdges G B₁ C₁`, so `C₁ ⊆ highDegSet G A` implies
`4 * (∑ v₀ ∈ B₁, natCrossEdges G C₁ (S ∩ N(v₀))) + C₁.card * A.card ^ 2 ≤
  2 * B₁.card * C₁.card * A.card`. -/
theorem four_mul_sum_natCrossEdges_highDegSet_sdiff_le (hG : G.CliqueFree 3)
    (A : Finset V) (hA_max : ∀ J : Finset V, IsIndepFinset G J → J.card ≤ A.card)
    {B₂ C₁ S : Finset V} (hB₂ : B₂ ⊆ A) (hC₁ : C₁ ⊆ highDegSet G A)
    (hS : S ⊆ lowDegSet G A) (hB₂_C₁ : natCrossEdges G B₂ C₁ = 0) :
    4 * (∑ v₀ ∈ A \ B₂, natCrossEdges G C₁ (S ∩ G.neighborFinset v₀)) +
      C₁.card * A.card ^ 2 ≤
      2 * (A \ B₂).card * C₁.card * A.card := by
  have h1 := two_mul_sum_natCrossEdges_highDegSet_sdiff_le G hG A hA_max hC₁ hS (B_sub := A \ B₂)
  have h2 := card_mul_le_two_mul_natCrossEdges_highDegSet G hC₁
  have h_decomp : natCrossEdges G A C₁ = natCrossEdges G (A \ B₂) C₁ + natCrossEdges G B₂ C₁ := by
    conv_lhs => rw [← Finset.sdiff_union_of_subset hB₂]
    exact natCrossEdges_union_left G Finset.disjoint_sdiff.symm
  rw [h_decomp, hB₂_C₁, add_zero] at h2
  have h2_mul := Nat.mul_le_mul_right A.card h2
  nlinarith

/-- Universal cross-edge bound into `S ∩ N(v₀)` (`(c1 + d1) * x_D00` in `bsh`):
for any `B_sub X S : Finset V`, since `natCrossEdges G X (S ∩ N(v₀)) ≤ X.card * (S ∩ N(v₀)).card`,
summing over `v₀ ∈ B_sub` yields
`∑ v₀ ∈ B_sub, natCrossEdges G X (S ∩ N(v₀)) ≤ X.card * natCrossEdges G B_sub S`. -/
theorem sum_natCrossEdges_inter_le_card_mul_natCrossEdges
    (B_sub X S : Finset V) :
    (∑ v₀ ∈ B_sub, natCrossEdges G X (S ∩ G.neighborFinset v₀)) ≤
      X.card * natCrossEdges G B_sub S := by
  have h_pt : ∀ v₀ ∈ B_sub,
      natCrossEdges G X (S ∩ G.neighborFinset v₀) ≤
        X.card * (G.neighborFinset v₀ ∩ S).card := by
    intro v₀ _
    rw [Finset.inter_comm S (G.neighborFinset v₀)]
    exact natCrossEdges_le_card_mul_card G X (G.neighborFinset v₀ ∩ S)
  calc
    (∑ v₀ ∈ B_sub, natCrossEdges G X (S ∩ G.neighborFinset v₀))
      ≤ ∑ v₀ ∈ B_sub, X.card * (G.neighborFinset v₀ ∩ S).card := Finset.sum_le_sum h_pt
    _ = X.card * natCrossEdges G B_sub S := by
      rw [← Finset.mul_sum, ← natCrossEdges_eq_sum_card_neighborFinset G B_sub S]

/-- Symmetry of averaged Split-`A` cross-edges (`h1A` vs `h12B` in Regime III):
for any `B₁ B₂ S : Finset V`,
`∑ v₀ ∈ B₁, natCrossEdges G B₂ (S ∩ N(v₀)) = ∑ v₀ ∈ B₂, natCrossEdges G B₁ (S ∩ N(v₀))`. -/
theorem sum_natCrossEdges_inter_neighborFinset_comm
    (B₁ B₂ S : Finset V) :
    (∑ v₀ ∈ B₁, natCrossEdges G B₂ (S ∩ G.neighborFinset v₀)) =
      ∑ v₀ ∈ B₂, natCrossEdges G B₁ (S ∩ G.neighborFinset v₀) := by
  rw [sum_natCrossEdges_inter_neighborFinset G B₁ B₂ S,
    sum_natCrossEdges_inter_neighborFinset G B₂ B₁ S]
  refine Finset.sum_congr rfl fun u _ => Nat.mul_comm _ _

/-- Dual upper bound on averaged Split-`A` cross-edges (`y0_p * b1` in `xy_1` and `e_cross_2B`):
`∑ v₀ ∈ B₁, natCrossEdges G B₂ (S ∩ N(v₀)) ≤ B₁.card * natCrossEdges G B₂ S`. -/
theorem sum_natCrossEdges_inter_le_card_mul_natCrossEdges_right
    (B₁ B₂ S : Finset V) :
    (∑ v₀ ∈ B₁, natCrossEdges G B₂ (S ∩ G.neighborFinset v₀)) ≤
      B₁.card * natCrossEdges G B₂ S := by
  rw [sum_natCrossEdges_inter_neighborFinset_comm G B₁ B₂ S]
  exact sum_natCrossEdges_inter_le_card_mul_natCrossEdges G B₂ B₁ S

omit [Fintype V] in
/-- Partition of `A`-cross-edges across `A = (A \ B₂) ∪ B₂`:
for any `B₂ ⊆ A` and `S : Finset V`,
`natCrossEdges G (A \ B₂) S + natCrossEdges G B₂ S = natCrossEdges G A S`. -/
theorem natCrossEdges_sdiff_add_eq
    {A B₂ : Finset V} (S : Finset V) (hB₂ : B₂ ⊆ A) :
    natCrossEdges G (A \ B₂) S + natCrossEdges G B₂ S = natCrossEdges G A S := by
  conv_rhs => rw [← Finset.sdiff_union_of_subset hB₂]
  exact (natCrossEdges_union_left G Finset.disjoint_sdiff.symm).symm

/-- Exact neighborhood-split decomposition for `e_cross_2B` (`h12B` in Regime III):
for any `B_avg X S : Finset V`,
`(∑ v₀ ∈ B_avg, natCrossEdges G X (S \ N(v₀))) +
  (∑ v₀ ∈ B_avg, natCrossEdges G X (S ∩ N(v₀))) = B_avg.card * natCrossEdges G X S`. -/
theorem sum_natCrossEdges_sdiff_add_inter_eq
    (B_avg X S : Finset V) :
    (∑ v₀ ∈ B_avg, natCrossEdges G X (S \ G.neighborFinset v₀)) +
      (∑ v₀ ∈ B_avg, natCrossEdges G X (S ∩ G.neighborFinset v₀)) =
      B_avg.card * natCrossEdges G X S := by
  rw [← Finset.sum_add_distrib]
  have h_pt : ∀ v₀ ∈ B_avg,
      natCrossEdges G X (S \ G.neighborFinset v₀) +
        natCrossEdges G X (S ∩ G.neighborFinset v₀) = natCrossEdges G X S := by
    intro v₀ _
    have h_disj : Disjoint (S \ G.neighborFinset v₀) (S ∩ G.neighborFinset v₀) :=
      Finset.disjoint_sdiff_inter _ _
    rw [← natCrossEdges_union_right G h_disj, Finset.sdiff_union_inter]
  rw [Finset.sum_congr rfl h_pt, Finset.sum_const, smul_eq_mul]

/-- Monotonicity corollary of `sum_natCrossEdges_sdiff_add_inter_eq`:
`∑ v₀ ∈ B_avg, natCrossEdges G X (S \ N(v₀)) ≤ B_avg.card * natCrossEdges G X S`. -/
theorem sum_natCrossEdges_sdiff_le
    (B_avg X S : Finset V) :
    (∑ v₀ ∈ B_avg, natCrossEdges G X (S \ G.neighborFinset v₀)) ≤
      B_avg.card * natCrossEdges G X S := by
  have h := sum_natCrossEdges_sdiff_add_inter_eq G B_avg X S
  omega

/-- Binomial expansion of `∑ v₀ ∈ A, natCrossEdges G A (S ∩ N(v₀))` across `A = (A \ B₂) ∪ B₂`:
`(∑ v₀ ∈ A \ B₂, natCrossEdges G (A \ B₂) (S ∩ N(v₀))) +
  2 * (∑ v₀ ∈ B₂, natCrossEdges G (A \ B₂) (S ∩ N(v₀))) +
  (∑ v₀ ∈ B₂, natCrossEdges G B₂ (S ∩ N(v₀))) =
  ∑ v₀ ∈ A, natCrossEdges G A (S ∩ N(v₀))`. -/
theorem sum_natCrossEdges_split_sq_eq
    {A B₂ : Finset V} (S : Finset V) (hB₂ : B₂ ⊆ A) :
    (∑ v₀ ∈ A \ B₂, natCrossEdges G (A \ B₂) (S ∩ G.neighborFinset v₀)) +
      2 * (∑ v₀ ∈ B₂, natCrossEdges G (A \ B₂) (S ∩ G.neighborFinset v₀)) +
      (∑ v₀ ∈ B₂, natCrossEdges G B₂ (S ∩ G.neighborFinset v₀)) =
      ∑ v₀ ∈ A, natCrossEdges G A (S ∩ G.neighborFinset v₀) := by
  rw [sum_natCrossEdges_inter_neighborFinset G (A \ B₂) (A \ B₂) S,
    sum_natCrossEdges_inter_neighborFinset G B₂ (A \ B₂) S,
    sum_natCrossEdges_inter_neighborFinset G B₂ B₂ S,
    sum_natCrossEdges_inter_neighborFinset G A A S,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h_union :
      (G.neighborFinset u ∩ (A \ B₂)) ∪ (G.neighborFinset u ∩ B₂) = G.neighborFinset u ∩ A := by
    rw [← Finset.inter_union_distrib_left, Finset.sdiff_union_of_subset hB₂]
  have h_disj : Disjoint (G.neighborFinset u ∩ (A \ B₂)) (G.neighborFinset u ∩ B₂) :=
    Finset.disjoint_sdiff.symm.mono Finset.inter_subset_right Finset.inter_subset_right
  have h_add :
      (G.neighborFinset u ∩ (A \ B₂)).card + (G.neighborFinset u ∩ B₂).card =
        (G.neighborFinset u ∩ A).card := by
    rw [← Finset.card_union_of_disjoint h_disj, h_union]
  rw [← h_add]
  ring

/-- Combining `natCrossEdges_highDegSet_add_lowDegSet_le` and
`card_mul_le_two_mul_natCrossEdges_highDegSet`:
`(highDegSet G A).card * A.card + 2 * natCrossEdges G A (lowDegSet G A) ≤ 2 * A.card * A.card`. -/
theorem two_mul_natCrossEdges_lowDegSet_add_card_mul_le (hG : G.CliqueFree 3)
    (A : Finset V) (hA_indep : IsIndepFinset G A)
    (hA_max : ∀ J : Finset V, IsIndepFinset G J → J.card ≤ A.card) :
    (highDegSet G A).card * A.card + 2 * natCrossEdges G A (lowDegSet G A) ≤
      2 * A.card * A.card := by
  have h1 := natCrossEdges_highDegSet_add_lowDegSet_le G hG hA_max hA_indep
  have h2 := card_mul_le_two_mul_natCrossEdges_highDegSet G (Finset.Subset.refl (highDegSet G A))
  nlinarith

/-- Ordering inequality between `D_bot` and `D_top`: if every `v ∈ D_bot` and `u ∈ D_top`
satisfies `d_A(v) ≤ d_A(u)`, then
`D_top.card * natCrossEdges G A D_bot ≤ D_bot.card * natCrossEdges G A D_top`. -/
theorem mul_natCrossEdges_bot_le_mul_natCrossEdges_top
    (A D_top D_bot : Finset V)
    (h_ord : ∀ u ∈ D_top, ∀ v ∈ D_bot,
      (G.neighborFinset v ∩ A).card ≤ (G.neighborFinset u ∩ A).card) :
    D_top.card * natCrossEdges G A D_bot ≤ D_bot.card * natCrossEdges G A D_top := by
  have h_inner : ∀ u ∈ D_top,
      natCrossEdges G A D_bot ≤ D_bot.card * (G.neighborFinset u ∩ A).card := by
    intro u hu
    exact natCrossEdges_le_card_mul_of_deg_le G A D_bot
      (G.neighborFinset u ∩ A).card (fun v hv => h_ord u hu v hv)
  have h_sum := Finset.sum_le_sum h_inner
  rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum,
    ← natCrossEdges_eq_sum_card_neighborFinset G D_top A,
    natCrossEdges_comm G D_top A] at h_sum
  exact h_sum

/-- In Regime III (`4 * |V| < 25 * |A|` and `5 * |A| < 2 * |V|`), every triangle-free graph `G`
with maximum independent set `A` admits an induced subgraph on `V'` with
`2 * |V'| + 1 ≥ |V|` and `50 * |E(G[V'])| ≤ |V|^2`. -/
theorem regime_mid_alpha (hG : G.CliqueFree 3)
    (A : Finset V) (hA_indep : IsIndepFinset G A)
    (hA_max : ∀ J : Finset V, IsIndepFinset G J → J.card ≤ A.card)
    (hA_low : 4 * Fintype.card V < 25 * A.card)
    (hA_high : 5 * A.card < 2 * Fintype.card V) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  let C := highDegSet G A
  let D := lowDegSet G A
  obtain ⟨D_top, D_bot, hD_top_sub, hD_bot_eq, hD_disj, hD_union,
    hD_top_card, hD_bot_card, h_ord, hW_sparse, hWbar_sparse⟩ :=
    exists_complementary_halves_W_Wbar G hG A hA_indep hA_max hA_high
  by_cases hW : 25 * (2 * natCrossEdges G C D_top + natTwoEdges G D_top) ≤ Fintype.card V ^ 2
  · exact hW_sparse hW
  · by_cases hWbar : 25 * (2 * natCrossEdges G A D_bot + natTwoEdges G D_bot) ≤ Fintype.card V ^ 2
    · exact hWbar_sparse hWbar
    · have hD_bot_sub : D_bot ⊆ D := hD_bot_eq ▸ Finset.sdiff_subset
      have hAD_bot_disj : Disjoint A D_bot := (disjoint_lowDegSet_left G A).mono_right hD_bot_sub
      have h2C : 2 * C.card < Fintype.card V := two_mul_card_highDegSet_lt G hG A hA_max hA_high
      have hD_top_pos : 0 < D_top.card := by
        change D_top.card = (Fintype.card V + 1) / 2 - C.card at hD_top_card
        omega
      obtain ⟨w_top, hw_top_mem, hW_top_bound⟩ :=
        exists_max_deg_W_top G C (Finset.card_pos.mp hD_top_pos)
      have hD_bot_mantel := two_mul_natTwoEdges_le_card_sq G hG D_bot
      have hWbar_deg := natCrossEdges_add_natTwoEdges_bot_le G hG A hA_max hAD_bot_disj
      have h_coupling := mul_natCrossEdges_bot_add_top_le G hG A hA_max hD_top_sub h_ord
      have h_avg_sdiff := sum_natCrossEdges_add_natTwoEdges_sdiff_le G hG A hA_max
      have h_deg_D := natCrossEdges_add_natTwoEdges_lowDegSet_le G hG A hA_max
      have h_deg_CD := two_mul_natCrossEdges_highDegSet_lowDegSet_le G hG A hA_max
      have h_deg_ACD := natCrossEdges_highDegSet_add_lowDegSet_le G hG hA_max hA_indep
      have h_deg_AD_bound := two_mul_natCrossEdges_lowDegSet_add_card_mul_le G hG A hA_indep hA_max
      have h_ord_AD := mul_natCrossEdges_bot_le_mul_natCrossEdges_top G A D_top D_bot h_ord
      rcases exists_max_deg_sum_adj_or_indep G D with hD_indep | ⟨w₁, hw₁D, w₂, hw₂D, hw₁₂, hD_max_edge⟩
      · have hD_le_A : D.card ≤ A.card := hA_max D hD_indep
        have hC_le_A : C.card ≤ A.card := hA_max C (isIndepFinset_high_degree G hG A)
        have hACD : A.card + C.card + D.card = Fintype.card V :=
          card_add_card_highDegSet_add_card_lowDegSet G A
        have hD_top_indep : IsIndepFinset G D_top := hD_indep.mono G hD_top_sub
        have hD_bot_indep : IsIndepFinset G D_bot :=
          hD_indep.mono G (hD_bot_eq ▸ Finset.sdiff_subset)
        have hD_zero : natTwoEdges G D = 0 :=
          natTwoEdges_eq_zero_of_isIndepFinset G hD_indep
        have hD_top_zero : natTwoEdges G D_top = 0 :=
          natTwoEdges_eq_zero_of_isIndepFinset G hD_top_indep
        have hD_bot_zero : natTwoEdges G D_bot = 0 :=
          natTwoEdges_eq_zero_of_isIndepFinset G hD_bot_indep
        have hCD_top_le : natCrossEdges G C D_top ≤ natCrossEdges G C D := by
          rw [natCrossEdges_comm G C D_top, natCrossEdges_comm G C D,
            natCrossEdges_eq_sum_card_neighborFinset, natCrossEdges_eq_sum_card_neighborFinset]
          exact Finset.sum_le_sum_of_subset hD_top_sub
        have hAD_bot_le : 2 * natCrossEdges G A D_bot ≤ A.card * D_bot.card :=
          two_mul_natCrossEdges_le_of_deg_le G A D_bot (fun u hu =>
            two_mul_deg_le_of_mem_lowDegSet G ((hD_bot_eq ▸ Finset.sdiff_subset) hu))
        have h_coup_indep :
            D_top.card * natCrossEdges G A D_bot + D_bot.card * natCrossEdges G C D_top ≤
              D_top.card * D_bot.card * A.card := by
          dsimp only [C, D] at h_coupling
          rw [hD_top_zero, add_zero] at h_coupling
          exact h_coupling
        have hW_indep : Fintype.card V ^ 2 < 50 * natCrossEdges G C D_top := by
          omega
        have hWbar_indep : Fintype.card V ^ 2 < 50 * natCrossEdges G A D_bot := by
          omega
        have h_n_le_3a : Fintype.card V ≤ 3 * A.card := by
          omega
        have h_n2_lt_25ca : Fintype.card V ^ 2 < 25 * (C.card * A.card) := by
          change 2 * natCrossEdges G C D ≤ C.card * A.card at h_deg_CD
          omega
        have h_n2_lt_25ad_bot : Fintype.card V ^ 2 < 25 * (A.card * D_bot.card) := by
          omega
        have hD_card_split : D_top.card + D_bot.card = D.card := by
          rw [← Finset.card_union_of_disjoint hD_disj, hD_union]
        have h_coup_n2 :
            D.card * Fintype.card V ^ 2 ≤
              50 * D_top.card * D_bot.card * A.card := by
          have h1 := Nat.mul_le_mul_left D_top.card (le_of_lt hWbar_indep)
          have h2 := Nat.mul_le_mul_left D_bot.card (le_of_lt hW_indep)
          have h3 := Nat.mul_le_mul_left 50 h_coup_indep
          nlinarith
        sorry
      · obtain ⟨hD₁₂_disj, hD₁₀₀_disj, hD₂₀₀_disj, hD_part_union, hD_part_card,
          hD₁_indep, hD₂_indep, hB₂₁_indep, hB₂₂_indep, hC₁_indep, hC₂_indep,
          hB₂₁_C₁, hB₂₁_D₂, hC₁_D₂, hB₂₂_C₂, hB₂₂_D₁, hC₂_D₁⟩ :=
          adj_neighborhood_extraction G hG hw₁₂ A C D
        let D₁ := G.neighborFinset w₂ ∩ D
        let D₂ := G.neighborFinset w₁ ∩ D
        let D₀₀ := D \ (D₁ ∪ D₂)
        let D₀₀_top := D₀₀ ∩ D_top
        let D₀₀_bot := D₀₀ ∩ D_bot
        let B₂₁ := G.neighborFinset w₁ ∩ A
        let B₂₂ := G.neighborFinset w₂ ∩ A
        let B₁₁ := A \ B₂₁
        let B₁₂ := A \ B₂₂
        have hCD_disj : Disjoint C D := disjoint_lowDegSet_right G A
        have hB₂₁_deg :=
          natCrossEdges_split_sub_add_le G hG A hA_max hCD_disj
            hD₁₂_disj hD₁₀₀_disj hD₂₀₀_disj hD_part_union
            (B_sub := B₂₁)
        have hB₁₁_deg :=
          natCrossEdges_split_sub_add_le G hG A hA_max hCD_disj
            hD₁₂_disj hD₁₀₀_disj hD₂₀₀_disj hD_part_union
            (B_sub := B₁₁)
        have hB₂₂_deg :=
          natCrossEdges_split_sub_add_le G hG A hA_max hCD_disj
            hD₁₂_disj hD₁₀₀_disj hD₂₀₀_disj hD_part_union
            (B_sub := B₂₂)
        have hB₁₂_deg :=
          natCrossEdges_split_sub_add_le G hG A hA_max hCD_disj
            hD₁₂_disj hD₁₀₀_disj hD₂₀₀_disj hD_part_union
            (B_sub := B₁₂)
        have hD₀₀_sub : D₀₀ ⊆ D := Finset.sdiff_subset
        have hD₀₀_bot_sub : D₀₀_bot ⊆ D :=
          Finset.inter_subset_left.trans hD₀₀_sub
        have hAD₁_disj : Disjoint A D₁ :=
          (disjoint_lowDegSet_left G A).mono_right Finset.inter_subset_right
        have hAD₂_disj : Disjoint A D₂ :=
          (disjoint_lowDegSet_left G A).mono_right Finset.inter_subset_right
        have hCD₁_disj : Disjoint C D₁ :=
          (disjoint_lowDegSet_right G A).mono_right Finset.inter_subset_right
        have hCD₂_disj : Disjoint C D₂ :=
          (disjoint_lowDegSet_right G A).mono_right Finset.inter_subset_right
        have hD₁_cap :=
          natCrossEdges_four_add_natTwoEdges_le G hG hA_max
            (disjoint_highDegSet G A) hAD₂_disj hCD₂_disj hAD₁_disj hCD₁_disj hD₁₂_disj.symm
        have hD₂_cap :=
          natCrossEdges_four_add_natTwoEdges_le G hG hA_max
            (disjoint_highDegSet G A) hAD₁_disj hCD₁_disj hAD₂_disj hCD₂_disj hD₁₂_disj
        have hD₁₂_cross := natCrossEdges_le_card_mul_card G D₁ D₂
        have hAD₀₀_disj : Disjoint A D₀₀ :=
          (disjoint_lowDegSet_left G A).mono_right hD₀₀_sub
        have hCD₀₀_disj : Disjoint C D₀₀ :=
          (disjoint_lowDegSet_right G A).mono_right hD₀₀_sub
        have hAD₀₀_top_disj : Disjoint A D₀₀_top :=
          hAD₀₀_disj.mono_right Finset.inter_subset_left
        have hCD₀₀_top_disj : Disjoint C D₀₀_top :=
          hCD₀₀_disj.mono_right Finset.inter_subset_left
        have hAD₀₀_bot_disj : Disjoint A D₀₀_bot :=
          hAD₀₀_disj.mono_right Finset.inter_subset_left
        have hCD₀₀_bot_disj : Disjoint C D₀₀_bot :=
          hCD₀₀_disj.mono_right Finset.inter_subset_left
        have hD₁₂_top_bot_disj : Disjoint ((D₁ ∪ D₂) ∪ D₀₀_top) D₀₀_bot := by
          refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
          · exact hD₁₀₀_disj.mono_right Finset.inter_subset_left
          · exact hD₂₀₀_disj.mono_right Finset.inter_subset_left
          · exact hD_disj.mono Finset.inter_subset_right Finset.inter_subset_right
        have hA_other_disj : Disjoint A ((D₁ ∪ D₂) ∪ D₀₀_top) :=
          Finset.disjoint_union_right.mpr
            ⟨Finset.disjoint_union_right.mpr ⟨hAD₁_disj, hAD₂_disj⟩, hAD₀₀_top_disj⟩
        have hC_other_disj : Disjoint C ((D₁ ∪ D₂) ∪ D₀₀_top) :=
          Finset.disjoint_union_right.mpr
            ⟨Finset.disjoint_union_right.mpr ⟨hCD₁_disj, hCD₂_disj⟩, hCD₀₀_top_disj⟩
        have hD₀₀_bot_cap :=
          natCrossEdges_four_add_natTwoEdges_le G hG hA_max
            (disjoint_highDegSet G A) hA_other_disj hC_other_disj
            hAD₀₀_bot_disj hCD₀₀_bot_disj hD₁₂_top_bot_disj
        have hD₀₀_deg := natCrossEdges_add_natTwoEdges_bot_le G hG A hA_max hAD₀₀_disj
        have hD₀₀_top_deg := natCrossEdges_add_natTwoEdges_bot_le G hG A hA_max hAD₀₀_top_disj
        have hD₀₀_bot_deg := natCrossEdges_add_natTwoEdges_bot_le G hG A hA_max hAD₀₀_bot_disj
        have hD₀₀_bot_mantel := two_mul_natTwoEdges_le_card_sq G hG D₀₀_bot
        have hD_edges_le :
            2 * natTwoEdges G D ≤
              D.card * ((G.neighborFinset w₁ ∩ D).card + (G.neighborFinset w₂ ∩ D).card) :=
          two_mul_natTwoEdges_le_of_adj_deg_sum_le G D
            ((G.neighborFinset w₁ ∩ D).card + (G.neighborFinset w₂ ∩ D).card) hD_max_edge
        have hD_bot_edges_le :
            2 * natTwoEdges G D_bot ≤
              D_bot.card * ((G.neighborFinset w₁ ∩ D).card + (G.neighborFinset w₂ ∩ D).card) :=
          two_mul_natTwoEdges_sub_le_of_adj_deg_sum_le G hD_bot_sub
            ((G.neighborFinset w₁ ∩ D).card + (G.neighborFinset w₂ ∩ D).card) hD_max_edge
        have hD₀₀_edges_le :
            2 * natTwoEdges G D₀₀ ≤
              D₀₀.card * ((G.neighborFinset w₁ ∩ D).card + (G.neighborFinset w₂ ∩ D).card) :=
          two_mul_natTwoEdges_sub_le_of_adj_deg_sum_le G hD₀₀_sub
            ((G.neighborFinset w₁ ∩ D).card + (G.neighborFinset w₂ ∩ D).card) hD_max_edge
        have hD₀₀_bot_edges_le :
            2 * natTwoEdges G D₀₀_bot ≤
              D₀₀_bot.card * ((G.neighborFinset w₁ ∩ D).card + (G.neighborFinset w₂ ∩ D).card) :=
          two_mul_natTwoEdges_sub_le_of_adj_deg_sum_le G hD₀₀_bot_sub
            ((G.neighborFinset w₁ ∩ D).card + (G.neighborFinset w₂ ∩ D).card) hD_max_edge
        have h_w₁_deg :
            (G.neighborFinset w₁ ∩ A).card + (G.neighborFinset w₁ ∩ C).card +
              (G.neighborFinset w₁ ∩ D).card ≤ A.card :=
          card_neighborFinset_inter_add_three_le G hG hA_max
            (disjoint_highDegSet G A) (disjoint_lowDegSet_left G A) (disjoint_lowDegSet_right G A) w₁
        have h_w₂_deg :
            (G.neighborFinset w₂ ∩ A).card + (G.neighborFinset w₂ ∩ C).card +
              (G.neighborFinset w₂ ∩ D).card ≤ A.card :=
          card_neighborFinset_inter_add_three_le G hG hA_max
            (disjoint_highDegSet G A) (disjoint_lowDegSet_left G A) (disjoint_lowDegSet_right G A) w₂
        have h_sdiff_D₀₀ := sum_natTwoEdges_sdiff_neighborFinset G hG A D₀₀
        have h_var_D₀₀_w₁ :=
          four_mul_card_mul_sum_natCrossEdges_sdiff_le G D₀₀ (Finset.inter_subset_right : B₂₁ ⊆ A)
        have h_var_D₀₀_w₂ :=
          four_mul_card_mul_sum_natCrossEdges_sdiff_le G D₀₀ (Finset.inter_subset_right : B₂₂ ⊆ A)
        have h_nf_ring_w₁ := sum_natCrossEdges_inter_add_inter_neighborFinset_le G hG A D₁ D₀₀
        have h_nf_ring_w₂ := sum_natCrossEdges_inter_add_inter_neighborFinset_le G hG A D₂ D₀₀
        have h_e10_B₁₁ :=
          two_mul_sum_natCrossEdges_inter_lowDegSet_le G
            (Finset.sdiff_subset : B₁₁ ⊆ A) hD₀₀_sub (X := D₁)
        have h_e10_B₂₁ :=
          two_mul_sum_natCrossEdges_inter_lowDegSet_le G
            (Finset.inter_subset_right : B₂₁ ⊆ A) hD₀₀_sub (X := D₁)
        have h_e10_B₁₂ :=
          two_mul_sum_natCrossEdges_inter_lowDegSet_le G
            (Finset.sdiff_subset : B₁₂ ⊆ A) hD₀₀_sub (X := D₂)
        have h_e10_B₂₂ :=
          two_mul_sum_natCrossEdges_inter_lowDegSet_le G
            (Finset.inter_subset_right : B₂₂ ⊆ A) hD₀₀_sub (X := D₂)
        have h_cap_D₁_B₁₁ := sum_natCrossEdges_inter_add_card_mul_le G hG B₁₁ D₁ D₀₀
        have h_cap_D₁_B₂₁ := sum_natCrossEdges_inter_add_card_mul_le G hG B₂₁ D₁ D₀₀
        have h_cap_D₂_B₁₂ := sum_natCrossEdges_inter_add_card_mul_le G hG B₁₂ D₂ D₀₀
        have h_cap_D₂_B₂₂ := sum_natCrossEdges_inter_add_card_mul_le G hG B₂₂ D₂ D₀₀
        let C₁ := G.neighborFinset w₁ ∩ C
        let C₂ := G.neighborFinset w₂ ∩ C
        have h_nf_C₁_D₁ := sum_natCrossEdges_inter_sdiff_add_card_mul_le G A C₁ D₁
        have h_nf_C₂_D₂ := sum_natCrossEdges_inter_sdiff_add_card_mul_le G A C₂ D₂
        have h_nf_C₁_top := sum_natCrossEdges_inter_sdiff_add_card_mul_le G A C₁ D₀₀_top
        have h_nf_C₁_bot := sum_natCrossEdges_inter_sdiff_add_card_mul_le G A C₁ D₀₀_bot
        have h_c1_B₁₁ :=
          two_mul_sum_natCrossEdges_highDegSet_sdiff_le G hG A hA_max
            (Finset.inter_subset_right : C₁ ⊆ C) hD₀₀_sub (B_sub := B₁₁)
        have h_c1_B₂₁ :=
          two_mul_sum_natCrossEdges_highDegSet_sdiff_le G hG A hA_max
            (Finset.inter_subset_right : C₁ ⊆ C) hD₀₀_sub (B_sub := B₂₁)
        have h_c2_B₁₂ :=
          two_mul_sum_natCrossEdges_highDegSet_sdiff_le G hG A hA_max
            (Finset.inter_subset_right : C₂ ⊆ C) hD₀₀_sub (B_sub := B₁₂)
        have h_c2_B₂₂ :=
          two_mul_sum_natCrossEdges_highDegSet_sdiff_le G hG A hA_max
            (Finset.inter_subset_right : C₂ ⊆ C) hD₀₀_sub (B_sub := B₂₂)
        have h_c1_B₁₁_quad :=
          four_mul_sum_natCrossEdges_highDegSet_sdiff_le G hG A hA_max
            (Finset.inter_subset_right : B₂₁ ⊆ A) (Finset.inter_subset_right : C₁ ⊆ C)
            hD₀₀_sub hB₂₁_C₁
        have h_c2_B₁₂_quad :=
          four_mul_sum_natCrossEdges_highDegSet_sdiff_le G hG A hA_max
            (Finset.inter_subset_right : B₂₂ ⊆ A) (Finset.inter_subset_right : C₂ ⊆ C)
            hD₀₀_sub hB₂₂_C₂
        have h_cd1_B₁₁ := sum_natCrossEdges_inter_le_card_mul_natCrossEdges G B₁₁ (C₁ ∪ D₁) D₀₀
        have h_cd1_B₂₁ := sum_natCrossEdges_inter_le_card_mul_natCrossEdges G B₂₁ (C₁ ∪ D₁) D₀₀
        have h_cd2_B₁₂ := sum_natCrossEdges_inter_le_card_mul_natCrossEdges G B₁₂ (C₂ ∪ D₂) D₀₀
        have h_cd2_B₂₂ := sum_natCrossEdges_inter_le_card_mul_natCrossEdges G B₂₂ (C₂ ∪ D₂) D₀₀
        have h_xy1_le_b2 := sum_natCrossEdges_inter_le_card_mul_natCrossEdges G B₁₁ B₂₁ D₀₀
        have h_xy1_le_b1 := sum_natCrossEdges_inter_le_card_mul_natCrossEdges_right G B₁₁ B₂₁ D₀₀
        have h_xyp_le_b2 := sum_natCrossEdges_inter_le_card_mul_natCrossEdges G B₂₁ B₂₁ D₀₀
        have h_xy1_symm := sum_natCrossEdges_inter_neighborFinset_comm G B₁₁ B₂₁ D₀₀
        let C₀₀ := C \ (C₁ ∪ C₂)
        have h_xyCl_w₁ :=
          four_mul_card_mul_sum_natCrossEdges_sdiff_le G C₀₀ (Finset.inter_subset_right : B₂₁ ⊆ A)
        have h_xyCl_b2 := sum_natCrossEdges_inter_le_card_mul_natCrossEdges G B₁₁ B₂₁ C₀₀
        have h_xyCl_b1 := sum_natCrossEdges_inter_le_card_mul_natCrossEdges_right G B₁₁ B₂₁ C₀₀
        have h_xyCl_p := sum_natCrossEdges_inter_le_card_mul_natCrossEdges G B₂₁ B₂₁ C₀₀
        have h_split_D₁ := natCrossEdges_sdiff_add_eq G D₁ (Finset.inter_subset_right : B₂₁ ⊆ A)
        have h_split_D₂ := natCrossEdges_sdiff_add_eq G D₂ (Finset.inter_subset_right : B₂₂ ⊆ A)
        have h_split_D₀₀_w₁ := natCrossEdges_sdiff_add_eq G D₀₀ (Finset.inter_subset_right : B₂₁ ⊆ A)
        have h_split_D₀₀_w₂ := natCrossEdges_sdiff_add_eq G D₀₀ (Finset.inter_subset_right : B₂₂ ⊆ A)
        have h_split_C₀₀_w₁ := natCrossEdges_sdiff_add_eq G C₀₀ (Finset.inter_subset_right : B₂₁ ⊆ A)
        have h_split_C₀₀_w₂ := natCrossEdges_sdiff_add_eq G C₀₀ (Finset.inter_subset_right : B₂₂ ⊆ A)
        have h_2B_w₁ := sum_natCrossEdges_sdiff_add_inter_eq G B₂₁ B₁₁ D₁
        have h_2B_w₂ := sum_natCrossEdges_sdiff_add_inter_eq G B₂₂ B₁₂ D₂
        have h_2B_le_w₁ := sum_natCrossEdges_sdiff_le G B₂₁ B₁₁ D₁
        have h_2B_le_w₂ := sum_natCrossEdges_sdiff_le G B₂₂ B₁₂ D₂
        have h_sq_split_D₁ :=
          sum_natCrossEdges_split_sq_eq G D₁ (Finset.inter_subset_right : B₂₁ ⊆ A)
        have h_sq_split_D₂ :=
          sum_natCrossEdges_split_sq_eq G D₂ (Finset.inter_subset_right : B₂₂ ⊆ A)
        have h_sq_split_D₀₀_w₁ :=
          sum_natCrossEdges_split_sq_eq G D₀₀ (Finset.inter_subset_right : B₂₁ ⊆ A)
        have h_sq_split_D₀₀_w₂ :=
          sum_natCrossEdges_split_sq_eq G D₀₀ (Finset.inter_subset_right : B₂₂ ⊆ A)
        sorry

end Erdos128
