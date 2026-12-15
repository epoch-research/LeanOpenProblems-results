import Submission.Basic
import Submission.WeightedPosa
import Submission.ProbTools

/-!
# Deterministic Cycle-Edge Decomposition of `(ε, γ)`-Sparse Graphs

This module proves that every `(ε, γ)`-sparse graph `G` on `n = |V|` vertices (`0 < ε < 1`,
`0 < γ`) admits an edge-disjoint decomposition into at most `C(ε, γ) * n` simple cycles and
single edges, where `C(ε, γ)` depends only on `ε` and `γ`.

The proof combines:
1. Core peeling (`core_peeling_aux`) at threshold `τ = e / (2 n)` to extract a nonempty
   subgraph `H_core` of minimum degree `≥ e / (2 n) ≥ 2`.
2. Weighted Pósa (`weighted_posa`) with constant vertex weight `1 / t` to find a simple cycle
   of length `L ≥ (e / (12 γ n))^(1 / (1 - ε))`.
3. A continuous concave potential `Ψ(e)` whose decrease on removing such a cycle is at least `1`,
   bounding the total number of cycles and edges by `⌊Ψ(e(G))⌋ ≤ C(ε, γ) * n`.
-/

namespace Erdos184

open SimpleGraph

section SparseDecomp

/-- Auxiliary real inequality: for `α > 0` and `0 < u' ≤ u`,
`u'^(-α) - u^(-α) ≥ α * u^(-α - 1) * (u - u')`. -/
private lemma rpow_neg_sub_ge {α u' u : ℝ} (hα : 0 < α) (hu' : 0 < u') (hle : u' ≤ u) :
    α * u ^ (-α - 1) * (u - u') ≤ u' ^ (-α) - u ^ (-α) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  have hcont : ContinuousOn (fun x : ℝ => x ^ (-α)) (Set.Icc u' u) := by
    intro x hx
    exact (Real.continuousAt_rpow_const x (-α) (Or.inl (ne_of_gt (lt_of_lt_of_le hu' hx.1)))).continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo u' u, HasDerivAt (fun t : ℝ => t ^ (-α)) ((-α) * x ^ (-α - 1)) x := by
    intro x hx
    exact Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (lt_trans hu' hx.1)))
  obtain ⟨c, ⟨hc1, hc2⟩, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (-α))
    (fun x => (-α) * x ^ (-α - 1)) hlt hcont hderiv
  have hpos_sub : 0 < u - u' := sub_pos.mpr hlt
  have heq : u' ^ (-α) - u ^ (-α) = α * c ^ (-α - 1) * (u - u') := by
    have hmul := congrArg (fun z => z * (u - u')) hslope
    rw [div_mul_cancel₀ _ (ne_of_gt hpos_sub)] at hmul
    linarith
  rw [heq]
  have hc_pos : 0 < c := lt_trans hu' hc1
  have hrpow : u ^ (-α - 1) ≤ c ^ (-α - 1) :=
    Real.rpow_le_rpow_of_nonpos hc_pos (le_of_lt hc2) (by linarith)
  have h1 : α * u ^ (-α - 1) ≤ α * c ^ (-α - 1) :=
    mul_le_mul_of_nonneg_left hrpow (le_of_lt hα)
  exact mul_le_mul_of_nonneg_right h1 (le_of_lt hpos_sub)

open Classical in
/-- Existence of a long simple cycle in a sufficiently dense `(ε, γ)`-sparse graph. -/
private lemma exists_long_cycle_of_sparse {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ε γ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hγ : 0 < γ)
    (hsp : IsEpsGammaSparse G ε γ)
    (hn : 0 < Fintype.card V)
    (he : max 4 (24 * γ) * (Fintype.card V : ℝ) < (G.edgeFinset.card : ℝ)) :
    ∃ (l : List V) (hl : l ≠ []),
      l.Nodup ∧ l.IsChain G.Adj ∧ 3 ≤ l.length ∧ G.Adj (l.getLast hl) (l.head hl) ∧
      ((G.edgeFinset.card : ℝ) / (12 * γ * (Fintype.card V : ℝ))) ^ (1 / (1 - ε)) ≤ (l.length : ℝ) := by
  set n : ℝ := (Fintype.card V : ℝ)
  set e : ℝ := (G.edgeFinset.card : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  have h4n : 4 * n < e := by
    have : 4 * n ≤ max 4 (24 * γ) * n := mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hn_pos)
    linarith
  have h24n : 24 * γ * n < e := by
    have : 24 * γ * n ≤ max 4 (24 * γ) * n := mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt hn_pos)
    linarith
  have he_pos : 0 < e := by linarith
  -- Step 1: Core peeling at threshold `τ = e / (2 * n) > 2`.
  set τ : ℝ := e / (2 * n)
  have hτ_gt2 : 2 < τ := by
    dsimp [τ]
    rw [lt_div_iff₀ (by positivity)]
    linarith
  obtain ⟨V_core, _, hVc_deg, hVc_edges⟩ := core_peeling_aux G Finset.univ τ (by linarith)
  set H : SimpleGraph V := inducedSubgraph G (V_core : Set V)
  have hH_le : H ≤ G := fun _ _ h => h.2.2
  have hG_univ : inducedSubgraph G ((Finset.univ : Finset V) : Set V) = G := by
    ext u v; simp [inducedSubgraph]
  have hdiff_lt : ((G \ H).edgeFinset.card : ℝ) < e := by
    have hcard_eq : (inducedSubgraph G ((Finset.univ : Finset V) : Set V) \ H).edgeFinset.card =
        (G \ H).edgeFinset.card := by
      rw [hG_univ]
    rw [← hcard_eq]
    have hsub_le : ((Finset.univ \ V_core).card : ℝ) ≤ n := by
      dsimp [n]
      exact_mod_cast Finset.card_le_univ (Finset.univ \ V_core)
    calc ((inducedSubgraph G ((Finset.univ : Finset V) : Set V) \ H).edgeFinset.card : ℝ)
        ≤ τ * ((Finset.univ \ V_core).card : ℝ) := hVc_edges
      _ ≤ τ * n := mul_le_mul_of_nonneg_left hsub_le (by linarith)
      _ = e / 2 := by dsimp [τ]; field_simp
      _ < e := by linarith
  have hH_ne : H.edgeSet.Nonempty := by
    have hadd : (G \ H).edgeFinset.card + H.edgeFinset.card = G.edgeFinset.card := by
      convert edgeFinset_card_sdiff_add hH_le
    have hlt_nat : (G \ H).edgeFinset.card < G.edgeFinset.card := by
      have : ((G \ H).edgeFinset.card : ℝ) < (G.edgeFinset.card : ℝ) := hdiff_lt
      exact_mod_cast this
    have hH_pos : 0 < H.edgeFinset.card := by omega
    obtain ⟨ed, hed⟩ := Finset.card_pos.mp hH_pos
    exact ⟨ed, SimpleGraph.mem_edgeFinset.mp hed⟩
  have hH_deg_Vc : ∀ v ∈ V_core, τ ≤ (H.degree v : ℝ) := by
    intro v hv
    have heq : H.neighborFinset v = G.neighborFinset v ∩ V_core := by
      ext u
      simp only [mem_neighborFinset, Finset.mem_inter]
      change (v ∈ V_core ∧ u ∈ V_core ∧ G.Adj v u) ↔ (G.Adj v u ∧ u ∈ V_core)
      constructor
      · intro ⟨_, hu, huv⟩; exact ⟨huv, hu⟩
      · intro ⟨huv, hu⟩; exact ⟨hv, hu, huv⟩
    rw [SimpleGraph.degree, heq]
    exact hVc_deg v hv
  have hH_deg_out : ∀ v, v ∉ V_core → H.degree v = 0 := by
    intro v hv
    rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    rw [mem_neighborFinset] at hu
    exact hv hu.1
  have hH_min : ∀ v : V, H.degree v = 0 ∨ 2 ≤ H.degree v := by
    intro v
    by_cases hv : v ∈ V_core
    · right
      have hgt : (2 : ℝ) < (H.degree v : ℝ) := lt_of_lt_of_le hτ_gt2 (hH_deg_Vc v hv)
      have hnat : 2 < H.degree v := by exact_mod_cast hgt
      omega
    · left; exact hH_deg_out v hv
  -- Step 2: Apply Weighted Pósa with constant weight `1 / t`.
  set t : ℝ := (e / (12 * γ * n)) ^ (1 / (1 - ε))
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  by_contra hno
  push Not at hno
  have hnocyc_H : ∀ (l : List V) (hl : l ≠ []),
      l.Nodup → l.IsChain H.Adj → 3 ≤ l.length → H.Adj (l.getLast hl) (l.head hl) →
      ∑ _v ∈ l.toFinset, (1 / t) < 1 := by
    intro l hl hnd hch hlen hadj
    have hchG : l.IsChain G.Adj := List.IsChain.imp (fun _ _ h => hH_le h) hch
    have hadjG : G.Adj (l.getLast hl) (l.head hl) := hH_le hadj
    have hlt := hno l hl hnd hchG hlen hadjG
    have hcard : l.toFinset.card = l.length := List.toFinset_card_of_nodup hnd
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
    rw [mul_one_div, div_lt_one ht_pos]
    exact hlt
  obtain ⟨S, hSne, hSdeg2, hUcard, hsumU⟩ :=
    weighted_posa H hH_ne hH_min (fun _ => 1 / t) (fun _ => by positivity) hnocyc_H
  set N_S : Finset V := Finset.univ.filter (fun u => ∃ v ∈ S, H.Adj v u)
  set U : Finset V := S ∪ N_S
  have hU_lt_t : (U.card : ℝ) < t := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_lt_one ht_pos] at hsumU
    exact hsumU
  have hS_sub_Vc : S ⊆ V_core := by
    intro v hv
    by_contra hv_not
    have h0 := hH_deg_out v hv_not
    have h2 := hSdeg2 v hv
    omega
  have hS_sub_U : S ⊆ U := Finset.subset_union_left
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := by
    obtain ⟨v, hv⟩ := hSne
    exact_mod_cast Finset.card_pos.mpr ⟨v, hS_sub_U hv⟩
  -- Lower bound on `∑ v ∈ S, H.degree v` vs sparsity upper bound on `G[U]`.
  have hsum_deg_le : ∑ v ∈ S, H.degree v ≤ 2 * (inducedSubgraph G (U : Set V)).edgeFinset.card := by
    have hdeg_le : ∀ v ∈ S, H.degree v ≤ (inducedSubgraph H (U : Set V)).degree v := by
      intro v hv
      rw [SimpleGraph.degree, SimpleGraph.degree]
      refine Finset.card_le_card fun u hu => ?_
      rw [mem_neighborFinset] at hu ⊢
      exact ⟨hS_sub_U hv, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, hu⟩), hu⟩
    have hsub_le : inducedSubgraph H (U : Set V) ≤ inducedSubgraph G (U : Set V) :=
      fun _ _ ⟨hu, hv, h⟩ => ⟨hu, hv, hH_le h⟩
    have hedge_le : (inducedSubgraph H (U : Set V)).edgeFinset.card ≤
        (inducedSubgraph G (U : Set V)).edgeFinset.card :=
      Finset.card_le_card (SimpleGraph.edgeFinset_mono hsub_le)
    calc ∑ v ∈ S, H.degree v
        ≤ ∑ v ∈ S, (inducedSubgraph H (U : Set V)).degree v := Finset.sum_le_sum hdeg_le
      _ ≤ ∑ v : V, (inducedSubgraph H (U : Set V)).degree v :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = 2 * (inducedSubgraph H (U : Set V)).edgeFinset.card :=
          SimpleGraph.sum_degrees_eq_twice_card_edges _
      _ ≤ 2 * (inducedSubgraph G (U : Set V)).edgeFinset.card := by omega
  have hS_lb : (S.card : ℝ) * τ ≤ ∑ v ∈ S, (H.degree v : ℝ) := by
    calc (S.card : ℝ) * τ
        = ∑ _v ∈ S, τ := by simp
      _ ≤ ∑ v ∈ S, (H.degree v : ℝ) := Finset.sum_le_sum fun v hv => hH_deg_Vc v (hS_sub_Vc hv)
  have hU_ne : U.Nonempty := hSne.mono hS_sub_U
  have hsp_U := hsp U hU_ne
  have hsum_deg_leR : (∑ v ∈ S, (H.degree v : ℝ)) ≤ 2 * γ * (U.card : ℝ) ^ (2 - ε) := by
    have h1 : (∑ v ∈ S, (H.degree v : ℝ)) ≤
        2 * ((inducedSubgraph G (U : Set V)).edgeFinset.card : ℝ) := by exact_mod_cast hsum_deg_le
    linarith
  have hU3S : (U.card : ℝ) < 3 * (S.card : ℝ) := by exact_mod_cast hUcard
  have hchain : (U.card : ℝ) / 3 * τ < 2 * γ * (U.card : ℝ) ^ (2 - ε) := by
    have h1 : (U.card : ℝ) / 3 * τ < (S.card : ℝ) * τ := by
      have : (U.card : ℝ) / 3 < (S.card : ℝ) := by linarith
      exact mul_lt_mul_of_pos_right this (by linarith)
    linarith
  -- Cancel `(U.card : ℝ)` to get `e / (12 * γ * n) < (U.card : ℝ) ^ (1 - ε)`.
  have hpow_split : (U.card : ℝ) ^ (2 - ε) = (U.card : ℝ) * (U.card : ℝ) ^ (1 - ε) := by
    rw [show (2 - ε : ℝ) = 1 + (1 - ε) by ring, Real.rpow_add hU_pos, Real.rpow_one]
  rw [hpow_split] at hchain
  have hcancel : τ / 3 < 2 * γ * (U.card : ℝ) ^ (1 - ε) := by
    have hrew : (U.card : ℝ) / 3 * τ = (U.card : ℝ) * (τ / 3) := by ring
    have hrew2 : 2 * γ * ((U.card : ℝ) * (U.card : ℝ) ^ (1 - ε)) =
        (U.card : ℝ) * (2 * γ * (U.card : ℝ) ^ (1 - ε)) := by ring
    rw [hrew, hrew2] at hchain
    exact lt_of_mul_lt_mul_left hchain (le_of_lt hU_pos)
  have hlt_rpow : e / (12 * γ * n) < (U.card : ℝ) ^ (1 - ε) := by
    have hdiv : τ / (6 * γ) < (U.card : ℝ) ^ (1 - ε) := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hsimp : τ / (6 * γ) = e / (12 * γ * n) := by dsimp [τ]; field_simp; ring
    rwa [hsimp] at hdiv
  have h1mε_pos : 0 < 1 - ε := by linarith
  have ht_lt_U : t < (U.card : ℝ) := by
    dsimp [t]
    calc (e / (12 * γ * n)) ^ (1 / (1 - ε))
        < ((U.card : ℝ) ^ (1 - ε)) ^ (1 / (1 - ε)) :=
          Real.rpow_lt_rpow (by positivity) hlt_rpow (by positivity)
      _ = (U.card : ℝ) ^ ((1 - ε) * (1 / (1 - ε))) := (Real.rpow_mul (le_of_lt hU_pos) _ _).symm
      _ = (U.card : ℝ) ^ (1 : ℝ) := by congr 1; field_simp
      _ = (U.card : ℝ) := Real.rpow_one _
  linarith

/-- Explicit constant `sparseDecompConst ε γ` bounding the cycle-edge decomposition size per
vertex for `(ε, γ)`-sparse graphs. -/
noncomputable def sparseDecompConst (ε γ : ℝ) : ℕ :=
  let K₀ : ℝ := max 4 (24 * γ)
  let α : ℝ := ε / (1 - ε)
  let A : ℝ := (12 * γ) ^ (1 / (1 - ε)) / α
  Nat.ceil (K₀ + A * K₀ ^ (-α))

open Classical in
/-- **Sparse Cycle-Edge Decomposition Theorem**:
Every `(ε, γ)`-sparse graph `G` on `V` (`0 < ε < 1`, `0 < γ`) decomposes into at most
`sparseDecompConst ε γ * Fintype.card V` simple cycles and single edges. -/
theorem sparse_cycle_edge_decomp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {ε γ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hγ : 0 < γ)
    (hsp : IsEpsGammaSparse G ε γ) :
    HasCycleEdgeDecomp G (sparseDecompConst ε γ * Fintype.card V) := by
  by_cases hn0 : Fintype.card V = 0
  · have hGbot : G = ⊥ := by
      ext u v
      exact False.elim ((Fintype.card_eq_zero_iff.mp hn0).elim u)
    rw [hGbot, hn0, mul_zero]
    exact hasCycleEdgeDecomp_bot
  have hn : 0 < Fintype.card V := Nat.pos_of_ne_zero hn0
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  set K₀ : ℝ := max 4 (24 * γ)
  set α : ℝ := ε / (1 - ε)
  set A : ℝ := (12 * γ) ^ (1 / (1 - ε)) / α
  have h1mε : 0 < 1 - ε := by linarith
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le (by norm_num) (le_max_left 4 (24 * γ))
  have hα_pos : 0 < α := div_pos hε0 h1mε
  have hA_pos : 0 < A := div_pos (Real.rpow_pos_of_pos (by positivity) _) hα_pos
  have hα_add : α + 1 = 1 / (1 - ε) := by dsimp [α]; field_simp; ring
  have hneg_α_sub : -α - 1 = -(1 / (1 - ε)) := by linarith
  -- Potential function `Ψ : ℝ → ℝ`.
  let Ψ : ℝ → ℝ := fun x =>
    if x ≤ K₀ * n then x else K₀ * n + A * n * (K₀ ^ (-α) - (x / n) ^ (-α))
  have hΨ_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ Ψ x := by
    intro x hx
    dsimp only [Ψ]
    split_ifs with h
    · exact hx
    · have hgt : K₀ < x / n := by rw [lt_div_iff₀ hn_pos]; linarith
      have hrp : (x / n) ^ (-α) ≤ K₀ ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos hK₀_pos (le_of_lt hgt) (by linarith)
      have hterm : 0 ≤ A * n * (K₀ ^ (-α) - (x / n) ^ (-α)) :=
        mul_nonneg (mul_nonneg (le_of_lt hA_pos) (le_of_lt hn_pos)) (sub_nonneg.mpr hrp)
      have hKn : 0 ≤ K₀ * n := mul_nonneg (le_of_lt hK₀_pos) (le_of_lt hn_pos)
      linarith
  have hΨ_le_bound : ∀ x : ℝ, 0 ≤ x → Ψ x ≤ (K₀ + A * K₀ ^ (-α)) * n := by
    intro x hx
    dsimp only [Ψ]
    have hKn_pos : 0 ≤ A * K₀ ^ (-α) * n :=
      mul_nonneg (mul_nonneg (le_of_lt hA_pos) (Real.rpow_nonneg (le_of_lt hK₀_pos) _))
        (le_of_lt hn_pos)
    split_ifs with h
    · nlinarith
    · have hgt : 0 < x / n := by
        have : K₀ * n < x := by linarith
        have : 0 < x := lt_trans (mul_pos hK₀_pos hn_pos) this
        exact div_pos this hn_pos
      have hrp : 0 ≤ (x / n) ^ (-α) := Real.rpow_nonneg (le_of_lt hgt) _
      have hterm : A * n * (K₀ ^ (-α) - (x / n) ^ (-α)) ≤ A * n * K₀ ^ (-α) := by
        nlinarith [mul_pos hA_pos hn_pos]
      nlinarith
  -- Step inequality: when `e > K₀ * n` and `L ≥ t = (e / (12 γ n))^(1 / (1 - ε))`,
  -- removing `L` edges decreases `Ψ` by at least `1`.
  have hΨ_step : ∀ (e L : ℝ), K₀ * n < e → 0 ≤ e - L →
      (e / (12 * γ * n)) ^ (1 / (1 - ε)) ≤ L → Ψ (e - L) + 1 ≤ Ψ e := by
    intro e L he hsub hL
    set t : ℝ := (e / (12 * γ * n)) ^ (1 / (1 - ε))
    have ht_ge1 : 1 ≤ t := by
      have h24 : 24 * γ * n ≤ K₀ * n :=
        mul_le_mul_of_nonneg_right (le_max_right 4 (24 * γ)) (le_of_lt hn_pos)
      have hge1 : 1 ≤ e / (12 * γ * n) := by
        rw [one_le_div (by positivity)]
        have hγn : 0 < γ * n := mul_pos hγ hn_pos
        linarith
      exact Real.one_le_rpow hge1 (by positivity)
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
    have hA_coeff : A * α * (e / n) ^ (-α - 1) = 1 / t := by
      have h1 : A * α = (12 * γ) ^ (1 / (1 - ε)) := by
        dsimp [A]; exact div_mul_cancel₀ _ (ne_of_gt hα_pos)
      rw [h1, hneg_α_sub]
      have he_pos : 0 < e := lt_trans (mul_pos hK₀_pos hn_pos) he
      have hen_pos : 0 < e / n := div_pos he_pos hn_pos
      have hdiv_eq : e / (12 * γ * n) = (e / n) / (12 * γ) := by field_simp
      dsimp [t]
      rw [hdiv_eq, Real.div_rpow (le_of_lt hen_pos) (by positivity), one_div_div,
        Real.rpow_neg (le_of_lt hen_pos)]
      ring
    -- Helper: for any `u' ∈ [K₀, e/n]`, `Ψ(e) - (K₀ n + A n (K₀^(-α) - u'^(-α))) ≥ (e - u' n) / t`.
    have hconcave : ∀ x' : ℝ, K₀ * n ≤ x' → x' ≤ e →
        (e - x') / t ≤ A * n * ((x' / n) ^ (-α) - (e / n) ^ (-α)) := by
      intro x' hx'1 hx'2
      have hu'_pos : 0 < x' / n := div_pos (lt_of_lt_of_le (mul_pos hK₀_pos hn_pos) hx'1) hn_pos
      have hu'_le : x' / n ≤ e / n := div_le_div_of_nonneg_right hx'2 (le_of_lt hn_pos)
      have hrp := rpow_neg_sub_ge hα_pos hu'_pos hu'_le
      calc (e - x') / t
          = (1 / t) * (e - x') := by ring
        _ = (A * α * (e / n) ^ (-α - 1)) * (e - x') := by rw [hA_coeff]
        _ = A * n * (α * (e / n) ^ (-α - 1) * (e / n - x' / n)) := by
            have hn_ne : n ≠ 0 := ne_of_gt hn_pos
            field_simp
        _ ≤ A * n * ((x' / n) ^ (-α) - (e / n) ^ (-α)) :=
            mul_le_mul_of_nonneg_left hrp (mul_nonneg (le_of_lt hA_pos) (le_of_lt hn_pos))
    have hΨe_eq : Ψ e = K₀ * n + A * n * (K₀ ^ (-α) - (e / n) ^ (-α)) := by
      dsimp only [Ψ]; rw [if_neg (not_le.mpr he)]
    have hL_div : 1 ≤ L / t := (one_le_div ht_pos).mpr hL
    by_cases hcase : e - L ≤ K₀ * n
    · have hΨsub_eq : Ψ (e - L) = e - L := by dsimp only [Ψ]; rw [if_pos hcase]
      have hpart1 := hconcave (K₀ * n) le_rfl (le_of_lt he)
      rw [mul_div_cancel_right₀ K₀ (ne_of_gt hn_pos)] at hpart1
      have hpart2 : (K₀ * n - (e - L)) / t ≤ K₀ * n - (e - L) :=
        div_le_self (by linarith) ht_ge1
      have hsum_div : L / t = (e - K₀ * n) / t + (K₀ * n - (e - L)) / t := by ring
      rw [hΨe_eq, hΨsub_eq]
      linarith
    · have hΨsub_eq : Ψ (e - L) = K₀ * n + A * n * (K₀ ^ (-α) - ((e - L) / n) ^ (-α)) := by
        dsimp only [Ψ]; rw [if_neg hcase]
      have hgt : K₀ * n < e - L := lt_of_not_ge hcase
      have hL_nonneg : 0 ≤ L := le_trans (le_of_lt ht_pos) hL
      have hpart := hconcave (e - L) (le_of_lt hgt) (by linarith)
      have hsub_eq : e - (e - L) = L := by ring
      rw [hsub_eq] at hpart
      rw [hΨe_eq, hΨsub_eq]
      have halg : A * n * (K₀ ^ (-α) - (e / n) ^ (-α)) -
          A * n * (K₀ ^ (-α) - ((e - L) / n) ^ (-α)) =
          A * n * (((e - L) / n) ^ (-α) - (e / n) ^ (-α)) := by ring
      linarith
  -- Strong induction on `H.edgeFinset.card` for any `H ≤ G`.
  have hind : ∀ (m : ℕ) (H : SimpleGraph V), H ≤ G → H.edgeFinset.card = m →
      HasCycleEdgeDecomp H (Nat.floor (Ψ (m : ℝ))) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro H hH_le hm
      by_cases hle : (m : ℝ) ≤ K₀ * n
      · have hΨm : Ψ (m : ℝ) = (m : ℝ) := by dsimp only [Ψ]; rw [if_pos hle]
        rw [hΨm, Nat.floor_natCast, ← hm]
        exact hasCycleEdgeDecomp_of_edgeFinset_card H
      · have hgt : K₀ * n < (m : ℝ) := lt_of_not_ge hle
        have hH_sp : IsEpsGammaSparse H ε γ := by
          intro X hX
          have hsub : inducedSubgraph H (X : Set V) ≤ inducedSubgraph G (X : Set V) :=
            fun _ _ ⟨hu, hv, h⟩ => ⟨hu, hv, hH_le h⟩
          have hle_c : ((inducedSubgraph H (X : Set V)).edgeFinset.card : ℝ) ≤
              ((inducedSubgraph G (X : Set V)).edgeFinset.card : ℝ) := by
            exact_mod_cast Finset.card_le_card (SimpleGraph.edgeFinset_mono hsub)
          exact le_trans hle_c (hsp X hX)
        obtain ⟨l, hl, hnd, hch, hlen3, hadj, hlen_ge⟩ :=
          exists_long_cycle_of_sparse hε0 hε1 hγ hH_sp hn (by simpa [hm, K₀, n] using hgt)
        set C : H.Subgraph := cycleSubgraphOfList H l hl hch hadj
        set CG : SimpleGraph V := C.spanningCoe
        have hCG_le : CG ≤ H := C.spanningCoe_le
        have hCG_cyc : IsCycleOrEdgeGraph C.coe :=
          cycleSubgraphOfList_isCycleOrEdge H hl hch hnd hlen3 hadj
        -- Compute `CG.edgeFinset.card = l.length` via handshaking (`deg_CG(v) = 2` on `l`, `0` off `l`).
        have hCG_edges : CG.edgeFinset.card = l.length := by
          have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges CG
          have hdeg := cycleSubgraphOfList_spanningCoe_degree H hl hch hnd hlen3 hadj
          have hsum : ∑ v : V, CG.degree v = 2 * l.length := by
            have hsum1 : ∑ v : V, CG.degree v = ∑ v : V, (if v ∈ l then 2 else 0) :=
              Finset.sum_congr rfl fun v _ => by convert hdeg v
            rw [hsum1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
              smul_eq_mul, mul_comm]
            have hfilt : (Finset.univ.filter (fun v : V => v ∈ l)) = l.toFinset := by
              ext v; simp [List.mem_toFinset]
            rw [hfilt, List.toFinset_card_of_nodup hnd]
          omega
        let H' : SimpleGraph V := H \ CG
        have hadd : H'.edgeFinset.card + l.length = m := by
          have h1 : H'.edgeFinset.card + CG.edgeFinset.card = H.edgeFinset.card := by
            convert edgeFinset_card_sdiff_add hCG_le
          omega
        have hH'_lt : H'.edgeFinset.card < m := by omega
        have hH'_decomp := ih H'.edgeFinset.card hH'_lt H'
          (le_trans sdiff_le hH_le) (by congr 1; ext e; simp [SimpleGraph.mem_edgeFinset])
        have hstep := hΨ_step (m : ℝ) (l.length : ℝ) hgt
          (by
            have hle' : (l.length : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show l.length ≤ m by omega)
            linarith)
          (by simpa [hm] using hlen_ge)
        have hcast_sub : (H'.edgeFinset.card : ℝ) = (m : ℝ) - (l.length : ℝ) := by
          have hR : (H'.edgeFinset.card : ℝ) + (l.length : ℝ) = (m : ℝ) := by exact_mod_cast hadd
          linarith
        rw [← hcast_sub] at hstep
        have hfloor_le : Nat.floor (Ψ (H'.edgeFinset.card : ℝ)) + 1 ≤ Nat.floor (Ψ (m : ℝ)) := by
          have hnn : 0 ≤ Ψ (H'.edgeFinset.card : ℝ) := hΨ_nonneg _ (Nat.cast_nonneg _)
          have h1 : (Nat.floor (Ψ (H'.edgeFinset.card : ℝ)) : ℝ) ≤ Ψ (H'.edgeFinset.card : ℝ) :=
            Nat.floor_le hnn
          exact Nat.le_floor (by push_cast; linarith)
        have hpack : IsCycleEdgePacking H ({C} : Finset H.Subgraph) := by
          refine ⟨fun K hK => ?_, ?_⟩
          · rw [Finset.mem_singleton.mp hK]
            exact hCG_cyc
          · intro K₁ hK₁ K₂ hK₂ hne
            rw [Finset.mem_singleton.mp hK₁, Finset.mem_singleton.mp hK₂] at hne
            exact False.elim (hne rfl)
        have hrem_eq : removePacking H ({C} : Finset H.Subgraph) = H' := by
          ext u v
          simp [removePacking, H', CG, SimpleGraph.deleteEdges_adj, SimpleGraph.sdiff_adj]
        have hrem_decomp : HasCycleEdgeDecomp (removePacking H ({C} : Finset H.Subgraph))
            (Nat.floor (Ψ (H'.edgeFinset.card : ℝ))) := by
          rw [hrem_eq]
          exact hH'_decomp
        have hH_decomp := hasCycleEdgeDecomp_of_packing hpack hrem_decomp
        rw [Finset.card_singleton] at hH_decomp
        exact hH_decomp.mono (by omega)
  have hmain := hind G.edgeFinset.card G le_rfl rfl
  have hbound : Nat.floor (Ψ (G.edgeFinset.card : ℝ)) ≤ sparseDecompConst ε γ * Fintype.card V := by
    have h1 := hΨ_le_bound (G.edgeFinset.card : ℝ) (Nat.cast_nonneg _)
    have h2 : K₀ + A * K₀ ^ (-α) ≤ (sparseDecompConst ε γ : ℝ) := Nat.le_ceil _
    have h3 : Ψ (G.edgeFinset.card : ℝ) ≤ ((sparseDecompConst ε γ * Fintype.card V : ℕ) : ℝ) := by
      push_cast
      calc Ψ (G.edgeFinset.card : ℝ)
          ≤ (K₀ + A * K₀ ^ (-α)) * n := h1
        _ ≤ (sparseDecompConst ε γ : ℝ) * n := mul_le_mul_of_nonneg_right h2 (le_of_lt hn_pos)
    exact Nat.floor_le_of_le h3
  exact hmain.mono hbound

open Classical in
/-- Supported version of `sparse_cycle_edge_decomp`: if `G` has all edges inside `S : Finset V`
and every nonempty subset `X ⊆ S` induces at most `γ * |X|^(2 - ε)` edges, then `G` decomposes
into at most `sparseDecompConst ε γ * S.card` simple cycles and single edges. -/
theorem sparse_cycle_edge_decomp_supported {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V)
    (hsupp : ∀ u v, G.Adj u v → u ∈ S ∧ v ∈ S)
    {ε γ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hγ : 0 < γ)
    (hsp : ∀ X : Finset V, X ⊆ S → X.Nonempty →
      ((inducedSubgraph G (X : Set V)).edgeFinset.card : ℝ) ≤ γ * (X.card : ℝ) ^ (2 - ε)) :
    HasCycleEdgeDecomp G (sparseDecompConst ε γ * S.card) := by
  let Sset : Set V := (S : Set V)
  let G_ind : SimpleGraph Sset := G.induce Sset
  have hsp_ind : IsEpsGammaSparse G_ind ε γ := by
    intro Y hY
    let X : Finset V := Y.map ⟨Subtype.val, Subtype.val_injective⟩
    have hX_sub : X ⊆ S := by
      intro v hv
      rcases Finset.mem_map.mp hv with ⟨y, _, rfl⟩
      exact y.2
    have hX_ne : X.Nonempty := hY.map
    have hX_card : X.card = Y.card := Finset.card_map _
    suffices hedge_eq : ∀ [Fintype (inducedSubgraph G_ind (Y : Set Sset)).edgeSet]
        [Fintype (inducedSubgraph G (X : Set V)).edgeSet],
        (inducedSubgraph G_ind (Y : Set Sset)).edgeFinset.card =
        (inducedSubgraph G (X : Set V)).edgeFinset.card by
      rw [hedge_eq, ← hX_card]
      exact hsp X hX_sub hX_ne
    intro _ _
    refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.map_mk, SimpleGraph.mem_edgeSet] at he ⊢
        rcases he with ⟨ha, hb, hab⟩
        exact ⟨Finset.mem_map.mpr ⟨a, ha, rfl⟩, Finset.mem_map.mpr ⟨b, hb, rfl⟩, hab⟩
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective Subtype.val_injective h
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeSet] at he
        rcases he with ⟨huX, hvX, huv⟩
        rcases Finset.mem_map.mp huX with ⟨a, haY, rfl⟩
        rcases Finset.mem_map.mp hvX with ⟨b, hbY, rfl⟩
        refine ⟨s(a, b), ?_, by simp [Sym2.map_mk]⟩
        rw [SimpleGraph.mem_edgeFinset]
        exact ⟨haY, hbY, huv⟩
  have hdecomp_ind := sparse_cycle_edge_decomp G_ind hε0 hε1 hγ hsp_ind
  have hcard_eq : Fintype.card Sset = S.card := by
    simp [Sset]
  rw [hcard_eq] at hdecomp_ind
  have hdecomp_G : HasCycleEdgeDecomp (inducedSubgraph G Sset) (sparseDecompConst ε γ * S.card) :=
    hasCycleEdgeDecomp_inducedSubgraph_of_induce (by convert hdecomp_ind)
  have hG_eq : inducedSubgraph G Sset = G := by
    ext u v
    simp only [inducedSubgraph, Sset, SetLike.mem_coe]
    constructor
    · intro h; exact h.2.2
    · intro h; exact ⟨(hsupp u v h).1, (hsupp u v h).2, h⟩
  rwa [hG_eq] at hdecomp_G

end SparseDecomp

end Erdos184
