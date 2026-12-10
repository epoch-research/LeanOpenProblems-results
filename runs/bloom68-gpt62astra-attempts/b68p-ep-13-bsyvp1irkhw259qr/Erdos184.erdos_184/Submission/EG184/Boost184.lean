import Submission.EG184.Approx184
import Submission.EG184.DFS184

/-! # Boosting an approximate cycle-or-edge packing

An `ApproxBound γ` pays linear cost for the **complement** of an actual spanning
remainder. Strip long cycles before applying DFS: at length scale `t`, all DFS
parts have order at most `3t` and their orders sum to at most `2n`. Applying the
black box on these vertex types saves a power of the scale at every round.
-/

open SimpleGraph
open scoped Classical

namespace EG184Work
universe u

/-- Same black-box interface (including the universe of the vertex types) as in `Approx184`. -/
abbrev ApproxBound (γ : ℝ) : Prop := CFS.Approx.{u} γ

namespace Boost184

variable {V : Type u} [Fintype V] {G H R : SimpleGraph V}

private theorem cost_bot_eq_zero (V : Type u) [Fintype V] : cost (⊥ : SimpleGraph V) = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using cost_le_card_edgeFinset (⊥ : SimpleGraph V))

/-- Split off an arbitrary spanning subgraph by gluing an optimal packing of its edges. -/
private theorem cost_split (hHG : H ≤ G) : cost G ≤ cost H + cost (G \ H) := by
  obtain ⟨D, hD, hcard⟩ := exists_exact_cost H
  let f := Copy.ofLE H G hHG
  let A := D.image (Subgraph.map f.toHom)
  obtain ⟨hd, hu⟩ := map_decomposition f hD.2
  have hA : IsPacking A := by
    refine ⟨?_, hd⟩
    intro K hK
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hK
    exact (isPiece_map_iff f P).mpr (hD.1 P hP)
  have hU : (⋃ K ∈ A, K.edgeSet) = H.edgeSet := by
    simpa only [A, f, Copy.coe_toHom, Copy.coe_ofLE, Sym2.map_id, Set.image_id] using hu
  exact (cost_le_card_add_cost_of_packing hA (R := G \ H) sdiff_le (by rw [hU, edgeSet_sdiff])).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans_eq hcard) _)

/-- Costs of successive *covered graphs* add as upper bounds. There is no
monotonicity assertion about cost under deletion of edges. -/
theorem cost_sdiff_trans (hRH : R ≤ H) (hHG : H ≤ G) :
    cost (G \ R) ≤ cost (G \ H) + cost (H \ R) := by
  have he : (G \ R) \ (G \ H) = H \ R := by
    ext x y
    change ((G.Adj x y ∧ ¬ R.Adj x y) ∧ ¬ (G.Adj x y ∧ ¬ H.Adj x y)) ↔ H.Adj x y ∧ ¬ R.Adj x y
    have h : H.Adj x y → G.Adj x y := fun ha ↦ hHG ha
    tauto
  simpa only [he] using cost_split (sdiff_le_sdiff_left hRH : G \ H ≤ G \ R)

private theorem cost_piece_le_one (P : G.Subgraph) (hP : IsPiece P) : cost P.spanningCoe ≤ 1 := by
  have hA : IsPacking ({P} : Finset G.Subgraph) := by
    refine ⟨by simpa using hP, ?_⟩
    simpa only [Finset.coe_singleton] using Set.pairwiseDisjoint_singleton P Subgraph.edgeSet
  simpa only [Finset.card_singleton] using
    hA.cost_le_card_of_edgeUnion (R := P.spanningCoe) (by simp [Subgraph.edgeSet_spanningCoe])

/-- Remove `k` cycles longer than `t`. The budget covers precisely the edges
removed from `G`, on the same vertex type, not merely a difference of costs. -/
theorem strip_long_cycles (G : SimpleGraph V) (t : ℕ) :
    ∃ (H : SimpleGraph V) (k : ℕ), H ≤ G ∧
      (∀ a (p : H.Walk a a), p.IsCycle → p.length ≤ t) ∧
      k * t + H.edgeFinset.card ≤ G.edgeFinset.card ∧ cost (G \ H) ≤ k := by
  by_cases cap : ∀ a (p : G.Walk a a), p.IsCycle → p.length ≤ t
  · exact ⟨G, 0, le_rfl, cap, by simp, by rw [sdiff_self, cost_bot_eq_zero]⟩
  push Not at cap
  obtain ⟨a, p, hp, hl⟩ := cap
  let J := G.deleteEdges p.toSubgraph.edgeSet
  have hJG : J ≤ G := deleteEdges_le _
  have he : J.edgeSet.ncard + p.length = G.edgeSet.ncard := by
    simpa only [J, edgeFinset_card, Set.fintypeCard_eq_ncard] using (delete_cycle p hp).1
  have hlt : J.edgeSet.ncard < G.edgeSet.ncard := by omega
  have hsingle : cost (G \ J) ≤ 1 := by
    have hJ : J = G \ p.toSubgraph.spanningCoe := by
      dsimp only [J]; rw [← p.toSubgraph.edgeSet_spanningCoe, deleteEdges_edgeSet]
    rw [hJ, sdiff_sdiff_eq_self p.toSubgraph.spanningCoe_le]
    exact cost_piece_le_one _ (isPiece_cycle p hp)
  obtain ⟨H, k, hHJ, hcap, hcount, hcost⟩ := strip_long_cycles J t
  exact ⟨H, k+1, hHJ.trans hJG, hcap, by
    simp only [Nat.succ_mul, edgeFinset_card, Set.fintypeCard_eq_ncard] at hcount ⊢; omega,
    (cost_sdiff_trans hHJ hJG).trans (by omega)⟩
termination_by G.edgeSet.ncard
decreasing_by exact hlt

/-- Lift remainders from a subgraph edge partition. The index is the subtype of
members of the finset: DFS parts may share vertices, but not edges. -/
theorem glue_partition {D : Finset G.Subgraph} (hD : IsDecomposition G D)
    (r : ∀ i : D, SimpleGraph i.val.verts) :
    ∃ R ≤ G, R.edgeFinset.card ≤ ∑ i : D, (r i).edgeFinset.card ∧
      cost (G \ R) ≤ ∑ i : D, cost (i.val.coe \ r i) := by
  let f (i : D) : i.val.verts ↪ V := Function.Embedding.subtype _
  have hmap (i : D) : i.val.coe.map (f i) = i.val.spanningCoe := i.val.spanningCoe_coe
  have hle (i : D) : i.val.coe.map (f i) ≤ G := (hmap i) ▸ i.val.spanningCoe_le
  have hsep : Pairwise fun i j : D ↦ Disjoint (i.val.coe.map (f i)).edgeSet
      (j.val.coe.map (f j)).edgeSet := by
    intro i j hij
    rw [hmap, hmap, Subgraph.edgeSet_spanningCoe, Subgraph.edgeSet_spanningCoe]
    exact hD.1 i.prop j.prop (fun he ↦ hij (Subtype.ext he))
  have hcover : (⨆ i : D, i.val.coe.map (f i)) = G := by
    apply edgeSet_inj.mp
    rw [edgeSet_iSup]
    simp_rw [hmap, Subgraph.edgeSet_spanningCoe]
    exact (Set.iUnion_subtype _ _).trans hD.2
  obtain ⟨R, hR, he, hc⟩ := CFS.glue_local_images f (fun i ↦ i.val.coe) r hle hsep
  refine ⟨R, hR, ?_, hc⟩
  simpa only [edgeFinset_card, Set.fintypeCard_eq_ncard, hcover, sdiff_self, edgeSet_bot,
    Set.ncard_empty, zero_add] using he

/-- One localization round at an integer edge-density scale. The greedy phase
uses at most `n` long cycles; the local approximation costs at most `2 C n`.
The edge bound involves the scale only to the *excess* exponent `q`. -/
theorem pack_at_scale {q : ℝ} (hq : 0 ≤ q) {C : ℕ}
    (pack : ∀ {W : Type u} [Fintype W] (J : SimpleGraph W), ∃ Z ≤ J,
      (Z.edgeFinset.card : ℝ) ≤ C * (Fintype.card W : ℝ)^(1+q) ∧
      cost (J \ Z) ≤ C * Fintype.card W)
    (G : SimpleGraph V) {t : ℕ} (ht : 2 ≤ t) (hm : G.edgeFinset.card ≤ Fintype.card V * t) :
    ∃ R ≤ G, (R.edgeFinset.card : ℝ) ≤ 2 * C * (3 * (t : ℝ))^q * Fintype.card V ∧
      cost (G \ R) ≤ (1 + 2*C) * Fintype.card V := by
  obtain ⟨H, k, hHG, hcap, hcount, hkcost⟩ := strip_long_cycles G t
  have hk : k ≤ Fintype.card V := Nat.le_of_mul_le_mul_right
    (by omega : k * t ≤ Fintype.card V * t) (by omega : 0 < t)
  obtain ⟨D, hD, hsmall, htotal⟩ := exists_dfs_packing_finset H (b := t) (by omega) ht hcap
  let s (i : D) := Fintype.card i.val.verts
  have hsum : ∑ i : D, s i ≤ 2 * Fintype.card V := by
    rw [show (∑ i : D, s i) = ∑ P ∈ D, Fintype.card P.verts from
      Finset.sum_coe_sort D (fun P : H.Subgraph ↦ Fintype.card P.verts)]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < t by omega)
    convert htotal using 1; ring
  choose r _ hr hc using fun i : D ↦ pack i.val.coe
  obtain ⟨R, hRH, hres, hcovered⟩ := glue_partition hD r
  refine ⟨R, hRH.trans hHG, ?_, ?_⟩
  · have per (i : D) : ((r i).edgeFinset.card : ℝ) ≤ C * (3 * (t : ℝ))^q * s i := by
      have hsize : (s i : ℝ) ≤ 3 * (t : ℝ) := by
        exact_mod_cast (show s i ≤ 3*t by have := hsmall i.val i.prop; dsimp [s]; omega)
      calc
        _ ≤ C * (s i : ℝ)^(1+q) := hr i
        _ = C * (s i : ℝ)^q * s i := by
          rw [add_comm (1 : ℝ), Real.rpow_add_one' (by positivity) (by linarith), mul_assoc]
        _ ≤ _ := by gcongr
    calc
      (R.edgeFinset.card : ℝ) ≤ ∑ i : D, ((r i).edgeFinset.card : ℝ) := by exact_mod_cast hres
      _ ≤ ∑ i : D, C * (3 * (t : ℝ))^q * (s i : ℝ) := Finset.sum_le_sum fun i _ ↦ per i
      _ = C * (3 * (t : ℝ))^q * (∑ i : D, s i : ℕ) := by rw [Nat.cast_sum, Finset.mul_sum]
      _ ≤ C * (3 * (t : ℝ))^q * (2 * Fintype.card V) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); exact_mod_cast hsum
      _ = _ := by ring
  · have hlocal : cost (H \ R) ≤ C * (2 * Fintype.card V) := calc
      _ ≤ ∑ i : D, C * s i := hcovered.trans (Finset.sum_le_sum fun i _ ↦ hc i)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ hsum
    calc
      _ ≤ cost (G \ H) + cost (H \ R) := cost_sdiff_trans hRH hHG
      _ ≤ Fintype.card V + C * (2 * Fintype.card V) := Nat.add_le_add (hkcost.trans hk) hlocal
      _ = _ := by ring

private theorem edges_zero_of_card_zero (G : SimpleGraph V) (h : Fintype.card V = 0) :
    G.edgeFinset.card = 0 := Nat.eq_zero_of_le_zero
  (card_edgeFinset_le_card_choose_two.trans (by simp [h]))

/-- Power-density form of one round, usable on a previously produced residual.
Take `t = ⌊m/n⌋ + 2`: it is at the average-degree scale, and under the input
bound it is at most `(A+2)n^a` for `n ≥ 1`. The new constant is uniform in
both the graph and its order. The empty graph needs no rounding argument. -/
theorem reduce_edges {γ a : ℝ} (approx : ApproxBound.{u} γ) (hγ : 1 ≤ γ) (ha : 0 ≤ a)
    (A : ℕ) : ∃ B : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      (G.edgeFinset.card : ℝ) ≤ A * (Fintype.card V : ℝ)^(1+a) →
      ∃ R ≤ G, (R.edgeFinset.card : ℝ) ≤ B * (Fintype.card V : ℝ)^(1+a*(γ-1)) ∧
        cost (G \ R) ≤ B * Fintype.card V := by
  let q := γ - 1
  have hq : 0 ≤ q := sub_nonneg.mpr hγ
  obtain ⟨C, pack⟩ := approx
  rw [show γ = 1+q by dsimp [q]; ring] at pack
  let K : ℝ := 2 * C * (3 * ((A : ℝ) + 2))^q
  let B := max (1 + 2*C) ⌈K⌉₊
  have hKB : K ≤ (B : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))
  refine ⟨B, fun {V} inst G hm ↦ ?_⟩
  let n := Fintype.card V
  let m := G.edgeFinset.card
  change (m : ℝ) ≤ A * (n : ℝ)^(1+a) at hm
  by_cases hn : n = 0
  · refine ⟨G, le_rfl, ?_, by simp [cost_bot_eq_zero]⟩
    rw [edges_zero_of_card_zero G hn, Nat.cast_zero]; positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnpos : 0 < (n : ℝ) := by linarith
  let t := m / n + 2
  have ht : 2 ≤ t := Nat.le_add_left 2 _
  have hm' : m ≤ n * t := (Nat.lt_mul_div_succ m (by omega : 0 < n)).le.trans
    (Nat.mul_le_mul_left _ (by dsimp [t]; omega))
  have hscale : (t : ℝ) ≤ ((A : ℝ)+2) * (n : ℝ)^a := by
    have hd : (↑(m / n) : ℝ) * n ≤ m := by exact_mod_cast Nat.div_mul_le_self m n
    rw [add_comm (1 : ℝ), Real.rpow_add_one hnpos.ne', ← mul_assoc] at hm
    have hd' := le_of_mul_le_mul_right (hd.trans hm) hnpos
    have h1 := Real.one_le_rpow hn1 ha
    dsimp only [t]; push_cast; linarith
  obtain ⟨R, hR, he, hc⟩ := pack_at_scale hq pack G ht hm'
  refine ⟨R, hR, ?_, hc.trans (Nat.mul_le_mul_right _ (le_max_left ..))⟩
  have hscale' : 3 * (t : ℝ) ≤ (3 * ((A : ℝ)+2)) * (n : ℝ)^a := by
    rw [mul_assoc]; gcongr
  have hp := Real.rpow_le_rpow (by positivity) hscale' hq
  rw [Real.mul_rpow (show 0 ≤ 3 * ((A : ℝ)+2) by positivity) (show 0 ≤ (n : ℝ)^a by positivity),
    ← Real.rpow_mul (Nat.cast_nonneg n)] at hp
  calc
    (R.edgeFinset.card : ℝ) ≤ 2 * C * (3 * (t : ℝ))^q * n := he
    _ ≤ 2 * C * ((3 * ((A : ℝ)+2))^q * (n : ℝ)^(a*q)) * n := by gcongr
    _ = K * (n : ℝ)^(1+a*q) := by
      rw [add_comm (1 : ℝ), Real.rpow_add_one hnpos.ne']; dsimp [K]; ring
    _ ≤ B * (n : ℝ)^(1+a*q) := mul_le_mul_of_nonneg_right hKB (by positivity)

end Boost184

/-- The trivial starting point for the iteration: retain all edges at no cost. -/
theorem approxBound_two : ApproxBound.{u} 2 := by
  refine ⟨1, fun {V} inst G ↦ ⟨G, le_rfl, ?_, by simp [Boost184.cost_bot_eq_zero]⟩⟩
  rw [Nat.cast_one, one_mul, Real.rpow_two]
  exact_mod_cast (card_edgeFinset_le_card_choose_two (G := G)).trans (Nat.choose_le_pow ..)

/-- Weaken the exponent, including at order zero (where there are no edges). -/
theorem ApproxBound.mono {α β : ℝ} (h : ApproxBound.{u} α) (hab : α ≤ β) : ApproxBound.{u} β := by
  obtain ⟨C, pack⟩ := h
  refine ⟨C, fun {V} inst G ↦ ?_⟩
  obtain ⟨R, hR, he, hc⟩ := pack G
  refine ⟨R, hR, ?_, hc⟩
  by_cases hn : Fintype.card V = 0
  · rw [Boost184.edges_zero_of_card_zero R hn, Nat.cast_zero]; positivity
  exact he.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1 ≤ Fintype.card V by omega)) hab) (by positivity))

/-- Apply the density-reduction step to the actual residual from an earlier
packing, then combine the two complementary edge sets on the original labels. -/
theorem ApproxBound.step {γ a : ℝ} (approx : ApproxBound.{u} γ) (hγ : 1 ≤ γ)
    (prev : ApproxBound.{u} (1+a)) (ha : 0 ≤ a) : ApproxBound.{u} (1+a*(γ-1)) := by
  obtain ⟨A, first⟩ := prev
  obtain ⟨B, next⟩ := Boost184.reduce_edges approx hγ ha A
  refine ⟨A+B, fun {V} inst G ↦ ?_⟩
  obtain ⟨H, hHG, heH, hcH⟩ := first G
  obtain ⟨R, hRH, heR, hcR⟩ := next H heH
  refine ⟨R, hRH.trans hHG, heR.trans ?_, (Boost184.cost_sdiff_trans hRH hHG).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_left B A)) (by positivity)
  · rw [Nat.add_mul]; exact Nat.add_le_add hcH hcR

/-- After `k` rounds the excess over the linear exponent is `(γ−1)^k`.
The cost coefficient may depend on `k` and the black box, never on `n`. -/
theorem ApproxBound.iterate {γ : ℝ} (h : ApproxBound.{u} γ) (hγ : 1 ≤ γ) (k : ℕ) :
    ApproxBound.{u} (1 + (γ-1)^k) := by
  induction k with
  | zero => simpa only [pow_zero, one_add_one_eq_two] using approxBound_two.{u}
  | succ k ih => rw [pow_succ]; exact h.step hγ ih (pow_nonneg (sub_nonneg.mpr hγ) k)

/-- A single strictly subquadratic black box yields *every* strictly
superlinear remainder exponent. Choose the round count before seeing the graph. -/
theorem ApproxBound.boost {γ β : ℝ} (h : ApproxBound.{u} γ) (hγ : γ < 2) (hβ : 1 < β) :
    ApproxBound.{u} β := by
  by_cases hab : γ ≤ β
  · exact h.mono hab
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hβ) (by linarith : γ-1 < 1)
  exact (h.iterate (by linarith) k).mono (by linarith)

/-- Absorb the all-order coefficient into any strictly larger exponent for
large orders, keeping the same linear cost bound. -/
theorem ApproxBound.large {α β : ℝ} (h : ApproxBound.{u} α) (hab : α < β) :
    ∃ C N : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), N ≤ Fintype.card V →
      ∃ R ≤ G, (R.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ)^β ∧
        cost (G \ R) ≤ C * Fintype.card V := by
  obtain ⟨C, pack⟩ := h
  have hlim := ((tendsto_rpow_atTop (sub_pos.mpr hab)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (C : ℝ)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hlim
  refine ⟨C, max 1 N, fun {V} inst G hn ↦ ?_⟩
  let n := Fintype.card V
  have hpow : (C : ℝ) ≤ (n : ℝ)^(β-α) := hN n ((le_max_right ..).trans hn)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 1 ≤ n from (le_max_left ..).trans hn)
  obtain ⟨R, hR, he, hc⟩ := pack G
  refine ⟨R, hR, he.trans ?_, hc⟩
  calc
    C * (n : ℝ)^α ≤ (n : ℝ)^(β-α) * (n : ℝ)^α := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = _ := by rw [← Real.rpow_add hnpos, sub_add_cancel]

/-- All-order target for a supplied black box, including one at `γ = 1.99`. -/
theorem boost_129_of_approx {γ : ℝ} (h : ApproxBound.{u} γ) (hγ : γ < 2) :
    ApproxBound.{u} (129/100) := h.boost hγ (by norm_num)

/-- Unconditional `O(n^1.29)` remainder for all orders. The CFS black box in
`Approx184` has `γ = 1.9`, so twelve rounds suffice. -/
theorem boost_129 : ApproxBound.{u} (129/100) :=
  (ApproxBound.iterate (γ := 19/10) cfs_approx.{u} (by norm_num) 12).mono (by norm_num)

/-- For all sufficiently large orders the remainder bound has coefficient one. -/
theorem boost_130_large : ∃ C N : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    N ≤ Fintype.card V → ∃ R ≤ G, (R.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ)^(13/10 : ℝ) ∧
      cost (G \ R) ≤ C * Fintype.card V :=
  boost_129.large (by norm_num)

end EG184Work
