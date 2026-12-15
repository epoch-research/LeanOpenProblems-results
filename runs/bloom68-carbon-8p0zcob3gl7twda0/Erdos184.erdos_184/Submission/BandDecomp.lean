/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.ScaleDescent

/-!
# Macro-Band Cross-Edge Reduction & Online Sliding-Window Super-Cycle Routing

This module implements the band-level cross-edge decomposition machinery connecting
`ScaleDescent` and `CutDenseDecomp`:

1. **`IsActiveRouter` & `open_cutDense_cluster_with_routers`**: Residual budget wrapper around
   `IsReservoirRouter` tracking per-vertex `U`-incident degree `B_deg : V → ℕ` and `U`-internal
   edge usage `B_edge : ℕ`, allowing sequential path and batch daisy-chain routing across both
   internal cluster decomposition and multi-band cross-edge absorption before decomposing the
   unused reservoir remainder in `2000000 * |Q|` pieces.
2. **`online_stack_cherry_routing`**: Online stack-based sliding-window routing of long simple
   super-cycles of vertex-disjoint cherries across arbitrary cluster scales (`k ≥ 65000`),
   using look-back (`11/48 < 3/4`), look-ahead (`27/40 < 3/4`), and loop excision (`1/16 < 1/8`).
3. **`multi_stage_laminar_split`**: Iterated alternating `upperScaleSparse_split_to_leaves` and
   `laminar_sparseCut_pass` reducing `IsUpperScaleSparse G (9 * K / 8)` down to a low-average-degree
   remainder `G_low` (`|E(G_low)| ≤ O(|V| * 2 ^ (K / 256))`).
4. **Unified Band Cross-Edge Reducers**: Decomposing `G_low(B)` (up to `G_low[V_1(B)]` sent to the
   global hub set `X_hub`) and `H_light(B)` into `O(|W|)` cycles and single edges.
-/

open SimpleGraph

namespace Erdos184Proof

/- ### Part 1: Residual Active Routers & Opening Cut-Dense Clusters -/

/-- Subgraph of `H` consisting of edges whose endpoints both lie in `U`. -/
def inducedOnSet {V : Type*} (H : SimpleGraph V) (U : Finset V) : SimpleGraph V where
  Adj a b := H.Adj a b ∧ a ∈ U ∧ b ∈ U
  symm := ⟨fun _ _ ⟨h, ha, hb⟩ ↦ ⟨h.symm, hb, ha⟩⟩
  loopless := ⟨fun _ ⟨h, _, _⟩ ↦ H.ne_of_adj h rfl⟩

lemma inducedOnSet_le {V : Type*} (H : SimpleGraph V) (U : Finset V) :
    inducedOnSet H U ≤ H :=
  fun _ _ h ↦ h.1

lemma inducedOnSet_mono {V : Type*} {H₁ H₂ : SimpleGraph V} (U : Finset V) (h : H₁ ≤ H₂) :
    inducedOnSet H₁ U ≤ inducedOnSet H₂ U :=
  fun _ _ ⟨hadj, ha, hb⟩ ↦ ⟨h hadj, ha, hb⟩

lemma inducedOnSet_sup {V : Type*} (H₁ H₂ : SimpleGraph V) (U : Finset V) :
    inducedOnSet (H₁ ⊔ H₂) U = inducedOnSet H₁ U ⊔ inducedOnSet H₂ U := by
  ext a b
  simp only [inducedOnSet, sup_adj]
  tauto

lemma inducedOnSet_bot {V : Type*} (U : Finset V) :
    inducedOnSet (⊥ : SimpleGraph V) U = ⊥ := by
  ext a b
  simp [inducedOnSet]

open scoped Classical in
private lemma card_edgeFinset_bot_bd {V : Type*} [Fintype V]
    {inst : Fintype (⊥ : SimpleGraph V).edgeSet} :
    (@edgeFinset V (⊥ : SimpleGraph V) inst).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  rw [mem_edgeFinset] at he
  exact Sym2.ind (fun _ _ h ↦ h) e he

open scoped Classical in
private lemma card_edgeFinset_le_add_sup_bd {V : Type*} [Fintype V]
    {G A B : SimpleGraph V} {instG : Fintype G.edgeSet}
    {instA : Fintype A.edgeSet} {instB : Fintype B.edgeSet}
    (hle : G ≤ A ⊔ B) :
    (@edgeFinset V G instG).card ≤
      (@edgeFinset V A instA).card + (@edgeFinset V B instB).card := by
  have hsub : (@edgeFinset V G instG) ⊆
      (@edgeFinset V A instA) ∪ (@edgeFinset V B instB) := by
    intro e he
    rw [Finset.mem_union, mem_edgeFinset, mem_edgeFinset]
    rw [mem_edgeFinset] at he
    exact Sym2.ind (fun a b h ↦ hle h) e he
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

open scoped Classical in
/-- `IsActiveRouter Γ U Γ_used B_deg B_edge` packages an `IsReservoirRouter Γ U` together with an
already-consumed subgraph `Γ_used ≤ Γ` bounded by `B_edge` internal `U`-edges and `B_deg z`
`U`-incident edges at each vertex `z ∉ U`. -/
def IsActiveRouter {V : Type*} [Fintype V] (Γ : SimpleGraph V) (U : Finset V)
    (Γ_used : SimpleGraph V) (B_deg : V → ℕ) (B_edge : ℕ) : Prop :=
  IsReservoirRouter Γ U ∧
  Γ_used ≤ Γ ∧
  (inducedOnSet Γ_used U).edgeFinset.card ≤ B_edge ∧
  (∀ z : V, z ∉ U → (U.filter (Γ_used.Adj z)).card ≤ B_deg z)

open scoped Classical in
lemma IsActiveRouter.init {V : Type*} [Fintype V] {Γ : SimpleGraph V} {U : Finset V}
    (hR : IsReservoirRouter Γ U) :
    IsActiveRouter Γ U ⊥ (fun _ ↦ 0) 0 := by
  refine ⟨hR, bot_le, ?_, ?_⟩
  · have hbot : inducedOnSet (⊥ : SimpleGraph V) U = ⊥ := inducedOnSet_bot U
    have hcard : ∀ (G : SimpleGraph V) (h : G = ⊥) (inst : Fintype G.edgeSet),
        (@edgeFinset V G inst).card = 0 := by
      rintro _ rfl inst
      exact card_edgeFinset_bot_bd
    exact le_of_eq (hcard _ hbot _)
  · intro z _
    simp

open scoped Classical in
lemma IsActiveRouter.mono_bounds {V : Type*} [Fintype V] {Γ : SimpleGraph V} {U : Finset V}
    {Γ_used : SimpleGraph V} {B_deg B_deg' : V → ℕ} {B_edge B_edge' : ℕ}
    (hA : IsActiveRouter Γ U Γ_used B_deg B_edge)
    (hdeg : ∀ z, z ∉ U → B_deg z ≤ B_deg' z)
    (hedge : B_edge ≤ B_edge') :
    IsActiveRouter Γ U Γ_used B_deg' B_edge' :=
  ⟨hA.1, hA.2.1, hA.2.2.1.trans hedge, fun z hz ↦ (hA.2.2.2 z hz).trans (hdeg z hz)⟩

open scoped Classical in
/-- Route ONE short path `Q : SimplePath (Γ \ Γ_used)` between `x ≠ y` (`x, y ∉ U`) avoiding
`W_extra ⊆ U`, updating `Γ_used` to `Γ_used ⊔ Q.graph` while incrementing `B_deg` by `+1` ONLY
at `x` and `y` and incrementing `B_edge` by `2 ^ (k / 16 + 15)`. -/
lemma IsActiveRouter.route_one {V : Type*} [Fintype V] {Γ : SimpleGraph V} {U : Finset V}
    {Γ_used : SimpleGraph V} {B_deg : V → ℕ} {B_edge : ℕ}
    (hA : IsActiveRouter Γ U Γ_used B_deg B_edge)
    {x y : V} (hne : x ≠ y) (hx : x ∉ U) (hy : y ∉ U)
    {W_extra : Finset V} (hW_sub : W_extra ⊆ U)
    (hW_card : W_extra.card + B_deg x + B_deg y ≤ 2 ^ (3 * Nat.log 2 (Fintype.card V) / 4 + 10))
    (hE_card : B_edge ≤ 2 ^ (25 * Nat.log 2 (Fintype.card V) / 16 + 15)) :
    ∃ Q : SimplePath Γ,
      Disjoint Q.graph Γ_used ∧
      Q.u = x ∧ Q.v = y ∧
      2 ≤ Q.walk.length ∧
      Q.walk.length ≤ 2 ^ (Nat.log 2 (Fintype.card V) / 16 + 15) ∧
      (∀ z ∈ Q.walk.support, z = x ∨ z = y ∨ z ∈ U \ W_extra) ∧
      IsActiveRouter Γ U (Γ_used ⊔ Q.graph)
        (fun z ↦ B_deg z + (if z = x ∨ z = y then 1 else 0))
        (B_edge + 2 ^ (Nat.log 2 (Fintype.card V) / 16 + 15)) := by
  rcases hA with ⟨hR, hused_le, hedge_le, hdeg_le⟩
  set k := Nat.log 2 (Fintype.card V)
  let W_forbid : Finset V := W_extra ∪ U.filter (Γ_used.Adj x) ∪ U.filter (Γ_used.Adj y)
  have hWf_sub : W_forbid ⊆ U := by
    intro u hu
    rcases Finset.mem_union.mp hu with h1 | hy_f
    · rcases Finset.mem_union.mp h1 with hex | hx_f
      · exact hW_sub hex
      · exact (Finset.mem_filter.mp hx_f).1
    · exact (Finset.mem_filter.mp hy_f).1
  have hWf_card : W_forbid.card ≤ 2 ^ (3 * k / 4 + 10) := by
    have hc1 : W_forbid.card ≤
        W_extra.card + (U.filter (Γ_used.Adj x)).card + (U.filter (Γ_used.Adj y)).card := by
      have ha := Finset.card_union_le (W_extra ∪ U.filter (Γ_used.Adj x)) (U.filter (Γ_used.Adj y))
      have hb := Finset.card_union_le W_extra (U.filter (Γ_used.Adj x))
      dsimp only [W_forbid]
      omega
    have hdx := hdeg_le x hx
    have hdy := hdeg_le y hy
    omega
  let E_used := inducedOnSet Γ_used U
  have hE_in_U : ∀ a b, E_used.Adj a b → a ∈ U ∧ b ∈ U :=
    fun _ _ h ↦ ⟨h.2.1, h.2.2⟩
  obtain ⟨Q₀, hQu, hQv, hQlen2, hQlen_ub, hQsup⟩ :=
    hR x y hne hx hy W_forbid hWf_sub hWf_card E_used hE_in_U (hedge_le.trans hE_card)
  let Q : SimplePath Γ := Q₀.mono sdiff_le
  have hQ_len_eq : Q.walk.length = Q₀.walk.length := by simp [Q, SimplePath.mono]
  have hQ_disj : Disjoint Q.graph Γ_used := by
    rw [disjoint_iff_inf_le]
    intro a b ⟨hQab, hUab⟩
    rw [SimplePath.mono_graph] at hQab
    have ha_sup : a ∈ Q₀.walk.support := (Q₀.adj_imp_mem_support hQab).1
    have hb_sup : b ∈ Q₀.walk.support := (Q₀.adj_imp_mem_support hQab).2
    have hno_ends : ¬ (a = x ∧ b = y) ∧ ¬ (a = y ∧ b = x) := by
      have hnot_uv := not_graph_adj_endpoints_of_two_le_length Q₀ hQlen2
      rw [hQu, hQv] at hnot_uv
      exact ⟨fun ⟨rfl, rfl⟩ ↦ hnot_uv hQab, fun ⟨rfl, rfl⟩ ↦ hnot_uv hQab.symm⟩
    have hadj_sdiff : (Γ \ E_used).Adj a b := Q₀.graph_le hQab
    rcases hQsup a ha_sup with rfl | rfl | haU <;> rcases hQsup b hb_sup with rfl | rfl | hbU
    · exact Γ_used.loopless.irrefl _ hUab
    · exact hno_ends.1 ⟨rfl, rfl⟩
    · rw [Finset.mem_sdiff] at hbU
      apply hbU.2
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbU.1, hUab⟩))
    · exact hno_ends.2 ⟨rfl, rfl⟩
    · exact Γ_used.loopless.irrefl _ hUab
    · rw [Finset.mem_sdiff] at hbU
      apply hbU.2
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbU.1, hUab⟩)
    · rw [Finset.mem_sdiff] at haU
      apply haU.2
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨haU.1, hUab.symm⟩))
    · rw [Finset.mem_sdiff] at haU
      apply haU.2
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haU.1, hUab.symm⟩)
    · rw [Finset.mem_sdiff] at haU hbU
      exact hadj_sdiff.2 ⟨hUab, haU.1, hbU.1⟩
  refine ⟨Q, hQ_disj, hQu, hQv, hQ_len_eq ▸ hQlen2, hQ_len_eq ▸ hQlen_ub, ?_, ?_⟩
  · intro z hz
    rw [SimplePath.mono_support] at hz
    rcases hQsup z hz with rfl | rfl | hzU
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · rw [Finset.mem_sdiff] at hzU ⊢
      exact Or.inr (Or.inr ⟨hzU.1, fun hWx ↦
        hzU.2 (Finset.mem_union_left _ (Finset.mem_union_left _ hWx))⟩)
  · refine ⟨hR, sup_le hused_le Q.graph_le, ?_, ?_⟩
    · have hle_sup : inducedOnSet (Γ_used ⊔ Q.graph) U ≤
          inducedOnSet Γ_used U ⊔ Q.graph := by
        rw [inducedOnSet_sup]
        exact sup_le_sup_left (inducedOnSet_le Q.graph U) _
      have hcard_add := card_edgeFinset_le_add_sup_bd
        (instG := (inducedOnSet (Γ_used ⊔ Q.graph) U).fintypeEdgeSet)
        (instA := (inducedOnSet Γ_used U).fintypeEdgeSet)
        (instB := Q.graph.fintypeEdgeSet) hle_sup
      have hQ_ecard : (@edgeFinset V Q.graph Q.graph.fintypeEdgeSet).card ≤ 2 ^ (k / 16 + 15) := by
        have heq_inst : (@edgeFinset V Q.graph Q.graph.fintypeEdgeSet).card =
            Q.graph.edgeFinset.card := by
          congr 2
        rw [heq_inst, Q.card_edgeFinset_graph, hQ_len_eq]
        exact hQlen_ub
      have heq_u : (@edgeFinset V (inducedOnSet Γ_used U)
          (inducedOnSet Γ_used U).fintypeEdgeSet).card =
          (inducedOnSet Γ_used U).edgeFinset.card := by
        congr 2
      have heq_g : (inducedOnSet (Γ_used ⊔ Q.graph) U).edgeFinset.card =
          (@edgeFinset V (inducedOnSet (Γ_used ⊔ Q.graph) U)
            (inducedOnSet (Γ_used ⊔ Q.graph) U).fintypeEdgeSet).card := by
        congr 2
      rw [heq_g]
      rw [heq_u] at hcard_add
      dsimp only [k] at hQ_ecard ⊢
      omega
    · intro z hz_not_U
      dsimp only
      have hc_add : (U.filter ((Γ_used ⊔ Q.graph).Adj z)).card ≤
          (U.filter (Γ_used.Adj z)).card + (U.filter (Q.graph.Adj z)).card := by
        have hsub_f : U.filter ((Γ_used ⊔ Q.graph).Adj z) ⊆
            U.filter (Γ_used.Adj z) ∪ U.filter (Q.graph.Adj z) := by
          intro u hu
          rw [Finset.mem_filter, sup_adj] at hu
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          exact hu.2.elim (fun h1 ↦ Or.inl ⟨hu.1, h1⟩) (fun h2 ↦ Or.inr ⟨hu.1, h2⟩)
        exact (Finset.card_le_card hsub_f).trans (Finset.card_union_le _ _)
      have hdz := hdeg_le z hz_not_U
      have hconv : (@Finset.filter V ((Γ_used ⊔ Q.graph).Adj z)
          (Classical.decPred _) U).card =
          (U.filter ((Γ_used ⊔ Q.graph).Adj z)).card := by
        congr 2
      rw [hconv]
      by_cases hzx : z = x ∨ z = y
      · rw [if_pos hzx]
        have hQ_z_le : (U.filter (Q.graph.Adj z)).card ≤ 1 := by
          have hsub_u : U.filter (Q.graph.Adj z) ⊆ Finset.univ.filter (Q.graph.Adj z) :=
            Finset.filter_subset_filter _ (Finset.subset_univ U)
          refine (Finset.card_le_card hsub_u).trans ?_
          rcases hzx with rfl | rfl
          · have hQu' : Q.u = z := hQu
            rw [← hQu']
            exact card_filter_graph_adj_u_le_one Q
          · have hQv' : Q.v = z := hQv
            rw [← hQv']
            exact card_filter_graph_adj_v_le_one Q
        omega
      · rw [if_neg hzx]
        push Not at hzx
        have hempty : U.filter (Q.graph.Adj z) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro u hu
          have hadj_zu := (Finset.mem_filter.mp hu).2
          rw [SimplePath.mono_graph] at hadj_zu
          have hz_sup : z ∈ Q₀.walk.support := (Q₀.adj_imp_mem_support hadj_zu).1
          rcases hQsup z hz_sup with h1 | h2 | h3
          · exact hzx.1 h1
          · exact hzx.2 h2
          · exact hz_not_U (Finset.mem_sdiff.mp h3).1
        rw [hempty, Finset.card_empty] at hc_add
        omega

open scoped Classical in
/-- Batch daisy-chain routing on an active router: closes `b` batches `(m : Fin b → ℕ)` of
vertex-disjoint paths into `b` cycles while preserving `IsActiveRouter` with explicit per-vertex
endpoint-multiplicity and edge-usage updates. -/
theorem daisy_chain_batches_active_emb {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph W} {Γ Γ_used : SimpleGraph V} {U : Finset V}
    {B_deg : V → ℕ} {B_edge : ℕ}
    (emb : V ↪ W)
    (hA : IsActiveRouter Γ U Γ_used B_deg B_edge)
    (hk : 400 ≤ Nat.log 2 (Fintype.card V))
    {b : ℕ} {m : Fin b → ℕ}
    (hm_pos : ∀ j, 1 ≤ m j)
    (hm_ub : ∀ j, m j ≤ 2 ^ (Nat.log 2 (Fintype.card V) / 2))
    (hsum_m : B_edge + (∑ j : Fin b, m j) * 2 ^ (Nat.log 2 (Fintype.card V) / 16 + 15) ≤
      2 ^ (25 * Nat.log 2 (Fintype.card V) / 16 + 15))
    (P : (j : Fin b) → Fin (m j) → SimplePath G)
    (endU endV : (j : Fin b) → Fin (m j) → V)
    (hendU : ∀ j r, (P j r).u = emb (endU j r))
    (hendV : ∀ j r, (P j r).v = emb (endV j r))
    (hbatch_vdisj : ∀ (j : Fin b) (r₁ r₂ : Fin (m j)), r₁ ≠ r₂ →
      ∀ z, z ∈ (P j r₁).walk.support → z ∉ (P j r₂).walk.support)
    (hP_edisj : ∀ (j₁ : Fin b) (r₁ : Fin (m j₁)) (j₂ : Fin b) (r₂ : Fin (m j₂)),
      (⟨j₁, r₁⟩ : Σ j : Fin b, Fin (m j)) ≠ ⟨j₂, r₂⟩ →
      Disjoint (P j₁ r₁).graph (P j₂ r₂).graph)
    (hP_Γ : ∀ j r, Disjoint (P j r).graph (Γ.map emb))
    (hP_U : ∀ j r, ∀ u ∈ U, emb u ∉ (P j r).walk.support)
    (hdeg_cap : ∀ v : V, v ∉ U →
      B_deg v + 2 * (∑ j : Fin b,
        ((Finset.univ : Finset (Fin (m j))).filter
          (fun r ↦ v = endU j r ∨ v = endV j r)).card) ≤
      2 ^ (3 * Nat.log 2 (Fintype.card V) / 4 + 8)) :
    ∃ Γ_add : SimpleGraph V,
      Disjoint Γ_add Γ_used ∧
      Γ_add ≤ Γ ∧
      HasCycleEdgeDecomp ((⨆ j : Fin b, ⨆ r : Fin (m j), (P j r).graph) ⊔ Γ_add.map emb) b ∧
      IsActiveRouter Γ U (Γ_used ⊔ Γ_add)
        (fun v ↦ B_deg v + 2 * ∑ j : Fin b,
          ((Finset.univ : Finset (Fin (m j))).filter
            (fun r ↦ v = endU j r ∨ v = endV j r)).card)
        (B_edge + (∑ j : Fin b, m j) * 2 ^ (Nat.log 2 (Fintype.card V) / 16 + 15)) := by
  set k := Nat.log 2 (Fintype.card V)
  have hendU_not_U : ∀ j r, endU j r ∉ U := by
    intro j r hu
    have hmem : emb (endU j r) ∈ (P j r).walk.support := hendU j r ▸ (P j r).u_mem_support
    exact hP_U j r (endU j r) hu hmem
  have hendV_not_U : ∀ j r, endV j r ∉ U := by
    intro j r hv
    have hmem : emb (endV j r) ∈ (P j r).walk.support := hendV j r ▸ (P j r).v_mem_support
    exact hP_U j r (endV j r) hv hmem
  have hend_ne : ∀ (j : Fin b) (r : Fin (m j)), endV j r ≠ endU j (finNext (hm_pos j) r) := by
    intro j r hEq
    by_cases hsame : finNext (hm_pos j) r = r
    · rw [hsame] at hEq
      have hne_P := (P j r).ne_endpoints
      rw [hendU j r, hendV j r] at hne_P
      exact hne_P (congrArg emb hEq.symm)
    · have hm1 : emb (endV j r) ∈ (P j r).walk.support := hendV j r ▸ (P j r).v_mem_support
      have hm2 : emb (endV j r) ∈ (P j (finNext (hm_pos j) r)).walk.support := by
        rw [hEq, ← hendU j (finNext (hm_pos j) r)]
        exact (P j (finNext (hm_pos j) r)).u_mem_support
      exact hbatch_vdisj j r (finNext (hm_pos j) r) (Ne.symm hsame) (emb (endV j r)) hm1 hm2
  let Idx := Σ j : Fin b, Fin (m j)
  have hcard_Idx : Fintype.card Idx = ∑ j : Fin b, m j := by simp [Idx]
  -- Bound link endpoint multiplicity on any `S : Finset Idx`.
  have hS_mult : ∀ (S : Finset Idx) (v : V),
      (S.filter (fun p ↦ v = endV p.1 p.2 ∨ v = endU p.1 (finNext (hm_pos p.1) p.2))).card ≤
      2 * ∑ j : Fin b,
        ((Finset.univ : Finset (Fin (m j))).filter
          (fun r ↦ v = endU j r ∨ v = endV j r)).card := by
    intro S v
    have hsub : S.filter (fun p ↦ v = endV p.1 p.2 ∨ v = endU p.1 (finNext (hm_pos p.1) p.2)) ⊆
        (Finset.univ : Finset Idx).filter
          (fun p ↦ v = endV p.1 p.2 ∨ v = endU p.1 (finNext (hm_pos p.1) p.2)) :=
      Finset.filter_subset_filter _ (Finset.subset_univ S)
    refine (Finset.card_le_card hsub).trans ?_
    have hbij_sum :
        ((Finset.univ : Finset Idx).filter
          (fun p ↦ v = endV p.1 p.2 ∨ v = endU p.1 (finNext (hm_pos p.1) p.2))).card =
        ∑ j : Fin b,
          ((Finset.univ : Finset (Fin (m j))).filter
            (fun r ↦ v = endV j r ∨ v = endU j (finNext (hm_pos j) r))).card := by
      have huniv_eq : (Finset.univ : Finset Idx) =
          (Finset.univ : Finset (Fin b)).sigma (fun j ↦ (Finset.univ : Finset (Fin (m j)))) := rfl
      rw [huniv_eq, Finset.filter_sigma, Finset.card_sigma]
    rw [hbij_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    let F_base := (Finset.univ : Finset (Fin (m j))).filter (fun r ↦ v = endU j r ∨ v = endV j r)
    let F₁ := (Finset.univ : Finset (Fin (m j))).filter (fun r ↦ v = endV j r)
    let F₂ := (Finset.univ : Finset (Fin (m j))).filter
      (fun r ↦ v = endU j (finNext (hm_pos j) r))
    have hunion : (Finset.univ : Finset (Fin (m j))).filter
        (fun r ↦ v = endV j r ∨ v = endU j (finNext (hm_pos j) r)) = F₁ ∪ F₂ := by
      ext r; simp [F₁, F₂]
    have hF₁ : F₁.card ≤ F_base.card :=
      Finset.card_le_card fun r hr ↦ by
        simp only [F₁, F_base, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        exact Or.inr hr
    have hF₂ : F₂.card ≤ F_base.card := by
      rw [← Finset.card_image_of_injective F₂ (finNext_injective (hm_pos j))]
      refine Finset.card_le_card fun r' hr' ↦ ?_
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hr'
      simp only [F₂, F_base, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact Or.inl hr
    rw [hunion]
    dsimp only [F_base] at hF₁ hF₂
    exact (Finset.card_union_le F₁ F₂).trans (by omega)
  -- Induct over `S : Finset Idx` maintaining `IsActiveRouter`.
  have hind : ∀ S : Finset Idx,
      ∃ Q : (p : Idx) → p ∈ S → SimplePath Γ,
        (∀ p (hp : p ∈ S),
          (Q p hp).u = endV p.1 p.2 ∧
          (Q p hp).v = endU p.1 (finNext (hm_pos p.1) p.2) ∧
          2 ≤ (Q p hp).walk.length ∧
          (Q p hp).walk.length ≤ 2 ^ (k / 16 + 15) ∧
          (∀ z ∈ (Q p hp).walk.support,
            z = endV p.1 p.2 ∨ z = endU p.1 (finNext (hm_pos p.1) p.2) ∨ z ∈ U) ∧
          Disjoint (Q p hp).graph Γ_used) ∧
        (∀ p₁ (hp₁ : p₁ ∈ S) p₂ (hp₂ : p₂ ∈ S), p₁ ≠ p₂ →
          Disjoint (Q p₁ hp₁).graph (Q p₂ hp₂).graph) ∧
        (∀ (j : Fin b) (r₁ r₂ : Fin (m j)) (h₁ : ⟨j, r₁⟩ ∈ S) (h₂ : ⟨j, r₂⟩ ∈ S),
          r₁ ≠ r₂ → ∀ u ∈ U,
            u ∈ (Q ⟨j, r₁⟩ h₁).walk.support → u ∉ (Q ⟨j, r₂⟩ h₂).walk.support) ∧
        IsActiveRouter Γ U (Γ_used ⊔ ⨆ p : S, (Q p.1 p.2).graph)
          (fun v ↦ B_deg v +
            (S.filter (fun p ↦ v = endV p.1 p.2 ∨ v = endU p.1 (finNext (hm_pos p.1) p.2))).card)
          (B_edge + S.card * 2 ^ (k / 16 + 15)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      let Q_emp : (p : Idx) → p ∈ (∅ : Finset Idx) → SimplePath Γ :=
        fun _ hp ↦ False.elim (Finset.notMem_empty _ hp)
      refine ⟨Q_emp, ?_, ?_, ?_, ?_⟩
      · intro _ hp; exact False.elim (Finset.notMem_empty _ hp)
      · intro _ hp; exact False.elim (Finset.notMem_empty _ hp)
      · intro _ _ _ h₁; exact False.elim (Finset.notMem_empty _ h₁)
      · have hbot_sup : (⨆ p : (∅ : Finset Idx), (Q_emp p.1 p.2).graph) = ⊥ := by
          ext a c; simp [iSup_adj]
        rw [hbot_sup, sup_bot_eq]
        simpa using hA
    | @insert p₀ S hp₀_not ih =>
      obtain ⟨Q, hQ_props, hQ_disj, hQ_batch, hA_S⟩ := ih
      let x := endV p₀.1 p₀.2
      let y := endU p₀.1 (finNext (hm_pos p₀.1) p₀.2)
      have hxy_ne : x ≠ y := hend_ne p₀.1 p₀.2
      have hx_not_U : x ∉ U := hendV_not_U p₀.1 p₀.2
      have hy_not_U : y ∉ U := hendU_not_U p₀.1 (finNext (hm_pos p₀.1) p₀.2)
      let W_extra : Finset V :=
        (S.attach.filter (fun p ↦ p.1.1 = p₀.1)).biUnion
          (fun p ↦ (Q p.1 p.2).walk.support.toFinset ∩ U)
      have hW_sub : W_extra ⊆ U := by
        intro u hu
        obtain ⟨_, -, hf⟩ := Finset.mem_biUnion.mp hu
        exact (Finset.mem_inter.mp hf).2
      have hW_card : W_extra.card ≤ 2 ^ (k / 2 + k / 16 + 16) := by
        have hc1 : W_extra.card ≤
            (S.attach.filter (fun p ↦ p.1.1 = p₀.1)).card * (2 ^ (k / 16 + 15) + 1) := by
          calc
            W_extra.card ≤ ∑ p ∈ S.attach.filter (fun p ↦ p.1.1 = p₀.1),
                ((Q p.1 p.2).walk.support.toFinset ∩ U).card := Finset.card_biUnion_le
            _ ≤ ∑ p ∈ S.attach.filter (fun p ↦ p.1.1 = p₀.1),
                (Q p.1 p.2).walk.support.length := by
              refine Finset.sum_le_sum fun p _ ↦ ?_
              exact (Finset.card_le_card Finset.inter_subset_left).trans (List.toFinset_card_le _)
            _ ≤ ∑ _p ∈ S.attach.filter (fun p ↦ p.1.1 = p₀.1), (2 ^ (k / 16 + 15) + 1) := by
              refine Finset.sum_le_sum fun p _ ↦ ?_
              rw [Walk.length_support]
              have hlen := (hQ_props p.1 p.2).2.2.2.1
              omega
            _ = (S.attach.filter (fun p ↦ p.1.1 = p₀.1)).card * (2 ^ (k / 16 + 15) + 1) := by simp
        have hc2 : (S.attach.filter (fun p ↦ p.1.1 = p₀.1)).card < m p₀.1 := by
          have hinj : (S.attach.filter (fun p ↦ p.1.1 = p₀.1)).card ≤
              ((Finset.univ : Finset (Fin (m p₀.1))).erase p₀.2).card := by
            refine Finset.card_le_card_of_injOn
              (fun p ↦ if h : p.1.1 = p₀.1 then h ▸ p.1.2 else p₀.2) ?_ ?_
            · intro p hp
              rw [Finset.mem_coe, Finset.mem_filter] at hp
              have hj : p.1.1 = p₀.1 := hp.2
              rw [Finset.mem_coe, Finset.mem_erase]
              refine ⟨?_, Finset.mem_univ _⟩
              intro hEq
              dsimp only at hEq
              rw [dif_pos hj] at hEq
              apply hp₀_not
              have hp_eq : p.1 = p₀ := by
                rcases p with ⟨⟨j', r'⟩, hpS⟩
                dsimp at hj hEq
                subst hj
                dsimp at hEq
                subst hEq
                rfl
              exact hp_eq ▸ p.2
            · intro p₁ hp₁ p₂ hp₂ hEq
              rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
              have hj₁ : p₁.1.1 = p₀.1 := hp₁.2
              have hj₂ : p₂.1.1 = p₀.1 := hp₂.2
              dsimp only at hEq
              rw [dif_pos hj₁, dif_pos hj₂] at hEq
              apply Subtype.ext
              rcases p₁ with ⟨⟨j₁, r₁⟩, _⟩
              rcases p₂ with ⟨⟨j₂, r₂⟩, _⟩
              dsimp at hj₁ hj₂ hEq
              subst hj₁
              subst hj₂
              dsimp at hEq
              subst hEq
              rfl
          have herase : ((Finset.univ : Finset (Fin (m p₀.1))).erase p₀.2).card < m p₀.1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ p₀.2), Finset.card_fin]
            have := hm_pos p₀.1
            omega
          exact lt_of_le_of_lt hinj herase
        have hm_le := hm_ub p₀.1
        have hstep1 : (S.attach.filter (fun p ↦ p.1.1 = p₀.1)).card ≤ 2 ^ (k / 2) := by omega
        have hstep2 : 2 ^ (k / 16 + 15) + 1 ≤ 2 ^ (k / 16 + 16) := by
          have h1 : 1 ≤ 2 ^ (k / 16 + 15) := Nat.one_le_pow _ 2 (by norm_num)
          have h2 : 2 ^ (k / 16 + 16) = 2 * 2 ^ (k / 16 + 15) := by
            rw [show k / 16 + 16 = (k / 16 + 15) + 1 by omega, pow_add]
            ring
          omega
        calc
          W_extra.card ≤ 2 ^ (k / 2) * 2 ^ (k / 16 + 16) :=
            hc1.trans (Nat.mul_le_mul hstep1 hstep2)
          _ = 2 ^ (k / 2 + k / 16 + 16) := by
            rw [← pow_add, show k / 2 + (k / 16 + 16) = k / 2 + k / 16 + 16 by omega]
      have hdeg_cap_S : ∀ z : V, z ∉ U →
          B_deg z + (S.filter (fun p ↦ z = endV p.1 p.2 ∨ z = endU p.1 (finNext (hm_pos p.1) p.2))).card ≤
            2 ^ (3 * k / 4 + 8) := by
        intro z hz
        have hsm := hS_mult S z
        have hdc := hdeg_cap z hz
        omega
      have hW_deg_le :
          W_extra.card +
            (B_deg x + (S.filter (fun p ↦ x = endV p.1 p.2 ∨ x = endU p.1 (finNext (hm_pos p.1) p.2))).card) +
            (B_deg y + (S.filter (fun p ↦ y = endV p.1 p.2 ∨ y = endU p.1 (finNext (hm_pos p.1) p.2))).card) ≤
          2 ^ (3 * k / 4 + 10) := by
        have hpw : 2 ^ (k / 2 + k / 16 + 16) ≤ 2 ^ (3 * k / 4 + 8) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have hdx := hdeg_cap_S x hx_not_U
        have hdy := hdeg_cap_S y hy_not_U
        have h4 : 2 ^ (3 * k / 4 + 10) = 4 * 2 ^ (3 * k / 4 + 8) := by
          rw [show 3 * k / 4 + 10 = (3 * k / 4 + 8) + 2 by omega, pow_add]
          ring
        omega
      have hE_le : B_edge + S.card * 2 ^ (k / 16 + 15) ≤ 2 ^ (25 * k / 16 + 15) := by
        have hScard : S.card ≤ ∑ j : Fin b, m j := by
          rw [← hcard_Idx]
          exact Finset.card_le_univ S
        exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hScard) B_edge).trans hsum_m
      obtain ⟨Q₀, hQ₀_disj, hQ₀u, hQ₀v, hQ₀len2, hQ₀len_ub, hQ₀sup, hA_next⟩ :=
        hA_S.route_one hxy_ne hx_not_U hy_not_U hW_sub hW_deg_le hE_le
      let Q' : (p : Idx) → p ∈ insert p₀ S → SimplePath Γ :=
        fun p hp ↦ if h : p = p₀ then Q₀ else Q p (Finset.mem_of_mem_insert_of_ne hp h)
      have hQ'_ne : ∀ p (hp : p ∈ insert p₀ S) (hne : p ≠ p₀),
          Q' p hp = Q p (Finset.mem_of_mem_insert_of_ne hp hne) := fun _ _ hne ↦ dif_neg hne
      refine ⟨Q', ?_, ?_, ?_, ?_⟩
      · intro p hp
        by_cases h : p = p₀
        · subst h
          dsimp only [Q']
          rw [dif_pos rfl]
          refine ⟨hQ₀u, hQ₀v, hQ₀len2, hQ₀len_ub, ?_, hQ₀_disj.mono_right le_sup_left⟩
          intro z hz
          rcases hQ₀sup z hz with rfl | rfl | hzU
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Finset.mem_sdiff.mp hzU).1)
        · rw [hQ'_ne p hp h]
          exact hQ_props p _
      · intro p₁ hp₁ p₂ hp₂ hne
        by_cases h₁ : p₁ = p₀
        · subst h₁
          have h₂ : p₂ ≠ p₁ := hne.symm
          dsimp only [Q']
          rw [dif_pos rfl, dif_neg h₂]
          have hp₂S : p₂ ∈ S := Finset.mem_of_mem_insert_of_ne hp₂ h₂
          exact hQ₀_disj.mono_right (le_sup_of_le_right (le_iSup (fun p : S ↦ (Q p.1 p.2).graph) ⟨p₂, hp₂S⟩))
        · by_cases h₂ : p₂ = p₀
          · subst h₂
            dsimp only [Q']
            rw [dif_neg h₁, dif_pos rfl]
            have hp₁S : p₁ ∈ S := Finset.mem_of_mem_insert_of_ne hp₁ h₁
            exact (hQ₀_disj.mono_right
              (le_sup_of_le_right (le_iSup (fun p : S ↦ (Q p.1 p.2).graph) ⟨p₁, hp₁S⟩))).symm
          · rw [hQ'_ne p₁ hp₁ h₁, hQ'_ne p₂ hp₂ h₂]
            exact hQ_disj p₁ _ p₂ _ hne
      · intro j r₁ r₂ h₁ h₂ hr_ne u huU hu₁ hu₂
        by_cases heq₁ : (⟨j, r₁⟩ : Idx) = p₀
        · have heq₂ : (⟨j, r₂⟩ : Idx) ≠ p₀ := by
            intro hEq
            have := heq₁.trans hEq.symm
            exact hr_ne (eq_of_heq (Sigma.mk.inj_iff.mp this).2)
          rw [hQ'_ne _ h₂ heq₂] at hu₂
          have hp₂S : (⟨j, r₂⟩ : Idx) ∈ S := Finset.mem_of_mem_insert_of_ne h₂ heq₂
          have hu_W : u ∈ W_extra := by
            refine Finset.mem_biUnion.mpr ⟨⟨⟨j, r₂⟩, hp₂S⟩, ?_, ?_⟩
            · rw [Finset.mem_filter]
              exact ⟨Finset.mem_attach _ _, (Sigma.mk.inj_iff.mp heq₁).1⟩
            · exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hu₂, huU⟩
          have hQp₀_eq : Q' ⟨j, r₁⟩ h₁ = Q₀ := dif_pos heq₁
          rw [hQp₀_eq] at hu₁
          rcases hQ₀sup u hu₁ with rfl | rfl | hu_sdiff
          · exact hx_not_U huU
          · exact hy_not_U huU
          · exact (Finset.mem_sdiff.mp hu_sdiff).2 hu_W
        · by_cases heq₂ : (⟨j, r₂⟩ : Idx) = p₀
          · rw [hQ'_ne _ h₁ heq₁] at hu₁
            have hp₁S : (⟨j, r₁⟩ : Idx) ∈ S := Finset.mem_of_mem_insert_of_ne h₁ heq₁
            have hu_W : u ∈ W_extra := by
              refine Finset.mem_biUnion.mpr ⟨⟨⟨j, r₁⟩, hp₁S⟩, ?_, ?_⟩
              · rw [Finset.mem_filter]
                exact ⟨Finset.mem_attach _ _, (Sigma.mk.inj_iff.mp heq₂).1⟩
              · exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hu₁, huU⟩
            have hQp₀_eq : Q' ⟨j, r₂⟩ h₂ = Q₀ := dif_pos heq₂
            rw [hQp₀_eq] at hu₂
            rcases hQ₀sup u hu₂ with rfl | rfl | hu_sdiff
            · exact hx_not_U huU
            · exact hy_not_U huU
            · exact (Finset.mem_sdiff.mp hu_sdiff).2 hu_W
          · rw [hQ'_ne _ h₁ heq₁] at hu₁
            rw [hQ'_ne _ h₂ heq₂] at hu₂
            exact hQ_batch j r₁ r₂ _ _ hr_ne u huU hu₁ hu₂
      · have hsup_eq : (Γ_used ⊔ ⨆ p : S, (Q p.1 p.2).graph) ⊔ Q₀.graph =
            Γ_used ⊔ ⨆ p : (insert p₀ S : Finset Idx), (Q' p.1 p.2).graph := by
          rw [sup_assoc]
          congr 1
          ext a c
          simp only [sup_adj, iSup_adj, Subtype.exists]
          constructor
          · rintro (⟨p, hpS, hadj⟩ | hadj₀)
            · have hp_ne : p ≠ p₀ := fun h ↦ hp₀_not (h ▸ hpS)
              refine ⟨p, Finset.mem_insert_of_mem hpS, ?_⟩
              dsimp only [Q']
              rw [dif_neg hp_ne]
              exact hadj
            · refine ⟨p₀, Finset.mem_insert_self p₀ S, ?_⟩
              dsimp only [Q']
              rw [dif_pos rfl]
              exact hadj₀
          · rintro ⟨p, hp_ins, hadj⟩
            by_cases h : p = p₀
            · subst h
              dsimp only [Q'] at hadj
              rw [dif_pos rfl] at hadj
              exact Or.inr hadj
            · rw [hQ'_ne p hp_ins h] at hadj
              exact Or.inl ⟨p, Finset.mem_of_mem_insert_of_ne hp_ins h, hadj⟩
        rw [hsup_eq] at hA_next
        refine hA_next.mono_bounds (fun z _ ↦ ?_) ?_
        · rw [Finset.filter_insert]
          by_cases hz_cond : z = endV p₀.1 p₀.2 ∨ z = endU p₀.1 (finNext (hm_pos p₀.1) p₀.2)
          · rw [if_pos hz_cond, if_pos (by simpa [x, y] using hz_cond)]
            have hp₀_nf : p₀ ∉ S.filter
                (fun p ↦ z = endV p.1 p.2 ∨ z = endU p.1 (finNext (hm_pos p.1) p.2)) :=
              fun hm ↦ hp₀_not (Finset.mem_filter.mp hm).1
            rw [Finset.card_insert_of_notMem hp₀_nf]
            omega
          · rw [if_neg hz_cond, if_neg (by simpa [x, y] using hz_cond), Nat.add_zero]
        · rw [Finset.card_insert_of_notMem hp₀_not, Nat.add_mul, one_mul]
          dsimp only [k]
          omega
  -- Instantiate `hind Finset.univ` and close each batch via `close_single_batch_daisy_chain`.
  obtain ⟨Q_univ, hQ_props, hQ_edisj, hQ_batchU, hA_univ⟩ := hind Finset.univ
  let Q : (j : Fin b) → Fin (m j) → SimplePath Γ :=
    fun j r ↦ Q_univ ⟨j, r⟩ (Finset.mem_univ _)
  let Γ_add : SimpleGraph V := ⨆ j : Fin b, ⨆ r : Fin (m j), (Q j r).graph
  have hΓ_add_eq : (⨆ p : (Finset.univ : Finset Idx), (Q_univ p.1 p.2).graph) = Γ_add := by
    ext a c
    simp [Γ_add, Q, Idx, iSup_adj]
  have hΓ_add_le : Γ_add ≤ Γ := iSup_le fun j ↦ iSup_le fun r ↦ (Q j r).graph_le
  have hΓ_add_disj : Disjoint Γ_add Γ_used := by
    rw [disjoint_iff_inf_le]
    intro a c ⟨h1, h2⟩
    rw [iSup_adj] at h1
    obtain ⟨j, hj⟩ := h1
    rw [iSup_adj] at hj
    obtain ⟨r, hr⟩ := hj
    exact disjoint_iff_inf_le.mp (hQ_props ⟨j, r⟩ (Finset.mem_univ _)).2.2.2.2.2 ⟨hr, h2⟩
  let G_amb : SimpleGraph W := G ⊔ Γ.map emb
  let φ : Γ →g G_amb :=
    { toFun := emb
      map_rel' := fun hadj ↦ Or.inr ((SimpleGraph.map_adj_apply (f := emb)).mpr hadj) }
  let P_amb : (j : Fin b) → Fin (m j) → SimplePath G_amb :=
    fun j r ↦ (P j r).mono le_sup_left
  let Q_amb : (j : Fin b) → Fin (m j) → SimplePath G_amb :=
    fun j r ↦ (Q j r).map φ emb.injective
  have hQ_amb_graph : ∀ j r, (Q_amb j r).graph = (Q j r).graph.map emb := by
    intro j r
    ext a c
    simp [Q_amb, φ, SimplePath.map_graph_adj, SimpleGraph.map_adj]
  let BatchGraph : Fin b → SimpleGraph W := fun j ↦
    (⨆ r : Fin (m j), (P j r).graph) ⊔ (⨆ r : Fin (m j), (Q j r).graph.map emb)
  have hbatch_decomp : ∀ j : Fin b, HasCycleEdgeDecomp (BatchGraph j) 1 := by
    intro j
    have h1 := close_single_batch_daisy_chain (hm_pos j) (P_amb j) (Q_amb j)
      (by
        intro r
        have hpr := hQ_props ⟨j, r⟩ (Finset.mem_univ _)
        simp [P_amb, Q_amb, Q, φ, hpr.1, hpr.2.1, hendU, hendV])
      (by
        intro r₁ r₂ hne w hw₁ hw₂
        rw [SimplePath.mono_support] at hw₁ hw₂
        exact hbatch_vdisj j r₁ r₂ hne w hw₁ hw₂)
      (by
        intro r₁ r₂
        rw [SimplePath.mono_graph, hQ_amb_graph]
        exact (hP_Γ j r₁).mono_right (map_mono_emb emb (Q j r₂).graph_le))
      (by
        intro r₁ r₂ hne
        rw [hQ_amb_graph, hQ_amb_graph]
        have hne_sig : (⟨j, r₁⟩ : Idx) ≠ ⟨j, r₂⟩ :=
          fun hEq ↦ hne (eq_of_heq (Sigma.mk.inj_iff.mp hEq).2)
        exact disjoint_map_emb emb
          (hQ_edisj ⟨j, r₁⟩ (Finset.mem_univ _) ⟨j, r₂⟩ (Finset.mem_univ _) hne_sig))
      (by
        intro r₁ r₂ w hwP hwQ
        rw [SimplePath.mono_support] at hwP
        rw [SimplePath.map_support, List.mem_map] at hwQ
        obtain ⟨z, hzQ, rfl⟩ := hwQ
        have hpr := hQ_props ⟨j, r₂⟩ (Finset.mem_univ _)
        rcases hpr.2.2.2.2.1 z hzQ with rfl | rfl | hzU
        · left; simp [Q_amb, Q, φ, hpr.1]
        · right; simp [Q_amb, Q, φ, hpr.2.1]
        · exact False.elim (hP_U j r₁ z hzU hwP))
      (by
        intro r₁ r₂ hne w hwQ₁ hwQ₂
        rw [SimplePath.map_support, List.mem_map] at hwQ₁ hwQ₂
        obtain ⟨z₁, hz₁, rfl⟩ := hwQ₁
        obtain ⟨z₂, hz₂, hw₂⟩ := hwQ₂
        have hz_eq : z₂ = z₁ := emb.injective hw₂
        rw [hz_eq] at hz₂
        have hpr₁ := hQ_props ⟨j, r₁⟩ (Finset.mem_univ _)
        have hpr₂ := hQ_props ⟨j, r₂⟩ (Finset.mem_univ _)
        have hc1 := hpr₁.2.2.2.2.1 z₁ hz₁
        have hc2 := hpr₂.2.2.2.2.1 z₁ hz₂
        have hnotU : z₁ ∉ U :=
          fun hzU ↦ hQ_batchU j r₁ r₂ (Finset.mem_univ _) (Finset.mem_univ _) hne z₁ hzU hz₁ hz₂
        refine ⟨?_, ?_⟩
        · rcases hc1 with rfl | rfl | hzU
          · left; simp [Q_amb, Q, φ, hpr₁.1]
          · right; simp [Q_amb, Q, φ, hpr₁.2.1]
          · exact False.elim (hnotU hzU)
        · rcases hc2 with rfl | rfl | hzU
          · left; simp [Q_amb, Q, φ, hpr₂.1]
          · right; simp [Q_amb, Q, φ, hpr₂.2.1]
          · exact False.elim (hnotU hzU))
    have heq : ((⨆ r : Fin (m j), (P_amb j r).graph) ⊔ (⨆ r : Fin (m j), (Q_amb j r).graph)) =
        BatchGraph j := by
      dsimp [BatchGraph, P_amb]
      congr 1
      · ext a c; simp [iSup_adj]
      · ext a c; simp [iSup_adj, hQ_amb_graph]
    exact h1.congr_graph heq
  have hbatches_disj : ((Finset.univ : Finset (Fin b)) : Set (Fin b)).PairwiseDisjoint BatchGraph := by
    intro j₁ _ j₂ _ hj_ne
    dsimp [Function.onFun, BatchGraph]
    rw [disjoint_sup_left]
    refine ⟨?_, ?_⟩
    · rw [disjoint_sup_right]
      refine ⟨?_, ?_⟩
      · rw [disjoint_iff_inf_le]
        intro a c ⟨h1, h2⟩
        rw [iSup_adj] at h1 h2
        obtain ⟨r₁, hr₁⟩ := h1
        obtain ⟨r₂, hr₂⟩ := h2
        have hne_sig : (⟨j₁, r₁⟩ : Idx) ≠ ⟨j₂, r₂⟩ :=
          fun hEq ↦ hj_ne (Sigma.mk.inj_iff.mp hEq).1
        exact disjoint_iff_inf_le.mp (hP_edisj j₁ r₁ j₂ r₂ hne_sig) ⟨hr₁, hr₂⟩
      · rw [disjoint_iff_inf_le]
        intro a c ⟨h1, h2⟩
        rw [iSup_adj] at h1 h2
        obtain ⟨r₁, hr₁⟩ := h1
        obtain ⟨r₂, hr₂⟩ := h2
        exact disjoint_iff_inf_le.mp
          ((hP_Γ j₁ r₁).mono_right (map_mono_emb emb (Q j₂ r₂).graph_le)) ⟨hr₁, hr₂⟩
    · rw [disjoint_sup_right]
      refine ⟨?_, ?_⟩
      · rw [disjoint_iff_inf_le]
        intro a c ⟨h1, h2⟩
        rw [iSup_adj] at h1 h2
        obtain ⟨r₁, hr₁⟩ := h1
        obtain ⟨r₂, hr₂⟩ := h2
        exact disjoint_iff_inf_le.mp
          (((hP_Γ j₂ r₂).mono_right (map_mono_emb emb (Q j₁ r₁).graph_le)).symm) ⟨hr₁, hr₂⟩
      · rw [disjoint_iff_inf_le]
        intro a c ⟨h1, h2⟩
        rw [iSup_adj] at h1 h2
        obtain ⟨r₁, hr₁⟩ := h1
        obtain ⟨r₂, hr₂⟩ := h2
        have hne_sig : (⟨j₁, r₁⟩ : Idx) ≠ ⟨j₂, r₂⟩ :=
          fun hEq ↦ hj_ne (Sigma.mk.inj_iff.mp hEq).1
        exact disjoint_iff_inf_le.mp
          (disjoint_map_emb emb
            (hQ_edisj ⟨j₁, r₁⟩ (Finset.mem_univ _) ⟨j₂, r₂⟩ (Finset.mem_univ _) hne_sig))
          ⟨hr₁, hr₂⟩
  have hbiSup := HasCycleEdgeDecomp.biSup_disjoint (Finset.univ : Finset (Fin b)) BatchGraph
    (fun _ ↦ 1) hbatches_disj (fun j _ ↦ hbatch_decomp j)
  have hsum_b : (∑ _j ∈ (Finset.univ : Finset (Fin b)), 1) = b := by simp
  rw [hsum_b] at hbiSup
  have hdec_all : HasCycleEdgeDecomp
      ((⨆ j : Fin b, ⨆ r : Fin (m j), (P j r).graph) ⊔ Γ_add.map emb) b := by
    refine hbiSup.congr_graph ?_
    ext a c
    simp only [BatchGraph, Γ_add, map_iSup_emb, sup_adj, iSup_adj, Finset.mem_univ, iSup_pos,
      exists_or]
  rw [hΓ_add_eq] at hA_univ
  refine ⟨Γ_add, hΓ_add_disj, hΓ_add_le, hdec_all, ?_⟩
  refine hA_univ.mono_bounds (fun z _ ↦ ?_) ?_
  · have hsm := hS_mult Finset.univ z
    omega
  · rw [Finset.card_univ, hcard_Idx]

open scoped Classical in
/-- Specialization of `daisy_chain_batches_active_emb` to `W = V` and `m _ = 1` (one path per cycle). -/
theorem route_paths_active {V : Type*} [Fintype V]
    {G Γ Γ_used : SimpleGraph V} {U : Finset V} {B_deg : V → ℕ} {B_edge : ℕ}
    (hA : IsActiveRouter Γ U Γ_used B_deg B_edge)
    (hk : 400 ≤ Nat.log 2 (Fintype.card V))
    {t : ℕ}
    (ht_edge : B_edge + t * 2 ^ (Nat.log 2 (Fintype.card V) / 16 + 15) ≤
      2 ^ (25 * Nat.log 2 (Fintype.card V) / 16 + 15))
    (P : Fin t → SimplePath G)
    (hP_disj : Pairwise (fun i j ↦ Disjoint (P i).graph (P j).graph))
    (hP_Γ : ∀ i, Disjoint (P i).graph Γ)
    (hP_U : ∀ i, ∀ z ∈ (P i).walk.support, z ∉ U)
    (hdeg_cap : ∀ v : V, v ∉ U →
      B_deg v + 2 * ((Finset.univ : Finset (Fin t)).filter
        (fun i ↦ v = (P i).u ∨ v = (P i).v)).card ≤
      2 ^ (3 * Nat.log 2 (Fintype.card V) / 4 + 8)) :
    ∃ Γ_add : SimpleGraph V,
      Disjoint Γ_add Γ_used ∧
      Γ_add ≤ Γ ∧
      HasCycleEdgeDecomp ((⨆ i : Fin t, (P i).graph) ⊔ Γ_add) t ∧
      IsActiveRouter Γ U (Γ_used ⊔ Γ_add)
        (fun v ↦ B_deg v + 2 * ((Finset.univ : Finset (Fin t)).filter
          (fun i ↦ v = (P i).u ∨ v = (P i).v)).card)
        (B_edge + t * 2 ^ (Nat.log 2 (Fintype.card V) / 16 + 15)) := by
  let emb := Function.Embedding.refl V
  let m : Fin t → ℕ := fun _ ↦ 1
  have hm_pos : ∀ j : Fin t, 1 ≤ m j := fun _ ↦ le_rfl
  have hm_ub : ∀ j : Fin t, m j ≤ 2 ^ (Nat.log 2 (Fintype.card V) / 2) :=
    fun _ ↦ Nat.one_le_pow _ 2 (by norm_num)
  have hsum_m : B_edge + (∑ j : Fin t, m j) * 2 ^ (Nat.log 2 (Fintype.card V) / 16 + 15) ≤
      2 ^ (25 * Nat.log 2 (Fintype.card V) / 16 + 15) := by
    simpa [m] using ht_edge
  have hsum_eq : ∀ v : V,
      (∑ j : Fin t,
        ((Finset.univ : Finset (Fin 1)).filter (fun _ ↦ v = (P j).u ∨ v = (P j).v)).card) =
      ((Finset.univ : Finset (Fin t)).filter (fun j ↦ v = (P j).u ∨ v = (P j).v)).card := by
    intro v
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hv : v = (P j).u ∨ v = (P j).v <;> simp [hv]
  obtain ⟨Γ_add, hdisj, hle, hdec, hA'⟩ :=
    daisy_chain_batches_active_emb emb hA hk hm_pos hm_ub hsum_m
      (fun j _ ↦ P j) (fun j _ ↦ (P j).u) (fun j _ ↦ (P j).v)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ r₁ r₂ hne ↦ False.elim (hne (Subsingleton.elim r₁ r₂)))
      (fun j₁ _ j₂ _ hne ↦
        hP_disj (fun hEq ↦ hne (by subst hEq; congr; exact Subsingleton.elim _ _)))
      (fun j _ ↦ by rw [map_refl_eq]; exact hP_Γ j)
      (fun j _ u hu hsup ↦ hP_U j u hsup hu)
      (fun v hv ↦ by rw [hsum_eq v]; exact hdeg_cap v hv)
  rw [map_refl_eq] at hdec
  refine ⟨Γ_add, hdisj, hle, ?_, ?_⟩
  · refine hdec.congr_graph ?_
    congr 1
    ext a c
    simp [iSup_adj, m]
  · refine hA'.mono_bounds (fun v _ ↦ ?_) (by simp [m])
    rw [hsum_eq v]

private lemma sqrt_two_mul_add_one_le_half_pow {n : ℕ} (_hk : 400 ≤ Nat.log 2 n) :
    2 * (Nat.sqrt (2 * n) + 1) ≤ 2 ^ (Nat.log 2 n / 2 + 3) := by
  set k := Nat.log 2 n
  have hn_lt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2n_lt : 2 * n < 2 ^ (k + 2) := by
    calc
      2 * n < 2 * 2 ^ (k + 1) := Nat.mul_lt_mul_of_pos_left hn_lt (by norm_num)
      _ = 2 ^ (k + 2) := by rw [← pow_succ', show k + 1 + 1 = k + 2 by omega]
  let e := k / 2 + 2
  have hsqrt_lt : Nat.sqrt (2 * n) < 2 ^ e := by
    by_contra hge
    push Not at hge
    have hsq : 2 ^ (2 * e) ≤ 2 * n := by
      calc
        2 ^ (2 * e) = 2 ^ e * 2 ^ e := by rw [show 2 * e = e + e by omega, pow_add]
        _ ≤ Nat.sqrt (2 * n) * Nat.sqrt (2 * n) := Nat.mul_le_mul hge hge
        _ ≤ 2 * n := Nat.sqrt_le (2 * n)
    have hpow_le : 2 ^ (k + 2) ≤ 2 ^ (2 * e) :=
      Nat.pow_le_pow_right (by norm_num) (by dsimp [e]; omega)
    omega
  have h1 : Nat.sqrt (2 * n) + 1 ≤ 2 ^ (k / 2 + 2) := by dsimp [e] at hsqrt_lt; omega
  calc
    2 * (Nat.sqrt (2 * n) + 1) ≤ 2 * 2 ^ (k / 2 + 2) := Nat.mul_le_mul_left 2 h1
    _ = 2 ^ (k / 2 + 3) := by rw [← pow_succ', show k / 2 + 2 + 1 = k / 2 + 3 by omega]

private lemma walk_exists_adj_aux_bd {V : Type*} {H : SimpleGraph V}
    {a b : V} (w : H.Walk a b) (hnil : ¬ w.Nil) {z : V} (hz : z ∈ w.support) :
    ∃ y : V, H.Adj z y := by
  induction w with
  | nil => exact False.elim (hnil Walk.Nil.nil)
  | @cons u v c hab rest ih =>
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨v, hab⟩
    · cases rest with
      | nil =>
        simp only [Walk.support_nil, List.mem_singleton] at hz
        subst z
        exact ⟨u, hab.symm⟩
      | cons _ _ =>
        exact ih (by rintro ⟨⟩) hz

private lemma walk_exists_adj_of_ne_bd {V : Type*} {H : SimpleGraph V}
    {a b : V} (hne : a ≠ b) (w : H.Walk a b) {z : V} (hz : z ∈ w.support) :
    ∃ y : V, H.Adj z y := by
  refine walk_exists_adj_aux_bd w ?_ hz
  cases w with
  | nil => exact False.elim (hne rfl)
  | cons _ _ => rintro ⟨⟩

open scoped Classical in
private lemma route_subgraph_avoiding_active {V : Type*} [Fintype V]
    {H Γ : SimpleGraph V} {U : Finset V}
    (hR : IsReservoirRouter Γ U)
    (hk : 400 ≤ Nat.log 2 (Fintype.card V))
    (hdisj : Disjoint H Γ)
    (havoid : ∀ x y : V, H.Adj x y → x ∉ U ∧ y ∉ U) :
    ∃ Γ_used : SimpleGraph V,
      Γ_used ≤ Γ ∧
      HasCycleEdgeDecomp (H ⊔ Γ_used) (3 * Fintype.card V) ∧
      IsActiveRouter Γ U Γ_used
        (fun _ ↦ 2 ^ (Nat.log 2 (Fintype.card V) / 2 + 3))
        (2 ^ (17 * Nat.log 2 (Fintype.card V) / 16 + 16)) := by
  set n := Fintype.card V
  set k := Nat.log 2 n
  obtain ⟨t, P, G_ex, ht_le, hP_disj, hdisj_ex, hsup_ex, hdec_ex, hmult_sqrt⟩ :=
    exists_sparse_path_edge_decomp H
  have hn_lt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have ht_edge_ub : t * 2 ^ (k / 16 + 15) ≤ 2 ^ (17 * k / 16 + 16) := by
    calc
      t * 2 ^ (k / 16 + 15) ≤ 2 ^ (k + 1) * 2 ^ (k / 16 + 15) :=
        Nat.mul_le_mul_right _ (ht_le.trans (le_of_lt hn_lt))
      _ = 2 ^ ((k + 1) + (k / 16 + 15)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (17 * k / 16 + 16) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have ht_edge : 0 + t * 2 ^ (k / 16 + 15) ≤ 2 ^ (25 * k / 16 + 15) := by
    rw [zero_add]
    exact ht_edge_ub.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hP_Γ : ∀ i : Fin t, Disjoint (P i).graph Γ :=
    fun i ↦ hdisj.mono_left (P i).graph_le
  have hP_U : ∀ i : Fin t, ∀ z ∈ (P i).walk.support, z ∉ U := by
    intro i z hz
    obtain ⟨y, hy⟩ := walk_exists_adj_of_ne_bd (P i).ne_endpoints (P i).walk hz
    exact (havoid z y hy).1
  have hsqrt_pow := sqrt_two_mul_add_one_le_half_pow hk
  have hdeg_cap : ∀ v : V, v ∉ U →
      0 + 2 * ((Finset.univ : Finset (Fin t)).filter
        (fun i ↦ v = (P i).u ∨ v = (P i).v)).card ≤
      2 ^ (3 * k / 4 + 8) := by
    intro v _
    rw [zero_add]
    exact (Nat.mul_le_mul_left 2 (hmult_sqrt v)).trans
      (hsqrt_pow.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  obtain ⟨Γ_used, _, hΓ_used_le, hdec_routed, hA'⟩ :=
    route_paths_active (IsActiveRouter.init hR) hk ht_edge P hP_disj hP_Γ hP_U hdeg_cap
  rw [bot_sup_eq] at hA'
  have hG_ex_le : G_ex ≤ H := le_sup_right.trans_eq hsup_ex
  have hdisj_used_ex : Disjoint ((⨆ i : Fin t, (P i).graph) ⊔ Γ_used) G_ex := by
    rw [disjoint_iff_inf_le]
    intro x y ⟨h1, h2⟩
    rcases h1 with h1a | h1b
    · exact disjoint_iff_inf_le.mp hdisj_ex ⟨h1a, h2⟩
    · exact disjoint_iff_inf_le.mp hdisj.symm ⟨hΓ_used_le h1b, hG_ex_le h2⟩
  have hsup_eq : ((⨆ i : Fin t, (P i).graph) ⊔ Γ_used) ⊔ G_ex = H ⊔ Γ_used := by
    calc
      ((⨆ i : Fin t, (P i).graph) ⊔ Γ_used) ⊔ G_ex
        = ((⨆ i : Fin t, (P i).graph) ⊔ G_ex) ⊔ Γ_used := by ac_rfl
      _ = H ⊔ Γ_used := by rw [hsup_ex]
  refine ⟨Γ_used, hΓ_used_le, ?_, ?_⟩
  · rw [← hsup_eq]
    exact (hdec_routed.sup_disjoint hdisj_used_ex hdec_ex).mono (by omega)
  · refine hA'.mono_bounds (fun v _ ↦ ?_) (by simpa using ht_edge_ub)
    rw [zero_add]
    exact (Nat.mul_le_mul_left 2 (hmult_sqrt v)).trans hsqrt_pow

open scoped Classical in
/-- **Open a Cut-Dense Cluster into Internal Pieces + Two Active Residual Routers**:
Given a cut-dense graph `G` on `V` (`400 ≤ k = Nat.log 2 |V|`), decomposes `G_main` internally
into `≤ 7 * |V|` pieces while returning two edge-disjoint active routers `(Γ₁, U₁, Γ_used₁)` and
`(Γ₂, U₂, Γ_used₂)` (`Disjoint U₁ U₂`) with small initial usage (`B_deg ≤ 2 ^ (k / 2 + 3)`,
`B_edge ≤ 2 ^ (17 * k / 16 + 16)`) and a global slice-remainder decomposition bound
`2000000 * |V|` for any subgraph of `Γ₁ ⊔ Γ₂`. -/
theorem open_cutDense_cluster_with_routers {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : 400 ≤ Nat.log 2 (Fintype.card V))
    (hcut : ∀ X : Finset V, 2 * X.card ≤ Fintype.card V →
      X.card * (Fintype.card V - X.card) ≤
        2 ^ (Nat.log 2 (Fintype.card V) / 32) * cutEdgeCount G X) :
    ∃ (Γ₁ Γ₂ G_main Γ_used₁ Γ_used₂ : SimpleGraph V) (U₁ U₂ : Finset V),
      Disjoint Γ₁ Γ₂ ∧ Disjoint (Γ₁ ⊔ Γ₂) G_main ∧ Γ₁ ⊔ Γ₂ ⊔ G_main = G ∧
      Disjoint U₁ U₂ ∧
      (U₁ ∪ U₂).card ≤ 3 * Fintype.card V / 2 ^ (Nat.log 2 (Fintype.card V) / 16) ∧
      U₁.card ≤ 3 * Fintype.card V / 2 ^ (Nat.log 2 (Fintype.card V) / 16) ∧
      U₂.card ≤ 3 * Fintype.card V / 2 ^ (Nat.log 2 (Fintype.card V) / 16) ∧
      Γ_used₁ ≤ Γ₁ ∧ Γ_used₂ ≤ Γ₂ ∧
      HasCycleEdgeDecomp (G_main ⊔ Γ_used₁ ⊔ Γ_used₂) (7 * Fintype.card V) ∧
      (∀ H : SimpleGraph V, H ≤ Γ₁ ⊔ Γ₂ → HasCycleEdgeDecomp H (2000000 * Fintype.card V)) ∧
      IsActiveRouter Γ₁ U₁ Γ_used₁
        (fun _ ↦ 2 ^ (Nat.log 2 (Fintype.card V) / 2 + 3))
        (2 ^ (17 * Nat.log 2 (Fintype.card V) / 16 + 16)) ∧
      IsActiveRouter Γ₂ U₂ Γ_used₂
        (fun _ ↦ 2 ^ (Nat.log 2 (Fintype.card V) / 2 + 3))
        (2 ^ (17 * Nat.log 2 (Fintype.card V) / 16 + 16)) := by
  set n := Fintype.card V
  set k := Nat.log 2 n
  obtain ⟨Γ₁, Γ₂, G_main, U₁, U₂, hdisj_Γ, hdisj_main, hsup_G, hdisj_U,
      hU12_card, hU1_card, hU2_card, hslice_decomp, hR₁, _, _, hR₂⟩ :=
    exists_cutDense_slice_and_reservoirs G hk hcut
  let G₁ : SimpleGraph V := {
    Adj := fun x y ↦ G_main.Adj x y ∧ x ∉ U₁ ∧ y ∉ U₁
    symm := ⟨fun _ _ ⟨h, hx, hy⟩ ↦ ⟨h.symm, hy, hx⟩⟩
    loopless := ⟨fun _ ⟨h, _, _⟩ ↦ G_main.ne_of_adj h rfl⟩
  }
  let G₂ : SimpleGraph V := {
    Adj := fun x y ↦ G_main.Adj x y ∧
      ((x ∈ U₁ ∧ y ∉ U₁ ∧ y ∉ U₂) ∨ (y ∈ U₁ ∧ x ∉ U₁ ∧ x ∉ U₂))
    symm := ⟨fun _ _ ⟨h, hor⟩ ↦ ⟨h.symm, hor.elim Or.inr Or.inl⟩⟩
    loopless := ⟨fun _ ⟨h, _⟩ ↦ G_main.ne_of_adj h rfl⟩
  }
  let G₃ : SimpleGraph V := {
    Adj := fun x y ↦ G_main.Adj x y ∧
      ((x ∈ U₁ ∧ y ∈ U₁ ∪ U₂) ∨ (y ∈ U₁ ∧ x ∈ U₁ ∪ U₂))
    symm := ⟨fun _ _ ⟨h, hor⟩ ↦ ⟨h.symm, hor.elim Or.inr Or.inl⟩⟩
    loopless := ⟨fun _ ⟨h, _⟩ ↦ G_main.ne_of_adj h rfl⟩
  }
  have hG₁_le : G₁ ≤ G_main := fun _ _ h ↦ h.1
  have hG₂_le : G₂ ≤ G_main := fun _ _ h ↦ h.1
  have hG₃_le : G₃ ≤ G_main := fun _ _ h ↦ h.1
  have hΓ₁_disj_main : Disjoint Γ₁ G_main := hdisj_main.mono_left le_sup_left
  have hΓ₂_disj_main : Disjoint Γ₂ G_main := hdisj_main.mono_left le_sup_right
  obtain ⟨Γ_used₁, hused₁_le, hdec₁, hA₁⟩ :=
    route_subgraph_avoiding_active hR₁ hk
      (hΓ₁_disj_main.symm.mono_left hG₁_le)
      (fun _ _ h ↦ ⟨h.2.1, h.2.2⟩)
  obtain ⟨Γ_used₂, hused₂_le, hdec₂, hA₂⟩ :=
    route_subgraph_avoiding_active hR₂ hk
      (hΓ₂_disj_main.symm.mono_left hG₂_le)
      (fun x y h ↦ by
        rcases h.2 with ⟨hxU₁, _, hyU₂⟩ | ⟨hyU₁, _, hxU₂⟩
        · exact ⟨Finset.disjoint_left.mp hdisj_U hxU₁, hyU₂⟩
        · exact ⟨hxU₂, Finset.disjoint_left.mp hdisj_U hyU₁⟩)
  -- Decompose `G₃` on `U₁ ∪ U₂` via `erdos_gallai_nlogn`.
  have hdec₃ : HasCycleEdgeDecomp G₃ n := by
    let U₁₂ := U₁ ∪ U₂
    let emb : ↥U₁₂ ↪ V := Function.Embedding.subtype (· ∈ U₁₂)
    let H₃ : SimpleGraph ↥U₁₂ := G₃.comap emb
    have hmap_eq : H₃.map emb = G₃ := by
      ext x y
      rw [SimpleGraph.map_adj]
      constructor
      · rintro ⟨a, b, hab, rfl, rfl⟩; exact hab
      · intro hxy
        rcases hxy.2 with ⟨hxU₁, hyU⟩ | ⟨hyU₁, hxU⟩
        · exact ⟨⟨x, Finset.mem_union_left U₂ hxU₁⟩, ⟨y, hyU⟩, hxy, rfl, rfl⟩
        · exact ⟨⟨x, hxU⟩, ⟨y, Finset.mem_union_left U₂ hyU₁⟩, hxy, rfl, rfl⟩
    have hdec_H₃ : HasCycleEdgeDecomp G₃
        (2 * Fintype.card ↥U₁₂ * (Nat.log 2 (Fintype.card ↥U₁₂) + 2)) := by
      rw [← hmap_eq]
      exact (erdos_gallai_nlogn H₃).map_emb emb
    refine hdec_H₃.mono ?_
    set m := Fintype.card ↥U₁₂
    have hm_eq : m = U₁₂.card := Fintype.card_coe U₁₂
    have hm_le_n : m ≤ n := by rw [hm_eq]; simpa [n] using Finset.card_le_univ U₁₂
    have hlog_le : Nat.log 2 m ≤ k := Nat.log_mono_right hm_le_n
    let u := k / 16
    have hu_ge : 25 ≤ u := by dsimp [u]; omega
    have h6k_le : 6 * (k + 2) ≤ 2 ^ u := by
      have hlt : u - 8 < 2 ^ (u - 8) := Nat.lt_two_pow_self
      have hpow_split : 2 ^ u = 256 * 2 ^ (u - 8) := by
        rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_add]
        congr 1; omega
      have hk_ub : k ≤ 16 * u + 15 := by dsimp [u]; omega
      omega
    let q := 3 * n / 2 ^ u
    have hm_le_q : m ≤ q := by rw [hm_eq]; exact hU12_card
    have hqd_le : q * 2 ^ u ≤ 3 * n := Nat.div_mul_le_self (3 * n) (2 ^ u)
    have h3mul : 3 * (2 * m * (Nat.log 2 m + 2)) ≤ 3 * n := by
      calc
        3 * (2 * m * (Nat.log 2 m + 2))
          ≤ 3 * (2 * q * (k + 2)) :=
            Nat.mul_le_mul_left 3
              (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm_le_q) (Nat.add_le_add_right hlog_le 2))
        _ = q * (6 * (k + 2)) := by ring
        _ ≤ q * 2 ^ u := Nat.mul_le_mul_left q h6k_le
        _ ≤ 3 * n := hqd_le
    omega
  have hdisj_G₁_G₂ : Disjoint G₁ G₂ := by
    rw [disjoint_iff_inf_le]
    intro x y ⟨⟨_, hx₁, hy₁⟩, ⟨_, hor⟩⟩
    rcases hor with ⟨hx, _, _⟩ | ⟨hy, _, _⟩
    · exact hx₁ hx
    · exact hy₁ hy
  have hdisj_G₁_G₃ : Disjoint G₁ G₃ := by
    rw [disjoint_iff_inf_le]
    intro x y ⟨⟨_, hx₁, hy₁⟩, ⟨_, hor⟩⟩
    rcases hor with ⟨hx, _⟩ | ⟨hy, _⟩
    · exact hx₁ hx
    · exact hy₁ hy
  have hdisj_G₂_G₃ : Disjoint G₂ G₃ := by
    rw [disjoint_iff_inf_le]
    intro x y ⟨⟨_, hor₂⟩, ⟨_, hor₃⟩⟩
    rcases hor₂ with ⟨_, hy₁, hy₂⟩ | ⟨_, hx₁, hx₂⟩
    · rcases hor₃ with ⟨_, hyU⟩ | ⟨hy, _⟩
      · rcases Finset.mem_union.mp hyU with h | h
        · exact hy₁ h
        · exact hy₂ h
      · exact hy₁ hy
    · rcases hor₃ with ⟨hx, _⟩ | ⟨_, hxU⟩
      · exact hx₁ hx
      · rcases Finset.mem_union.mp hxU with h | h
        · exact hx₁ h
        · exact hx₂ h
  have hsup_main : G₁ ⊔ G₂ ⊔ G₃ = G_main := by
    ext x y
    simp only [sup_adj, G₁, G₂, G₃, Finset.mem_union]
    constructor
    · rintro ((h | h) | h) <;> exact h.1
    · intro hmain
      by_cases hx₁ : x ∈ U₁
      · by_cases hyU : y ∈ U₁ ∨ y ∈ U₂
        · exact Or.inr ⟨hmain, Or.inl ⟨hx₁, hyU⟩⟩
        · push Not at hyU
          exact Or.inl (Or.inr ⟨hmain, Or.inl ⟨hx₁, hyU.1, hyU.2⟩⟩)
      · by_cases hy₁ : y ∈ U₁
        · by_cases hxU : x ∈ U₁ ∨ x ∈ U₂
          · exact Or.inr ⟨hmain, Or.inr ⟨hy₁, hxU⟩⟩
          · push Not at hxU
            exact Or.inl (Or.inr ⟨hmain, Or.inr ⟨hy₁, hxU.1, hxU.2⟩⟩)
        · exact Or.inl (Or.inl ⟨hmain, hx₁, hy₁⟩)
  have hdisj_12 : Disjoint (G₁ ⊔ Γ_used₁) (G₂ ⊔ Γ_used₂) := by
    rw [disjoint_iff_inf_le]
    intro x y ⟨h1, h2⟩
    rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
    · exact disjoint_iff_inf_le.mp hdisj_G₁_G₂ ⟨h1a, h2a⟩
    · exact disjoint_iff_inf_le.mp hΓ₂_disj_main ⟨hused₂_le h2b, hG₁_le h1a⟩
    · exact disjoint_iff_inf_le.mp hΓ₁_disj_main ⟨hused₁_le h1b, hG₂_le h2a⟩
    · exact disjoint_iff_inf_le.mp hdisj_Γ ⟨hused₁_le h1b, hused₂_le h2b⟩
  have hdisj_12_3 : Disjoint ((G₁ ⊔ Γ_used₁) ⊔ (G₂ ⊔ Γ_used₂)) G₃ := by
    rw [disjoint_iff_inf_le]
    intro x y ⟨h12, h3⟩
    rcases h12 with (h1a | h1b) | (h2a | h2b)
    · exact disjoint_iff_inf_le.mp hdisj_G₁_G₃ ⟨h1a, h3⟩
    · exact disjoint_iff_inf_le.mp hΓ₁_disj_main ⟨hused₁_le h1b, hG₃_le h3⟩
    · exact disjoint_iff_inf_le.mp hdisj_G₂_G₃ ⟨h2a, h3⟩
    · exact disjoint_iff_inf_le.mp hΓ₂_disj_main ⟨hused₂_le h2b, hG₃_le h3⟩
  have hdec_123 : HasCycleEdgeDecomp (((G₁ ⊔ Γ_used₁) ⊔ (G₂ ⊔ Γ_used₂)) ⊔ G₃) (7 * n) :=
    ((hdec₁.sup_disjoint hdisj_12 hdec₂).sup_disjoint hdisj_12_3 hdec₃).mono (by omega)
  have heq_main_used : (((G₁ ⊔ Γ_used₁) ⊔ (G₂ ⊔ Γ_used₂)) ⊔ G₃) = G_main ⊔ Γ_used₁ ⊔ Γ_used₂ := by
    rw [← hsup_main]
    ac_rfl
  rw [heq_main_used] at hdec_123
  exact ⟨Γ₁, Γ₂, G_main, Γ_used₁, Γ_used₂, U₁, U₂, hdisj_Γ, hdisj_main, hsup_G,
    hdisj_U, hU12_card, hU1_card, hU2_card, hused₁_le, hused₂_le,
    hdec_123, hslice_decomp, hA₁, hA₂⟩

end Erdos184Proof
