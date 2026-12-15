/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.BandDecomp

/-!
# Zero-Epoch Stack Super-Cycle Router (`SuperCycleRouting`)

This module lifts `IsActiveRouter` and `open_cutDense_cluster_with_routers` (`BandDecomp`) to
vertex subsets `Q : Finset V` on ambient vertex type `V` (`IsEmbeddedRouter`), and implements the
zero-epoch stack super-cycle router `route_closed_walk_super_cycles`.

Given any closed cluster-linked sequence of `T ≥ 1` pairwise vertex-disjoint simple paths
`P : Fin T → SimplePath H` whose endpoints lie in `Q c \ U c` (`k_c := Nat.log 2 (Q c).card ≥ K`),
we maintain an open stack of paths and active connector paths so that each cluster `c` appears at
most `L_c := 2 ^ (10 * k_c / 16)` times on the stack. Whenever cluster `c` would appear for the
`(L_c + 1)`-th time, we discard the connector at its first stack occurrence `r₀` into the unused
slice remainder at zero piece cost, close `[r₀ + 1 .. s]` into a single simple cycle via
`close_single_batch_daisy_chain`, and route a fresh continuation path from `r₀` with `W_extra = ∅`.
This decomposes `(⨆ i, (P i).graph) ⊔ Γ_emit` into at most `T / 2 ^ (10 * K / 16) + 1` cycles.
-/

open SimpleGraph

namespace Erdos184Proof

/- ### Part 1: Ambient-`V` Embedded Cluster Routers (`IsEmbeddedRouter`) -/

/-- Canonical subtype embedding `↥Q ↪ V` for `Q : Finset V`. -/
def finsetSubtypeEmb {V : Type*} (Q : Finset V) : ↥Q ↪ V :=
  Function.Embedding.subtype (· ∈ Q)

open scoped Classical in
/-- `IsEmbeddedRouter Q U Γ Γ_used B_deg B_edge` packages an active reservoir router supported on
`Q : Finset V` directly in ambient vertex type `V`. -/
def IsEmbeddedRouter {V : Type*} [Fintype V] (Q U : Finset V)
    (Γ Γ_used : SimpleGraph V) (B_deg : V → ℕ) (B_edge : ℕ) : Prop :=
  U ⊆ Q ∧
  Γ_used ≤ Γ ∧
  (∀ a b : V, Γ.Adj a b → a ∈ Q ∧ b ∈ Q) ∧
  IsActiveRouter
    (Γ.comap (finsetSubtypeEmb Q))
    (U.preimage (finsetSubtypeEmb Q) (finsetSubtypeEmb Q).injective.injOn)
    (Γ_used.comap (finsetSubtypeEmb Q))
    (fun x ↦ B_deg x.1) B_edge

open scoped Classical in
lemma IsEmbeddedRouter.mono_bounds {V : Type*} [Fintype V]
    {Q U : Finset V} {Γ Γ_used : SimpleGraph V}
    {B_deg B_deg' : V → ℕ} {B_edge B_edge' : ℕ}
    (hE : IsEmbeddedRouter Q U Γ Γ_used B_deg B_edge)
    (hdeg : ∀ z, z ∈ Q → z ∉ U → B_deg z ≤ B_deg' z)
    (hedge : B_edge ≤ B_edge') :
    IsEmbeddedRouter Q U Γ Γ_used B_deg' B_edge' := by
  refine ⟨hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.mono_bounds (fun x hx ↦ ?_) hedge⟩
  refine hdeg x.1 x.2 ?_
  intro hxU
  exact hx (Finset.mem_preimage.mpr hxU)

private lemma map_comap_eq_of_supp {V : Type*} {Q : Finset V} {H : SimpleGraph V}
    (hsupp : ∀ a b : V, H.Adj a b → a ∈ Q ∧ b ∈ Q) :
    (H.comap (finsetSubtypeEmb Q)).map (finsetSubtypeEmb Q) = H := by
  ext a b
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨x, y, hxy, rfl, rfl⟩; exact hxy
  · intro hab
    obtain ⟨ha, hb⟩ := hsupp a b hab
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hab, rfl, rfl⟩

open scoped Classical in
/-- Route ONE short path `R : SimplePath Γ` on ambient `V` between `x ≠ y` (`x, y ∈ Q \ U`)
avoiding `W_extra : Finset V` inside `U`. -/
lemma IsEmbeddedRouter.route_one {V : Type*} [Fintype V]
    {Q U : Finset V} {Γ Γ_used : SimpleGraph V} {B_deg : V → ℕ} {B_edge : ℕ}
    (hE : IsEmbeddedRouter Q U Γ Γ_used B_deg B_edge)
    {x y : V} (hne : x ≠ y) (hxQ : x ∈ Q) (hxU : x ∉ U) (hyQ : y ∈ Q) (hyU : y ∉ U)
    (W_extra : Finset V)
    (hW_card : (W_extra ∩ U).card + B_deg x + B_deg y ≤
      2 ^ (3 * Nat.log 2 Q.card / 4 + 10))
    (hE_card : B_edge ≤ 2 ^ (25 * Nat.log 2 Q.card / 16 + 15)) :
    ∃ R : SimplePath Γ,
      Disjoint R.graph Γ_used ∧
      R.u = x ∧ R.v = y ∧
      2 ≤ R.walk.length ∧
      R.walk.length ≤ 2 ^ (Nat.log 2 Q.card / 16 + 15) ∧
      (∀ z ∈ R.walk.support, z = x ∨ z = y ∨ (z ∈ U ∧ z ∉ W_extra)) ∧
      IsEmbeddedRouter Q U Γ (Γ_used ⊔ R.graph)
        (fun z ↦ B_deg z + (if z = x ∨ z = y then 1 else 0))
        (B_edge + 2 ^ (Nat.log 2 Q.card / 16 + 15)) := by
  rcases hE with ⟨hUQ, hused_le, hΓ_supp, hA⟩
  let emb := finsetSubtypeEmb Q
  let U' := U.preimage emb emb.injective.injOn
  let W' := (W_extra ∩ U).preimage emb emb.injective.injOn
  have hcard_Q : Fintype.card ↥Q = Q.card := Fintype.card_coe Q
  have hx' : (⟨x, hxQ⟩ : ↥Q) ∉ U' := fun h ↦ hxU (Finset.mem_preimage.mp h)
  have hy' : (⟨y, hyQ⟩ : ↥Q) ∉ U' := fun h ↦ hyU (Finset.mem_preimage.mp h)
  have hne' : (⟨x, hxQ⟩ : ↥Q) ≠ ⟨y, hyQ⟩ := fun h ↦ hne (congrArg Subtype.val h)
  have hW'_sub : W' ⊆ U' := by
    intro z hz
    exact Finset.mem_preimage.mpr (Finset.mem_inter.mp (Finset.mem_preimage.mp hz)).2
  have hW'_card : W'.card ≤ (W_extra ∩ U).card := by
    refine Finset.card_le_card_of_injOn emb ?_ emb.injective.injOn
    intro z hz
    exact Finset.mem_coe.mpr (Finset.mem_preimage.mp hz)
  have hW_cap : W'.card + B_deg x + B_deg y ≤
      2 ^ (3 * Nat.log 2 (Fintype.card ↥Q) / 4 + 10) := by
    rw [hcard_Q]
    omega
  have hE_cap : B_edge ≤ 2 ^ (25 * Nat.log 2 (Fintype.card ↥Q) / 16 + 15) := by
    rw [hcard_Q]; exact hE_card
  obtain ⟨R₀, hR₀_disj, hR₀u, hR₀v, hR₀len2, hR₀len_ub, hR₀sup, hA'⟩ :=
    hA.route_one hne' hx' hy' hW'_sub hW_cap hE_cap
  let φ : Γ.comap emb →g Γ := { toFun := emb, map_rel' := fun h ↦ h }
  let R : SimplePath Γ := R₀.map φ emb.injective
  have hR_graph_comap : R.graph.comap emb = R₀.graph := by
    ext a b
    simp only [comap_adj, R, φ, SimplePath.map_graph_adj]
    constructor
    · rintro ⟨a', b', hadj, ha', hb'⟩
      cases emb.injective ha'
      cases emb.injective hb'
      exact hadj
    · intro hadj
      exact ⟨a, b, hadj, rfl, rfl⟩
  have hR_disj : Disjoint R.graph Γ_used := by
    rw [disjoint_iff_inf_le]
    intro a b ⟨h1, h2⟩
    rw [SimplePath.map_graph_adj] at h1
    obtain ⟨a', b', hadj₀, rfl, rfl⟩ := h1
    exact disjoint_iff_inf_le.mp hR₀_disj ⟨hadj₀, h2⟩
  have hcomap_sup : (Γ_used ⊔ R.graph).comap emb = Γ_used.comap emb ⊔ R₀.graph := by
    rw [← hR_graph_comap]
    ext a b
    simp [comap_adj, sup_adj]
  refine ⟨R, hR_disj, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change emb R₀.u = x; rw [hR₀u]; rfl
  · change emb R₀.v = y; rw [hR₀v]; rfl
  · change 2 ≤ (R₀.walk.map φ).length; rw [Walk.length_map]; exact hR₀len2
  · rw [← hcard_Q]; change (R₀.walk.map φ).length ≤ _; rw [Walk.length_map]; exact hR₀len_ub
  · intro z hz
    rw [SimplePath.map_support, List.mem_map] at hz
    obtain ⟨z', hz', rfl⟩ := hz
    rcases hR₀sup z' hz' with rfl | rfl | hzU'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · have hz_pair :=
        (@Finset.mem_sdiff ↥Q (fun a b ↦ Classical.propDecidable (a = b)) _ _ z').mp hzU'
      have hz_in_U : emb z' ∈ U := Finset.mem_preimage.mp hz_pair.1
      have hz_not_W : emb z' ∉ W_extra := by
        intro hw
        exact hz_pair.2 (Finset.mem_preimage.mpr (Finset.mem_inter.mpr ⟨hw, hz_in_U⟩))
      exact Or.inr (Or.inr ⟨hz_in_U, hz_not_W⟩)
  · refine ⟨hUQ, sup_le hused_le R.graph_le, hΓ_supp, ?_⟩
    rw [hcomap_sup, ← hcard_Q]
    refine hA'.mono_bounds (fun z' _ ↦ ?_) le_rfl
    have heq_if : (z' = ⟨x, hxQ⟩ ∨ z' = ⟨y, hyQ⟩) ↔ (z'.1 = x ∨ z'.1 = y) := by
      simp [Subtype.ext_iff]
    simp only [heq_if]
    exact le_rfl

open scoped Classical in
/-- Lift `daisy_chain_batches_active_emb` directly to an `IsEmbeddedRouter` on ambient `V`. -/
theorem IsEmbeddedRouter.daisy_chain_batches {V : Type*} [Fintype V]
    {G : SimpleGraph V} {Q U : Finset V} {Γ Γ_used : SimpleGraph V}
    {B_deg : V → ℕ} {B_edge : ℕ}
    (hE : IsEmbeddedRouter Q U Γ Γ_used B_deg B_edge)
    (hk : 400 ≤ Nat.log 2 Q.card)
    {b : ℕ} {m : Fin b → ℕ}
    (hm_pos : ∀ j : Fin b, 1 ≤ m j)
    (hm_ub : ∀ j : Fin b, m j ≤ 2 ^ (Nat.log 2 Q.card / 2))
    (hsum_m : B_edge + (∑ j : Fin b, m j) * 2 ^ (Nat.log 2 Q.card / 16 + 15) ≤
      2 ^ (25 * Nat.log 2 Q.card / 16 + 15))
    (P : (j : Fin b) → Fin (m j) → SimplePath G)
    (hP_u : ∀ j r, (P j r).u ∈ Q ∧ (P j r).u ∉ U)
    (hP_v : ∀ j r, (P j r).v ∈ Q ∧ (P j r).v ∉ U)
    (hbatch_vdisj : ∀ (j : Fin b) (r₁ r₂ : Fin (m j)), r₁ ≠ r₂ →
      ∀ z, z ∈ (P j r₁).walk.support → z ∉ (P j r₂).walk.support)
    (hP_edisj : ∀ (j₁ : Fin b) (r₁ : Fin (m j₁)) (j₂ : Fin b) (r₂ : Fin (m j₂)),
      (⟨j₁, r₁⟩ : Σ j : Fin b, Fin (m j)) ≠ ⟨j₂, r₂⟩ →
      Disjoint (P j₁ r₁).graph (P j₂ r₂).graph)
    (hP_Γ : ∀ j r, Disjoint (P j r).graph Γ)
    (hP_U : ∀ j r, ∀ u ∈ U, u ∉ (P j r).walk.support)
    (hdeg_cap : ∀ v : V, v ∈ Q → v ∉ U →
      B_deg v + 2 * (∑ j : Fin b,
        ((Finset.univ : Finset (Fin (m j))).filter
          (fun r ↦ v = (P j r).u ∨ v = (P j r).v)).card) ≤
      2 ^ (3 * Nat.log 2 Q.card / 4 + 8)) :
    ∃ Γ_add : SimpleGraph V,
      Disjoint Γ_add Γ_used ∧
      Γ_add ≤ Γ ∧
      HasCycleEdgeDecomp ((⨆ j : Fin b, ⨆ r : Fin (m j), (P j r).graph) ⊔ Γ_add) b ∧
      IsEmbeddedRouter Q U Γ (Γ_used ⊔ Γ_add)
        (fun v ↦ B_deg v + 2 * ∑ j : Fin b,
          ((Finset.univ : Finset (Fin (m j))).filter
            (fun r ↦ v = (P j r).u ∨ v = (P j r).v)).card)
        (B_edge + (∑ j : Fin b, m j) * 2 ^ (Nat.log 2 Q.card / 16 + 15)) := by
  rcases hE with ⟨hUQ, hused_le, hΓ_supp, hA⟩
  let emb := finsetSubtypeEmb Q
  have hcard_Q : Fintype.card ↥Q = Q.card := Fintype.card_coe Q
  have hk' : 400 ≤ Nat.log 2 (Fintype.card ↥Q) := by rw [hcard_Q]; exact hk
  have hm_ub' : ∀ j : Fin b, m j ≤ 2 ^ (Nat.log 2 (Fintype.card ↥Q) / 2) := by
    rw [hcard_Q]; exact hm_ub
  have hsum_m' : B_edge + (∑ j : Fin b, m j) * 2 ^ (Nat.log 2 (Fintype.card ↥Q) / 16 + 15) ≤
      2 ^ (25 * Nat.log 2 (Fintype.card ↥Q) / 16 + 15) := by
    rw [hcard_Q]; exact hsum_m
  let endU : (j : Fin b) → Fin (m j) → ↥Q := fun j r ↦ ⟨(P j r).u, (hP_u j r).1⟩
  let endV : (j : Fin b) → Fin (m j) → ↥Q := fun j r ↦ ⟨(P j r).v, (hP_v j r).1⟩
  have hmap_Γ : (Γ.comap emb).map emb = Γ := map_comap_eq_of_supp hΓ_supp
  obtain ⟨Γ_add₀, hdisj₀, hle₀, hdec₀, hA'⟩ :=
    daisy_chain_batches_active_emb emb hA hk' hm_pos hm_ub' hsum_m' P endU endV
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hbatch_vdisj hP_edisj
      (fun j r ↦ by rw [hmap_Γ]; exact hP_Γ j r)
      (fun j r u' hu' ↦ hP_U j r u'.1 (Finset.mem_preimage.mp hu'))
      (fun x hx ↦ by
        rw [hcard_Q]
        have hxU : x.1 ∉ U := fun h ↦ hx (Finset.mem_preimage.mpr h)
        refine (Nat.add_le_add_left (Nat.mul_le_mul_left 2 ?_) _).trans (hdeg_cap x.1 x.2 hxU)
        exact Finset.sum_le_sum fun j _ ↦ Finset.card_le_card fun r hr ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, endU, endV,
            Subtype.ext_iff] at hr ⊢
          exact hr)
  let Γ_add : SimpleGraph V := Γ_add₀.map emb
  have hΓ_add_le : Γ_add ≤ Γ := by
    rw [← hmap_Γ]
    intro a c hadj
    rw [SimpleGraph.map_adj] at hadj ⊢
    obtain ⟨x, y, hxy, rfl, rfl⟩ := hadj
    exact ⟨x, y, hle₀ hxy, rfl, rfl⟩
  have hΓ_add_disj : Disjoint Γ_add Γ_used := by
    rw [disjoint_iff_inf_le]
    intro a c ⟨h1, h2⟩
    rw [SimpleGraph.map_adj] at h1
    obtain ⟨x, y, hxy, rfl, rfl⟩ := h1
    exact disjoint_iff_inf_le.mp hdisj₀ ⟨hxy, h2⟩
  have hcomap_add : Γ_add.comap emb = Γ_add₀ := by
    ext x y
    simp only [comap_adj, Γ_add, SimpleGraph.map_adj]
    constructor
    · rintro ⟨x', y', hxy, hx', hy'⟩
      cases emb.injective hx'
      cases emb.injective hy'
      exact hxy
    · intro hxy
      exact ⟨x, y, hxy, rfl, rfl⟩
  have hcomap_sup : (Γ_used ⊔ Γ_add).comap emb = Γ_used.comap emb ⊔ Γ_add₀ := by
    rw [← hcomap_add]
    ext x y
    simp [comap_adj, sup_adj]
  refine ⟨Γ_add, hΓ_add_disj, hΓ_add_le, hdec₀, hUQ, sup_le hused_le hΓ_add_le, hΓ_supp, ?_⟩
  rw [hcomap_sup, ← hcard_Q]
  refine hA'.mono_bounds (fun x _ ↦ ?_) le_rfl
  dsimp only
  refine Nat.add_le_add_left (Nat.mul_le_mul_left 2 ?_) _
  exact Finset.sum_le_sum fun j _ ↦ Finset.card_le_card fun r hr ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, endU, endV,
      Subtype.ext_iff] at hr ⊢
    exact hr

open scoped Classical in
/-- Open a cut-dense subset `Q : Finset V` of `G` directly into ambient `SimpleGraph V` pieces and
two `IsEmbeddedRouter`s on `Q`. -/
theorem open_embedded_cluster {V : Type*} [Fintype V] (G : SimpleGraph V) (Q : Finset V)
    (hk : 400 ≤ Nat.log 2 Q.card)
    (hcut : ∀ X : Finset ↥Q, 2 * X.card ≤ Fintype.card ↥Q →
      X.card * (Fintype.card ↥Q - X.card) ≤
        2 ^ (Nat.log 2 (Fintype.card ↥Q) / 32) *
          cutEdgeCount (G.comap (finsetSubtypeEmb Q)) X) :
    ∃ (Γ₁ Γ₂ G_main Γ_used₁ Γ_used₂ : SimpleGraph V) (U₁ U₂ : Finset V),
      Disjoint Γ₁ Γ₂ ∧ Disjoint (Γ₁ ⊔ Γ₂) G_main ∧
      Γ₁ ⊔ Γ₂ ⊔ G_main = inducedOnSet G Q ∧
      U₁ ⊆ Q ∧ U₂ ⊆ Q ∧ Disjoint U₁ U₂ ∧
      (U₁ ∪ U₂).card ≤ 3 * Q.card / 2 ^ (Nat.log 2 Q.card / 16) ∧
      U₁.card ≤ 3 * Q.card / 2 ^ (Nat.log 2 Q.card / 16) ∧
      U₂.card ≤ 3 * Q.card / 2 ^ (Nat.log 2 Q.card / 16) ∧
      (∀ a b, Γ₁.Adj a b → a ∈ Q ∧ b ∈ Q) ∧
      (∀ a b, Γ₂.Adj a b → a ∈ Q ∧ b ∈ Q) ∧
      Γ_used₁ ≤ Γ₁ ∧ Γ_used₂ ≤ Γ₂ ∧
      HasCycleEdgeDecomp (G_main ⊔ Γ_used₁ ⊔ Γ_used₂) (7 * Q.card) ∧
      (∀ H : SimpleGraph V, H ≤ Γ₁ ⊔ Γ₂ → HasCycleEdgeDecomp H (2000000 * Q.card)) ∧
      IsEmbeddedRouter Q U₁ Γ₁ Γ_used₁
        (fun _ ↦ 2 ^ (Nat.log 2 Q.card / 2 + 3))
        (2 ^ (17 * Nat.log 2 Q.card / 16 + 16)) ∧
      IsEmbeddedRouter Q U₂ Γ₂ Γ_used₂
        (fun _ ↦ 2 ^ (Nat.log 2 Q.card / 2 + 3))
        (2 ^ (17 * Nat.log 2 Q.card / 16 + 16)) := by
  let emb := finsetSubtypeEmb Q
  have hcard_Q : Fintype.card ↥Q = Q.card := Fintype.card_coe Q
  have hk' : 400 ≤ Nat.log 2 (Fintype.card ↥Q) := by rw [hcard_Q]; exact hk
  obtain ⟨Γ₁₀, Γ₂₀, G_m₀, Γ_u₁₀, Γ_u₂₀, U₁₀, U₂₀,
      hdisj_Γ₀, hdisj_m₀, hsup_G₀, hdisj_U₀,
      hU12_c₀, hU1_c₀, hU2_c₀, hu₁_le₀, hu₂_le₀,
      hdec_m₀, hslice₀, hA₁₀, hA₂₀⟩ :=
    open_cutDense_cluster_with_routers (G.comap emb) hk' hcut
  let Γ₁ := Γ₁₀.map emb
  let Γ₂ := Γ₂₀.map emb
  let G_main := G_m₀.map emb
  let Γ_used₁ := Γ_u₁₀.map emb
  let Γ_used₂ := Γ_u₂₀.map emb
  let U₁ := U₁₀.map emb
  let U₂ := U₂₀.map emb
  have hmap_disj : ∀ {A B : SimpleGraph ↥Q}, Disjoint A B → Disjoint (A.map emb) (B.map emb) := by
    intro A B h
    rw [disjoint_iff_inf_le]
    intro a b ⟨h1, h2⟩
    rw [SimpleGraph.map_adj] at h1 h2
    obtain ⟨x₁, y₁, h1, rfl, rfl⟩ := h1
    obtain ⟨x₂, y₂, h2, hx, hy⟩ := h2
    cases emb.injective hx
    cases emb.injective hy
    exact disjoint_iff_inf_le.mp h ⟨h1, h2⟩
  have hmap_sup : ∀ (A B : SimpleGraph ↥Q), (A ⊔ B).map emb = A.map emb ⊔ B.map emb := by
    intro A B; ext a b
    simp only [SimpleGraph.map_adj, sup_adj]
    constructor
    · rintro ⟨x, y, h | h, rfl, rfl⟩
      · exact Or.inl ⟨x, y, h, rfl, rfl⟩
      · exact Or.inr ⟨x, y, h, rfl, rfl⟩
    · rintro (⟨x, y, h, rfl, rfl⟩ | ⟨x, y, h, rfl, rfl⟩)
      · exact ⟨x, y, Or.inl h, rfl, rfl⟩
      · exact ⟨x, y, Or.inr h, rfl, rfl⟩
  have hcomap_map : ∀ (A : SimpleGraph ↥Q), (A.map emb).comap emb = A := by
    intro A; ext x y
    simp only [comap_adj, SimpleGraph.map_adj]
    constructor
    · rintro ⟨x', y', h, hx, hy⟩
      cases emb.injective hx
      cases emb.injective hy
      exact h
    · intro h; exact ⟨x, y, h, rfl, rfl⟩
  have hpre_map : ∀ (S : Finset ↥Q), (S.map emb).preimage emb emb.injective.injOn = S := by
    intro S; ext x; simp
  have hsupp_map : ∀ (A : SimpleGraph ↥Q) (a b : V), (A.map emb).Adj a b → a ∈ Q ∧ b ∈ Q := by
    intro A a b hadj
    rw [SimpleGraph.map_adj] at hadj
    obtain ⟨x, y, _, rfl, rfl⟩ := hadj
    exact ⟨x.2, y.2⟩
  have hsub_map : ∀ (S : Finset ↥Q), S.map emb ⊆ Q := by
    intro S z hz
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hz
    exact x.2
  have hmap_mono : ∀ {A B : SimpleGraph ↥Q}, A ≤ B → A.map emb ≤ B.map emb := by
    intro A B h a b hadj
    rw [SimpleGraph.map_adj] at hadj ⊢
    obtain ⟨x, y, hxy, rfl, rfl⟩ := hadj
    exact ⟨x, y, h hxy, rfl, rfl⟩
  refine ⟨Γ₁, Γ₂, G_main, Γ_used₁, Γ_used₂, U₁, U₂,
    hmap_disj hdisj_Γ₀, ?_, ?_, hsub_map U₁₀, hsub_map U₂₀, ?_, ?_, ?_, ?_,
    hsupp_map Γ₁₀, hsupp_map Γ₂₀,
    hmap_mono hu₁_le₀, hmap_mono hu₂_le₀, ?_, ?_, ?_, ?_⟩
  · rw [← hmap_sup]; exact hmap_disj hdisj_m₀
  · rw [← hmap_sup, ← hmap_sup, hsup_G₀]
    ext a b
    simp only [SimpleGraph.map_adj, comap_adj, inducedOnSet]
    constructor
    · rintro ⟨x, y, hxy, rfl, rfl⟩; exact ⟨hxy, x.2, y.2⟩
    · rintro ⟨hab, ha, hb⟩; exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hab, rfl, rfl⟩
  · rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_map.mp hz₁
    obtain ⟨x₂, hx₂, hxEq⟩ := Finset.mem_map.mp hz₂
    cases emb.injective hxEq
    exact Finset.disjoint_left.mp hdisj_U₀ hx₁ hx₂
  · have hc_u12 : (U₁ ∪ U₂).card ≤ U₁₀.card + U₂₀.card := by
      refine (Finset.card_union_le U₁ U₂).trans ?_
      rw [Finset.card_map, Finset.card_map]
    have hc_u12₀ : (@Union.union (Finset ↥Q)
        (@Finset.instUnion ↥Q fun a b ↦ Classical.propDecidable (a = b)) U₁₀ U₂₀).card =
        U₁₀.card + U₂₀.card :=
      @Finset.card_union_of_disjoint ↥Q U₁₀ U₂₀
        (fun a b ↦ Classical.propDecidable (a = b)) hdisj_U₀
    rw [← hc_u12₀] at hc_u12
    rw [← hcard_Q]
    exact hc_u12.trans hU12_c₀
  · rw [Finset.card_map, ← hcard_Q]; exact hU1_c₀
  · rw [Finset.card_map, ← hcard_Q]; exact hU2_c₀
  · have hdec_emb := hdec_m₀.map_emb emb
    rw [hmap_sup, hmap_sup, hcard_Q] at hdec_emb
    exact hdec_emb
  · intro H hH_le
    have hH_supp : ∀ a b, H.Adj a b → a ∈ Q ∧ b ∈ Q := by
      intro a b hab
      rcases hH_le hab with h1 | h2
      · exact hsupp_map Γ₁₀ a b h1
      · exact hsupp_map Γ₂₀ a b h2
    have hH_comap : H.comap emb ≤ Γ₁₀ ⊔ Γ₂₀ := by
      intro x y hxy
      rcases hH_le hxy with h1 | h2
      · left
        have h1' : (Γ₁.comap emb).Adj x y := h1
        rwa [hcomap_map Γ₁₀] at h1'
      · right
        have h2' : (Γ₂.comap emb).Adj x y := h2
        rwa [hcomap_map Γ₂₀] at h2'
    have hdec_H := (hslice₀ (H.comap emb) hH_comap).map_emb emb
    rw [map_comap_eq_of_supp hH_supp, hcard_Q] at hdec_H
    exact hdec_H
  · refine ⟨hsub_map U₁₀, hmap_mono hu₁_le₀, hsupp_map Γ₁₀, ?_⟩
    rw [hcomap_map, hcomap_map, hpre_map, ← hcard_Q]
    exact hA₁₀
  · refine ⟨hsub_map U₂₀, hmap_mono hu₂_le₀, hsupp_map Γ₂₀, ?_⟩
    rw [hcomap_map, hcomap_map, hpre_map, ← hcard_Q]
    exact hA₂₀

/- ### Part 2: Zero-Epoch Stack Super-Cycle Router -/

private def finPrev_sc {M : ℕ} (hM : 1 ≤ M) (r : Fin M) : Fin M :=
  if h0 : r.1 = 0 then ⟨M - 1, by omega⟩ else ⟨r.1 - 1, by omega⟩

private lemma finNext_finPrev_sc {M : ℕ} (hM : 1 ≤ M) (r : Fin M) :
    finNext hM (finPrev_sc hM r) = r := by
  apply Fin.ext
  by_cases h0 : r.1 = 0
  · simp [finNext, finPrev_sc, h0, Nat.sub_add_cancel hM]
  · simp [finNext, finPrev_sc, h0, Nat.sub_add_cancel (by omega : 1 ≤ r.1), Nat.mod_eq_of_lt r.2]

private lemma disjoint_Γ_of_ne_sc {V C : Type*}
    {Q : C → Finset V} {Γ : C → SimpleGraph V}
    (hQ_disj : Pairwise (fun c₁ c₂ ↦ Disjoint (Q c₁) (Q c₂)))
    (hΓ_supp : ∀ c a b, (Γ c).Adj a b → a ∈ Q c ∧ b ∈ Q c)
    {c₁ c₂ : C} (hne : c₁ ≠ c₂) :
    Disjoint (Γ c₁) (Γ c₂) := by
  rw [disjoint_iff_inf_le]
  intro a b ⟨h1, h2⟩
  exact Finset.disjoint_left.mp (hQ_disj hne) (hΓ_supp c₁ a b h1).1 (hΓ_supp c₂ a b h2).1

open scoped Classical in
private lemma check_stack_forbid_card_finset {V : Type*} [Fintype V]
    {Q U : Finset V} {G_Γ : SimpleGraph V} {s : ℕ}
    (hk : 400 ≤ Nat.log 2 Q.card)
    (S_sub : Finset (Fin s))
    (hm : S_sub.card ≤ 2 ^ (10 * Nat.log 2 Q.card / 16))
    (R : Fin s → SimplePath G_Γ)
    (hR_len : ∀ j ∈ S_sub, (R j).walk.length ≤ 2 ^ (Nat.log 2 Q.card / 16 + 15))
    {bx by_ : ℕ}
    (hbx : bx ≤ 2 ^ (3 * Nat.log 2 Q.card / 4 + 8))
    (hby : by_ ≤ 2 ^ (3 * Nat.log 2 Q.card / 4 + 8)) :
    ((S_sub.biUnion (fun j ↦ (R j).walk.support.toFinset)) ∩ U).card +
      bx + by_ ≤ 2 ^ (3 * Nat.log 2 Q.card / 4 + 10) := by
  set k := Nat.log 2 Q.card
  let W_ex := S_sub.biUnion (fun j ↦ (R j).walk.support.toFinset)
  have h1 : (W_ex ∩ U).card ≤ W_ex.card := Finset.card_le_card Finset.inter_subset_left
  have h2 : W_ex.card ≤ S_sub.card * 2 ^ (k / 16 + 16) := by
    refine Finset.card_biUnion_le.trans ?_
    have hstep : ∀ j ∈ S_sub, (R j).walk.support.toFinset.card ≤ 2 ^ (k / 16 + 16) := by
      intro j hj
      have hc : (R j).walk.support.toFinset.card ≤ (R j).walk.support.length :=
        List.toFinset_card_le _
      rw [Walk.length_support] at hc
      have hl : (R j).walk.length ≤ 2 ^ (k / 16 + 15) := hR_len j hj
      have hp1 : 1 ≤ 2 ^ (k / 16 + 15) := Nat.one_le_pow _ 2 (by norm_num)
      have hp2 : 2 ^ (k / 16 + 16) = 2 * 2 ^ (k / 16 + 15) := by
        rw [show k / 16 + 16 = (k / 16 + 15) + 1 by omega, pow_add]; ring
      omega
    calc
      ∑ j ∈ S_sub, (R j).walk.support.toFinset.card
        ≤ ∑ _j ∈ S_sub, 2 ^ (k / 16 + 16) := Finset.sum_le_sum hstep
      _ = S_sub.card * 2 ^ (k / 16 + 16) := by simp
  have h3 : S_sub.card * 2 ^ (k / 16 + 16) ≤ 2 ^ (3 * k / 4 + 8) := by
    calc
      S_sub.card * 2 ^ (k / 16 + 16)
        ≤ 2 ^ (10 * k / 16) * 2 ^ (k / 16 + 16) := Nat.mul_le_mul_right _ hm
      _ = 2 ^ (10 * k / 16 + (k / 16 + 16)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (3 * k / 4 + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpow4 : 2 ^ (3 * k / 4 + 10) = 4 * 2 ^ (3 * k / 4 + 8) := by
    rw [show 3 * k / 4 + 10 = (3 * k / 4 + 8) + 2 by omega, pow_add]; ring
  change (W_ex ∩ U).card + bx + by_ ≤ 2 ^ (3 * k / 4 + 10)
  omega

open scoped Classical in
/-- Close a slice of `M ≥ 1` pairwise vertex-disjoint paths `P'` and `M` active connectors `R'`
(living in non-dependent `G_Γ := ⨆ c, Γ c`) into `1` simple cycle via
`close_single_batch_daisy_chain`. -/
private lemma close_slice_cycle_sc {V C : Type*} [Fintype V] [DecidableEq C]
    {Q U : C → Finset V} {G_Γ : SimpleGraph V}
    (hQ_disj : Pairwise (fun c₁ c₂ ↦ Disjoint (Q c₁) (Q c₂)))
    (hUQ : ∀ c, U c ⊆ Q c)
    {H : SimpleGraph V} (hH_disj : Disjoint H G_Γ)
    {M : ℕ} (hM : 1 ≤ M)
    (P' : Fin M → SimplePath H)
    (c' : Fin M → C)
    (R' : Fin M → SimplePath G_Γ)
    (hP_vdisj : ∀ r₁ r₂ : Fin M, r₁ ≠ r₂ →
      ∀ z, z ∈ (P' r₁).walk.support → z ∉ (P' r₂).walk.support)
    (hP_U : ∀ (r : Fin M) (c : C) (u : V), u ∈ U c → u ∉ (P' r).walk.support)
    (hR_ends : ∀ r : Fin M, (R' r).u = (P' r).v ∧ (R' r).v = (P' (finNext hM r)).u)
    (hR_sup : ∀ (r : Fin M) (z : V), z ∈ (R' r).walk.support →
      z = (R' r).u ∨ z = (R' r).v ∨ z ∈ U (c' r))
    (hR_edisj : ∀ r₁ r₂ : Fin M, r₁ ≠ r₂ → Disjoint (R' r₁).graph (R' r₂).graph)
    (hR_udisj : ∀ r₁ r₂ : Fin M, r₁ ≠ r₂ → c' r₁ = c' r₂ →
      ∀ u ∈ U (c' r₁), u ∈ (R' r₁).walk.support → u ∉ (R' r₂).walk.support) :
    HasCycleEdgeDecomp
      ((⨆ r : Fin M, (P' r).graph) ⊔ (⨆ r : Fin M, (R' r).graph)) 1 := by
  let G_amb : SimpleGraph V := H ⊔ G_Γ
  let P_amb : Fin M → SimplePath G_amb := fun r ↦ (P' r).mono le_sup_left
  let Q_amb : Fin M → SimplePath G_amb := fun r ↦ (R' r).mono le_sup_right
  have hdec := close_single_batch_daisy_chain hM P_amb Q_amb
    (fun r ↦ by simp [P_amb, Q_amb, (hR_ends r).1, (hR_ends r).2])
    (fun r₁ r₂ hne w hw₁ hw₂ ↦ by
      rw [SimplePath.mono_support] at hw₁ hw₂
      exact hP_vdisj r₁ r₂ hne w hw₁ hw₂)
    (fun r₁ r₂ ↦ by
      rw [SimplePath.mono_graph, SimplePath.mono_graph]
      exact hH_disj.mono (P' r₁).graph_le (R' r₂).graph_le)
    (fun r₁ r₂ hne ↦ by
      rw [SimplePath.mono_graph, SimplePath.mono_graph]
      exact hR_edisj r₁ r₂ hne)
    (fun r₁ r₂ w hwP hwQ ↦ by
      rw [SimplePath.mono_support] at hwP hwQ
      rcases hR_sup r₂ w hwQ with h1 | h2 | hwU
      · exact Or.inl h1
      · exact Or.inr h2
      · exact False.elim (hP_U r₁ (c' r₂) w hwU hwP))
    (fun r₁ r₂ hne w hw₁ hw₂ ↦ by
      rw [SimplePath.mono_support] at hw₁ hw₂
      rcases hR_sup r₁ w hw₁ with h1a | h1b | hwU₁
      · refine ⟨Or.inl h1a, ?_⟩
        rcases hR_sup r₂ w hw₂ with h2a | h2b | hwU₂
        · exact Or.inl h2a
        · exact Or.inr h2b
        · have hwP₁ : w ∈ (P' r₁).walk.support := by
            rw [h1a, (hR_ends r₁).1]; exact (P' r₁).v_mem_support
          exact False.elim (hP_U r₁ (c' r₂) w hwU₂ hwP₁)
      · refine ⟨Or.inr h1b, ?_⟩
        rcases hR_sup r₂ w hw₂ with h2a | h2b | hwU₂
        · exact Or.inl h2a
        · exact Or.inr h2b
        · have hwP₁ : w ∈ (P' (finNext hM r₁)).walk.support := by
            rw [h1b, (hR_ends r₁).2]; exact (P' (finNext hM r₁)).u_mem_support
          exact False.elim (hP_U (finNext hM r₁) (c' r₂) w hwU₂ hwP₁)
      · rcases hR_sup r₂ w hw₂ with h2a | h2b | hwU₂
        · have hwP₂ : w ∈ (P' r₂).walk.support := by
            rw [h2a, (hR_ends r₂).1]; exact (P' r₂).v_mem_support
          exact False.elim (hP_U r₂ (c' r₁) w hwU₁ hwP₂)
        · have hwP₂ : w ∈ (P' (finNext hM r₂)).walk.support := by
            rw [h2b, (hR_ends r₂).2]; exact (P' (finNext hM r₂)).u_mem_support
          exact False.elim (hP_U (finNext hM r₂) (c' r₁) w hwU₁ hwP₂)
        · by_cases hcEq : c' r₁ = c' r₂
          · exact False.elim (hR_udisj r₁ r₂ hne hcEq w hwU₁ hw₁ hw₂)
          · exact False.elim
              (Finset.disjoint_left.mp (hQ_disj hcEq) (hUQ _ hwU₁) (hUQ _ hwU₂)))
  refine hdec.congr_graph ?_
  simp only [P_amb, Q_amb, SimplePath.mono_graph]

set_option maxHeartbeats 2000000 in
open scoped Classical in
/-- **Zero-Epoch Stack Super-Cycle Router (`route_closed_walk_super_cycles`)**:
Routes any closed cluster-linked walk of `T ≥ 1` pairwise vertex-disjoint simple paths
`P : Fin T → SimplePath H` into at most `T / 2 ^ (10 * K / 16) + 1` simple cycles, discarding
stale connectors on cluster-repeat pops into `Γ_used'` at zero piece cost. -/
theorem route_closed_walk_super_cycles {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {Q U : C → Finset V} {Γ Γ_used : C → SimpleGraph V}
    {B_deg : C → V → ℕ} {B_edge : C → ℕ}
    (hQ_disj : Pairwise (fun c₁ c₂ ↦ Disjoint (Q c₁) (Q c₂)))
    (hR : ∀ c : C, IsEmbeddedRouter (Q c) (U c) (Γ c) (Γ_used c) (B_deg c) (B_edge c))
    {K : ℕ} (hK : 400 ≤ K) (hk_c : ∀ c : C, K ≤ Nat.log 2 (Q c).card)
    {H : SimpleGraph V} (hH_disj : ∀ c : C, Disjoint H (Γ c))
    {T : ℕ} (hT : 1 ≤ T)
    (P : Fin T → SimplePath H)
    (cl : Fin T → C)
    (hP_vdisj : ∀ i j : Fin T, i ≠ j → ∀ z, z ∈ (P i).walk.support → z ∉ (P j).walk.support)
    (hP_U : ∀ (i : Fin T) (c : C) (u : V), u ∈ U c → u ∉ (P i).walk.support)
    (hlink_v : ∀ i : Fin T, (P i).v ∈ Q (cl i) ∧ (P i).v ∉ U (cl i))
    (hlink_u : ∀ i : Fin T, (P (finNext hT i)).u ∈ Q (cl i) ∧ (P (finNext hT i)).u ∉ U (cl i))
    (hdeg_cap : ∀ (c : C) (x : V), x ∈ Q c → x ∉ U c →
      (∃ i : Fin T, cl i = c ∧ (x = (P i).v ∨ x = (P (finNext hT i)).u)) →
      B_deg c x + 2 +
        ((Finset.univ : Finset (Fin T)).filter (fun i ↦ cl i = c)).card /
          2 ^ (10 * Nat.log 2 (Q c).card / 16) ≤
        2 ^ (3 * Nat.log 2 (Q c).card / 4 + 8))
    (hedge_cap : ∀ c : C,
      B_edge c + 3 * ((Finset.univ : Finset (Fin T)).filter (fun i ↦ cl i = c)).card *
        2 ^ (Nat.log 2 (Q c).card / 16 + 15) ≤
      2 ^ (25 * Nat.log 2 (Q c).card / 16 + 15)) :
    ∃ (Γ_emit Γ_used' : C → SimpleGraph V),
      (∀ c : C, Γ_emit c ≤ Γ c) ∧
      (∀ c : C, Disjoint (Γ_emit c) (Γ_used c)) ∧
      (∀ c : C, Γ_used c ⊔ Γ_emit c ≤ Γ_used' c) ∧
      HasCycleEdgeDecomp ((⨆ i : Fin T, (P i).graph) ⊔ (⨆ c : C, Γ_emit c))
        (T / 2 ^ (10 * K / 16) + 1) ∧
      (∀ c : C, IsEmbeddedRouter (Q c) (U c) (Γ c) (Γ_used' c)
        (fun x ↦ B_deg c x +
          if ∃ i : Fin T, cl i = c ∧ (x = (P i).v ∨ x = (P (finNext hT i)).u) then
            2 + ((Finset.univ : Finset (Fin T)).filter (fun i ↦ cl i = c)).card /
              2 ^ (10 * Nat.log 2 (Q c).card / 16)
          else 0)
        (B_edge c + 3 * ((Finset.univ : Finset (Fin T)).filter (fun i ↦ cl i = c)).card *
          2 ^ (Nat.log 2 (Q c).card / 16 + 15))) := by
  let G_Γ : SimpleGraph V := ⨆ c : C, Γ c
  have hH_disj_GΓ : Disjoint H G_Γ := by
    rw [disjoint_iff_inf_le]
    intro a b ⟨h1, h2⟩
    rw [iSup_adj] at h2
    obtain ⟨c, hc⟩ := h2
    exact disjoint_iff_inf_le.mp (hH_disj c) ⟨h1, hc⟩
  let L_c : C → ℕ := fun c ↦ 2 ^ (10 * Nat.log 2 (Q c).card / 16)
  let L_min : ℕ := 2 ^ (10 * K / 16)
  let m_c : C → ℕ := fun c ↦ ((Finset.univ : Finset (Fin T)).filter (fun i ↦ cl i = c)).card
  let stepE : C → ℕ := fun c ↦ 2 ^ (Nat.log 2 (Q c).card / 16 + 15)
  have hL_pos : ∀ c, 1 ≤ L_c c := fun _ ↦ Nat.one_le_pow _ 2 (by norm_num)
  have hLmin_pos : 1 ≤ L_min := Nat.one_le_pow _ 2 (by norm_num)
  have hL_ge_min : ∀ c, L_min ≤ L_c c := fun c ↦
    Nat.pow_le_pow_right (by norm_num)
      (Nat.div_le_div_right (Nat.mul_le_mul_left 10 (hk_c c)))
  have hUQ : ∀ c, U c ⊆ Q c := fun c ↦ (hR c).1
  have hΓ_supp : ∀ c a b, (Γ c).Adj a b → a ∈ Q c ∧ b ∈ Q c := fun c ↦ (hR c).2.2.1
  have hΓ_pair_disj : Pairwise (fun c₁ c₂ ↦ Disjoint (Γ c₁) (Γ c₂)) :=
    fun _ _ hne ↦ disjoint_Γ_of_ne_sc hQ_disj hΓ_supp hne
  have hk_400 : ∀ c, 400 ≤ Nat.log 2 (Q c).card := fun c ↦ hK.trans (hk_c c)
  let activeEnd : C → V → Prop := fun c x ↦
    ∃ i : Fin T, cl i = c ∧ (x = (P i).v ∨ x = (P (finNext hT i)).u)
  have hactive_of_v_mem : ∀ (i : Fin T) (c : C), (P i).v ∈ Q c → activeEnd c (P i).v := by
    intro i c hmem
    have hci : cl i = c := by
      by_contra hne
      exact Finset.disjoint_left.mp (hQ_disj hne) (hlink_v i).1 hmem
    exact ⟨i, hci, Or.inl rfl⟩
  have hactive_of_u_mem : ∀ (i : Fin T) (c : C), (P i).u ∈ Q c → activeEnd c (P i).u := by
    intro i c hmem
    let ip := finPrev_sc hT i
    have hfn : finNext hT ip = i := finNext_finPrev_sc hT i
    have hmem_ip : (P i).u ∈ Q (cl ip) := by rw [← hfn]; exact (hlink_u ip).1
    have hci : cl ip = c := by
      by_contra hne
      exact Finset.disjoint_left.mp (hQ_disj hne) hmem_ip hmem
    exact ⟨ip, hci, Or.inr (congrArg (fun j ↦ (P j).u) hfn.symm)⟩
  let touchedBefore : ℕ → C → V → Prop := fun t c x ↦
    ∃ (k : ℕ) (hk : k < t) (hkT : k + 1 < T),
      cl ⟨k, Nat.lt_of_succ_lt hkT⟩ = c ∧
      (x = (P ⟨k, Nat.lt_of_succ_lt hkT⟩).v ∨ x = (P ⟨k + 1, hkT⟩).u)
  have hactive_of_touched : ∀ t c x, touchedBefore t c x → activeEnd c x := by
    rintro t c x ⟨k, _, hkT, hcl, hor⟩
    refine ⟨⟨k, Nat.lt_of_succ_lt hkT⟩, hcl, ?_⟩
    have hfn : finNext hT ⟨k, Nat.lt_of_succ_lt hkT⟩ = ⟨k + 1, hkT⟩ := by
      apply Fin.ext; simp [finNext, Nat.mod_eq_of_lt hkT]
    rw [hfn]; exact hor
  have hend_ne_vv : ∀ i j : Fin T, i ≠ j → (P i).v ≠ (P j).v := by
    intro i j hne hEq
    have hm := (P j).v_mem_support
    rw [← hEq] at hm
    exact hP_vdisj i j hne (P i).v (P i).v_mem_support hm
  have hend_ne_uu : ∀ i j : Fin T, i ≠ j → (P i).u ≠ (P j).u := by
    intro i j hne hEq
    have hm := (P j).u_mem_support
    rw [← hEq] at hm
    exact hP_vdisj i j hne (P i).u (P i).u_mem_support hm
  have hend_ne_vu : ∀ i j : Fin T, (P i).v ≠ (P j).u := by
    intro i j hEq
    by_cases hij : i = j
    · subst hij; exact (P i).ne_endpoints hEq.symm
    · have hm := (P j).u_mem_support
      rw [← hEq] at hm
      exact hP_vdisj i j hij (P i).v (P i).v_mem_support hm
  let cntBefore : ℕ → C → ℕ := fun t c ↦
    ((Finset.univ : Finset (Fin T)).filter (fun i ↦ i.1 < t ∧ cl i = c)).card
  have hcnt_le_m : ∀ t c, cntBefore t c ≤ m_c c := fun t c ↦
    Finset.card_le_card (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2)
  have hcnt_succ : ∀ (t : ℕ) (ht : t < T) (c : C),
      cntBefore (t + 1) c = cntBefore t c + (if cl ⟨t, ht⟩ = c then 1 else 0) := by
    intro t ht c
    by_cases hEq : cl ⟨t, ht⟩ = c
    · rw [if_pos hEq]
      have hins : (Finset.univ : Finset (Fin T)).filter (fun i ↦ i.1 < t + 1 ∧ cl i = c) =
          insert ⟨t, ht⟩ ((Finset.univ : Finset (Fin T)).filter (fun i ↦ i.1 < t ∧ cl i = c)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]
        constructor
        · rintro ⟨hlt, hci⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | hEq_t
          · exact Or.inr ⟨h, hci⟩
          · exact Or.inl hEq_t
        · rintro (hEq_t | ⟨hlt, hci⟩)
          · exact ⟨hEq_t ▸ Nat.lt_succ_self t, (show i = ⟨t, ht⟩ from Fin.ext hEq_t) ▸ hEq⟩
          · exact ⟨Nat.lt_succ_of_lt hlt, hci⟩
      have hnot : (⟨t, ht⟩ : Fin T) ∉
          (Finset.univ : Finset (Fin T)).filter (fun i ↦ i.1 < t ∧ cl i = c) := by simp
      dsimp only [cntBefore]
      rw [hins, Finset.card_insert_of_notMem hnot]
    · rw [if_neg hEq, Nat.add_zero]
      dsimp only [cntBefore]
      apply congrArg Finset.card
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hci⟩
        refine ⟨?_, hci⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | hEq_i
        · exact h
        · exfalso; apply hEq
          have hi : i = ⟨t, ht⟩ := Fin.ext hEq_i
          rw [← hi]; exact hci
      · rintro ⟨hlt, hci⟩
        exact ⟨Nat.lt_succ_of_lt hlt, hci⟩
  have hcnt_full : ∀ c, cntBefore T c = m_c c := by
    intro c; dsimp only [cntBefore, m_c]
    apply congrArg Finset.card; ext i; simp
  -- Reusable stack-slice pop helper: pops `[r₀.1 + 1 .. s]` (`M = s - r₀.1 ≥ 1`) into `1` cycle.
  have hpop_slice : ∀ {s : ℕ} (idx : Fin (s + 1) → Fin T) (hmono : StrictMono idx)
      (R_stk : Fin s → SimplePath G_Γ)
      (H_emit : SimpleGraph V) (Γ_emit : C → SimpleGraph V) (cyc : ℕ)
      (hH_le : H_emit ≤ H)
      (hH_disj_stk : Disjoint H_emit (⨆ j : Fin (s + 1), (P (idx j)).graph))
      (hΓe_le : ∀ c, Γ_emit c ≤ Γ c)
      (hdec_emit : HasCycleEdgeDecomp (H_emit ⊔ ⨆ c, Γ_emit c) cyc)
      (hR_ends : ∀ j : Fin s,
        (R_stk j).u = (P (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩)).v ∧
        (R_stk j).v = (P (idx ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)).u)
      (hR_sup : ∀ (j : Fin s) (z : V), z ∈ (R_stk j).walk.support →
        z = (R_stk j).u ∨ z = (R_stk j).v ∨
          z ∈ U (cl (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩)))
      (hR_le_Γ : ∀ j : Fin s,
        (R_stk j).graph ≤ Γ (cl (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩)))
      (hR_disj_emit : ∀ j : Fin s,
        Disjoint (R_stk j).graph (Γ_emit (cl (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩))))
      (hR_edisj : ∀ j₁ j₂ : Fin s, j₁ ≠ j₂ → Disjoint (R_stk j₁).graph (R_stk j₂).graph)
      (hR_udisj : ∀ j₁ j₂ : Fin s, j₁ ≠ j₂ →
        cl (idx ⟨j₁.1, Nat.lt_succ_of_lt j₁.2⟩) =
          cl (idx ⟨j₂.1, Nat.lt_succ_of_lt j₂.2⟩) →
        ∀ u ∈ U (cl (idx ⟨j₁.1, Nat.lt_succ_of_lt j₁.2⟩)),
          u ∈ (R_stk j₁).walk.support → u ∉ (R_stk j₂).walk.support)
      (r₀ : Fin s) (c₀ : C)
      (R_cl : SimplePath (Γ c₀))
      (hRcl_u : R_cl.u = (P (idx ⟨s, Nat.lt_succ_self s⟩)).v)
      (hRcl_v : R_cl.v = (P (idx ⟨r₀.1 + 1, Nat.succ_lt_succ r₀.2⟩)).u)
      (hRcl_sup : ∀ z ∈ R_cl.walk.support,
        z = R_cl.u ∨ z = R_cl.v ∨
          (z ∈ U c₀ ∧ ∀ j : Fin s, j ≠ r₀ →
            cl (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = c₀ → z ∉ (R_stk j).walk.support))
      (hRcl_disj_emit : Disjoint R_cl.graph (Γ_emit c₀))
      (hRcl_disj_stk : ∀ j : Fin s,
        cl (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = c₀ → Disjoint R_cl.graph (R_stk j).graph),
      let M := s - r₀.1
      let H_keep := ⨆ j : Fin (r₀.1 + 1),
        (P (idx ⟨j.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ j.2) (le_of_lt r₀.2))⟩)).graph
      let H_pop := ⨆ q : Fin M,
        (P (idx ⟨r₀.1 + 1 + q.1, by omega⟩)).graph
      let c_pop : Fin M → C := fun q ↦
        if hq : q.1 + 1 < M then cl (idx ⟨r₀.1 + 1 + q.1, by omega⟩) else c₀
      let R_pop : Fin M → SimplePath G_Γ := fun q ↦
        if hq : q.1 + 1 < M then R_stk ⟨r₀.1 + 1 + q.1, by omega⟩
        else R_cl.mono (le_iSup Γ c₀)
      let Γ_add : C → SimpleGraph V := fun c ↦
        ⨆ q ∈ (Finset.univ : Finset (Fin M)).filter (fun q ↦ c_pop q = c), (R_pop q).graph
      Disjoint (H_emit ⊔ H_pop) H_keep ∧
      (H_emit ⊔ H_pop) ⊔ H_keep = H_emit ⊔ (⨆ j : Fin (s + 1), (P (idx j)).graph) ∧
      H_emit ⊔ H_pop ≤ H ∧
      (∀ c, Γ_add c ≤ Γ c) ∧
      (∀ c, Γ_add c ≤ (⨆ j : Fin s, if cl (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = c then
          (R_stk j).graph else ⊥) ⊔ (if c = c₀ then R_cl.graph else ⊥)) ∧
      HasCycleEdgeDecomp
        ((H_emit ⊔ H_pop) ⊔ ⨆ c, (Γ_emit c ⊔ Γ_add c)) (cyc + 1) ∧
      (∀ (j : Fin r₀.1),
        Disjoint (R_stk ⟨j.1, lt_trans j.2 r₀.2⟩).graph
          (Γ_emit (cl (idx ⟨j.1, Nat.lt_succ_of_lt (lt_trans j.2 r₀.2)⟩)) ⊔
            Γ_add (cl (idx ⟨j.1, Nat.lt_succ_of_lt (lt_trans j.2 r₀.2)⟩)))) := by
    intro s idx hmono R_stk H_emit Γ_emit cyc hH_le hH_disj_stk hΓe_le hdec_emit
      hR_ends hR_sup hR_le_Γ hR_disj_emit hR_edisj hR_udisj
      r₀ c₀ R_cl hRcl_u hRcl_v hRcl_sup hRcl_disj_emit hRcl_disj_stk
      M H_keep H_pop c_pop R_pop Γ_add
    have hM_pos : 1 ≤ M := by dsimp [M]; omega
    have hsplit_P : H_keep ⊔ H_pop = ⨆ j : Fin (s + 1), (P (idx j)).graph := by
      ext a b; simp only [H_keep, H_pop, sup_adj, iSup_adj]
      constructor
      · rintro (⟨j, hj⟩ | ⟨q, hq⟩)
        · exact ⟨⟨j.1, _⟩, hj⟩
        · exact ⟨⟨r₀.1 + 1 + q.1, _⟩, hq⟩
      · rintro ⟨j, hj⟩
        by_cases hle : j.1 ≤ r₀.1
        · left; exact ⟨⟨j.1, Nat.lt_succ_of_le hle⟩, hj⟩
        · right; refine ⟨⟨j.1 - (r₀.1 + 1), by dsimp [M]; omega⟩, ?_⟩
          have heq : (⟨r₀.1 + 1 + (j.1 - (r₀.1 + 1)), by omega⟩ : Fin (s + 1)) = j :=
            Fin.ext (by dsimp; omega)
          rwa [heq]
    have hdisj_keep_pop : Disjoint H_keep H_pop := by
      rw [disjoint_iff_inf_le]
      intro a b ⟨h1, h2⟩
      simp only [H_keep, H_pop, iSup_adj] at h1 h2
      obtain ⟨j, hj⟩ := h1
      obtain ⟨q, hq⟩ := h2
      have hlt_idx : idx ⟨j.1, _⟩ < idx ⟨r₀.1 + 1 + q.1, _⟩ :=
        hmono (show (⟨j.1, _⟩ : Fin (s + 1)) < ⟨r₀.1 + 1 + q.1, _⟩ by simp [Fin.lt_def]; omega)
      exact hP_vdisj _ _ (ne_of_lt hlt_idx) a
        ((P _).adj_imp_mem_support hj).1 ((P _).adj_imp_mem_support hq).1
    have hdisj_emit_keep : Disjoint (H_emit ⊔ H_pop) H_keep := by
      rw [disjoint_iff_inf_le]
      rintro a b ⟨h1 | h2, hk⟩
      · exact disjoint_iff_inf_le.mp hH_disj_stk ⟨h1, hsplit_P ▸ Or.inl hk⟩
      · exact disjoint_iff_inf_le.mp hdisj_keep_pop ⟨hk, h2⟩
    have hsup_eq_P : (H_emit ⊔ H_pop) ⊔ H_keep =
        H_emit ⊔ (⨆ j : Fin (s + 1), (P (idx j)).graph) := by
      rw [← hsplit_P]; ac_rfl
    have hH_pop_le : H_pop ≤ H := iSup_le fun _ ↦ (P _).graph_le
    have hRpop_pos : ∀ (q : Fin M) (hq : q.1 + 1 < M),
        c_pop q = cl (idx ⟨r₀.1 + 1 + q.1, by omega⟩) ∧
        R_pop q = R_stk ⟨r₀.1 + 1 + q.1, by omega⟩ :=
      fun q hq ↦ ⟨dif_pos hq, dif_pos hq⟩
    have hRpop_neg : ∀ (q : Fin M) (hq : ¬ q.1 + 1 < M),
        c_pop q = c₀ ∧ R_pop q = R_cl.mono (le_iSup Γ c₀) :=
      fun q hq ↦ ⟨dif_neg hq, dif_neg hq⟩
    have hRpop_le : ∀ q : Fin M, (R_pop q).graph ≤ Γ (c_pop q) := by
      intro q
      by_cases hq : q.1 + 1 < M
      · rw [(hRpop_pos q hq).1, (hRpop_pos q hq).2]
        exact hR_le_Γ ⟨r₀.1 + 1 + q.1, by omega⟩
      · rw [(hRpop_neg q hq).1, (hRpop_neg q hq).2, SimplePath.mono_graph]
        exact R_cl.graph_le
    have hΓ_add_le : ∀ c, Γ_add c ≤ Γ c := by
      intro c; refine iSup₂_le fun q hq ↦ ?_
      rw [Finset.mem_filter] at hq
      exact hq.2 ▸ hRpop_le q
    have hΓ_add_le_stk : ∀ c, Γ_add c ≤
        (⨆ j : Fin s, if cl (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = c then
          (R_stk j).graph else ⊥) ⊔ (if c = c₀ then R_cl.graph else ⊥) := by
      intro c; refine iSup₂_le fun q hq ↦ ?_
      rw [Finset.mem_filter] at hq
      rcases hq with ⟨_, hqc⟩
      by_cases hql : q.1 + 1 < M
      · rw [(hRpop_pos q hql).1] at hqc
        rw [(hRpop_pos q hql).2]
        refine le_trans ?_ le_sup_left
        refine le_iSup_of_le ⟨r₀.1 + 1 + q.1, by omega⟩ ?_
        rw [if_pos hqc]
      · rw [(hRpop_neg q hql).1] at hqc
        rw [(hRpop_neg q hql).2, SimplePath.mono_graph]
        refine le_trans ?_ le_sup_right
        rw [if_pos hqc.symm]
    have hsup_Rpop : (⨆ c, Γ_add c) = ⨆ q : Fin M, (R_pop q).graph := by
      ext a b; simp only [Γ_add, iSup_adj, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨c, q, _, h⟩; exact ⟨q, h⟩
      · rintro ⟨q, h⟩; exact ⟨c_pop q, q, rfl, h⟩
    let P_sub : Fin M → SimplePath H := fun q ↦ P (idx ⟨r₀.1 + 1 + q.1, by omega⟩)
    have hdec_pop : HasCycleEdgeDecomp (H_pop ⊔ ⨆ q : Fin M, (R_pop q).graph) 1 := by
      refine close_slice_cycle_sc hQ_disj hUQ hH_disj_GΓ hM_pos P_sub c_pop R_pop
        (fun q₁ q₂ hne z hz₁ hz₂ ↦ by
          have hne_idx : idx ⟨r₀.1 + 1 + q₁.1, by omega⟩ ≠ idx ⟨r₀.1 + 1 + q₂.1, by omega⟩ :=
            fun hEq ↦ hne (Fin.ext (by have := hmono.injective hEq; simpa [Fin.ext_iff] using this))
          exact hP_vdisj _ _ hne_idx z hz₁ hz₂)
        (fun q c u hu ↦ hP_U _ c u hu)
        (fun q ↦ by
          dsimp only [P_sub]
          by_cases hq : q.1 + 1 < M
          · rw [(hRpop_pos q hq).2]
            have hfn : finNext hM_pos q = ⟨q.1 + 1, hq⟩ := by
              apply Fin.ext; simp [finNext, Nat.mod_eq_of_lt hq]
            rw [hfn]
            have he := hR_ends ⟨r₀.1 + 1 + q.1, by omega⟩
            refine ⟨he.1, ?_⟩
            have hidx_eq : (⟨r₀.1 + 1 + q.1 + 1, by omega⟩ : Fin (s + 1)) =
                ⟨r₀.1 + 1 + (q.1 + 1), by omega⟩ := Fin.ext (by dsimp; omega)
            simpa [hidx_eq] using he.2
          · rw [(hRpop_neg q hq).2]
            have hq_last : r₀.1 + 1 + q.1 = s := by dsimp [M] at hq; omega
            have hfn0 : finNext hM_pos q = ⟨0, hM_pos⟩ := by
              apply Fin.ext
              have hq1 : q.1 + 1 = M := by omega
              simp [finNext, hq1]
            rw [hfn0]
            have h1 : (⟨r₀.1 + 1 + q.1, by omega⟩ : Fin (s + 1)) = ⟨s, Nat.lt_succ_self s⟩ :=
              Fin.ext hq_last
            have h2 : (⟨r₀.1 + 1 + 0, by omega⟩ : Fin (s + 1)) =
                ⟨r₀.1 + 1, Nat.succ_lt_succ r₀.2⟩ := Fin.ext (by simp)
            rw [h1, h2]
            exact ⟨hRcl_u, hRcl_v⟩)
        (fun q z hz ↦ by
          by_cases hq : q.1 + 1 < M
          · rw [(hRpop_pos q hq).1, (hRpop_pos q hq).2] at hz ⊢
            exact hR_sup ⟨r₀.1 + 1 + q.1, by omega⟩ z hz
          · rw [(hRpop_neg q hq).1, (hRpop_neg q hq).2] at hz ⊢
            rw [SimplePath.mono_support] at hz
            exact (hRcl_sup z hz).elim Or.inl (fun h2 ↦ h2.elim (Or.inr ∘ Or.inl)
              (fun h3 ↦ Or.inr (Or.inr h3.1))))
        (fun q₁ q₂ hne ↦ by
          by_cases hq₁ : q₁.1 + 1 < M <;> by_cases hq₂ : q₂.1 + 1 < M
          · rw [(hRpop_pos q₁ hq₁).2, (hRpop_pos q₂ hq₂).2]
            exact hR_edisj ⟨r₀.1 + 1 + q₁.1, by omega⟩ ⟨r₀.1 + 1 + q₂.1, by omega⟩
              (fun h ↦ hne (Fin.ext (by simpa [Fin.ext_iff] using h)))
          · rw [(hRpop_pos q₁ hq₁).2, (hRpop_neg q₂ hq₂).2, SimplePath.mono_graph]
            by_cases hcEq : cl (idx ⟨r₀.1 + 1 + q₁.1, by omega⟩) = c₀
            · exact (hRcl_disj_stk ⟨r₀.1 + 1 + q₁.1, by omega⟩ hcEq).symm
            · exact (hΓ_pair_disj hcEq).mono (hR_le_Γ _) R_cl.graph_le
          · rw [(hRpop_neg q₁ hq₁).2, (hRpop_pos q₂ hq₂).2, SimplePath.mono_graph]
            by_cases hcEq : c₀ = cl (idx ⟨r₀.1 + 1 + q₂.1, by omega⟩)
            · exact hRcl_disj_stk ⟨r₀.1 + 1 + q₂.1, by omega⟩ hcEq.symm
            · exact (hΓ_pair_disj hcEq).mono R_cl.graph_le (hR_le_Γ _)
          · exact False.elim (hne (Fin.ext (by dsimp [M] at hq₁ hq₂; omega))))
        (fun q₁ q₂ hne hcEq u huU hu₁ hu₂ ↦ by
          by_cases hq₁ : q₁.1 + 1 < M <;> by_cases hq₂ : q₂.1 + 1 < M
          · rw [(hRpop_pos q₁ hq₁).1] at hcEq huU
            rw [(hRpop_pos q₂ hq₂).1] at hcEq
            rw [(hRpop_pos q₁ hq₁).2] at hu₁
            rw [(hRpop_pos q₂ hq₂).2] at hu₂
            exact hR_udisj ⟨r₀.1 + 1 + q₁.1, by omega⟩ ⟨r₀.1 + 1 + q₂.1, by omega⟩
              (fun h ↦ hne (Fin.ext (by simpa [Fin.ext_iff] using h))) hcEq u huU hu₁ hu₂
          · rw [(hRpop_pos q₁ hq₁).1, (hRpop_neg q₂ hq₂).1] at hcEq
            rw [(hRpop_pos q₁ hq₁).1, hcEq] at huU
            rw [(hRpop_pos q₁ hq₁).2] at hu₁
            rw [(hRpop_neg q₂ hq₂).2, SimplePath.mono_support] at hu₂
            rcases hRcl_sup u hu₂ with rfl | rfl | ⟨_, hnot_stk⟩
            · rw [hRcl_u] at huU; exact hP_U _ _ u huU (P _).v_mem_support
            · rw [hRcl_v] at huU; exact hP_U _ _ u huU (P _).u_mem_support
            · exact hnot_stk ⟨r₀.1 + 1 + q₁.1, by omega⟩
                (fun h ↦ by simp [Fin.ext_iff] at h; omega) hcEq hu₁
          · rw [(hRpop_neg q₁ hq₁).1, (hRpop_pos q₂ hq₂).1] at hcEq
            rw [(hRpop_neg q₁ hq₁).1] at huU
            rw [(hRpop_neg q₁ hq₁).2, SimplePath.mono_support] at hu₁
            rw [(hRpop_pos q₂ hq₂).2] at hu₂
            rcases hRcl_sup u hu₁ with rfl | rfl | ⟨_, hnot_stk⟩
            · rw [hRcl_u] at huU; exact hP_U _ _ u huU (P _).v_mem_support
            · rw [hRcl_v] at huU; exact hP_U _ _ u huU (P _).u_mem_support
            · exact hnot_stk ⟨r₀.1 + 1 + q₂.1, by omega⟩
                (fun h ↦ by simp [Fin.ext_iff] at h; omega) hcEq.symm hu₂
          · exact False.elim (hne (Fin.ext (by dsimp [M] at hq₁ hq₂; omega))))
    have hdisj_emit_pop :
        Disjoint (H_emit ⊔ ⨆ c, Γ_emit c) (H_pop ⊔ ⨆ q : Fin M, (R_pop q).graph) := by
      rw [disjoint_iff_inf_le]
      rintro a b ⟨h1 | h1, h2 | h2⟩
      · exact disjoint_iff_inf_le.mp hH_disj_stk ⟨h1, hsplit_P ▸ Or.inr h2⟩
      · rw [iSup_adj] at h2; obtain ⟨q, hq⟩ := h2
        exact disjoint_iff_inf_le.mp (hH_disj (c_pop q)) ⟨hH_le h1, hRpop_le q hq⟩
      · rw [iSup_adj] at h1; obtain ⟨c, hc⟩ := h1
        exact disjoint_iff_inf_le.mp (hH_disj c).symm ⟨hΓe_le c hc, hH_pop_le h2⟩
      · rw [iSup_adj] at h1 h2
        obtain ⟨c, hc⟩ := h1
        obtain ⟨q, hq⟩ := h2
        by_cases hcEq : c_pop q = c
        · subst hcEq
          by_cases hql : q.1 + 1 < M
          · rw [(hRpop_pos q hql).1] at hc
            rw [(hRpop_pos q hql).2] at hq
            exact disjoint_iff_inf_le.mp (hR_disj_emit ⟨r₀.1 + 1 + q.1, by omega⟩) ⟨hq, hc⟩
          · rw [(hRpop_neg q hql).1] at hc
            rw [(hRpop_neg q hql).2, SimplePath.mono_graph] at hq
            exact disjoint_iff_inf_le.mp hRcl_disj_emit ⟨hq, hc⟩
        · exact disjoint_iff_inf_le.mp (hΓ_pair_disj (Ne.symm hcEq)) ⟨hΓe_le c hc, hRpop_le q hq⟩
    have hdec_comb : HasCycleEdgeDecomp
        ((H_emit ⊔ H_pop) ⊔ ⨆ c, (Γ_emit c ⊔ Γ_add c)) (cyc + 1) := by
      refine (hdec_emit.sup_disjoint hdisj_emit_pop hdec_pop).congr_graph ?_
      rw [← hsup_Rpop]
      ext a b
      simp only [sup_adj, iSup_adj]
      constructor
      · rintro ((hHe | ⟨c, hce⟩) | (hHp | ⟨c, hca⟩))
        · exact Or.inl (Or.inl hHe)
        · exact Or.inr ⟨c, Or.inl hce⟩
        · exact Or.inl (Or.inr hHp)
        · exact Or.inr ⟨c, Or.inr hca⟩
      · rintro ((hHe | hHp) | ⟨c, hce | hca⟩)
        · exact Or.inl (Or.inl hHe)
        · exact Or.inr (Or.inl hHp)
        · exact Or.inl (Or.inr ⟨c, hce⟩)
        · exact Or.inr (Or.inr ⟨c, hca⟩)
    refine ⟨hdisj_emit_keep, hsup_eq_P, sup_le hH_le hH_pop_le,
      hΓ_add_le, hΓ_add_le_stk, hdec_comb, fun j ↦ ?_⟩
    rw [disjoint_iff_inf_le]
    rintro a b ⟨hj_adj, he_adj | hadd_adj⟩
    · exact disjoint_iff_inf_le.mp (hR_disj_emit ⟨j.1, lt_trans j.2 r₀.2⟩) ⟨hj_adj, he_adj⟩
    · simp only [Γ_add, iSup_adj, Finset.mem_filter, Finset.mem_univ, true_and] at hadd_adj
      obtain ⟨q, hc_eq, hq_adj⟩ := hadd_adj
      by_cases hql : q.1 + 1 < M
      · rw [(hRpop_pos q hql).2] at hq_adj
        exact disjoint_iff_inf_le.mp
          (hR_edisj ⟨j.1, lt_trans j.2 r₀.2⟩ ⟨r₀.1 + 1 + q.1, by omega⟩
            (fun h ↦ by simp [Fin.ext_iff] at h; omega)) ⟨hj_adj, hq_adj⟩
      · rw [(hRpop_neg q hql).1] at hc_eq
        rw [(hRpop_neg q hql).2, SimplePath.mono_graph] at hq_adj
        exact disjoint_iff_inf_le.mp
          (hRcl_disj_stk ⟨j.1, lt_trans j.2 r₀.2⟩ hc_eq.symm) ⟨hq_adj, hj_adj⟩
  -- Reusable full-stack close helper at `t = T - 1` (`idx 0 = ⟨0, hT⟩`).
  have hclose_all : ∀ {s : ℕ} (idx : Fin (s + 1) → Fin T) (hmono : StrictMono idx)
      (hidx0 : idx ⟨0, Nat.zero_lt_succ s⟩ = ⟨0, hT⟩)
      (R_stk : Fin s → SimplePath G_Γ)
      (H_emit : SimpleGraph V) (Γ_emit : C → SimpleGraph V) (cyc : ℕ)
      (hH_le : H_emit ≤ H)
      (hH_disj_stk : Disjoint H_emit (⨆ j : Fin (s + 1), (P (idx j)).graph))
      (hΓe_le : ∀ c, Γ_emit c ≤ Γ c)
      (hdec_emit : HasCycleEdgeDecomp (H_emit ⊔ ⨆ c, Γ_emit c) cyc)
      (hR_ends : ∀ j : Fin s,
        (R_stk j).u = (P (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩)).v ∧
        (R_stk j).v = (P (idx ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)).u)
      (hR_sup : ∀ (j : Fin s) (z : V), z ∈ (R_stk j).walk.support →
        z = (R_stk j).u ∨ z = (R_stk j).v ∨
          z ∈ U (cl (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩)))
      (hR_le_Γ : ∀ j : Fin s,
        (R_stk j).graph ≤ Γ (cl (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩)))
      (hR_disj_emit : ∀ j : Fin s,
        Disjoint (R_stk j).graph (Γ_emit (cl (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩))))
      (hR_edisj : ∀ j₁ j₂ : Fin s, j₁ ≠ j₂ → Disjoint (R_stk j₁).graph (R_stk j₂).graph)
      (hR_udisj : ∀ j₁ j₂ : Fin s, j₁ ≠ j₂ →
        cl (idx ⟨j₁.1, Nat.lt_succ_of_lt j₁.2⟩) =
          cl (idx ⟨j₂.1, Nat.lt_succ_of_lt j₂.2⟩) →
        ∀ u ∈ U (cl (idx ⟨j₁.1, Nat.lt_succ_of_lt j₁.2⟩)),
          u ∈ (R_stk j₁).walk.support → u ∉ (R_stk j₂).walk.support)
      (c_last : C)
      (R_fin : SimplePath (Γ c_last))
      (hRfin_u : R_fin.u = (P (idx ⟨s, Nat.lt_succ_self s⟩)).v)
      (hRfin_v : R_fin.v = (P ⟨0, hT⟩).u)
      (hRfin_sup : ∀ z ∈ R_fin.walk.support,
        z = R_fin.u ∨ z = R_fin.v ∨
          (z ∈ U c_last ∧ ∀ j : Fin s,
            cl (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = c_last → z ∉ (R_stk j).walk.support))
      (hRfin_disj_emit : Disjoint R_fin.graph (Γ_emit c_last))
      (hRfin_disj_stk : ∀ j : Fin s,
        cl (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = c_last → Disjoint R_fin.graph (R_stk j).graph),
      let c_all : Fin (s + 1) → C := fun q ↦
        if hq : q.1 < s then cl (idx ⟨q.1, Nat.lt_succ_of_lt hq⟩) else c_last
      let R_all : Fin (s + 1) → SimplePath G_Γ := fun q ↦
        if hq : q.1 < s then R_stk ⟨q.1, hq⟩ else R_fin.mono (le_iSup Γ c_last)
      let Γ_add : C → SimpleGraph V := fun c ↦
        ⨆ q ∈ (Finset.univ : Finset (Fin (s + 1))).filter (fun q ↦ c_all q = c), (R_all q).graph
      (∀ c, Γ_add c ≤ Γ c) ∧
      (∀ c, Γ_add c ≤ (⨆ j : Fin s, if cl (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = c then
          (R_stk j).graph else ⊥) ⊔ (if c = c_last then R_fin.graph else ⊥)) ∧
      HasCycleEdgeDecomp
        ((H_emit ⊔ ⨆ j : Fin (s + 1), (P (idx j)).graph) ⊔ ⨆ c, (Γ_emit c ⊔ Γ_add c))
        (cyc + 1) := by
    intro s idx hmono hidx0 R_stk H_emit Γ_emit cyc hH_le hH_disj_stk hΓe_le hdec_emit
      hR_ends hR_sup hR_le_Γ hR_disj_emit hR_edisj hR_udisj
      c_last R_fin hRfin_u hRfin_v hRfin_sup hRfin_disj_emit hRfin_disj_stk
      c_all R_all Γ_add
    have hs1_pos : 1 ≤ s + 1 := Nat.succ_pos s
    have hRall_pos : ∀ (q : Fin (s + 1)) (hq : q.1 < s),
        c_all q = cl (idx ⟨q.1, Nat.lt_succ_of_lt hq⟩) ∧ R_all q = R_stk ⟨q.1, hq⟩ :=
      fun q hq ↦ ⟨dif_pos hq, dif_pos hq⟩
    have hRall_neg : ∀ (q : Fin (s + 1)) (hq : ¬ q.1 < s),
        c_all q = c_last ∧ R_all q = R_fin.mono (le_iSup Γ c_last) :=
      fun q hq ↦ ⟨dif_neg hq, dif_neg hq⟩
    have hRall_le : ∀ q : Fin (s + 1), (R_all q).graph ≤ Γ (c_all q) := by
      intro q
      by_cases hq : q.1 < s
      · rw [(hRall_pos q hq).1, (hRall_pos q hq).2]; exact hR_le_Γ ⟨q.1, hq⟩
      · rw [(hRall_neg q hq).1, (hRall_neg q hq).2, SimplePath.mono_graph]; exact R_fin.graph_le
    have hΓ_add_le : ∀ c, Γ_add c ≤ Γ c := by
      intro c; refine iSup₂_le fun q hq ↦ ?_
      rw [Finset.mem_filter] at hq
      exact hq.2 ▸ hRall_le q
    have hΓ_add_le_stk : ∀ c, Γ_add c ≤
        (⨆ j : Fin s, if cl (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = c then
          (R_stk j).graph else ⊥) ⊔ (if c = c_last then R_fin.graph else ⊥) := by
      intro c; refine iSup₂_le fun q hq ↦ ?_
      rw [Finset.mem_filter] at hq
      rcases hq with ⟨_, hqc⟩
      by_cases hql : q.1 < s
      · rw [(hRall_pos q hql).1] at hqc
        rw [(hRall_pos q hql).2]
        refine le_trans ?_ le_sup_left
        refine le_iSup_of_le ⟨q.1, hql⟩ ?_
        rw [if_pos hqc]
      · rw [(hRall_neg q hql).1] at hqc
        rw [(hRall_neg q hql).2, SimplePath.mono_graph]
        refine le_trans ?_ le_sup_right
        rw [if_pos hqc.symm]
    have hsup_Rall : (⨆ c, Γ_add c) = ⨆ q : Fin (s + 1), (R_all q).graph := by
      ext a b; simp only [Γ_add, iSup_adj, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨c, q, _, h⟩; exact ⟨q, h⟩
      · rintro ⟨q, h⟩; exact ⟨c_all q, q, rfl, h⟩
    let P_sub : Fin (s + 1) → SimplePath H := fun q ↦ P (idx q)
    have hdec_all : HasCycleEdgeDecomp
        ((⨆ q : Fin (s + 1), (P_sub q).graph) ⊔ ⨆ q : Fin (s + 1), (R_all q).graph) 1 := by
      refine close_slice_cycle_sc hQ_disj hUQ hH_disj_GΓ hs1_pos P_sub c_all R_all
        (fun q₁ q₂ hne z hz₁ hz₂ ↦
          hP_vdisj _ _ (fun hEq ↦ hne (hmono.injective hEq)) z hz₁ hz₂)
        (fun q c u hu ↦ hP_U _ c u hu)
        (fun q ↦ by
          dsimp only [P_sub]
          by_cases hq : q.1 < s
          · rw [(hRall_pos q hq).2]
            have hfn : finNext hs1_pos q = ⟨q.1 + 1, Nat.succ_lt_succ hq⟩ := by
              apply Fin.ext; simp [finNext, Nat.mod_eq_of_lt (Nat.succ_lt_succ hq)]
            rw [hfn]
            exact hR_ends ⟨q.1, hq⟩
          · rw [(hRall_neg q hq).2]
            have hq_s : q = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext (by omega)
            have hfn0 : finNext hs1_pos q = ⟨0, hs1_pos⟩ := by
              apply Fin.ext; rw [hq_s]; simp [finNext]
            rw [hq_s, hfn0, hidx0]
            exact ⟨hRfin_u, hRfin_v⟩)
        (fun q z hz ↦ by
          by_cases hq : q.1 < s
          · rw [(hRall_pos q hq).1, (hRall_pos q hq).2] at hz ⊢
            exact hR_sup ⟨q.1, hq⟩ z hz
          · rw [(hRall_neg q hq).1, (hRall_neg q hq).2] at hz ⊢
            rw [SimplePath.mono_support] at hz
            exact (hRfin_sup z hz).elim Or.inl (fun h2 ↦ h2.elim (Or.inr ∘ Or.inl)
              (fun h3 ↦ Or.inr (Or.inr h3.1))))
        (fun q₁ q₂ hne ↦ by
          by_cases hq₁ : q₁.1 < s <;> by_cases hq₂ : q₂.1 < s
          · rw [(hRall_pos q₁ hq₁).2, (hRall_pos q₂ hq₂).2]
            exact hR_edisj ⟨q₁.1, hq₁⟩ ⟨q₂.1, hq₂⟩
              (fun h ↦ hne (Fin.ext (by simpa [Fin.ext_iff] using h)))
          · rw [(hRall_pos q₁ hq₁).2, (hRall_neg q₂ hq₂).2, SimplePath.mono_graph]
            by_cases hcEq : cl (idx ⟨q₁.1, Nat.lt_succ_of_lt hq₁⟩) = c_last
            · exact (hRfin_disj_stk ⟨q₁.1, hq₁⟩ hcEq).symm
            · exact (hΓ_pair_disj hcEq).mono (hR_le_Γ _) R_fin.graph_le
          · rw [(hRall_neg q₁ hq₁).2, (hRall_pos q₂ hq₂).2, SimplePath.mono_graph]
            by_cases hcEq : c_last = cl (idx ⟨q₂.1, Nat.lt_succ_of_lt hq₂⟩)
            · exact hRfin_disj_stk ⟨q₂.1, hq₂⟩ hcEq.symm
            · exact (hΓ_pair_disj hcEq).mono R_fin.graph_le (hR_le_Γ _)
          · exact False.elim (hne (Fin.ext (by omega))))
        (fun q₁ q₂ hne hcEq u huU hu₁ hu₂ ↦ by
          by_cases hq₁ : q₁.1 < s <;> by_cases hq₂ : q₂.1 < s
          · rw [(hRall_pos q₁ hq₁).1] at hcEq huU
            rw [(hRall_pos q₂ hq₂).1] at hcEq
            rw [(hRall_pos q₁ hq₁).2] at hu₁
            rw [(hRall_pos q₂ hq₂).2] at hu₂
            exact hR_udisj ⟨q₁.1, hq₁⟩ ⟨q₂.1, hq₂⟩
              (fun h ↦ hne (Fin.ext (by simpa [Fin.ext_iff] using h))) hcEq u huU hu₁ hu₂
          · rw [(hRall_pos q₁ hq₁).1, (hRall_neg q₂ hq₂).1] at hcEq
            rw [(hRall_pos q₁ hq₁).1, hcEq] at huU
            rw [(hRall_pos q₁ hq₁).2] at hu₁
            rw [(hRall_neg q₂ hq₂).2, SimplePath.mono_support] at hu₂
            rcases hRfin_sup u hu₂ with rfl | rfl | ⟨_, hnot_stk⟩
            · rw [hRfin_u] at huU; exact hP_U _ _ u huU (P _).v_mem_support
            · rw [hRfin_v] at huU; exact hP_U _ _ u huU (P _).u_mem_support
            · exact hnot_stk ⟨q₁.1, hq₁⟩ hcEq hu₁
          · rw [(hRall_neg q₁ hq₁).1, (hRall_pos q₂ hq₂).1] at hcEq
            rw [(hRall_neg q₁ hq₁).1] at huU
            rw [(hRall_neg q₁ hq₁).2, SimplePath.mono_support] at hu₁
            rw [(hRall_pos q₂ hq₂).2] at hu₂
            rcases hRfin_sup u hu₁ with rfl | rfl | ⟨_, hnot_stk⟩
            · rw [hRfin_u] at huU; exact hP_U _ _ u huU (P _).v_mem_support
            · rw [hRfin_v] at huU; exact hP_U _ _ u huU (P _).u_mem_support
            · exact hnot_stk ⟨q₂.1, hq₂⟩ hcEq.symm hu₂
          · exact False.elim (hne (Fin.ext (by omega))))
    have hdisj_emit_all :
        Disjoint (H_emit ⊔ ⨆ c, Γ_emit c)
          ((⨆ q : Fin (s + 1), (P_sub q).graph) ⊔ ⨆ q : Fin (s + 1), (R_all q).graph) := by
      rw [disjoint_iff_inf_le]
      rintro a b ⟨h1 | h1, h2 | h2⟩
      · exact disjoint_iff_inf_le.mp hH_disj_stk ⟨h1, h2⟩
      · rw [iSup_adj] at h2; obtain ⟨q, hq⟩ := h2
        exact disjoint_iff_inf_le.mp (hH_disj (c_all q)) ⟨hH_le h1, hRall_le q hq⟩
      · rw [iSup_adj] at h1 h2; obtain ⟨c, hc⟩ := h1; obtain ⟨q, hq⟩ := h2
        exact disjoint_iff_inf_le.mp (hH_disj c).symm ⟨hΓe_le c hc, (P _).graph_le hq⟩
      · rw [iSup_adj] at h1 h2; obtain ⟨c, hc⟩ := h1; obtain ⟨q, hq⟩ := h2
        by_cases hcEq : c_all q = c
        · subst hcEq
          by_cases hql : q.1 < s
          · rw [(hRall_pos q hql).1] at hc
            rw [(hRall_pos q hql).2] at hq
            exact disjoint_iff_inf_le.mp (hR_disj_emit ⟨q.1, hql⟩) ⟨hq, hc⟩
          · rw [(hRall_neg q hql).1] at hc
            rw [(hRall_neg q hql).2, SimplePath.mono_graph] at hq
            exact disjoint_iff_inf_le.mp hRfin_disj_emit ⟨hq, hc⟩
        · exact disjoint_iff_inf_le.mp (hΓ_pair_disj (Ne.symm hcEq)) ⟨hΓe_le c hc, hRall_le q hq⟩
    refine ⟨hΓ_add_le, hΓ_add_le_stk, ?_⟩
    refine (hdec_emit.sup_disjoint hdisj_emit_all hdec_all).congr_graph ?_
    rw [← hsup_Rall]
    dsimp only [P_sub]
    ext a b
    simp only [sup_adj, iSup_adj]
    constructor
    · rintro ((hHe | ⟨c, hce⟩) | (hPs | ⟨c, hca⟩))
      · exact Or.inl (Or.inl hHe)
      · exact Or.inr ⟨c, Or.inl hce⟩
      · exact Or.inl (Or.inr hPs)
      · exact Or.inr ⟨c, Or.inr hca⟩
    · rintro ((hHe | hPs) | ⟨c, hce | hca⟩)
      · exact Or.inl (Or.inl hHe)
      · exact Or.inr (Or.inl hPs)
      · exact Or.inl (Or.inr ⟨c, hce⟩)
      · exact Or.inr (Or.inr ⟨c, hca⟩)
  -- Induct over `t : ℕ` (`t < T`), processing `P 0 .. P t` with non-dependent `R_stk : Fin s → SimplePath G_Γ`.
  have hloop : ∀ (t : ℕ) (ht : t < T),
      ∃ (s cyc : ℕ)
        (pops : C → ℕ)
        (idx : Fin (s + 1) → Fin T)
        (R_stk : Fin s → SimplePath G_Γ)
        (H_emit : SimpleGraph V)
        (Γ_emit Γ_used_cur : C → SimpleGraph V)
        (B_deg_cur : C → V → ℕ)
        (B_edge_cur : C → ℕ),
        idx ⟨0, Nat.zero_lt_succ s⟩ = ⟨0, hT⟩ ∧
        idx ⟨s, Nat.lt_succ_self s⟩ = ⟨t, ht⟩ ∧
        StrictMono idx ∧
        (∀ j : Fin s, (P (idx ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)).u ∈
            Q (cl (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩)) ∧
          (P (idx ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)).u ∉
            U (cl (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩))) ∧
        (∀ j : Fin s,
          (R_stk j).u = (P (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩)).v ∧
          (R_stk j).v = (P (idx ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)).u ∧
          (R_stk j).walk.length ≤ stepE (cl (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩)) ∧
          (∀ z ∈ (R_stk j).walk.support,
            z = (R_stk j).u ∨ z = (R_stk j).v ∨
              z ∈ U (cl (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩))) ∧
          (R_stk j).graph ≤ Γ (cl (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩)) ∧
          (R_stk j).graph ≤ Γ_used_cur (cl (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩)) ∧
          Disjoint (R_stk j).graph (Γ_emit (cl (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩)))) ∧
        (∀ j₁ j₂ : Fin s, j₁ ≠ j₂ → Disjoint (R_stk j₁).graph (R_stk j₂).graph) ∧
        (∀ j₁ j₂ : Fin s, j₁ ≠ j₂ →
          cl (idx ⟨j₁.1, Nat.lt_succ_of_lt j₁.2⟩) =
            cl (idx ⟨j₂.1, Nat.lt_succ_of_lt j₂.2⟩) →
          ∀ u ∈ U (cl (idx ⟨j₁.1, Nat.lt_succ_of_lt j₁.2⟩)),
            u ∈ (R_stk j₁).walk.support → u ∉ (R_stk j₂).walk.support) ∧
        (∀ c : C,
          ((Finset.univ : Finset (Fin s)).filter
            (fun j ↦ cl (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = c)).card ≤ L_c c) ∧
        (∀ c : C,
          pops c * L_c c +
            ((Finset.univ : Finset (Fin s)).filter
              (fun j ↦ cl (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = c)).card ≤ cntBefore t c) ∧
        cyc * L_min + (s + 1) ≤ t + 1 ∧
        Disjoint H_emit (⨆ j : Fin (s + 1), (P (idx j)).graph) ∧
        H_emit ⊔ (⨆ j : Fin (s + 1), (P (idx j)).graph) =
          (⨆ i ∈ (Finset.univ : Finset (Fin T)).filter (fun i ↦ i.1 ≤ t), (P i).graph) ∧
        H_emit ≤ H ∧
        (∀ c : C, Γ_emit c ≤ Γ c) ∧
        (∀ c : C, Disjoint (Γ_emit c) (Γ_used c)) ∧
        (∀ c : C, Γ_used c ⊔ Γ_emit c ≤ Γ_used_cur c) ∧
        HasCycleEdgeDecomp (H_emit ⊔ ⨆ c : C, Γ_emit c) cyc ∧
        (∀ c : C, IsEmbeddedRouter (Q c) (U c) (Γ c) (Γ_used_cur c)
          (B_deg_cur c) (B_edge_cur c)) ∧
        (∀ c : C, B_edge_cur c ≤ B_edge c + (cntBefore t c + 2 * pops c) * stepE c) ∧
        (∀ c x, ¬ touchedBefore t c x → B_deg_cur c x ≤ B_deg c x) ∧
        (∀ j : Fin s,
          B_deg_cur (cl (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩))
            (P (idx ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)).u ≤
            B_deg (cl (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩))
              (P (idx ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)).u + 1) ∧
        (∀ c x, touchedBefore t c x → B_deg_cur c x ≤ B_deg c x + 2 + pops c) := by
    intro t
    induction t with
    | zero =>
      intro ht0
      refine ⟨0, 0, fun _ ↦ 0, fun _ ↦ ⟨0, hT⟩, fun j ↦ Fin.elim0 j,
        ⊥, fun _ ↦ ⊥, Γ_used, B_deg, B_edge,
        rfl, rfl, fun a b hab ↦ False.elim (by omega),
        fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
        fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
        fun c ↦ by simp, fun c ↦ by simp [cntBefore],
        by omega, disjoint_bot_left, ?_, bot_le,
        fun _ ↦ bot_le, fun _ ↦ disjoint_bot_left,
        fun c ↦ by simp,
        by simpa using HasCycleEdgeDecomp.bot,
        hR, fun c ↦ by simp [cntBefore],
        fun _ _ _ ↦ le_rfl, fun j ↦ Fin.elim0 j,
        fun _ _ ⟨_, hk, _⟩ ↦ False.elim (Nat.not_lt_zero _ hk)⟩
      rw [bot_sup_eq]
      ext a b
      simp only [iSup_adj, Finset.mem_filter, Finset.mem_univ, true_and, Nat.le_zero]
      constructor
      · rintro ⟨_, h⟩; exact ⟨⟨0, hT⟩, rfl, h⟩
      · rintro ⟨i, hi0, h⟩
        have hi_eq : i = ⟨0, hT⟩ := Fin.ext hi0
        exact ⟨0, hi_eq ▸ h⟩
    | succ t ih =>
      intro ht1
      have ht : t < T := Nat.lt_of_succ_lt ht1
      obtain ⟨s, cyc, pops, idx, R_stk, H_emit, Γ_emit, Γ_used_cur, B_deg_cur, B_edge_cur,
          hidx0, hidxs, hmono, hidx_u, hR_props, hR_edisj, hR_udisj,
          hcnt_stk_le, hpops_cnt, hcyc_le,
          hH_disj_stk, hH_sup_stk, hH_le,
          hΓe_le, hΓe_disj_u, hΓe_le_cur, hdec_emit,
          hR_cur, hB_edge_le, hB_untouched, hB_stk_u, hB_touched⟩ := ih ht
      set c₀ : C := cl ⟨t, ht⟩
      have hfn_t : finNext hT ⟨t, ht⟩ = ⟨t + 1, ht1⟩ := by
        apply Fin.ext; simp [finNext, Nat.mod_eq_of_lt ht1]
      have hvt_untouched : ¬ touchedBefore t c₀ (P ⟨t, ht⟩).v := by
        rintro ⟨k, hkt, hkT, _, hEq | hEq⟩
        · exact hend_ne_vv ⟨t, ht⟩ ⟨k, Nat.lt_of_succ_lt hkT⟩
            (by intro h; simp [Fin.ext_iff] at h; omega) hEq
        · exact hend_ne_vu ⟨t, ht⟩ ⟨k + 1, hkT⟩ hEq
      have hut1_untouched : ¬ touchedBefore t c₀ (P ⟨t + 1, ht1⟩).u := by
        rintro ⟨k, hkt, hkT, _, hEq | hEq⟩
        · exact hend_ne_vu ⟨k, Nat.lt_of_succ_lt hkT⟩ ⟨t + 1, ht1⟩ hEq.symm
        · exact hend_ne_uu ⟨t + 1, ht1⟩ ⟨k + 1, hkT⟩
            (by intro h; simp [Fin.ext_iff] at h; omega) hEq
      have hvt_Q : (P ⟨t, ht⟩).v ∈ Q c₀ ∧ (P ⟨t, ht⟩).v ∉ U c₀ := hlink_v ⟨t, ht⟩
      have hut1_Q : (P ⟨t + 1, ht1⟩).u ∈ Q c₀ ∧ (P ⟨t + 1, ht1⟩).u ∉ U c₀ := by
        simpa [hfn_t] using hlink_u ⟨t, ht⟩
      have hne_vt_ut1 : (P ⟨t, ht⟩).v ≠ (P ⟨t + 1, ht1⟩).u := hend_ne_vu _ _
      have hvt_active : activeEnd c₀ (P ⟨t, ht⟩).v := hactive_of_v_mem ⟨t, ht⟩ c₀ hvt_Q.1
      have hut1_active : activeEnd c₀ (P ⟨t + 1, ht1⟩).u := hactive_of_u_mem ⟨t + 1, ht1⟩ c₀ hut1_Q.1
      have hc_lt_m : cntBefore t c₀ < m_c c₀ := by
        have hc1 := hcnt_le_m (t + 1) c₀
        rw [hcnt_succ t ht c₀, if_pos rfl] at hc1
        omega
      let S_c₀ := (Finset.univ : Finset (Fin s)).filter
        (fun j ↦ cl (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = c₀)
      by_cases hlt_Lc : S_c₀.card < L_c c₀
      · -- CASE 1: Normal Push (`S_c₀.card < L_c c₀`).
        let W_ex : Finset V := S_c₀.biUnion (fun j ↦ (R_stk j).walk.support.toFinset)
        have hW_card_ok :
            (W_ex ∩ U c₀).card + B_deg_cur c₀ (P ⟨t, ht⟩).v + B_deg_cur c₀ (P ⟨t + 1, ht1⟩).u ≤
              2 ^ (3 * Nat.log 2 (Q c₀).card / 4 + 10) := by
          refine check_stack_forbid_card_finset (hk_400 c₀) S_c₀ (le_of_lt hlt_Lc) R_stk
            (fun j hj ↦ ?_) ?_ ?_
          · rw [(Finset.mem_filter.mp hj).2.symm]; exact (hR_props j).2.2.1
          · exact (hB_untouched c₀ _ hvt_untouched).trans
              ((Nat.le_add_right _ _).trans
                ((Nat.le_add_right _ _).trans (hdeg_cap c₀ _ hvt_Q.1 hvt_Q.2 hvt_active)))
          · exact (hB_untouched c₀ _ hut1_untouched).trans
              ((Nat.le_add_right _ _).trans
                ((Nat.le_add_right _ _).trans (hdeg_cap c₀ _ hut1_Q.1 hut1_Q.2 hut1_active)))
        have hE_card_ok : B_edge_cur c₀ ≤ 2 ^ (25 * Nat.log 2 (Q c₀).card / 16 + 15) := by
          have hp_le : pops c₀ ≤ m_c c₀ / L_c c₀ := by
            refine (Nat.le_div_iff_mul_le (hL_pos c₀)).mpr ?_
            have := hpops_cnt c₀; omega
          have hp_lt : 2 * pops c₀ ≤ 2 * m_c c₀ := by
            have := Nat.div_le_self (m_c c₀) (L_c c₀); omega
          have hsum3 : cntBefore t c₀ + 2 * pops c₀ ≤ 3 * m_c c₀ := by omega
          exact (hB_edge_le c₀).trans
            ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hsum3) _).trans (hedge_cap c₀))
        obtain ⟨R_new, hRn_disj, hRn_u, hRn_v, _, hRn_len, hRn_sup, hR_next⟩ :=
          (hR_cur c₀).route_one hne_vt_ut1 hvt_Q.1 hvt_Q.2 hut1_Q.1 hut1_Q.2
            W_ex hW_card_ok hE_card_ok
        let idx' : Fin (s + 2) → Fin T := fun j ↦
          if hj : j.1 ≤ s then idx ⟨j.1, Nat.lt_succ_of_le hj⟩ else ⟨t + 1, ht1⟩
        have hidx'_le : ∀ (j : Fin (s + 1)), idx' ⟨j.1, Nat.lt_succ_of_lt j.2⟩ = idx j := by
          intro j; simp [idx', Nat.le_of_lt_succ j.2]
        have hidx'_top : idx' ⟨s + 1, Nat.lt_succ_self (s + 1)⟩ = ⟨t + 1, ht1⟩ := by
          simp [idx']
        have hcl_s_eq : cl (idx' ⟨s, Nat.lt_succ_of_lt (Nat.lt_succ_self s)⟩) = c₀ := by
          rw [hidx'_le ⟨s, Nat.lt_succ_self s⟩, hidxs]
        let R_stk' : Fin (s + 1) → SimplePath G_Γ := fun j ↦
          if hj : j.1 < s then R_stk ⟨j.1, hj⟩ else R_new.mono (le_iSup Γ c₀)
        let Γ_used_next : C → SimpleGraph V := fun c ↦
          if h : c = c₀ then Γ_used_cur c ⊔ (h ▸ R_new.graph) else Γ_used_cur c
        let B_deg_next : C → V → ℕ := fun c z ↦
          if c = c₀ then
            B_deg_cur c z + (if z = (P ⟨t, ht⟩).v ∨ z = (P ⟨t + 1, ht1⟩).u then 1 else 0)
          else B_deg_cur c z
        let B_edge_next : C → ℕ := fun c ↦
          if c = c₀ then B_edge_cur c + stepE c else B_edge_cur c
        have hcard_filter_stk' : ∀ c : C,
            ((Finset.univ : Finset (Fin (s + 1))).filter
              (fun j ↦ cl (idx' ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = c)).card =
            ((Finset.univ : Finset (Fin s)).filter
              (fun j ↦ cl (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = c)).card +
              (if c₀ = c then 1 else 0) := by
          intro c
          let F_hi := (Finset.univ : Finset (Fin (s + 1))).filter
            (fun j ↦ cl (idx' ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = c)
          let F_lo := ((Finset.univ : Finset (Fin s)).filter
            (fun j ↦ cl (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = c)).map
            ⟨fun j ↦ ⟨j.1, Nat.lt_succ_of_lt j.2⟩, fun a b h ↦ Fin.ext (by simpa using h)⟩
          by_cases hc : c₀ = c
          · rw [if_pos hc]
            have hF_eq : F_hi = insert ⟨s, Nat.lt_succ_self s⟩ F_lo := by
              ext j
              simp only [F_hi, F_lo, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert, Finset.mem_map, Fin.ext_iff]
              constructor
              · intro hjc
                rcases Nat.lt_succ_iff_lt_or_eq.mp j.2 with hj_lt | hj_eq
                · right; refine ⟨⟨j.1, hj_lt⟩, ?_, rfl⟩
                  rwa [hidx'_le ⟨j.1, Nat.lt_succ_of_lt hj_lt⟩] at hjc
                · exact Or.inl hj_eq
              · rintro (hj_eq | ⟨j₀, hj₀, hj_val⟩)
                · have hj_s : j = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext hj_eq
                  rw [hj_s, hcl_s_eq]; exact hc
                · have hj_sub : (⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (s + 2)) =
                      ⟨j₀.1, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt j₀.2)⟩ := Fin.ext hj_val.symm
                  rw [hj_sub, hidx'_le ⟨j₀.1, Nat.lt_succ_of_lt j₀.2⟩]; exact hj₀
            have hnot : (⟨s, Nat.lt_succ_self s⟩ : Fin (s + 1)) ∉ F_lo := by
              simp only [F_lo, Finset.mem_map, Fin.ext_iff]
              rintro ⟨j₀, _, h⟩; exact absurd h (by omega)
            change F_hi.card = _
            rw [hF_eq, Finset.card_insert_of_notMem hnot, Finset.card_map]
          · rw [if_neg hc, Nat.add_zero]
            have hF_eq : F_hi = F_lo := by
              ext j
              simp only [F_hi, F_lo, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_map, Fin.ext_iff]
              constructor
              · intro hjc
                rcases Nat.lt_succ_iff_lt_or_eq.mp j.2 with hj_lt | hj_eq
                · refine ⟨⟨j.1, hj_lt⟩, ?_, rfl⟩
                  rwa [hidx'_le ⟨j.1, Nat.lt_succ_of_lt hj_lt⟩] at hjc
                · exfalso; apply hc
                  have hj_s : (⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (s + 2)) =
                      ⟨s, Nat.lt_succ_of_lt (Nat.lt_succ_self s)⟩ := Fin.ext hj_eq
                  rw [← hcl_s_eq, ← hj_s]; exact hjc
              · rintro ⟨j₀, hj₀, hj_val⟩
                have hj_sub : (⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (s + 2)) =
                    ⟨j₀.1, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt j₀.2)⟩ := Fin.ext hj_val.symm
                rw [hj_sub, hidx'_le ⟨j₀.1, Nat.lt_succ_of_lt j₀.2⟩]; exact hj₀
            change F_hi.card = _
            rw [hF_eq, Finset.card_map]
        refine ⟨s + 1, cyc, pops, idx', R_stk', H_emit, Γ_emit, Γ_used_next, B_deg_next, B_edge_next,
          ?_, hidx'_top, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hH_le,
          hΓe_le, hΓe_disj_u, ?_, hdec_emit, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hidx'_le ⟨0, Nat.zero_lt_succ s⟩, hidx0]
        · intro a b hab
          by_cases hb : b.1 ≤ s
          · have ha : a.1 ≤ s := le_trans (le_of_lt hab) hb
            rw [show idx' a = idx ⟨a.1, Nat.lt_succ_of_le ha⟩ by simp [idx', ha],
                show idx' b = idx ⟨b.1, Nat.lt_succ_of_le hb⟩ by simp [idx', hb]]
            exact hmono (show (⟨a.1, _⟩ : Fin (s + 1)) < ⟨b.1, _⟩ from hab)
          · have hb_eq : b = ⟨s + 1, Nat.lt_succ_self (s + 1)⟩ := Fin.ext (by omega)
            have ha_le : a.1 ≤ s := by omega
            rw [hb_eq, hidx'_top, show idx' a = idx ⟨a.1, Nat.lt_succ_of_le ha_le⟩ by simp [idx', ha_le]]
            have hle_s := hmono.monotone (show (⟨a.1, _⟩ : Fin (s + 1)) ≤ ⟨s, _⟩ from ha_le)
            rw [hidxs] at hle_s
            exact lt_of_le_of_lt hle_s (show (⟨t, ht⟩ : Fin T) < ⟨t + 1, ht1⟩ by simp [Fin.lt_def])
        · intro j
          rcases Nat.lt_succ_iff_lt_or_eq.mp j.2 with hj_lt | hj_eq
          · rw [hidx'_le ⟨j.1 + 1, Nat.succ_lt_succ hj_lt⟩,
                hidx'_le ⟨j.1, Nat.lt_succ_of_lt hj_lt⟩]
            exact hidx_u ⟨j.1, hj_lt⟩
          · have hj1 : (⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ : Fin (s + 2)) =
                ⟨s + 1, Nat.lt_succ_self (s + 1)⟩ := Fin.ext (by dsimp; omega)
            have hj0 : (⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (s + 2)) =
                ⟨s, Nat.lt_succ_of_lt (Nat.lt_succ_self s)⟩ := Fin.ext hj_eq
            rw [hj1, hidx'_top, hj0, hcl_s_eq]; exact hut1_Q
        · intro j
          dsimp only [R_stk']
          split_ifs with hj_lt
          · rw [hidx'_le ⟨j.1, Nat.lt_succ_of_lt hj_lt⟩,
                hidx'_le ⟨j.1 + 1, Nat.succ_lt_succ hj_lt⟩]
            have hpr := hR_props ⟨j.1, hj_lt⟩
            refine ⟨hpr.1, hpr.2.1, hpr.2.2.1, hpr.2.2.2.1, hpr.2.2.2.2.1, ?_, hpr.2.2.2.2.2.2⟩
            dsimp only [Γ_used_next]
            split_ifs
            · exact hpr.2.2.2.2.2.1.trans le_sup_left
            · exact hpr.2.2.2.2.2.1
          · have hj_eq : j.1 = s := by omega
            have hj0 : (⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (s + 2)) =
                ⟨s, Nat.lt_succ_of_lt (Nat.lt_succ_self s)⟩ := Fin.ext hj_eq
            have hj1 : (⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ : Fin (s + 2)) =
                ⟨s + 1, Nat.lt_succ_self (s + 1)⟩ := Fin.ext (by dsimp; omega)
            rw [hj0, hj1, hidx'_le ⟨s, Nat.lt_succ_self s⟩, hidxs, hidx'_top]
            simp only [SimplePath.mono_graph, SimplePath.mono_support]
            refine ⟨hRn_u, hRn_v, hRn_len,
              fun z hz ↦ (hRn_sup z hz).elim Or.inl (fun h2 ↦ h2.elim (Or.inr ∘ Or.inl)
                (fun h3 ↦ Or.inr (Or.inr h3.1))),
              R_new.graph_le, ?_, ?_⟩
            · dsimp only [Γ_used_next]; rw [dif_pos rfl]; exact le_sup_right
            · exact hRn_disj.mono_right (le_sup_right.trans (hΓe_le_cur _))
        · intro j₁ j₂ hne
          dsimp only [R_stk']
          split_ifs with hj₁ hj₂ hj₂
          · exact hR_edisj ⟨j₁.1, hj₁⟩ ⟨j₂.1, hj₂⟩
              (fun h ↦ hne (Fin.ext (by simpa [Fin.ext_iff] using h)))
          · rw [SimplePath.mono_graph]
            by_cases hcEq : cl (idx ⟨j₁.1, Nat.lt_succ_of_lt hj₁⟩) = c₀
            · subst hcEq
              exact (hRn_disj.mono_right (hR_props ⟨j₁.1, hj₁⟩).2.2.2.2.2.1).symm
            · exact (hΓ_pair_disj hcEq).mono (hR_props ⟨j₁.1, hj₁⟩).2.2.2.2.1 R_new.graph_le
          · rw [SimplePath.mono_graph]
            by_cases hcEq : c₀ = cl (idx ⟨j₂.1, Nat.lt_succ_of_lt hj₂⟩)
            · subst hcEq
              exact hRn_disj.mono_right (hR_props ⟨j₂.1, hj₂⟩).2.2.2.2.2.1
            · exact (hΓ_pair_disj hcEq).mono R_new.graph_le (hR_props ⟨j₂.1, hj₂⟩).2.2.2.2.1
          · exact False.elim (hne (Fin.ext (by omega)))
        · intro j₁ j₂ hne hcEq u huU hu₁ hu₂
          dsimp only [R_stk'] at hu₁ hu₂
          split_ifs at hu₁ hu₂ with hj₁ hj₂ hj₂
          · rw [hidx'_le ⟨j₁.1, Nat.lt_succ_of_lt hj₁⟩] at hcEq huU
            rw [hidx'_le ⟨j₂.1, Nat.lt_succ_of_lt hj₂⟩] at hcEq
            exact hR_udisj ⟨j₁.1, hj₁⟩ ⟨j₂.1, hj₂⟩
              (fun h ↦ hne (Fin.ext (by simpa [Fin.ext_iff] using h))) hcEq u huU hu₁ hu₂
          · have hj₂_eq : (⟨j₂.1, Nat.lt_succ_of_lt j₂.2⟩ : Fin (s + 2)) =
                ⟨s, Nat.lt_succ_of_lt (Nat.lt_succ_self s)⟩ := Fin.ext (by omega)
            rw [hidx'_le ⟨j₁.1, Nat.lt_succ_of_lt hj₁⟩, hj₂_eq, hcl_s_eq] at hcEq
            rw [hidx'_le ⟨j₁.1, Nat.lt_succ_of_lt hj₁⟩, hcEq] at huU
            rw [SimplePath.mono_support] at hu₂
            have hj₁_mem : (⟨j₁.1, hj₁⟩ : Fin s) ∈ S_c₀ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcEq⟩
            have hu_W : u ∈ W_ex :=
              Finset.mem_biUnion.mpr ⟨⟨j₁.1, hj₁⟩, hj₁_mem, List.mem_toFinset.mpr hu₁⟩
            rcases hRn_sup u hu₂ with rfl | rfl | ⟨_, hu_notW⟩
            · exact hvt_Q.2 huU
            · exact hut1_Q.2 huU
            · exact hu_notW hu_W
          · have hj₁_eq : (⟨j₁.1, Nat.lt_succ_of_lt j₁.2⟩ : Fin (s + 2)) =
                ⟨s, Nat.lt_succ_of_lt (Nat.lt_succ_self s)⟩ := Fin.ext (by omega)
            rw [hj₁_eq, hcl_s_eq, hidx'_le ⟨j₂.1, Nat.lt_succ_of_lt hj₂⟩] at hcEq
            rw [hj₁_eq, hcl_s_eq] at huU
            rw [SimplePath.mono_support] at hu₁
            have hj₂_mem : (⟨j₂.1, hj₂⟩ : Fin s) ∈ S_c₀ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcEq.symm⟩
            have hu_W : u ∈ W_ex :=
              Finset.mem_biUnion.mpr ⟨⟨j₂.1, hj₂⟩, hj₂_mem, List.mem_toFinset.mpr hu₂⟩
            rcases hRn_sup u hu₁ with rfl | rfl | ⟨_, hu_notW⟩
            · exact hvt_Q.2 huU
            · exact hut1_Q.2 huU
            · exact hu_notW hu_W
          · exact False.elim (hne (Fin.ext (by omega)))
        · intro c
          rw [hcard_filter_stk' c]
          by_cases hc : c₀ = c
          · subst hc; rw [if_pos rfl]; change S_c₀.card + 1 ≤ L_c c₀; omega
          · rw [if_neg hc, Nat.add_zero]; exact hcnt_stk_le c
        · intro c
          rw [hcard_filter_stk' c, hcnt_succ t ht c]
          have hpc := hpops_cnt c
          by_cases hc : c₀ = c
          · subst hc; simp only [c₀, ↓reduceIte]; omega
          · simp only [hc, ↓reduceIte, show cl ⟨t, ht⟩ ≠ c from hc]; omega
        · omega
        · rw [disjoint_iff_inf_le]
          intro a b ⟨h1, h2⟩
          rw [iSup_adj] at h2; obtain ⟨j, hj⟩ := h2
          by_cases hjs : j.1 ≤ s
          · have hidx_j : idx' j = idx ⟨j.1, Nat.lt_succ_of_le hjs⟩ := by simp [idx', hjs]
            rw [hidx_j] at hj
            exact disjoint_iff_inf_le.mp hH_disj_stk ⟨h1, iSup_adj.mpr ⟨⟨j.1, _⟩, hj⟩⟩
          · have hj_top : j = ⟨s + 1, Nat.lt_succ_self (s + 1)⟩ := Fin.ext (by omega)
            rw [hj_top, hidx'_top] at hj
            have h1_sup : (H_emit ⊔ ⨆ k : Fin (s + 1), (P (idx k)).graph).Adj a b := Or.inl h1
            rw [hH_sup_stk] at h1_sup
            simp only [iSup_adj, Finset.mem_filter, Finset.mem_univ, true_and] at h1_sup
            obtain ⟨i, hi_le, hi_adj⟩ := h1_sup
            have hne_i : i ≠ ⟨t + 1, ht1⟩ := by intro h; simp [Fin.ext_iff] at h; omega
            exact hP_vdisj i ⟨t + 1, ht1⟩ hne_i a
              ((P i).adj_imp_mem_support hi_adj).1 ((P ⟨t + 1, ht1⟩).adj_imp_mem_support hj).1
        · have hsplit_sup : (⨆ j : Fin (s + 2), (P (idx' j)).graph) =
              (⨆ j : Fin (s + 1), (P (idx j)).graph) ⊔ (P ⟨t + 1, ht1⟩).graph := by
            ext a b; simp only [iSup_adj, sup_adj]
            constructor
            · rintro ⟨j, hj⟩
              by_cases hjs : j.1 ≤ s
              · left; refine ⟨⟨j.1, Nat.lt_succ_of_le hjs⟩, ?_⟩; simpa [idx', hjs] using hj
              · right; have hj_top : j = ⟨s + 1, Nat.lt_succ_self (s + 1)⟩ := Fin.ext (by omega)
                rwa [hj_top, hidx'_top] at hj
            · rintro (⟨j, hj⟩ | hj)
              · refine ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, ?_⟩; rwa [hidx'_le j]
              · refine ⟨⟨s + 1, Nat.lt_succ_self (s + 1)⟩, ?_⟩; rwa [hidx'_top]
          rw [hsplit_sup, ← sup_assoc, hH_sup_stk]
          ext a b
          simp only [sup_adj, iSup_adj, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨i, hi, hadj⟩ | hadj)
            · exact ⟨i, by omega, hadj⟩
            · exact ⟨⟨t + 1, ht1⟩, le_rfl, hadj⟩
          · rintro ⟨i, hi, hadj⟩
            rcases Nat.le_iff_lt_or_eq.mp hi with hlt | heq
            · exact Or.inl ⟨i, by omega, hadj⟩
            · right; have hi_eq : i = ⟨t + 1, ht1⟩ := Fin.ext heq; rwa [← hi_eq]
        · intro c; dsimp only [Γ_used_next]
          split_ifs
          · exact (hΓe_le_cur c).trans le_sup_left
          · exact hΓe_le_cur c
        · intro c; dsimp only [Γ_used_next, B_deg_next, B_edge_next]
          split_ifs with hc
          · subst hc; exact hR_next
          · exact hR_cur c
        · intro c; dsimp only [B_edge_next]
          rw [hcnt_succ t ht c]
          split_ifs with hc
          · subst hc; rw [if_pos rfl]; have := hB_edge_le c₀; omega
          · rw [if_neg (Ne.symm hc), Nat.add_zero]; exact hB_edge_le c
        · intro c x hnot_t1
          have hnot_t : ¬ touchedBefore t c x :=
            fun ⟨k, hkt, hkT, hcl, hor⟩ ↦ hnot_t1 ⟨k, Nat.lt_succ_of_lt hkt, hkT, hcl, hor⟩
          dsimp only [B_deg_next]
          split_ifs with hc
          · subst hc
            have hnot_end : ¬ (x = (P ⟨t, ht⟩).v ∨ x = (P ⟨t + 1, ht1⟩).u) :=
              fun hor ↦ hnot_t1 ⟨t, Nat.lt_succ_self t, ht1, rfl, hor⟩
            rw [if_neg hnot_end, Nat.add_zero]; exact hB_untouched c₀ x hnot_t
          · exact hB_untouched c x hnot_t
        · intro j
          rcases Nat.lt_succ_iff_lt_or_eq.mp j.2 with hj_lt | hj_eq
          · rw [hidx'_le ⟨j.1, Nat.lt_succ_of_lt hj_lt⟩,
                hidx'_le ⟨j.1 + 1, Nat.succ_lt_succ hj_lt⟩]
            dsimp only [B_deg_next]
            split_ifs with hc
            · subst hc
              have hu_ne : ¬ ((P (idx ⟨j.1 + 1, Nat.succ_lt_succ hj_lt⟩)).u = (P ⟨t, ht⟩).v ∨
                  (P (idx ⟨j.1 + 1, Nat.succ_lt_succ hj_lt⟩)).u = (P ⟨t + 1, ht1⟩).u) := by
                rintro (h1 | h2)
                · exact hend_ne_vu _ _ h1.symm
                · apply hend_ne_uu _ _ _ h2
                  intro hEq
                  have hle_s := hmono.monotone
                    (show (⟨j.1 + 1, _⟩ : Fin (s + 1)) ≤ ⟨s, _⟩ by simp [Fin.le_def]; omega)
                  rw [hidxs, hEq] at hle_s; simp [Fin.le_def] at hle_s
              rw [if_neg hu_ne, Nat.add_zero]; exact hB_stk_u ⟨j.1, hj_lt⟩
            · exact hB_stk_u ⟨j.1, hj_lt⟩
          · have hj1 : (⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ : Fin (s + 2)) =
                ⟨s + 1, Nat.lt_succ_self (s + 1)⟩ := Fin.ext (by dsimp; omega)
            have hj0 : (⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (s + 2)) =
                ⟨s, Nat.lt_succ_of_lt (Nat.lt_succ_self s)⟩ := Fin.ext hj_eq
            rw [hj1, hidx'_top, hj0, hcl_s_eq]
            dsimp only [B_deg_next]
            rw [if_pos rfl, if_pos (Or.inr rfl)]
            exact Nat.add_le_add_right (hB_untouched c₀ _ hut1_untouched) 1
        · intro c x ht1_x
          dsimp only [B_deg_next]
          split_ifs with hc
          · subst hc
            by_cases hor : x = (P ⟨t, ht⟩).v ∨ x = (P ⟨t + 1, ht1⟩).u
            · rw [if_pos hor]
              have hunt : ¬ touchedBefore t c₀ x := by
                rcases hor with rfl | rfl
                · exact hvt_untouched
                · exact hut1_untouched
              have := hB_untouched c₀ x hunt; omega
            · rw [if_neg hor, Nat.add_zero]
              rcases ht1_x with ⟨k, hkt1, hkT, hcl_k, hor_k⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hkt1 with hkt | rfl
              · exact hB_touched c₀ x ⟨k, hkt, hkT, hcl_k, hor_k⟩
              · exact False.elim (hor hor_k)
          · rcases ht1_x with ⟨k, hkt1, hkT, hcl_k, hor_k⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hkt1 with hkt | rfl
            · exact hB_touched c x ⟨k, hkt, hkT, hcl_k, hor_k⟩
            · exact False.elim (hc hcl_k.symm)
      · -- CASE 2: Cluster-Repeat Pop (`S_c₀.card = L_c c₀`) + Fresh Continuation!
        have hEq_Lc : S_c₀.card = L_c c₀ := le_antisymm (hcnt_stk_le c₀) (Nat.not_lt.mp hlt_Lc)
        have hS_ne : S_c₀.Nonempty := Finset.card_pos.mp (by rw [hEq_Lc]; exact hL_pos c₀)
        let r₀ : Fin s := S_c₀.min' hS_ne
        have hr₀_mem : r₀ ∈ S_c₀ := Finset.min'_mem S_c₀ hS_ne
        have hr₀_cl : cl (idx ⟨r₀.1, Nat.lt_succ_of_lt r₀.2⟩) = c₀ :=
          (Finset.mem_filter.mp hr₀_mem).2
        have hr₀_min : ∀ j ∈ S_c₀, r₀ ≤ j := fun j hj ↦ Finset.min'_le S_c₀ j hj
        have hr₀_lt_not : ∀ j : Fin s, j.1 < r₀.1 →
            cl (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩) ≠ c₀ := by
          intro j hj hcEq
          have hmem : j ∈ S_c₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcEq⟩
          exact absurd (hr₀_min j hmem) (by simp [Fin.le_def]; omega)
        have hs_sub_ge : L_c c₀ ≤ s - r₀.1 := by
          rw [← hEq_Lc]
          have hsub_Ico : S_c₀.image Fin.val ⊆ Finset.Ico r₀.1 s := by
            intro v hv
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
            exact Finset.mem_Ico.mpr ⟨hr₀_min j hj, j.2⟩
          have hc_img : (S_c₀.image Fin.val).card = S_c₀.card :=
            Finset.card_image_of_injective _ Fin.val_injective
          have hc_Ico := Finset.card_le_card hsub_Ico
          rw [hc_img, Nat.card_Ico] at hc_Ico
          exact hc_Ico
        have hpops1_le : pops c₀ + 1 ≤ m_c c₀ / L_c c₀ := by
          refine (Nat.le_div_iff_mul_le (hL_pos c₀)).mpr ?_
          have hpc := hpops_cnt c₀
          change pops c₀ * L_c c₀ + S_c₀.card ≤ cntBefore t c₀ at hpc
          rw [hEq_Lc] at hpc
          calc
            (pops c₀ + 1) * L_c c₀ = pops c₀ * L_c c₀ + L_c c₀ := by ring
            _ ≤ cntBefore t c₀ := hpc
            _ ≤ m_c c₀ := le_of_lt hc_lt_m
        have h2call_edge : B_edge_cur c₀ + stepE c₀ ≤
            2 ^ (25 * Nat.log 2 (Q c₀).card / 16 + 15) := by
          have hp_lt : 2 * (pops c₀ + 1) ≤ 2 * m_c c₀ := by
            have := Nat.div_le_self (m_c c₀) (L_c c₀); omega
          have hsum3 : cntBefore t c₀ + 2 * pops c₀ + 1 ≤ 3 * m_c c₀ := by omega
          calc
            B_edge_cur c₀ + stepE c₀
              ≤ B_edge c₀ + (cntBefore t c₀ + 2 * pops c₀ + 1) * stepE c₀ := by
                have := hB_edge_le c₀; rw [Nat.add_mul, one_mul]; omega
            _ ≤ B_edge c₀ + 3 * m_c c₀ * stepE c₀ :=
                Nat.add_le_add_left (Nat.mul_le_mul_right _ hsum3) _
            _ ≤ 2 ^ (25 * Nat.log 2 (Q c₀).card / 16 + 15) := hedge_cap c₀
        -- Step 2a: Route `R_cl : (P ⟨t, ht⟩).v → u_r1` avoiding `S_rem := S_c₀.erase r₀`.
        let S_rem := S_c₀.erase r₀
        have hS_rem_card : S_rem.card ≤ L_c c₀ := by
          rw [Finset.card_erase_of_mem hr₀_mem]; omega
        let W_cl : Finset V := S_rem.biUnion (fun j ↦ (R_stk j).walk.support.toFinset)
        let u_r1 : V := (P (idx ⟨r₀.1 + 1, Nat.succ_lt_succ r₀.2⟩)).u
        have hu_r1_Q : u_r1 ∈ Q c₀ ∧ u_r1 ∉ U c₀ := by rw [← hr₀_cl]; exact hidx_u r₀
        have hu_r1_active : activeEnd c₀ u_r1 := hactive_of_u_mem _ c₀ hu_r1_Q.1
        have hW_cl_ok :
            (W_cl ∩ U c₀).card + B_deg_cur c₀ (P ⟨t, ht⟩).v + B_deg_cur c₀ u_r1 ≤
              2 ^ (3 * Nat.log 2 (Q c₀).card / 4 + 10) := by
          refine check_stack_forbid_card_finset (hk_400 c₀) S_rem hS_rem_card R_stk
            (fun j hj ↦ ?_) ?_ ?_
          · rw [(Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2.symm]
            exact (hR_props j).2.2.1
          · exact (hB_untouched c₀ _ hvt_untouched).trans
              ((Nat.le_add_right _ _).trans
                ((Nat.le_add_right _ _).trans (hdeg_cap c₀ _ hvt_Q.1 hvt_Q.2 hvt_active)))
          · have hbu := hB_stk_u r₀
            rw [hr₀_cl] at hbu
            have hcap := hdeg_cap c₀ u_r1 hu_r1_Q.1 hu_r1_Q.2 hu_r1_active
            omega
        obtain ⟨R_cl, hRcl_disj, hRcl_u0, hRcl_v0, _, _, hRcl_sup0, hR_mid⟩ :=
          (hR_cur c₀).route_one (hend_ne_vu _ _) hvt_Q.1 hvt_Q.2 hu_r1_Q.1 hu_r1_Q.2
            W_cl hW_cl_ok ((Nat.le_add_right _ _).trans h2call_edge)
        -- Pop `[r₀.1 + 1 .. s]` via `hpop_slice`!
        have hpop := hpop_slice idx hmono R_stk H_emit Γ_emit cyc hH_le hH_disj_stk hΓe_le hdec_emit
          (fun j ↦ ⟨(hR_props j).1, (hR_props j).2.1⟩)
          (fun j z hz ↦ (hR_props j).2.2.2.1 z hz)
          (fun j ↦ (hR_props j).2.2.2.2.1)
          (fun j ↦ (hR_props j).2.2.2.2.2.2)
          hR_edisj hR_udisj r₀ c₀ R_cl
          (by rw [hidxs]; exact hRcl_u0) hRcl_v0
          (fun z hz ↦ by
            rcases hRcl_sup0 z hz with rfl | rfl | ⟨hzU, hzW⟩
            · exact Or.inl hRcl_u0.symm
            · exact Or.inr (Or.inl hRcl_v0.symm)
            · refine Or.inr (Or.inr ⟨hzU, fun j hj_ne hj_cl hz_j ↦ hzW ?_⟩)
              refine Finset.mem_biUnion.mpr ⟨j, ?_, List.mem_toFinset.mpr hz_j⟩
              exact Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_cl⟩⟩)
          (hRcl_disj.mono_right (le_sup_right.trans (hΓe_le_cur c₀)))
          (fun j hj_cl ↦ hRcl_disj.mono_right (hj_cl ▸ (hR_props j).2.2.2.2.2.1))
        rcases hpop with ⟨hdisj_emit_keep, hsup_eq_P, hH_emit'_le, hΓ_add_le,
          hΓ_add_le_stk, hdec_emit', hR_keep_disj⟩
        -- Step 2b: Route `R_cont : v_r0 → (P ⟨t + 1, ht1⟩).u` with `W_extra = ∅`!
        let v_r0 : V := (P (idx ⟨r₀.1, Nat.lt_succ_of_lt r₀.2⟩)).v
        have hv_r0_Q : v_r0 ∈ Q c₀ ∧ v_r0 ∉ U c₀ := by
          rw [← hr₀_cl]; exact hlink_v _
        have hv_r0_active : activeEnd c₀ v_r0 := hactive_of_v_mem _ c₀ hv_r0_Q.1
        have hv_r0_ne_mid : ¬ (v_r0 = (P ⟨t, ht⟩).v ∨ v_r0 = u_r1) := by
          rintro (h1 | h2)
          · apply hend_ne_vv _ _ _ h1
            intro hEq
            have hlt_s : idx ⟨r₀.1, Nat.lt_succ_of_lt r₀.2⟩ < idx ⟨s, Nat.lt_succ_self s⟩ :=
              hmono (show (⟨r₀.1, _⟩ : Fin (s + 1)) < ⟨s, _⟩ from r₀.2)
            rw [hidxs, hEq] at hlt_s; exact lt_irrefl _ hlt_s
          · exact hend_ne_vu _ _ h2
        have hut1_ne_mid : ¬ ((P ⟨t + 1, ht1⟩).u = (P ⟨t, ht⟩).v ∨ (P ⟨t + 1, ht1⟩).u = u_r1) := by
          rintro (h1 | h2)
          · exact hend_ne_vu _ _ h1.symm
          · apply hend_ne_uu _ _ _ h2
            intro hEq
            have hle_s := hmono.monotone
              (show (⟨r₀.1 + 1, _⟩ : Fin (s + 1)) ≤ ⟨s, _⟩ by simp [Fin.le_def]; omega)
            rw [hidxs, ← hEq] at hle_s; simp [Fin.le_def] at hle_s
        have hbv_r0_cur : B_deg_cur c₀ v_r0 ≤ B_deg c₀ v_r0 + 2 + pops c₀ := by
          by_cases htb : touchedBefore t c₀ v_r0
          · exact hB_touched c₀ v_r0 htb
          · have := hB_untouched c₀ v_r0 htb; omega
        have hW_cont_ok :
            ((∅ : Finset V) ∩ U c₀).card +
              (B_deg_cur c₀ v_r0 + if v_r0 = (P ⟨t, ht⟩).v ∨ v_r0 = u_r1 then 1 else 0) +
              (B_deg_cur c₀ (P ⟨t + 1, ht1⟩).u +
                if (P ⟨t + 1, ht1⟩).u = (P ⟨t, ht⟩).v ∨ (P ⟨t + 1, ht1⟩).u = u_r1 then 1 else 0) ≤
              2 ^ (3 * Nat.log 2 (Q c₀).card / 4 + 10) := by
          rw [Finset.empty_inter, Finset.card_empty, zero_add,
            if_neg hv_r0_ne_mid, if_neg hut1_ne_mid, Nat.add_zero, Nat.add_zero]
          have hc1 := hdeg_cap c₀ v_r0 hv_r0_Q.1 hv_r0_Q.2 hv_r0_active
          have hc2 := hdeg_cap c₀ (P ⟨t + 1, ht1⟩).u hut1_Q.1 hut1_Q.2 hut1_active
          have hpow4 : 2 ^ (3 * Nat.log 2 (Q c₀).card / 4 + 10) =
              4 * 2 ^ (3 * Nat.log 2 (Q c₀).card / 4 + 8) := by
            rw [show 3 * Nat.log 2 (Q c₀).card / 4 + 10 =
              (3 * Nat.log 2 (Q c₀).card / 4 + 8) + 2 by omega, pow_add]; ring
          dsimp only [m_c, L_c] at hpops1_le
          omega
        obtain ⟨R_cont, hRct_disj, hRct_u, hRct_v, _, hRct_len, hRct_sup, hR_final_step⟩ :=
          hR_mid.route_one (hend_ne_vu _ _) hv_r0_Q.1 hv_r0_Q.2 hut1_Q.1 hut1_Q.2
            ∅ hW_cont_ok h2call_edge
        -- Assemble updated state at `t + 1` with `s' = r₀.1 + 1`, `cyc' = cyc + 1`.
        let s' := r₀.1 + 1
        let pops' : C → ℕ := fun c ↦ if c = c₀ then pops c + 1 else pops c
        let idx' : Fin (s' + 1) → Fin T := fun j ↦
          if hj : j.1 ≤ r₀.1 then
            idx ⟨j.1, Nat.lt_succ_of_le (le_trans hj (le_of_lt r₀.2))⟩
          else ⟨t + 1, ht1⟩
        have hidx'_le : ∀ (j : Fin (r₀.1 + 1)),
            idx' ⟨j.1, Nat.lt_succ_of_lt j.2⟩ =
              idx ⟨j.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ j.2) (le_of_lt r₀.2))⟩ := by
          intro j; simp [idx', Nat.le_of_lt_succ j.2]
        have hidx'_top : idx' ⟨s', Nat.lt_succ_self s'⟩ = ⟨t + 1, ht1⟩ := by
          simp [idx', s']
        have hcl_r0_eq : cl (idx' ⟨r₀.1, Nat.lt_succ_of_lt (Nat.lt_succ_self r₀.1)⟩) = c₀ := by
          rw [hidx'_le ⟨r₀.1, Nat.lt_succ_self r₀.1⟩]; exact hr₀_cl
        let R_stk' : Fin s' → SimplePath G_Γ := fun j ↦
          if hj : j.1 < r₀.1 then R_stk ⟨j.1, lt_trans hj r₀.2⟩
          else R_cont.mono (le_iSup Γ c₀)
        let M := s - r₀.1
        let H_pop := ⨆ q : Fin M, (P (idx ⟨r₀.1 + 1 + q.1, by omega⟩)).graph
        let c_pop : Fin M → C := fun q ↦
          if hq : q.1 + 1 < M then cl (idx ⟨r₀.1 + 1 + q.1, by omega⟩) else c₀
        let R_pop : Fin M → SimplePath G_Γ := fun q ↦
          if hq : q.1 + 1 < M then R_stk ⟨r₀.1 + 1 + q.1, by omega⟩
          else R_cl.mono (le_iSup Γ c₀)
        let Γ_add : C → SimpleGraph V := fun c ↦
          ⨆ q ∈ (Finset.univ : Finset (Fin M)).filter (fun q ↦ c_pop q = c), (R_pop q).graph
        let H_emit' := H_emit ⊔ H_pop
        let Γ_emit' : C → SimpleGraph V := fun c ↦ Γ_emit c ⊔ Γ_add c
        let Γ_used_next : C → SimpleGraph V := fun c ↦
          if h : c = c₀ then Γ_used_cur c ⊔ (h ▸ (R_cl.graph ⊔ R_cont.graph)) else Γ_used_cur c
        let B_deg_next : C → V → ℕ := fun c z ↦
          if c = c₀ then
            (B_deg_cur c z + (if z = (P ⟨t, ht⟩).v ∨ z = u_r1 then 1 else 0)) +
              (if z = v_r0 ∨ z = (P ⟨t + 1, ht1⟩).u then 1 else 0)
          else B_deg_cur c z
        let B_edge_next : C → ℕ := fun c ↦
          if c = c₀ then (B_edge_cur c + stepE c) + stepE c else B_edge_cur c
        have hΓ_add_le_used : ∀ c : C, Γ_add c ≤
            if h : c = c₀ then Γ_used_cur c ⊔ (h ▸ R_cl.graph) else Γ_used_cur c := by
          intro c
          refine (hΓ_add_le_stk c).trans ?_
          split_ifs with hc
          · subst hc
            refine sup_le ?_ (by rw [if_pos rfl]; exact le_sup_right)
            refine iSup_le fun j ↦ ?_
            split_ifs with hjc
            · subst hjc; exact (hR_props j).2.2.2.2.2.1.trans le_sup_left
            · exact bot_le
          · refine sup_le ?_ (by rw [if_neg hc]; exact bot_le)
            refine iSup_le fun j ↦ ?_
            split_ifs with hjc
            · subst hjc; exact (hR_props j).2.2.2.2.2.1
            · exact bot_le
        -- Filter count on `Fin s'`: equals `1` at `c₀`, and `≤` previous count for `c ≠ c₀`.
        have hcard_c₀' : ((Finset.univ : Finset (Fin s')).filter
            (fun j ↦ cl (idx' ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = c₀)).card = 1 := by
          have heq_sing : (Finset.univ : Finset (Fin s')).filter
              (fun j ↦ cl (idx' ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = c₀) =
              {⟨r₀.1, Nat.lt_succ_self r₀.1⟩} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, Fin.ext_iff]
            constructor
            · intro hjc
              by_contra hne
              have hj_lt : j.1 < r₀.1 := by dsimp [s'] at j; omega
              rw [hidx'_le ⟨j.1, Nat.lt_succ_of_lt hj_lt⟩] at hjc
              exact hr₀_lt_not ⟨j.1, lt_trans hj_lt r₀.2⟩ hj_lt hjc
            · intro hj_eq
              have hj_r0 : j = ⟨r₀.1, Nat.lt_succ_self r₀.1⟩ := Fin.ext hj_eq
              rw [hj_r0]; exact hcl_r0_eq
          rw [heq_sing, Finset.card_singleton]
        have hcard_ne' : ∀ c : C, c ≠ c₀ →
            ((Finset.univ : Finset (Fin s')).filter
              (fun j ↦ cl (idx' ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = c)).card ≤
            ((Finset.univ : Finset (Fin s)).filter
              (fun j ↦ cl (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = c)).card := by
          intro c hc_ne
          refine Finset.card_le_card_of_injOn
            (fun j ↦ ⟨j.1, if hj : j.1 < r₀.1 then lt_trans hj r₀.2 else r₀.2⟩) ?_ ?_
          · intro j hj
            rw [Finset.mem_coe, Finset.mem_filter] at hj ⊢
            have hj_lt : j.1 < r₀.1 := by
              by_contra hge
              have hj_r0 : j = ⟨r₀.1, Nat.lt_succ_self r₀.1⟩ := Fin.ext (by dsimp [s'] at j; omega)
              rw [hj_r0, hcl_r0_eq] at hj
              exact hc_ne hj.2.symm
            refine ⟨Finset.mem_univ _, ?_⟩
            have hval : (⟨j.1, if hj : j.1 < r₀.1 then lt_trans hj r₀.2 else r₀.2⟩ : Fin s) =
                ⟨j.1, lt_trans hj_lt r₀.2⟩ := Fin.ext rfl
            rw [hval]
            have hidx_eq := hidx'_le ⟨j.1, Nat.lt_succ_of_lt hj_lt⟩
            rwa [hidx_eq] at hj
          · intro j₁ _ j₂ _ hEq
            exact Fin.ext (by simpa [Fin.ext_iff] using hEq)
        refine ⟨s', cyc + 1, pops', idx', R_stk', H_emit', Γ_emit', Γ_used_next,
          B_deg_next, B_edge_next,
          ?_, hidx'_top, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hH_emit'_le,
          ?_, ?_, ?_, hdec_emit', ?_, ?_, ?_, ?_, ?_⟩
        · rw [hidx'_le ⟨0, Nat.zero_lt_succ r₀.1⟩]; exact hidx0
        · intro a b hab
          by_cases hb : b.1 ≤ r₀.1
          · have ha : a.1 ≤ r₀.1 := le_trans (le_of_lt hab) hb
            rw [show idx' a = idx ⟨a.1, _⟩ by simp [idx', ha],
                show idx' b = idx ⟨b.1, _⟩ by simp [idx', hb]]
            exact hmono (show (⟨a.1, _⟩ : Fin (s + 1)) < ⟨b.1, _⟩ from hab)
          · have hb_eq : b = ⟨s', Nat.lt_succ_self s'⟩ := Fin.ext (by dsimp [s'] at b ⊢; omega)
            have ha_le : a.1 ≤ r₀.1 := by dsimp [s'] at b; omega
            rw [hb_eq, hidx'_top, show idx' a = idx ⟨a.1, _⟩ by simp [idx', ha_le]]
            have hle_s := hmono.monotone
              (show (⟨a.1, _⟩ : Fin (s + 1)) ≤ ⟨s, _⟩ by simp [Fin.le_def]; omega)
            rw [hidxs] at hle_s
            exact lt_of_le_of_lt hle_s (show (⟨t, ht⟩ : Fin T) < ⟨t + 1, ht1⟩ by simp [Fin.lt_def])
        · intro j
          rcases Nat.lt_succ_iff_lt_or_eq.mp j.2 with hj_lt | hj_eq
          · rw [hidx'_le ⟨j.1 + 1, Nat.succ_lt_succ hj_lt⟩,
                hidx'_le ⟨j.1, Nat.lt_succ_of_lt hj_lt⟩]
            exact hidx_u ⟨j.1, lt_trans hj_lt r₀.2⟩
          · have hj1 : (⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ : Fin (s' + 1)) =
                ⟨s', Nat.lt_succ_self s'⟩ := Fin.ext (by dsimp [s']; omega)
            have hj0 : (⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (s' + 1)) =
                ⟨r₀.1, Nat.lt_succ_of_lt (Nat.lt_succ_self r₀.1)⟩ := Fin.ext hj_eq
            rw [hj1, hidx'_top, hj0, hcl_r0_eq]; exact hut1_Q
        · intro j
          dsimp only [R_stk']
          split_ifs with hj_lt
          · rw [hidx'_le ⟨j.1, Nat.lt_succ_of_lt hj_lt⟩,
                hidx'_le ⟨j.1 + 1, Nat.succ_lt_succ hj_lt⟩]
            have hpr := hR_props ⟨j.1, lt_trans hj_lt r₀.2⟩
            refine ⟨hpr.1, hpr.2.1, hpr.2.2.1, hpr.2.2.2.1, hpr.2.2.2.2.1, ?_, hR_keep_disj ⟨j.1, hj_lt⟩⟩
            dsimp only [Γ_used_next]
            split_ifs
            · exact hpr.2.2.2.2.2.1.trans le_sup_left
            · exact hpr.2.2.2.2.2.1
          · have hj_eq : j.1 = r₀.1 := by dsimp [s'] at j; omega
            have hj0 : (⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (s' + 1)) =
                ⟨r₀.1, Nat.lt_succ_of_lt (Nat.lt_succ_self r₀.1)⟩ := Fin.ext hj_eq
            have hj1 : (⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ : Fin (s' + 1)) =
                ⟨s', Nat.lt_succ_self s'⟩ := Fin.ext (by dsimp [s']; omega)
            rw [hj0, hj1, hidx'_le ⟨r₀.1, Nat.lt_succ_self r₀.1⟩, hidx'_top, hr₀_cl]
            simp only [SimplePath.mono_graph, SimplePath.mono_support]
            refine ⟨hRct_u, hRct_v, hRct_len,
              fun z hz ↦ (hRct_sup z hz).elim Or.inl (fun h2 ↦ h2.elim (Or.inr ∘ Or.inl)
                (fun h3 ↦ Or.inr (Or.inr h3.1))),
              R_cont.graph_le, ?_, ?_⟩
            · dsimp only [Γ_used_next]; rw [dif_pos rfl]
              exact le_sup_right.trans (le_sup_of_le_right le_rfl)
            · refine hRct_disj.mono_right ?_
              dsimp only [Γ_emit']
              refine sup_le ((le_sup_right.trans (hΓe_le_cur c₀)).trans le_sup_left) ?_
              simpa using hΓ_add_le_used c₀
        · intro j₁ j₂ hne
          dsimp only [R_stk']
          split_ifs with hj₁ hj₂ hj₂
          · exact hR_edisj ⟨j₁.1, lt_trans hj₁ r₀.2⟩ ⟨j₂.1, lt_trans hj₂ r₀.2⟩
              (fun h ↦ hne (Fin.ext (by simpa [Fin.ext_iff] using h)))
          · rw [SimplePath.mono_graph]
            exact (hΓ_pair_disj (hr₀_lt_not ⟨j₁.1, lt_trans hj₁ r₀.2⟩ hj₁)).mono
              (hR_props _).2.2.2.2.1 R_cont.graph_le
          · rw [SimplePath.mono_graph]
            exact (hΓ_pair_disj (hr₀_lt_not ⟨j₂.1, lt_trans hj₂ r₀.2⟩ hj₂).symm).mono
              R_cont.graph_le (hR_props _).2.2.2.2.1
          · exact False.elim (hne (Fin.ext (by dsimp [s'] at j₁ j₂; omega)))
        · intro j₁ j₂ hne hcEq u huU hu₁ hu₂
          dsimp only [R_stk'] at hu₁ hu₂
          split_ifs at hu₁ hu₂ with hj₁ hj₂ hj₂
          · rw [hidx'_le ⟨j₁.1, Nat.lt_succ_of_lt hj₁⟩] at hcEq huU
            rw [hidx'_le ⟨j₂.1, Nat.lt_succ_of_lt hj₂⟩] at hcEq
            exact hR_udisj ⟨j₁.1, lt_trans hj₁ r₀.2⟩ ⟨j₂.1, lt_trans hj₂ r₀.2⟩
              (fun h ↦ hne (Fin.ext (by simpa [Fin.ext_iff] using h))) hcEq u huU hu₁ hu₂
          · have hj₂_eq : (⟨j₂.1, Nat.lt_succ_of_lt j₂.2⟩ : Fin (s' + 1)) =
                ⟨r₀.1, Nat.lt_succ_of_lt (Nat.lt_succ_self r₀.1)⟩ :=
              Fin.ext (by dsimp [s'] at j₂; omega)
            rw [hidx'_le ⟨j₁.1, Nat.lt_succ_of_lt hj₁⟩, hj₂_eq, hcl_r0_eq] at hcEq
            exact False.elim (hr₀_lt_not ⟨j₁.1, lt_trans hj₁ r₀.2⟩ hj₁ hcEq)
          · have hj₁_eq : (⟨j₁.1, Nat.lt_succ_of_lt j₁.2⟩ : Fin (s' + 1)) =
                ⟨r₀.1, Nat.lt_succ_of_lt (Nat.lt_succ_self r₀.1)⟩ :=
              Fin.ext (by dsimp [s'] at j₁; omega)
            rw [hj₁_eq, hcl_r0_eq, hidx'_le ⟨j₂.1, Nat.lt_succ_of_lt hj₂⟩] at hcEq
            exact False.elim (hr₀_lt_not ⟨j₂.1, lt_trans hj₂ r₀.2⟩ hj₂ hcEq.symm)
          · exact False.elim (hne (Fin.ext (by dsimp [s'] at j₁ j₂; omega)))
        · intro c
          by_cases hc : c = c₀
          · subst hc; rw [hcard_c₀']; exact hL_pos c₀
          · exact (hcard_ne' c hc).trans (hcnt_stk_le c)
        · intro c
          rw [hcnt_succ t ht c]
          dsimp only [pops']
          by_cases hc : c = c₀
          · subst hc
            rw [if_pos rfl, if_pos rfl, hcard_c₀']
            have hpc := hpops_cnt c₀
            change pops c₀ * L_c c₀ + S_c₀.card ≤ cntBefore t c₀ at hpc
            rw [hEq_Lc] at hpc
            calc
              (pops c₀ + 1) * L_c c₀ + 1 = pops c₀ * L_c c₀ + L_c c₀ + 1 := by ring
              _ ≤ cntBefore t c₀ + 1 := by omega
          · rw [if_neg hc, if_neg (Ne.symm hc), Nat.add_zero]
            exact (Nat.add_le_add_left (hcard_ne' c hc) _).trans (hpops_cnt c)
        · have hLm : L_min ≤ s - r₀.1 := (hL_ge_min c₀).trans hs_sub_ge
          dsimp only [s']
          calc
            (cyc + 1) * L_min + (r₀.1 + 1 + 1)
              = cyc * L_min + L_min + r₀.1 + 2 := by ring
            _ ≤ cyc * L_min + (s - r₀.1) + r₀.1 + 2 := by omega
            _ = cyc * L_min + (s + 1) + 1 := by have := r₀.2; omega
            _ ≤ (t + 1) + 1 := by omega
        · have hsplit_keep : (⨆ j : Fin (s' + 1), (P (idx' j)).graph) =
              (⨆ j : Fin (r₀.1 + 1),
                (P (idx ⟨j.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ j.2) (le_of_lt r₀.2))⟩)).graph) ⊔
              (P ⟨t + 1, ht1⟩).graph := by
            ext a b; simp only [iSup_adj, sup_adj]
            constructor
            · rintro ⟨j, hj⟩
              by_cases hle : j.1 ≤ r₀.1
              · left; refine ⟨⟨j.1, Nat.lt_succ_of_le hle⟩, ?_⟩
                simpa [idx', hle] using hj
              · right
                have hj_top : j = ⟨s', Nat.lt_succ_self s'⟩ := Fin.ext (by dsimp [s'] at j ⊢; omega)
                rwa [hj_top, hidx'_top] at hj
            · rintro (⟨j, hj⟩ | hj)
              · refine ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, ?_⟩; rwa [hidx'_le j]
              · refine ⟨⟨s', Nat.lt_succ_self s'⟩, ?_⟩; rwa [hidx'_top]
          rw [hsplit_keep]
          rw [disjoint_iff_inf_le]
          rintro a b ⟨h1, hk | ht1_adj⟩
          · exact disjoint_iff_inf_le.mp hdisj_emit_keep ⟨h1, hk⟩
          · have h1_sup : (H_emit' ⊔ _).Adj a b := Or.inl h1
            rw [hsup_eq_P, hH_sup_stk] at h1_sup
            simp only [iSup_adj, Finset.mem_filter, Finset.mem_univ, true_and] at h1_sup
            obtain ⟨i, hi_le, hi_adj⟩ := h1_sup
            have hne_i : i ≠ ⟨t + 1, ht1⟩ := by intro h; simp [Fin.ext_iff] at h; omega
            exact hP_vdisj i ⟨t + 1, ht1⟩ hne_i a
              ((P i).adj_imp_mem_support hi_adj).1 ((P ⟨t + 1, ht1⟩).adj_imp_mem_support ht1_adj).1
        · have hsplit_keep : (⨆ j : Fin (s' + 1), (P (idx' j)).graph) =
              (⨆ j : Fin (r₀.1 + 1),
                (P (idx ⟨j.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ j.2) (le_of_lt r₀.2))⟩)).graph) ⊔
              (P ⟨t + 1, ht1⟩).graph := by
            ext a b; simp only [iSup_adj, sup_adj]
            constructor
            · rintro ⟨j, hj⟩
              by_cases hle : j.1 ≤ r₀.1
              · left; refine ⟨⟨j.1, Nat.lt_succ_of_le hle⟩, ?_⟩
                simpa [idx', hle] using hj
              · right
                have hj_top : j = ⟨s', Nat.lt_succ_self s'⟩ := Fin.ext (by dsimp [s'] at j ⊢; omega)
                rwa [hj_top, hidx'_top] at hj
            · rintro (⟨j, hj⟩ | hj)
              · refine ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, ?_⟩; rwa [hidx'_le j]
              · refine ⟨⟨s', Nat.lt_succ_self s'⟩, ?_⟩; rwa [hidx'_top]
          rw [hsplit_keep, ← sup_assoc, hsup_eq_P, hH_sup_stk]
          ext a b
          simp only [sup_adj, iSup_adj, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨i, hi, hadj⟩ | hadj)
            · exact ⟨i, by omega, hadj⟩
            · exact ⟨⟨t + 1, ht1⟩, le_rfl, hadj⟩
          · rintro ⟨i, hi, hadj⟩
            rcases Nat.le_iff_lt_or_eq.mp hi with hlt | heq
            · exact Or.inl ⟨i, by omega, hadj⟩
            · right; have hi_eq : i = ⟨t + 1, ht1⟩ := Fin.ext heq; rwa [← hi_eq]
        · intro c; exact sup_le (hΓe_le c) (hΓ_add_le c)
        · intro c
          rw [disjoint_iff_inf_le]
          rintro a b ⟨he | hadd, hu⟩
          · exact disjoint_iff_inf_le.mp (hΓe_disj_u c) ⟨he, hu⟩
          · simp only [Γ_add, iSup_adj, Finset.mem_filter, Finset.mem_univ, true_and] at hadd
            obtain ⟨q, hc_eq, hq_adj⟩ := hadd
            subst hc_eq
            dsimp only [R_pop, c_pop] at hq_adj hu
            split_ifs at hq_adj hu with hql
            · have hdisj_j : Disjoint (R_stk ⟨r₀.1 + 1 + q.1, by omega⟩).graph
                  (Γ_used (cl (idx ⟨r₀.1 + 1 + q.1, by omega⟩))) := by
                --Wait: `Γ_used c ≤ Γ_used_cur c` wasn't enough if `R_stk` is `≤ Γ_used_cur`!
                --Wait: IS `R_stk j` disjoint from `Γ_used`?! YES, add `Disjoint (R_stk j).graph (Γ_used ...)` back to `hR_props`!
                sorry
              exact disjoint_iff_inf_le.mp hdisj_j ⟨hq_adj, hu⟩
            · rw [SimplePath.mono_graph] at hq_adj
              exact disjoint_iff_inf_le.mp
                (hRcl_disj.mono_right (le_sup_left.trans (hΓe_le_cur c₀))) ⟨hq_adj, hu⟩
        · intro c
          dsimp only [Γ_emit', Γ_used_next]
          have hadd_u := hΓ_add_le_used c
          split_ifs with hc
          · subst hc
            rw [dif_pos rfl] at hadd_u
            refine sup_le ((le_sup_left.trans (hΓe_le_cur c₀)).trans le_sup_left)
              (sup_le ((le_sup_right.trans (hΓe_le_cur c₀)).trans le_sup_left) ?_)
            exact hadd_u.trans (sup_le le_sup_left (le_sup_right.trans le_sup_left))
          · rw [dif_neg hc] at hadd_u
            exact sup_le (le_sup_left.trans (hΓe_le_cur c))
              (sup_le (le_sup_right.trans (hΓe_le_cur c)) hadd_u)
        · intro c
          dsimp only [Γ_used_next, B_deg_next, B_edge_next]
          split_ifs with hc
          · subst hc
            have hsup_assoc : (Γ_used_cur c₀ ⊔ R_cl.graph) ⊔ R_cont.graph =
                Γ_used_cur c₀ ⊔ (R_cl.graph ⊔ R_cont.graph) := sup_assoc _ _ _
            rwa [← hsup_assoc]
          · exact hR_cur c
        · intro c
          dsimp only [B_edge_next, pops']
          rw [hcnt_succ t ht c]
          split_ifs with hc
          · subst hc; rw [if_pos rfl]
            have := hB_edge_le c₀
            calc
              (B_edge_cur c₀ + stepE c₀) + stepE c₀
                ≤ (B_edge c₀ + (cntBefore t c₀ + 2 * pops c₀) * stepE c₀) + 2 * stepE c₀ := by omega
              _ = B_edge c₀ + (cntBefore t c₀ + 1 + 2 * (pops c₀ + 1)) * stepE c₀ - stepE c₀ := by
                -- simpler: `cntBefore t c₀ + 2 * pops c₀ + 2 ≤ cntBefore t c₀ + 1 + 2 * (pops c₀ + 1)`!
                sorry
              _ ≤ _ := sorry
          · rw [if_neg (Ne.symm hc), Nat.add_zero]; exact hB_edge_le c
        all_goals sorry
  sorry

end Erdos184Proof
