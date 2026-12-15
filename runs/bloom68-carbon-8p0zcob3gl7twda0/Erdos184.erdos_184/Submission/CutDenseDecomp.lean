/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.ReservoirRouting
import Submission.LovaszPaths

/-!
# Linear Cycle-and-Edge Decomposition of Cut-Dense Graphs

This module combines:
1. **`exists_cutDense_slice_and_reservoirs`** (`ReservoirRouting.lean`): partitions any cut-dense
   graph `G` on `n` vertices (`400 ≤ Nat.log 2 n`) into `Γ₁ ⊔ Γ₂ ⊔ G_main = G` where every subgraph
   of `Γ₁ ⊔ Γ₂` decomposes into `≤ 2000000 * n` cycles and single edges, and disjoint reservoirs
   `U₁, U₂` (`(U₁ ∪ U₂).card ≤ 3 * n / 2 ^ (k / 16)`) satisfy `IsReservoirRouter Γ₁ U₁` and
   `IsReservoirRouter Γ₂ U₂`.
2. **`exists_sparse_path_edge_decomp`** and **`erdos_gallai_nlogn`** (`LovaszPaths.lean`):
   decomposes `G_main[V \ U₁]` and `G_main[U₁, V \ (U₁ ∪ U₂)]` into `≤ n` paths of endpoint
   multiplicity `≤ √(2n) + 1` plus `≤ 2n` single edges, routes the two path families into cycles
   inside `Γ₁` (via `U₁`) and `Γ₂` (via `U₂`) with zero collision (`Disjoint Γ₁ Γ₂`), and decomposes
   the residual subgraph on `U₁ ∪ U₂` via `erdos_gallai_nlogn` into `≤ n` pieces.

For `Nat.log 2 n < 400`, `erdos_gallai_nlogn` directly gives `≤ 802 * n` pieces. Thus every
cut-dense graph `G` (for all `n ≥ 0`) decomposes into at most `2001000 * |V|` cycles and edges.
-/

open SimpleGraph

namespace Erdos184Proof

/-- Constant bounding the cycle-and-edge decomposition of any cut-dense graph. -/
def cutDenseDecompConst : ℕ := 2001000

private lemma walk_not_nil_of_ne {V : Type*} {H : SimpleGraph V}
    {a b : V} (hne : a ≠ b) (w : H.Walk a b) : ¬ w.Nil := by
  cases w with
  | nil => exact False.elim (hne rfl)
  | cons _ _ => rintro ⟨⟩

private lemma walk_exists_adj_of_mem_support {V : Type*} {H : SimpleGraph V}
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

private lemma sqrt_two_mul_add_one_le_pow {n : ℕ} (hk : 400 ≤ Nat.log 2 n) :
    Nat.sqrt (2 * n) + 1 ≤ 2 ^ (3 * Nat.log 2 n / 4) := by
  set k := Nat.log 2 n
  have hn_lt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2n_lt : 2 * n < 2 ^ (k + 2) := by
    calc
      2 * n < 2 * 2 ^ (k + 1) := Nat.mul_lt_mul_of_pos_left hn_lt (by norm_num)
      _ = 2 ^ (k + 2) := by rw [← pow_succ', show k + 1 + 1 = k + 2 by omega]
  let e := 3 * k / 4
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
  dsimp only [e] at hsqrt_lt
  omega

open scoped Classical in
/-- Any subgraph `H` edge-disjoint from `Γ` whose edges avoid `U` decomposes together with some
`Γ_used ≤ Γ` into at most `3 * |V|` cycles and single edges. -/
private lemma route_subgraph_avoiding_reservoir {V : Type*} [Fintype V]
    {H Γ : SimpleGraph V} {U : Finset V}
    (hR : IsReservoirRouter Γ U)
    (hk : 400 ≤ Nat.log 2 (Fintype.card V))
    (hdisj : Disjoint H Γ)
    (havoid : ∀ x y : V, H.Adj x y → x ∉ U ∧ y ∉ U) :
    ∃ Γ_used : SimpleGraph V,
      Γ_used ≤ Γ ∧
      HasCycleEdgeDecomp (H ⊔ Γ_used) (3 * Fintype.card V) := by
  set n := Fintype.card V
  set k := Nat.log 2 n
  obtain ⟨t, P, G_ex, ht_le, hP_disj, hdisj_ex, hsup_ex, hdec_ex, hmult_sqrt⟩ :=
    exists_sparse_path_edge_decomp H
  have hn_lt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have ht_pow : t ≤ 2 ^ (3 * k / 2) := by
    have h1 : t ≤ 2 ^ (k + 1) := ht_le.trans (le_of_lt hn_lt)
    exact h1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hP_Γ : ∀ i : Fin t, Disjoint (P i).graph Γ :=
    fun i ↦ hdisj.mono_left (P i).graph_le
  have hP_U : ∀ i : Fin t, ∀ z ∈ (P i).walk.support, z ∉ U := by
    intro i z hz
    obtain ⟨y, hy⟩ := walk_exists_adj_of_mem_support (P i).walk
      (walk_not_nil_of_ne (P i).ne_endpoints (P i).walk) hz
    exact (havoid z y hy).1
  have hsqrt_pow := sqrt_two_mul_add_one_le_pow hk
  have hmult : ∀ v : V,
      ((Finset.univ : Finset (Fin t)).filter (fun i ↦ v = (P i).u ∨ v = (P i).v)).card ≤
      2 ^ (3 * k / 4) :=
    fun v ↦ (hmult_sqrt v).trans hsqrt_pow
  obtain ⟨Γ_used, hΓ_used_le, hdec_routed⟩ :=
    route_paths_to_cycles hR hk ht_pow P hP_disj hP_Γ hP_U hmult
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
  refine ⟨Γ_used, hΓ_used_le, ?_⟩
  rw [← hsup_eq]
  exact (hdec_routed.sup_disjoint hdisj_used_ex hdec_ex).mono (by omega)

open scoped Classical in
/-- Any graph `G₃` supported on `U₁₂` with `U₁₂.card ≤ 3 * n / 2 ^ (k / 16)` (`400 ≤ k`) decomposes
into at most `n` cycles and single edges via `erdos_gallai_nlogn`. -/
private lemma small_reservoir_subgraph_decomp {V : Type*} [Fintype V]
    (G₃ : SimpleGraph V) (U₁₂ : Finset V)
    (hk : 400 ≤ Nat.log 2 (Fintype.card V))
    (hsupp : ∀ x y : V, G₃.Adj x y → x ∈ U₁₂ ∧ y ∈ U₁₂)
    (hcard : U₁₂.card ≤ 3 * Fintype.card V / 2 ^ (Nat.log 2 (Fintype.card V) / 16)) :
    HasCycleEdgeDecomp G₃ (Fintype.card V) := by
  set n := Fintype.card V
  set k := Nat.log 2 n
  let emb : ↥U₁₂ ↪ V := Function.Embedding.subtype (· ∈ U₁₂)
  let H₃ : SimpleGraph ↥U₁₂ := G₃.comap emb
  have hmap_eq : H₃.map emb = G₃ := by
    ext x y
    rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨a, b, hab, rfl, rfl⟩
      exact hab
    · intro hxy
      obtain ⟨hx, hy⟩ := hsupp x y hxy
      exact ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy, rfl, rfl⟩
  have hdec_H₃ : HasCycleEdgeDecomp G₃
      (2 * Fintype.card ↥U₁₂ * (Nat.log 2 (Fintype.card ↥U₁₂) + 2)) := by
    rw [← hmap_eq]
    exact (erdos_gallai_nlogn H₃).map_emb emb
  refine hdec_H₃.mono ?_
  set m := Fintype.card ↥U₁₂
  have hm_eq : m = U₁₂.card := Fintype.card_coe U₁₂
  have hm_le_n : m ≤ n := by
    rw [hm_eq]
    simpa [n] using Finset.card_le_univ U₁₂
  have hlog_le : Nat.log 2 m ≤ k := Nat.log_mono_right hm_le_n
  let u := k / 16
  have hu_ge : 25 ≤ u := by dsimp [u]; omega
  have h6k_le : 6 * (k + 2) ≤ 2 ^ u := by
    have hlt : u - 8 < 2 ^ (u - 8) := Nat.lt_two_pow_self
    have hpow_split : 2 ^ u = 256 * 2 ^ (u - 8) := by
      rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_add]
      congr 1
      omega
    have hk_ub : k ≤ 16 * u + 15 := by dsimp [u]; omega
    omega
  let q := 3 * n / 2 ^ u
  have hm_le_q : m ≤ q := by rw [hm_eq]; exact hcard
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

open scoped Classical in
/-- **Linear Cycle-and-Edge Decomposition of Cut-Dense Graphs (`cutDense_cycle_edge_decomp`)**:
Every graph `G` on `V` satisfying the cut-density hypothesis
  `∀ X : Finset V, 2 * X.card ≤ |V| → X.card * (|V| - X.card) ≤ 2 ^ (Nat.log 2 |V| / 32) * cutEdgeCount G X`
decomposes into at most `2001000 * Fintype.card V` edge-disjoint cycles and single edges. -/
theorem cutDense_cycle_edge_decomp {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcut : ∀ X : Finset V, 2 * X.card ≤ Fintype.card V →
      X.card * (Fintype.card V - X.card) ≤
        2 ^ (Nat.log 2 (Fintype.card V) / 32) * cutEdgeCount G X) :
    HasCycleEdgeDecomp G (cutDenseDecompConst * Fintype.card V) := by
  set n := Fintype.card V
  set k := Nat.log 2 n
  by_cases hk : 400 ≤ k
  · obtain ⟨Γ₁, Γ₂, G_main, U₁, U₂, hdisj_Γ, hdisj_main, hsup_G, hdisj_U,
        hU12_card, _, _, hslice_decomp, hR₁, _, _, hR₂⟩ :=
      exists_cutDense_slice_and_reservoirs G hk hcut
    -- Partition `G_main` into `G₁` (outside `U₁`), `G₂` (`U₁` to `V \ (U₁ ∪ U₂)`), and `G₃` (inside `U₁ ∪ U₂`).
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
    -- Route `G₁` in `(Γ₁, U₁)` and `G₂` in `(Γ₂, U₂)`.
    obtain ⟨Γ_used₁, hused₁_le, hdec₁⟩ :=
      route_subgraph_avoiding_reservoir hR₁ hk
        (hΓ₁_disj_main.symm.mono_left hG₁_le)
        (fun _ _ h ↦ ⟨h.2.1, h.2.2⟩)
    obtain ⟨Γ_used₂, hused₂_le, hdec₂⟩ :=
      route_subgraph_avoiding_reservoir hR₂ hk
        (hΓ₂_disj_main.symm.mono_left hG₂_le)
        (fun x y h ↦ by
          rcases h.2 with ⟨hxU₁, _, hyU₂⟩ | ⟨hyU₁, _, hxU₂⟩
          · exact ⟨Finset.disjoint_left.mp hdisj_U hxU₁, hyU₂⟩
          · exact ⟨hxU₂, Finset.disjoint_left.mp hdisj_U hyU₁⟩)
    -- Decompose `G₃` on `U₁ ∪ U₂` via `erdos_gallai_nlogn`.
    have hdec₃ : HasCycleEdgeDecomp G₃ n :=
      small_reservoir_subgraph_decomp G₃ (U₁ ∪ U₂) hk
        (fun x y h ↦ by
          rcases h.2 with ⟨hxU₁, hyU⟩ | ⟨hyU₁, hxU⟩
          · exact ⟨Finset.mem_union_left U₂ hxU₁, hyU⟩
          · exact ⟨hxU, Finset.mem_union_left U₂ hyU₁⟩)
        hU12_card
    -- Decompose the unused reservoir slice `Γ_rem ≤ Γ₁ ⊔ Γ₂`.
    let Γ_rem : SimpleGraph V := (Γ₁ ⊔ Γ₂) \ (Γ_used₁ ⊔ Γ_used₂)
    have hdec_rem : HasCycleEdgeDecomp Γ_rem (2000000 * n) :=
      hslice_decomp Γ_rem sdiff_le
    -- Pairwise disjointness of `G₁, G₂, G₃`.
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
    -- Combine the four pairwise edge-disjoint decompositions!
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
    have hdisj_123_rem : Disjoint (((G₁ ⊔ Γ_used₁) ⊔ (G₂ ⊔ Γ_used₂)) ⊔ G₃) Γ_rem := by
      rw [disjoint_iff_inf_le]
      intro x y ⟨h123, hrem⟩
      rw [sdiff_adj] at hrem
      rcases h123 with ((h1a | h1b) | (h2a | h2b)) | h3
      · exact disjoint_iff_inf_le.mp hdisj_main ⟨hrem.1, hG₁_le h1a⟩
      · exact hrem.2 (Or.inl h1b)
      · exact disjoint_iff_inf_le.mp hdisj_main ⟨hrem.1, hG₂_le h2a⟩
      · exact hrem.2 (Or.inr h2b)
      · exact disjoint_iff_inf_le.mp hdisj_main ⟨hrem.1, hG₃_le h3⟩
    have hused_le_slice : Γ_used₁ ⊔ Γ_used₂ ≤ Γ₁ ⊔ Γ₂ :=
      sup_le_sup hused₁_le hused₂_le
    have htotal_eq : (((G₁ ⊔ Γ_used₁) ⊔ (G₂ ⊔ Γ_used₂)) ⊔ G₃) ⊔ Γ_rem = G := by
      calc
        (((G₁ ⊔ Γ_used₁) ⊔ (G₂ ⊔ Γ_used₂)) ⊔ G₃) ⊔ Γ_rem
          = (Γ_rem ⊔ (Γ_used₁ ⊔ Γ_used₂)) ⊔ (G₁ ⊔ G₂ ⊔ G₃) := by ac_rfl
        _ = (Γ₁ ⊔ Γ₂) ⊔ G_main := by
          rw [sdiff_sup_cancel hused_le_slice, hsup_main]
        _ = G := hsup_G
    have hdec_all :=
      (((hdec₁.sup_disjoint hdisj_12 hdec₂).sup_disjoint hdisj_12_3 hdec₃).sup_disjoint
        hdisj_123_rem hdec_rem)
    rw [htotal_eq] at hdec_all
    exact hdec_all.mono (by dsimp [cutDenseDecompConst]; omega)
  · -- Small-order regime `Nat.log 2 n < 400`: `erdos_gallai_nlogn` gives `≤ 802 * n` pieces.
    push Not at hk
    refine (erdos_gallai_nlogn G).mono ?_
    dsimp [cutDenseDecompConst]
    have h2 : k + 2 ≤ 401 := by omega
    calc
      2 * n * (k + 2) ≤ 2 * n * 401 := Nat.mul_le_mul_left (2 * n) h2
      _ = 802 * n := by ring
      _ ≤ 2001000 * n := Nat.mul_le_mul_right n (by norm_num)

end Erdos184Proof
