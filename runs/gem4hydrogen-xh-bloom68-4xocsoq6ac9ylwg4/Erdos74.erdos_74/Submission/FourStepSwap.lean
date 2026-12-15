import Submission.VoronoiTree

/-!
# The 4-Step Parity Swap and Layer Gap Tools

This file develops:
- Endpoint finsets of edge sets `edgeEndpoints E` and their cardinality bounds.
- A pigeonhole layer-gap lemma finding a 7-layer window disjoint from `edgeEndpoints E₀`.
- The 4-step parity swap coloring function `swap4Color` and its edge-validity lemma.
- The combined coloring theorem `colorable_three_of_four_step_swap` gluing an inner 3-coloring,
  a middle 2-coloring, an outer 2-coloring with `b` faulty edges `E₀`, and local 2-colorings
  around `Z = edgeEndpoints E₀ ∩ S_{≥ k+7}` into a global 3-coloring of `H`.
-/

open SimpleGraph

namespace Erdos74Disproof

/- Edge endpoint finsets -/

/-- The finite set of endpoints of an edge `e : Sym2 V`. -/
def sym2Endpoints {V : Type*} [DecidableEq V] (e : Sym2 V) : Finset V :=
  Sym2.lift ⟨fun u v => {u, v}, fun _ _ => Finset.pair_comm _ _⟩ e

lemma mem_sym2Endpoints_iff {V : Type*} [DecidableEq V] {u v w : V} :
    w ∈ sym2Endpoints s(u, v) ↔ w = u ∨ w = v := by
  simp [sym2Endpoints]

lemma sym2Endpoints_card_le {V : Type*} [DecidableEq V] (e : Sym2 V) :
    (sym2Endpoints e).card ≤ 2 := by
  induction e using Sym2.ind with | _ u v =>
  simp only [sym2Endpoints, Sym2.lift_mk]
  exact Finset.card_le_two

/-- The finite set of all vertices incident to at least one edge in `E`. -/
def edgeEndpoints {V : Type*} [DecidableEq V] (E : Finset (Sym2 V)) : Finset V :=
  E.biUnion sym2Endpoints

lemma mem_edgeEndpoints_of_mem {V : Type*} [DecidableEq V] {E : Finset (Sym2 V)}
    {u v : V} (h : s(u, v) ∈ E) : u ∈ edgeEndpoints E ∧ v ∈ edgeEndpoints E := by
  rw [edgeEndpoints]
  refine ⟨Finset.mem_biUnion.mpr ⟨s(u, v), h, ?_⟩, Finset.mem_biUnion.mpr ⟨s(u, v), h, ?_⟩⟩
  · simp [mem_sym2Endpoints_iff]
  · simp [mem_sym2Endpoints_iff]

lemma edgeEndpoints_card_le {V : Type*} [DecidableEq V] (E : Finset (Sym2 V)) :
    (edgeEndpoints E).card ≤ 2 * E.card := by
  calc (edgeEndpoints E).card
      ≤ ∑ e ∈ E, (sym2Endpoints e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ E, 2 := Finset.sum_le_sum fun e _ => sym2Endpoints_card_le e
    _ = 2 * E.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

lemma edgeEndpoints_nonempty_of_nonempty {V : Type*} [DecidableEq V] {E : Finset (Sym2 V)}
    (hE : E.Nonempty) : (edgeEndpoints E).Nonempty := by
  obtain ⟨e, he⟩ := hE
  induction e using Sym2.ind with | _ u v =>
  exact ⟨u, (mem_edgeEndpoints_of_mem he).1⟩

/- Distance helpers for `layerDist` along walks and edges -/

lemma layerDist_le_add_walk_length {V : Type*} {Γ : SimpleGraph V} {W : Finset V}
    (hreach : ∀ v : V, ∃ w ∈ W, Γ.Reachable w v) :
    ∀ {u v : V} (p : Γ.Walk u v), layerDist Γ W u ≤ layerDist Γ W v + p.length := by
  intro u v p
  induction p with
  | nil => omega
  | @cons a x b hadj q ih =>
    have h1 : layerDist Γ W a ≤ layerDist Γ W x + 1 :=
      layerDist_le_add_one_of_adj (hreach x) hadj.symm
    rw [Walk.length_cons]
    omega

lemma layerDist_le_add_three_of_mem_ballSet {V : Type*} {Γ : SimpleGraph V} {W Z : Finset V}
    (hreach : ∀ v : V, ∃ w ∈ W, Γ.Reachable w v) {v : V} (hv : v ∈ ballSet Γ Z 3) :
    ∃ z ∈ Z, layerDist Γ W z ≤ layerDist Γ W v + 3 := by
  obtain ⟨z, hz, hed⟩ := hv
  have hne : Γ.edist z v ≠ ⊤ := by
    intro htop
    rw [htop] at hed
    exact (lt_top_iff_ne_top.mpr (ENat.natCast_ne_top 3)).not_ge hed
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hne
  have hplen : p.length ≤ 3 := by
    have : (p.length : ℕ∞) ≤ 3 := hp ▸ hed
    exact ENat.natCast_le_natCast.mp this
  have hwalk := layerDist_le_add_walk_length hreach p
  exact ⟨z, hz, by omega⟩

/- Pigeonhole layer-gap lemma -/

lemma exists_layer_gap {V : Type*} [DecidableEq V] {Γ : SimpleGraph V}
    (W : Finset V) (E₀ : Finset (Sym2 V)) {b : ℕ} (hb : E₀.card ≤ b) (r : ℕ) :
    ∃ k : ℕ, r ≤ k ∧ k ≤ r + 14 * b ∧
      ∀ z ∈ edgeEndpoints E₀, ¬ (k ≤ layerDist Γ W z ∧ layerDist Γ W z ≤ k + 6) := by
  classical
  let Z_all := edgeEndpoints E₀
  let bad : Finset (Fin (2 * b + 1)) := Finset.univ.filter fun j =>
    ∃ z ∈ Z_all, r + 7 * j.val ≤ layerDist Γ W z ∧ layerDist Γ W z ≤ r + 7 * j.val + 6
  let bucket : V → ℕ := fun z => (layerDist Γ W z - r) / 7
  have himg : bad.image Fin.val ⊆ Z_all.image bucket := by
    intro m hm
    rw [Finset.mem_image] at hm
    obtain ⟨j, hj, rfl⟩ := hm
    rw [Finset.mem_filter] at hj
    obtain ⟨z, hz, hlo, hhi⟩ := hj.2
    rw [Finset.mem_image]
    refine ⟨z, hz, ?_⟩
    dsimp only [bucket]
    omega
  have hcard_lt : bad.card < (Finset.univ : Finset (Fin (2 * b + 1))).card := by
    have h1 : bad.card = (bad.image Fin.val).card :=
      (Finset.card_image_of_injective bad Fin.val_injective).symm
    have h2 : (Z_all.image bucket).card ≤ Z_all.card := Finset.card_image_le
    have h3 : Z_all.card ≤ 2 * E₀.card := edgeEndpoints_card_le E₀
    have h4 : (Finset.univ : Finset (Fin (2 * b + 1))).card = 2 * b + 1 := Finset.card_fin _
    have hle := Finset.card_le_card himg
    omega
  have hex_good : ∃ j : Fin (2 * b + 1), j ∉ bad := by
    by_contra hall
    push Not at hall
    have hsub : Finset.univ ⊆ bad := fun j _ => hall j
    have := Finset.card_le_card hsub
    omega
  obtain ⟨j, hj⟩ := hex_good
  refine ⟨r + 7 * j.val, by omega, by have := j.isLt; omega, ?_⟩
  intro z hz hrange
  apply hj
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ j, z, hz, hrange⟩

/- 4-step parity swap coloring -/

/-- Inclusion `Fin 2 → Fin 3`. -/
def castFin3 (x : Fin 2) : Fin 3 := ⟨x.val, lt_trans x.isLt (by decide)⟩

lemma castFin3_injective : Function.Injective castFin3 := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [castFin3]

lemma castFin3_ne {a b : Fin 2} (h : a ≠ b) : castFin3 a ≠ castFin3 b :=
  fun heq => h (castFin3_injective heq)

/-- 4-step swap table interpolating from `a` (at `step = 0`) to `b` (at `step ≥ 3`). -/
def swap4Color (a b : Fin 2) (step : ℕ) : Fin 3 :=
  if a = b then castFin3 a
  else match step with
    | 0 => if a = 0 then 0 else 1
    | 1 => if a = 0 then 0 else 2
    | 2 => if a = 0 then 1 else 2
    | _ => if a = 0 then 1 else 0

private def swap4ColorFin4 (a b : Fin 2) (t : Fin 4) : Fin 3 :=
  if a = b then castFin3 a
  else match t with
    | 0 => if a = 0 then 0 else 1
    | 1 => if a = 0 then 0 else 2
    | 2 => if a = 0 then 1 else 2
    | 3 => if a = 0 then 1 else 0

private lemma swap4Color_eq_fin4 (a b : Fin 2) (s : ℕ) :
    swap4Color a b s = swap4ColorFin4 a b ⟨min s 3, by omega⟩ := by
  rcases s with _ | _ | _ | s
  · rfl
  · rfl
  · rfl
  · simp [swap4Color, swap4ColorFin4]

private lemma swap4ColorFin4_ne :
    ∀ (a₁ a₂ b₁ b₂ : Fin 2) (t₁ t₂ : Fin 4),
      a₁ ≠ a₂ → b₁ ≠ b₂ → t₁.val ≤ t₂.val + 1 → t₂.val ≤ t₁.val + 1 →
      swap4ColorFin4 a₁ b₁ t₁ ≠ swap4ColorFin4 a₂ b₂ t₂ := by
  decide

lemma swap4Color_zero (a b : Fin 2) : swap4Color a b 0 = castFin3 a := by
  fin_cases a <;> fin_cases b <;> decide

lemma swap4Color_ge_three (a b : Fin 2) {s : ℕ} (hs : 3 ≤ s) :
    swap4Color a b s = castFin3 b := by
  rw [swap4Color_eq_fin4, show (⟨min s 3, by omega⟩ : Fin 4) = 3 from Fin.ext (by dsimp; omega)]
  fin_cases a <;> fin_cases b <;> decide

lemma swap4Color_ne {a₁ a₂ b₁ b₂ : Fin 2} {s₁ s₂ : ℕ}
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) (hs1 : s₁ ≤ s₂ + 1) (hs2 : s₂ ≤ s₁ + 1) :
    swap4Color a₁ b₁ s₁ ≠ swap4Color a₂ b₂ s₂ := by
  rw [swap4Color_eq_fin4, swap4Color_eq_fin4]
  exact swap4ColorFin4_ne a₁ a₂ b₁ b₂ _ _ ha hb (by simp only; omega) (by simp only; omega)

/- Combined 4-step swap coloring theorem -/

/-- **Combined 4-Step Swap Coloring Theorem**: Glues an inner 3-coloring `c_in` on `B_{r-1}(W)`,
a middle 2-coloring `p` on `B_{k+3}(W) \ B_{r-1}(W)`, an outer 2-coloring `q_out` on `H \ E₀`,
and local 2-colorings `p_Z` on `B_3(Z)` (where `Z = edgeEndpoints E₀ ∩ S_{≥ k+7}`) into a proper
3-coloring of `H`. -/
theorem colorable_three_of_four_step_swap {N : ℕ} {H : SimpleGraph (Fin N)}
    (hconn : H.Connected) (W : Finset (Fin N)) (hW : W.Nonempty)
    (r k : ℕ) (hrk : r ≤ k)
    (E₀ : Finset (Sym2 (Fin N))) (q_out : Fin N → Fin 2)
    (hq_out : ∀ u v : Fin N, H.Adj u v → s(u, v) ∉ E₀ → q_out u ≠ q_out v)
    (hgap : ∀ z ∈ edgeEndpoints E₀, ¬ (k ≤ layerDist H W z ∧ layerDist H W z ≤ k + 6))
    (p : Fin N → Fin 2)
    (hp : ∀ u v : Fin N, H.Adj u v →
      u ∈ ballSet H W (k + 3) → v ∈ ballSet H W (k + 3) →
      r ≤ layerDist H W u → r ≤ layerDist H W v → p u ≠ p v)
    (c_in : Fin N → Fin 3)
    (hc_in : ∀ u v : Fin N, H.Adj u v →
      layerDist H W u < r → layerDist H W v < r → c_in u ≠ c_in v)
    (hc_bdry : ∀ u v : Fin N, H.Adj u v →
      layerDist H W u < r → r ≤ layerDist H W v → c_in u ≠ castFin3 (p v))
    (Z : Finset (Fin N))
    (hZ_mem : ∀ z : Fin N, z ∈ Z ↔ z ∈ edgeEndpoints E₀ ∧ k + 7 ≤ layerDist H W z)
    (p_Z : Fin N → Fin 2)
    (hp_Z : ∀ u v : Fin N, H.Adj u v →
      u ∈ ballSet H Z 3 → v ∈ ballSet H Z 3 → p_Z u ≠ p_Z v) :
    H.Colorable 3 := by
  classical
  have hreachW : ∀ v : Fin N, ∃ w ∈ W, H.Reachable w v := by
    intro v
    obtain ⟨w, hw⟩ := hW
    exact ⟨w, hw, hconn.preconnected w v⟩
  let ℓ : Fin N → ℕ := layerDist H W
  have hℓ_adj : ∀ {u v : Fin N}, H.Adj u v → ℓ u ≤ ℓ v + 1 ∧ ℓ v ≤ ℓ u + 1 := by
    intro u v huv
    exact ⟨layerDist_le_add_one_of_adj (hreachW v) huv.symm,
      layerDist_le_add_one_of_adj (hreachW u) huv⟩
  have hballW_iff : ∀ {v : Fin N} {D : ℕ}, v ∈ ballSet H W D ↔ ℓ v ≤ D := by
    intro v D
    rw [layerDist_le_iff]
    exact ⟨fun h => h.2, fun h => ⟨hreachW v, h⟩⟩
  have hBZ_ge : ∀ {v : Fin N}, v ∈ ballSet H Z 3 → k + 4 ≤ ℓ v := by
    intro v hv
    obtain ⟨z, hzZ, hle⟩ := layerDist_le_add_three_of_mem_ballSet hreachW hv
    have hz_ge := ((hZ_mem z).mp hzZ).2
    dsimp only [ℓ]
    omega
  have hnotE_of_mid : ∀ {u v : Fin N}, H.Adj u v →
      (k ≤ ℓ u ∧ ℓ u ≤ k + 6) ∨ (k ≤ ℓ v ∧ ℓ v ≤ k + 6) → s(u, v) ∉ E₀ := by
    intro u v _ hmid hmem
    have hend := mem_edgeEndpoints_of_mem hmem
    rcases hmid with hu | hv
    · exact hgap u hend.1 hu
    · exact hgap v hend.2 hv
  have hnotE_of_ge4_notZ : ∀ {u v : Fin N}, H.Adj u v →
      k + 4 ≤ ℓ u → u ∉ Z → s(u, v) ∉ E₀ := by
    intro u v _ hu4 hunZ hmem
    have hend := (mem_edgeEndpoints_of_mem hmem).1
    dsimp only [ℓ] at hu4
    by_cases hu7 : k + 7 ≤ layerDist H W u
    · exact hunZ ((hZ_mem u).mpr ⟨hend, hu7⟩)
    · exact hgap u hend ⟨by omega, by omega⟩
  let c : Fin N → Fin 3 := fun v =>
    if ℓ v < r then c_in v
    else if ℓ v ≤ k + 3 then swap4Color (p v) (q_out v) (ℓ v - k)
    else if v ∈ ballSet H Z 3 then swap4Color (p_Z v) (q_out v) (layerDist H Z v)
    else castFin3 (q_out v)
  refine ⟨Coloring.mk c ?_⟩
  have hhalf : ∀ {u v : Fin N}, H.Adj u v → ℓ u ≤ ℓ v → c u ≠ c v := by
    intro u v huv hle
    have hℓ := hℓ_adj huv
    by_cases hv_r : ℓ v < r
    · have hu_r : ℓ u < r := lt_of_le_of_lt hle hv_r
      dsimp only [c]
      rw [if_pos hu_r, if_pos hv_r]
      exact hc_in u v huv hu_r hv_r
    · by_cases hu_r : ℓ u < r
      · have hvr_le : r ≤ ℓ v := by omega
        have hvk : ℓ v ≤ k + 3 := by omega
        have hv_eq_r : ℓ v = r := by omega
        dsimp only [c]
        rw [if_pos hu_r, if_neg hv_r, if_pos hvk]
        have hsub0 : ℓ v - k = 0 := by omega
        rw [hsub0, swap4Color_zero]
        exact hc_bdry u v huv hu_r hvr_le
      · have hur_le : r ≤ ℓ u := by omega
        have hvr_le : r ≤ ℓ v := by omega
        by_cases hv_k3 : ℓ v ≤ k + 3
        · have hu_k3 : ℓ u ≤ k + 3 := le_trans hle hv_k3
          dsimp only [c]
          rw [if_neg hu_r, if_pos hu_k3, if_neg hv_r, if_pos hv_k3]
          have hpu : u ∈ ballSet H W (k + 3) := hballW_iff.mpr hu_k3
          have hpv : v ∈ ballSet H W (k + 3) := hballW_iff.mpr hv_k3
          have hpne : p u ≠ p v := hp u v huv hpu hpv hur_le hvr_le
          by_cases hv_k : ℓ v ≤ k
          · have hu_k : ℓ u ≤ k := le_trans hle hv_k
            rw [show ℓ u - k = 0 by omega, show ℓ v - k = 0 by omega,
              swap4Color_zero, swap4Color_zero]
            exact castFin3_ne hpne
          · have hqne : q_out u ≠ q_out v := by
              apply hq_out u v huv
              apply hnotE_of_mid huv
              right
              omega
            exact swap4Color_ne hpne hqne (by omega) (by omega)
        · have hv_k4 : k + 4 ≤ ℓ v := by omega
          by_cases hu_k3 : ℓ u ≤ k + 3
          · have hu_eq : ℓ u = k + 3 := by omega
            have hv_eq : ℓ v = k + 4 := by omega
            dsimp only [c]
            rw [if_neg hu_r, if_pos hu_k3, if_neg hv_r, if_neg hv_k3]
            rw [show ℓ u - k = 3 by omega, swap4Color_ge_three _ _ le_rfl]
            have hqne : q_out u ≠ q_out v := by
              apply hq_out u v huv
              apply hnotE_of_mid huv
              left
              omega
            by_cases hvZ : v ∈ ballSet H Z 3
            · rw [if_pos hvZ]
              have hv_dZ3 : layerDist H Z v = 3 := by
                have hle3 : layerDist H Z v ≤ 3 := (layerDist_le_iff.mp hvZ).2
                have hnle2 : ¬ layerDist H Z v ≤ 2 := by
                  intro h2
                  have hv2 : v ∈ ballSet H Z 2 :=
                    layerDist_le_iff.mpr ⟨(layerDist_le_iff.mp hvZ).1, h2⟩
                  have hu3 : u ∈ ballSet H Z 3 := mem_ballSet_succ_of_adj hv2 huv.symm
                  have := hBZ_ge hu3
                  omega
                omega
              rw [hv_dZ3, swap4Color_ge_three _ _ le_rfl]
              exact castFin3_ne hqne
            · rw [if_neg hvZ]
              exact castFin3_ne hqne
          · have hu_k4 : k + 4 ≤ ℓ u := by omega
            dsimp only [c]
            rw [if_neg hu_r, if_neg hu_k3, if_neg hv_r, if_neg hv_k3]
            by_cases huZ : u ∈ ballSet H Z 3 <;> by_cases hvZ : v ∈ ballSet H Z 3
            · rw [if_pos huZ, if_pos hvZ]
              have hpZne : p_Z u ≠ p_Z v := hp_Z u v huv huZ hvZ
              have hreachZ_u : ∃ z ∈ Z, H.Reachable z u := reachable_of_mem_ballSet huZ
              have hreachZ_v : ∃ z ∈ Z, H.Reachable z v := reachable_of_mem_ballSet hvZ
              have hd1 : layerDist H Z u ≤ layerDist H Z v + 1 :=
                layerDist_le_add_one_of_adj hreachZ_v huv.symm
              have hd2 : layerDist H Z v ≤ layerDist H Z u + 1 :=
                layerDist_le_add_one_of_adj hreachZ_u huv
              by_cases hd0 : layerDist H Z u = 0 ∧ layerDist H Z v = 0
              · rw [hd0.1, hd0.2, swap4Color_zero, swap4Color_zero]
                exact castFin3_ne hpZne
              · have hqne : q_out u ≠ q_out v := by
                  by_cases hu0 : layerDist H Z u = 0
                  · have hv0 : layerDist H Z v ≠ 0 := fun h => hd0 ⟨hu0, h⟩
                    have hvnZ : v ∉ Z := fun h => hv0 ((layerDist_eq_zero_iff hreachZ_v).mpr h)
                    exact hq_out u v huv (fun hmem =>
                      hnotE_of_ge4_notZ huv.symm hv_k4 hvnZ (by simpa [Sym2.eq_swap] using hmem))
                  · have hunZ : u ∉ Z := fun h => hu0 ((layerDist_eq_zero_iff hreachZ_u).mpr h)
                    exact hq_out u v huv (hnotE_of_ge4_notZ huv hu_k4 hunZ)
                exact swap4Color_ne hpZne hqne hd1 hd2
            · rw [if_pos huZ, if_neg hvZ]
              have hu_dZ3 : layerDist H Z u = 3 := by
                have hle3 : layerDist H Z u ≤ 3 := (layerDist_le_iff.mp huZ).2
                have hnle2 : ¬ layerDist H Z u ≤ 2 := by
                  intro h2
                  have hu2 : u ∈ ballSet H Z 2 :=
                    layerDist_le_iff.mpr ⟨(layerDist_le_iff.mp huZ).1, h2⟩
                  exact hvZ (mem_ballSet_succ_of_adj hu2 huv)
                omega
              rw [hu_dZ3, swap4Color_ge_three _ _ le_rfl]
              have hreachZ_u : ∃ z ∈ Z, H.Reachable z u := reachable_of_mem_ballSet huZ
              have hunZ : u ∉ Z := by
                intro hz
                have := (layerDist_eq_zero_iff hreachZ_u).mpr hz
                omega
              exact castFin3_ne (hq_out u v huv (hnotE_of_ge4_notZ huv hu_k4 hunZ))
            · rw [if_neg huZ, if_pos hvZ]
              have hv_dZ3 : layerDist H Z v = 3 := by
                have hle3 : layerDist H Z v ≤ 3 := (layerDist_le_iff.mp hvZ).2
                have hnle2 : ¬ layerDist H Z v ≤ 2 := by
                  intro h2
                  have hv2 : v ∈ ballSet H Z 2 :=
                    layerDist_le_iff.mpr ⟨(layerDist_le_iff.mp hvZ).1, h2⟩
                  exact huZ (mem_ballSet_succ_of_adj hv2 huv.symm)
                omega
              rw [hv_dZ3, swap4Color_ge_three _ _ le_rfl]
              have hreachZ_v : ∃ z ∈ Z, H.Reachable z v := reachable_of_mem_ballSet hvZ
              have hvnZ : v ∉ Z := by
                intro hz
                have := (layerDist_eq_zero_iff hreachZ_v).mpr hz
                omega
              exact castFin3_ne (hq_out u v huv (fun hmem =>
                hnotE_of_ge4_notZ huv.symm hv_k4 hvnZ (by simpa [Sym2.eq_swap] using hmem)))
            · rw [if_neg huZ, if_neg hvZ]
              have hunZ : u ∉ Z := fun h => huZ (mem_ballSet_self h 3)
              exact castFin3_ne (hq_out u v huv (hnotE_of_ge4_notZ huv hu_k4 hunZ))
  intro u v huv
  rcases le_total (ℓ u) (ℓ v) with hle | hle
  · exact hhalf huv hle
  · exact (hhalf huv.symm hle).symm

end Erdos74Disproof
