import FormalConjecturesUtil

/-!
# Basic Extremal Graph Theory Utilities for Erdős Problem 571

This file provides foundational extremal-number lemmas for `Erdos571`:
- monotonicity of `extremalNumber` for graphs without isolated vertices,
- `Asymptotics.IsTheta` wrapper for upper and lower power bounds,
- Bertrand prime-scale lower-bound extension,
- the base case `α = 1` via `K₁,₂`,
- the Kővári–Sós–Turán upper bound via Zarankiewicz numbers,
- the deterministic strong-induction bipartite almost-regularization reduction.
-/

open Filter SimpleGraph
open Finset

namespace Erdos571

/-- Monotonicity of `extremalNumber` for graphs without isolated vertices. -/
theorem extremalNumber_mono_of_no_isolated {W : Type*} (H : SimpleGraph W)
    (h_no_iso : ∀ w : W, ∃ w', H.Adj w w') {m n : ℕ} (hmn : m ≤ n) :
    extremalNumber m H ≤ extremalNumber n H := by
  classical
  rw [← Fintype.card_fin m, extremalNumber_le_iff]
  intro G _ hG_free
  let e : Fin m ↪ Fin n := Fin.castLEEmb hmn
  let G' : SimpleGraph (Fin n) := G.map e
  have hG'_free : H.Free G' := by
    intro ⟨f⟩
    have h_in_range : ∀ w : W, ∃ u : Fin m, e u = f w := by
      intro w
      obtain ⟨w', hw'⟩ := h_no_iso w
      have hadj : G'.Adj (f w) (f w') := f.toHom.map_adj hw'
      rw [SimpleGraph.map_adj] at hadj
      obtain ⟨u, _, _, hu, _⟩ := hadj
      exact ⟨u, hu⟩
    let g : W → Fin m := fun w ↦ (h_in_range w).choose
    have hg : ∀ w : W, e (g w) = f w := fun w ↦ (h_in_range w).choose_spec
    have hg_hom : ∀ {w₁ w₂ : W}, H.Adj w₁ w₂ → G.Adj (g w₁) (g w₂) := by
      intro w₁ w₂ hadj
      have hadj' : G'.Adj (f w₁) (f w₂) := f.toHom.map_adj hadj
      rw [← hg w₁, ← hg w₂, SimpleGraph.map_adj_apply] at hadj'
      exact hadj'
    have hg_inj : Function.Injective g := by
      intro w₁ w₂ h_eq
      apply f.injective
      simp only [Copy.toHom_apply, ← hg w₁, ← hg w₂, h_eq]
    exact hG_free ⟨⟨⟨g, hg_hom⟩, hg_inj⟩⟩
  have hcard : #G.edgeFinset = #G'.edgeFinset := by
    convert (G.card_edgeFinset_map e).symm
  have hle : #G'.edgeFinset ≤ extremalNumber (Fintype.card (Fin n)) H :=
    card_edgeFinset_le_extremalNumber hG'_free
  rw [Fintype.card_fin] at hle
  exact hcard.trans_le hle

/-- `Asymptotics.IsTheta` wrapper for `extremalNumber` given eventual upper and lower bounds. -/
theorem isTheta_extremalNumber_of_bounds {W : Type*} (H : SimpleGraph W)
    (α c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (N₀ : ℕ)
    (h_lo : ∀ n ≥ N₀, c₁ * (n : ℝ) ^ α ≤ (extremalNumber n H : ℝ))
    (h_hi : ∀ n ≥ N₀, (extremalNumber n H : ℝ) ≤ c₂ * (n : ℝ) ^ α) :
    Asymptotics.IsTheta Filter.atTop
      (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ) ^ α) := by
  have _ := hc₂
  refine ⟨Asymptotics.IsBigO.of_bound c₂ ?_, Asymptotics.IsBigO.of_bound c₁⁻¹ ?_⟩
  · rw [Filter.eventually_atTop]
    refine ⟨N₀, fun n hn ↦ ?_⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) α)]
    exact h_hi n hn
  · rw [Filter.eventually_atTop]
    refine ⟨N₀, fun n hn ↦ ?_⟩
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) α),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact (le_inv_mul_iff₀ hc₁).mpr (h_lo n hn)

/-- Bertrand prime-scale lower-bound extension for `extremalNumber`. -/
theorem extremalNumber_lower_of_prime_scale {W : Type*} (H : SimpleGraph W)
    (h_no_iso : ∀ w : W, ∃ w', H.Adj w w')
    (a : ℕ) (ha : 1 ≤ a) (α : ℝ) (hα : 0 ≤ α) (c : ℝ) (hc : 0 < c) (P₀ : ℕ)
    (h_prime : ∀ p : ℕ, Nat.Prime p → P₀ ≤ p →
      c * (p : ℝ) ^ α ≤ (extremalNumber (a * p) H : ℝ)) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      c' * (n : ℝ) ^ α ≤ (extremalNumber n H : ℝ) := by
  have ha_pos : (0 : ℝ) < 2 * (a : ℝ) := by positivity
  have hrpow_pos : (0 : ℝ) < (2 * (a : ℝ)) ^ α := Real.rpow_pos_of_pos ha_pos α
  refine ⟨c / (2 * (a : ℝ)) ^ α, div_pos hc hrpow_pos, 2 * a * max P₀ 1, fun n hn ↦ ?_⟩
  let k : ℕ := n / (2 * a)
  have h2a_pos : 0 < 2 * a := by omega
  have hk_ge : max P₀ 1 ≤ k := by
    rw [Nat.le_div_iff_mul_le h2a_pos]
    calc
      max P₀ 1 * (2 * a) = 2 * a * max P₀ 1 := Nat.mul_comm _ _
      _ ≤ n := hn
  have hk_ne_zero : k ≠ 0 := by
    have h1 : 1 ≤ k := le_trans (le_max_right P₀ 1) hk_ge
    omega
  obtain ⟨p, hp_prime, hkp, hp2k⟩ := Nat.exists_prime_lt_and_le_two_mul k hk_ne_zero
  have hp_ge : P₀ ≤ p := by
    have hP0 : P₀ ≤ k := le_trans (le_max_left P₀ 1) hk_ge
    omega
  have hap_le_n : a * p ≤ n := by
    calc
      a * p ≤ a * (2 * k) := Nat.mul_le_mul_left a hp2k
      _ = 2 * a * k := by ring
      _ ≤ n := Nat.mul_div_le n (2 * a)
  have hn_le_2ap : n ≤ 2 * a * p := by
    have hmod : n = 2 * a * k + n % (2 * a) := (Nat.div_add_mod n (2 * a)).symm
    have hrem : n % (2 * a) < 2 * a := Nat.mod_lt n h2a_pos
    have hkp1 : k + 1 ≤ p := hkp
    have hn_lt : n < 2 * a * p := by
      calc
        n < 2 * a * k + 2 * a := by omega
        _ = 2 * a * (k + 1) := by ring
        _ ≤ 2 * a * p := Nat.mul_le_mul_left (2 * a) hkp1
    exact le_of_lt hn_lt
  have hn_rpow : (n : ℝ) ^ α ≤ (2 * (a : ℝ)) ^ α * (p : ℝ) ^ α := by
    have hn_cast : (n : ℝ) ≤ (2 * (a : ℝ)) * (p : ℝ) := by
      exact_mod_cast (show n ≤ (2 * a) * p by simpa [Nat.mul_assoc] using hn_le_2ap)
    calc
      (n : ℝ) ^ α ≤ ((2 * (a : ℝ)) * (p : ℝ)) ^ α :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) hn_cast hα
      _ = (2 * (a : ℝ)) ^ α * (p : ℝ) ^ α :=
        Real.mul_rpow (by positivity) (Nat.cast_nonneg p)
  calc
    c / (2 * (a : ℝ)) ^ α * (n : ℝ) ^ α
      ≤ c / (2 * (a : ℝ)) ^ α * ((2 * (a : ℝ)) ^ α * (p : ℝ) ^ α) :=
        mul_le_mul_of_nonneg_left hn_rpow (le_of_lt (div_pos hc hrpow_pos))
    _ = c * (p : ℝ) ^ α := by
        have hne : (2 * (a : ℝ)) ^ α ≠ 0 := ne_of_gt hrpow_pos
        field_simp [hne]
    _ ≤ (extremalNumber (a * p) H : ℝ) := h_prime p hp_prime hp_ge
    _ ≤ (extremalNumber n H : ℝ) :=
        Nat.cast_le.mpr (extremalNumber_mono_of_no_isolated H h_no_iso hap_le_n)

/-- Base case `α = 1`: `K₁,₂` (`P₂` on `Fin 3`) is bipartite and has `ex(n; G) = Θ(n)`. -/
theorem exists_bipartite_isTheta_one :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta Filter.atTop
        (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
  let G : SimpleGraph (Fin 3) := {
    Adj := fun i j ↦ (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)
    symm := ⟨fun _ _ h ↦ h.symm⟩
    loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩
  }
  have hG_bip : G.IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk (fun i : Fin 3 ↦ if i = 0 then (0 : Fin 2) else 1) ?_⟩
    intro i j hadj
    rcases hadj with ⟨hi, hj⟩ | ⟨hj, hi⟩ <;> simp [hi, hj]
  refine ⟨3, G, hG_bip, ?_⟩
  apply isTheta_extremalNumber_of_bounds G 1 (1 / 3) 1 (by norm_num) (by norm_num) 2
  · intro n hn
    classical
    let M : SimpleGraph (Fin n) := {
      Adj := fun i j ↦ i.val / 2 = j.val / 2 ∧ i ≠ j
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.2 rfl⟩
    }
    have hM_free : G.Free M := by
      intro ⟨c⟩
      have hadj01 : M.Adj (c 0) (c 1) := c.toHom.map_adj (by simp [G])
      have hadj02 : M.Adj (c 0) (c 2) := c.toHom.map_adj (by simp [G])
      have hne01 : (c 0).val ≠ (c 1).val := by
        intro h
        exact absurd (c.injective (Fin.ext h)) (by decide)
      have hne02 : (c 0).val ≠ (c 2).val := by
        intro h
        exact absurd (c.injective (Fin.ext h)) (by decide)
      have hne12 : (c 1).val ≠ (c 2).val := by
        intro h
        exact absurd (c.injective (Fin.ext h)) (by decide)
      have hdiv01 : (c 0).val / 2 = (c 1).val / 2 := hadj01.1
      have hdiv02 : (c 0).val / 2 = (c 2).val / 2 := hadj02.1
      omega
    let pairEdge : Fin (n / 2) → Sym2 (Fin n) := fun k ↦
      s(⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩)
    have h_inj : Function.Injective pairEdge := by
      intro k₁ k₂ hk
      simp only [pairEdge, Sym2.eq_iff, Fin.ext_iff] at hk
      apply Fin.ext
      omega
    have h_sub : Finset.univ.image pairEdge ⊆ M.edgeFinset := by
      intro e he
      rw [Finset.mem_image] at he
      obtain ⟨k, _, rfl⟩ := he
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      simp only [M, ne_eq, Fin.ext_iff]
      omega
    have hM_edges : n / 2 ≤ #M.edgeFinset := by
      calc
        n / 2 = #(Finset.univ : Finset (Fin (n / 2))) := by simp
        _ = #(Finset.univ.image pairEdge) := (Finset.card_image_of_injective _ h_inj).symm
        _ ≤ #M.edgeFinset := Finset.card_le_card h_sub
    have hex_le : #M.edgeFinset ≤ extremalNumber (Fintype.card (Fin n)) G :=
      card_edgeFinset_le_extremalNumber hM_free
    rw [Fintype.card_fin] at hex_le
    have hn_div : n ≤ 3 * (n / 2) := by omega
    have hn_real : (1 / 3 : ℝ) * (n : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by
      have hcast : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hn_div
      linarith
    rw [Real.rpow_one]
    exact hn_real.trans (Nat.cast_le.mpr (hM_edges.trans hex_le))
  · intro n _
    classical
    have hex_le_n : extremalNumber n G ≤ n := by
      rw [← Fintype.card_fin n, extremalNumber_le_iff]
      intro H _ hH_free
      have hdeg_le_one : ∀ v : Fin n, H.degree v ≤ 1 := by
        intro v
        by_contra! hdeg
        rw [← H.card_neighborFinset_eq_degree] at hdeg
        obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ := Finset.one_lt_card.mp hdeg
        rw [SimpleGraph.mem_neighborFinset] at hu₁ hu₂
        have hvu₁ : v ≠ u₁ := H.ne_of_adj hu₁
        have hvu₂ : v ≠ u₂ := H.ne_of_adj hu₂
        let f : Fin 3 → Fin n := fun i ↦ if i = 0 then v else if i = 1 then u₁ else u₂
        have hf_hom : ∀ {i j : Fin 3}, G.Adj i j → H.Adj (f i) (f j) := by
          intro i j hadj
          fin_cases i <;> fin_cases j <;>
            simp [G, f] at hadj ⊢ <;>
            first | exact hu₁ | exact hu₂ | exact hu₁.symm | exact hu₂.symm
        have hf_inj : Function.Injective f := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
          all_goals exfalso
          · exact hvu₁ hij
          · exact hvu₂ hij
          · exact hvu₁ hij.symm
          · exact hu₁₂ hij
          · exact hvu₂ hij.symm
          · exact hu₁₂ hij.symm
        exact hH_free ⟨⟨⟨f, hf_hom⟩, hf_inj⟩⟩
      have hsum : 2 * #H.edgeFinset ≤ n := by
        calc
          2 * #H.edgeFinset = ∑ v : Fin n, H.degree v := H.sum_degrees_eq_twice_card_edges.symm
          _ ≤ ∑ _v : Fin n, 1 := Finset.sum_le_sum (fun v _ ↦ hdeg_le_one v)
          _ = n := by simp
      rw [Fintype.card_fin]
      omega
    rw [Real.rpow_one, one_mul]
    exact Nat.cast_le.mpr hex_le_n

/-- Kővári–Sós–Turán upper bound on the extremal number of `K_{s,t}`. -/
theorem kovari_sos_turan_upper (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (extremalNumber n (completeBipartiteGraph (Fin s) (Fin t)) : ℝ) ≤
        C * (n : ℝ) ^ (2 - 1 / (s : ℝ)) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) ^ (1 / (s : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg t) _
  let C : ℝ := (s : ℝ) + (t : ℝ) ^ (1 / (s : ℝ))
  have hC_pos : 0 < C := add_pos_of_pos_of_nonneg hs_pos ht_nonneg
  refine ⟨C, hC_pos, 1, fun n hn ↦ ?_⟩
  classical
  have : NeZero s := ⟨by omega⟩
  have : NeZero t := ⟨by omega⟩
  have h_two_ex : 2 * extremalNumber n (completeBipartiteGraph (Fin s) (Fin t)) ≤
      zarankiewicz n n s t :=
    two_mul_extremalNumber_le_zarankiewicz_symm (Fintype.card_fin s) (Fintype.card_fin t)
  have hex_le_zar : (extremalNumber n (completeBipartiteGraph (Fin s) (Fin t)) : ℝ) ≤
      (zarankiewicz n n s t : ℝ) := by
    have hle : extremalNumber n (completeBipartiteGraph (Fin s) (Fin t)) ≤
        zarankiewicz n n s t := by omega
    exact Nat.cast_le.mpr hle
  refine hex_le_zar.trans ?_
  have hrhs_nonneg : 0 ≤ C * (n : ℝ) ^ (2 - 1 / (s : ℝ)) :=
    mul_nonneg (le_of_lt hC_pos) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  rw [zarankiewicz_le_iff_of_nonneg (Fintype.card_fin n) (Fintype.card_fin n)
    (Fintype.card_fin s) (Fintype.card_fin t) hrhs_nonneg]
  intro B _ hB_le hB_free
  let N : Fin n → Finset (Fin n) := fun v ↦
    Finset.univ.filter (fun u : Fin n ↦ B.Adj (.inl u) (.inr v))
  have h_edges_eq_sum : #B.edgeFinset = ∑ v : Fin n, #(N v) := by
    let pairs : Finset (Fin n × Fin n) :=
      Finset.univ.filter (fun p : Fin n × Fin n ↦ B.Adj (.inl p.1) (.inr p.2))
    have h1 : #B.edgeFinset = #pairs := by
      symm
      refine Finset.card_bij (fun p _ ↦ s(Sum.inl p.1, Sum.inr p.2)) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter] at hp
        rw [SimpleGraph.mem_edgeFinset]
        exact hp.2
      · intro p₁ _ p₂ _ h_eq
        rw [Sym2.eq_iff] at h_eq
        rcases h_eq with ⟨h_l, h_r⟩ | ⟨h_lr, _⟩
        · exact Prod.ext (Sum.inl.inj h_l) (Sum.inr.inj h_r)
        · exact absurd h_lr Sum.inl_ne_inr
      · intro e he
        rw [SimpleGraph.mem_edgeFinset] at he
        induction e with
        | h x y =>
          have hxy := hB_le he
          rcases x with u | v <;> rcases y with u' | v'
          · simp at hxy
          · exact ⟨(u, v'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
          · exact ⟨(u', v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm⟩, Sym2.eq_swap⟩
          · simp at hxy
    have h2 : #pairs = ∑ v : Fin n, #(N v) := by
      have hprod : pairs = (Finset.univ ×ˢ Finset.univ).filter
          (fun p : Fin n × Fin n ↦ B.Adj (.inl p.1) (.inr p.2)) := by
        ext ⟨u, v⟩
        simp [pairs]
      rw [hprod, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [N]
    exact h1.trans h2
  have h_double_count : ∑ v : Fin n, (#(N v)).choose s ≤
      (t - 1) * n.choose s := by
    have h_lhs : ∑ v : Fin n, (#(N v)).choose s =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          #(Finset.univ.filter (fun v : Fin n ↦ S ⊆ N v)) := by
      have h_v : ∀ v : Fin n, (#(N v)).choose s =
          #((Finset.univ : Finset (Fin n)).powersetCard s |>.filter (fun S ↦ S ⊆ N v)) := by
        intro v
        rw [← Finset.card_powersetCard]
        congr 1
        ext S
        simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ, true_and]
        tauto
      simp_rw [h_v, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
    rw [h_lhs]
    have h_common_le : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        #(Finset.univ.filter (fun v : Fin n ↦ S ⊆ N v)) ≤ t - 1 := by
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      by_contra! h_gt
      have ht_le : t ≤ #(Finset.univ.filter (fun v : Fin n ↦ S ⊆ N v)) := by omega
      obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq ht_le
      let left : Finset (Fin n ⊕ Fin n) := S.map ⟨Sum.inl, Sum.inl_injective⟩
      let right : Finset (Fin n ⊕ Fin n) := T.map ⟨Sum.inr, Sum.inr_injective⟩
      have h_complete : B.IsCompleteBetween (left : Set (Fin n ⊕ Fin n))
          (right : Set (Fin n ⊕ Fin n)) := by
        intro x hx y hy
        simp only [left, right, Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk] at hx hy
        obtain ⟨u, huS, rfl⟩ := hx
        obtain ⟨v, hvT, rfl⟩ := hy
        have hv_mem := hT_sub hvT
        rw [Finset.mem_filter] at hv_mem
        have huN : u ∈ N v := hv_mem.2 huS
        simpa [N] using huN
      have h_cont : completeBipartiteGraph (Fin s) (Fin t) ⊑ B := by
        rw [completeBipartiteGraph_isContained_iff]
        refine ⟨left, right, ?_, ?_, h_complete⟩
        · simp [left, hS.2]
        · simp [right, hT_card]
      exact hB_free h_cont
    calc
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          #(Finset.univ.filter (fun v : Fin n ↦ S ⊆ N v))
        ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, (t - 1) :=
          Finset.sum_le_sum h_common_le
      _ = #((Finset.univ : Finset (Fin n)).powersetCard s) * (t - 1) := by simp
      _ = (t - 1) * n.choose s := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
  let x : Fin n → ℝ := fun v ↦ ((s.factorial * (#(N v)).choose s : ℕ) : ℝ)
  have hx_nonneg : ∀ v : Fin n, 0 ≤ x v := fun v ↦ Nat.cast_nonneg _
  have h_deg_bound : ∀ v : Fin n,
      (#(N v) : ℝ) ≤ (s : ℝ) + (x v) ^ (1 / (s : ℝ)) := by
    intro v
    set d := #(N v)
    by_cases hd : d < s
    · have hd_le : (d : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr (le_of_lt hd)
      have hr_nonneg : 0 ≤ (x v) ^ (1 / (s : ℝ)) := Real.rpow_nonneg (hx_nonneg v) _
      linarith
    · push Not at hd
      have h_pow_le : (d + 1 - s) ^ s ≤ s.factorial * d.choose s := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]
        exact d.pow_sub_le_descFactorial s
      have h_sub_le : ((d + 1 - s : ℕ) : ℝ) ≤ (x v) ^ (1 / (s : ℝ)) := by
        have h_cast : (((d + 1 - s : ℕ) : ℝ)) ^ (s : ℝ) ≤ x v := by
          dsimp only [x]
          rw [Real.rpow_natCast]
          exact_mod_cast h_pow_le
        have h_eq : ((d + 1 - s : ℕ) : ℝ) =
            ((((d + 1 - s : ℕ) : ℝ)) ^ (s : ℝ)) ^ (1 / (s : ℝ)) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel (ne_of_gt hs_pos),
            Real.rpow_one]
        rw [h_eq]
        exact Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) h_cast (by positivity)
      have hd_split : (d : ℝ) ≤ (s : ℝ) + ((d + 1 - s : ℕ) : ℝ) := by
        have hd_nat : d ≤ s + (d + 1 - s) := by omega
        exact_mod_cast hd_nat
      linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hp0 : 0 ≤ 1 / (s : ℝ) := by positivity
  have hp1 : 1 / (s : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hs_pos, one_mul]
    exact_mod_cast hs
  have h_jensen : ∑ v : Fin n, (x v) ^ (1 / (s : ℝ)) ≤
      (n : ℝ) * ((1 / (n : ℝ)) * ∑ v : Fin n, x v) ^ (1 / (s : ℝ)) := by
    have hconc := Real.concaveOn_rpow hp0 hp1
    have hw0 : ∀ v ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (1 / (n : ℝ)) :=
      fun _ _ ↦ by positivity
    have hw1 : ∑ _v ∈ (Finset.univ : Finset (Fin n)), (1 / (n : ℝ)) = 1 := by
      simp [ne_of_gt hn_pos]
    have hmem : ∀ v ∈ (Finset.univ : Finset (Fin n)), x v ∈ Set.Ici (0 : ℝ) :=
      fun v _ ↦ hx_nonneg v
    have hj := hconc.le_map_sum hw0 hw1 hmem
    simp only [smul_eq_mul, ← Finset.mul_sum] at hj
    have hj' := mul_le_mul_of_nonneg_left hj (le_of_lt hn_pos)
    rwa [← mul_assoc, mul_one_div_cancel (ne_of_gt hn_pos), one_mul] at hj'
  have h_sum_x_le : (1 / (n : ℝ)) * ∑ v : Fin n, x v ≤
      (t : ℝ) * (n : ℝ) ^ ((s : ℝ) - 1) := by
    have h_choose_pow : s.factorial * n.choose s ≤ n ^ s := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact n.descFactorial_le_pow s
    have h_sum_nat : ∑ v : Fin n, s.factorial * (#(N v)).choose s ≤ t * n ^ s := by
      calc
        ∑ v : Fin n, s.factorial * (#(N v)).choose s
          = s.factorial * ∑ v : Fin n, (#(N v)).choose s := (Finset.mul_sum _ _ _).symm
        _ ≤ s.factorial * ((t - 1) * n.choose s) :=
            Nat.mul_le_mul_left _ h_double_count
        _ = (t - 1) * (s.factorial * n.choose s) := by ring
        _ ≤ t * n ^ s := Nat.mul_le_mul (Nat.sub_le t 1) h_choose_pow
    have h_sum_real : ∑ v : Fin n, x v ≤ (t : ℝ) * (n : ℝ) ^ (s : ℝ) := by
      dsimp only [x]
      rw [Real.rpow_natCast]
      exact_mod_cast h_sum_nat
    calc
      (1 / (n : ℝ)) * ∑ v : Fin n, x v
        ≤ (1 / (n : ℝ)) * ((t : ℝ) * (n : ℝ) ^ (s : ℝ)) :=
          mul_le_mul_of_nonneg_left h_sum_real (by positivity)
      _ = (t : ℝ) * ((n : ℝ) ^ (s : ℝ) / (n : ℝ)) := by ring
      _ = (t : ℝ) * (n : ℝ) ^ ((s : ℝ) - 1) := by
          congr 1
          rw [Real.rpow_sub hn_pos, Real.rpow_one]
  have h_rpow_sum : ∑ v : Fin n, (x v) ^ (1 / (s : ℝ)) ≤
      (t : ℝ) ^ (1 / (s : ℝ)) * (n : ℝ) ^ (2 - 1 / (s : ℝ)) := by
    have h_base_nonneg : 0 ≤ (1 / (n : ℝ)) * ∑ v : Fin n, x v :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ ↦ hx_nonneg v)
    calc
      ∑ v : Fin n, (x v) ^ (1 / (s : ℝ))
        ≤ (n : ℝ) * ((1 / (n : ℝ)) * ∑ v : Fin n, x v) ^ (1 / (s : ℝ)) := h_jensen
      _ ≤ (n : ℝ) * ((t : ℝ) * (n : ℝ) ^ ((s : ℝ) - 1)) ^ (1 / (s : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h_base_nonneg h_sum_x_le hp0)
            (le_of_lt hn_pos)
      _ = (n : ℝ) * ((t : ℝ) ^ (1 / (s : ℝ)) *
            ((n : ℝ) ^ ((s : ℝ) - 1)) ^ (1 / (s : ℝ))) := by
          rw [Real.mul_rpow (Nat.cast_nonneg t) (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
      _ = (t : ℝ) ^ (1 / (s : ℝ)) * ((n : ℝ) * (n : ℝ) ^ (1 - 1 / (s : ℝ))) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg n)]
          have hexp : ((s : ℝ) - 1) * (1 / (s : ℝ)) = 1 - 1 / (s : ℝ) := by
            have hne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
            field_simp [hne]
          rw [hexp]
          ring
      _ = (t : ℝ) ^ (1 / (s : ℝ)) * (n : ℝ) ^ (2 - 1 / (s : ℝ)) := by
          congr 1
          conv_lhs =>
            enter [1]
            rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos]
          ring_nf
  have hn_le_rpow : (n : ℝ) ≤ (n : ℝ) ^ (2 - 1 / (s : ℝ)) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hexp1 : (1 : ℝ) ≤ 2 - 1 / (s : ℝ) := by linarith
    calc
      (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (2 - 1 / (s : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn1 hexp1
  calc
    (#B.edgeFinset : ℝ) = ∑ v : Fin n, (#(N v) : ℝ) := by exact_mod_cast h_edges_eq_sum
    _ ≤ ∑ v : Fin n, ((s : ℝ) + (x v) ^ (1 / (s : ℝ))) :=
        Finset.sum_le_sum fun v _ ↦ h_deg_bound v
    _ = (n : ℝ) * (s : ℝ) + ∑ v : Fin n, (x v) ^ (1 / (s : ℝ)) := by
        rw [Finset.sum_add_distrib]
        simp
    _ ≤ (n : ℝ) ^ (2 - 1 / (s : ℝ)) * (s : ℝ) +
          (t : ℝ) ^ (1 / (s : ℝ)) * (n : ℝ) ^ (2 - 1 / (s : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_right hn_le_rpow (Nat.cast_nonneg s)) h_rpow_sum
    _ = C * (n : ℝ) ^ (2 - 1 / (s : ℝ)) := by
        dsimp [C]
        ring

/- ### Deterministic Bipartite Almost-Regularization Reduction -/

open scoped Classical in
/-- `IsAlmostRegularBipartiteHost H α K C₀ m G δ` packages the properties of an `H`-free bipartite
host graph `G` on `Fin m` with minimum degree at least `δ ≥ C₀ * m ^ α`, maximum degree at most
`K * δ`, and upper-bounded edge counts on all induced subgraphs. -/
structure IsAlmostRegularBipartiteHost {W : Type*} (H : SimpleGraph W)
    (α K C₀ : ℝ) (m : ℕ) (G : SimpleGraph (Fin m)) (δ : ℝ) : Prop where
  isBipartite : G.IsBipartite
  free : H.Free G
  deg_lower_bound : C₀ * (m : ℝ) ^ α ≤ δ
  degree_bounds : ∀ v : Fin m, δ ≤ (G.degree v : ℝ) ∧ (G.degree v : ℝ) ≤ K * δ
  induce_edge_bound : ∀ U : Finset (Fin m),
    ((G.induce (U : Set (Fin m))).edgeFinset.card : ℝ) ≤
      256 * (δ / (m : ℝ) ^ α) * (U.card : ℝ) ^ (1 + α)

private lemma powersetCard_filter_mem_mul_card {V : Type*} [DecidableEq V]
    (A : Finset V) {v : V} (hv : v ∈ A) {q : ℕ} (hq1 : 1 ≤ q) (hqA : q ≤ #A) :
    #{T' ∈ A.powersetCard q | v ∈ T'} * #A = q * #(A.powersetCard q) := by
  have h_bij : #{T' ∈ A.powersetCard q | v ∈ T'} = #((A.erase v).powersetCard (q - 1)) := by
    refine Finset.card_bij (fun T' _ ↦ T'.erase v) ?_ ?_ ?_
    · intro T' hT'
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hT'
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [Finset.mem_erase] at hx
        exact Finset.mem_erase.mpr ⟨hx.1, hT'.1.1 hx.2⟩
      · rw [Finset.card_erase_of_mem hT'.2, hT'.1.2]
    · intro T₁ hT₁ T₂ hT₂ h_eq
      rw [Finset.mem_filter] at hT₁ hT₂
      rw [← Finset.insert_erase hT₁.2, ← Finset.insert_erase hT₂.2, h_eq]
    · intro S' hS'
      rw [Finset.mem_powersetCard] at hS'
      have hv_not : v ∉ S' := fun hmem ↦ (Finset.mem_erase.mp (hS'.1 hmem)).1 rfl
      refine ⟨insert v S', ?_, Finset.erase_insert hv_not⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self v S'⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxS'
        · exact hv
        · exact Finset.erase_subset v A (hS'.1 hxS')
      · rw [Finset.card_insert_of_notMem hv_not, hS'.2]
        omega
  rw [h_bij, Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_erase_of_mem hv]
  have hA1 : 1 ≤ #A := hq1.trans hqA
  set m := #A - 1
  set k := q - 1
  have hm : #A = m + 1 := by omega
  have hk : q = k + 1 := by omega
  rw [hm, hk]
  have hchoose := Nat.add_one_mul_choose_eq m k
  linarith

private lemma card_between_compl_eq_filter_prod {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) :
    #(G.between (S : Set (Fin n)) ((Sᶜ : Finset (Fin n)) : Set (Fin n))).edgeFinset =
      #((S ×ˢ Sᶜ).filter (fun p : Fin n × Fin n ↦ G.Adj p.1 p.2)) := by
  symm
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.between_adj]
    exact ⟨hp.2, Or.inl ⟨hp.1.1, hp.1.2⟩⟩
  · intro p₁ hp₁ p₂ hp₂ h_eq
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp₁ hp₂
    rw [Sym2.eq_iff] at h_eq
    rcases h_eq with ⟨h1, h2⟩ | ⟨h12, _⟩
    · exact Prod.ext h1 h2
    · exact absurd (h12 ▸ hp₁.1.1) hp₂.1.2
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e with
    | h x y =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.between_adj] at he
      rcases he.2 with ⟨hxS, hySc⟩ | ⟨hxSc, hyS⟩
      · refine ⟨(x, y), ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hxS, hySc⟩, he.1⟩
      · refine ⟨(y, x), ?_, Sym2.eq_swap⟩
        rw [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hyS, hxSc⟩, he.1.symm⟩

private lemma exists_subset_cross_edges_ge {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) {q : ℕ} (hq1 : 1 ≤ q) (hqSc : q ≤ #Sᶜ) :
    ∃ T' ∈ Sᶜ.powersetCard q,
      #(G.between (S : Set (Fin n)) ((Sᶜ : Finset (Fin n)) : Set (Fin n))).edgeFinset * q ≤
        #Sᶜ * #(G.induce ((S ∪ T' : Finset (Fin n)) : Set (Fin n))).edgeFinset := by
  let P : Finset (Fin n × Fin n) := (S ×ˢ Sᶜ).filter (fun p ↦ G.Adj p.1 p.2)
  have hP_eq : #(G.between (S : Set (Fin n)) ((Sᶜ : Finset (Fin n)) : Set (Fin n))).edgeFinset =
      #P := card_between_compl_eq_filter_prod G S
  rw [hP_eq]
  have h_double : ∑ T' ∈ Sᶜ.powersetCard q, #Sᶜ * #{p ∈ P | p.2 ∈ T'} =
      ∑ _T' ∈ Sᶜ.powersetCard q, #P * q := by
    calc
      ∑ T' ∈ Sᶜ.powersetCard q, #Sᶜ * #{p ∈ P | p.2 ∈ T'}
        = #Sᶜ * ∑ T' ∈ Sᶜ.powersetCard q, #{p ∈ P | p.2 ∈ T'} := (Finset.mul_sum _ _ _).symm
      _ = #Sᶜ * ∑ p ∈ P, #{T' ∈ Sᶜ.powersetCard q | p.2 ∈ T'} := by
          congr 1
          simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          rw [Finset.sum_comm]
      _ = ∑ p ∈ P, #{T' ∈ Sᶜ.powersetCard q | p.2 ∈ T'} * #Sᶜ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ Nat.mul_comm _ _
      _ = ∑ _p ∈ P, q * #(Sᶜ.powersetCard q) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hpSc : p.2 ∈ Sᶜ := ((Finset.mem_product.mp (Finset.mem_filter.mp hp).1)).2
          exact powersetCard_filter_mem_mul_card Sᶜ hpSc hq1 hqSc
      _ = #(Sᶜ.powersetCard q) * (#P * q) := by
          simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = ∑ _T' ∈ Sᶜ.powersetCard q, #P * q := by simp
  have h_nonempty : (Sᶜ.powersetCard q).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_powersetCard]
    exact Nat.choose_pos hqSc
  obtain ⟨T', hT', h_le⟩ := Finset.exists_le_of_sum_le h_nonempty h_double.symm.le
  refine ⟨T', hT', h_le.trans (Nat.mul_le_mul_left #Sᶜ ?_)⟩
  rw [← G.card_filter_edgeFinset_toFinset_subset (S ∪ T')]
  have h_inj_edges : #{p ∈ P | p.2 ∈ T'} ≤ #{e ∈ G.edgeFinset | e.toFinset ⊆ S ∪ T'} := by
    have h_card_img : #{p ∈ P | p.2 ∈ T'} =
        #((P.filter (fun p ↦ p.2 ∈ T')).image (fun p ↦ s(p.1, p.2))) := by
      symm
      apply Finset.card_image_of_injOn
      intro p₁ hp₁ p₂ hp₂ h_eq
      simp only [Finset.mem_coe, Finset.mem_filter, P, Finset.mem_product, Finset.mem_compl]
        at hp₁ hp₂
      rw [Sym2.eq_iff] at h_eq
      rcases h_eq with ⟨h1, h2⟩ | ⟨h12, _⟩
      · exact Prod.ext h1 h2
      · exact absurd (h12 ▸ hp₁.1.1.1) hp₂.1.1.2
    rw [h_card_img]
    apply Finset.card_le_card
    intro e he
    rw [Finset.mem_image] at he
    obtain ⟨p, hp, rfl⟩ := he
    simp only [Finset.mem_filter, P, Finset.mem_product] at hp
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    refine ⟨hp.1.2, ?_⟩
    intro x hx
    simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_union_left T' hp.1.1.1
    · exact Finset.mem_union_right S hp.2
  exact h_inj_edges

private lemma exists_bipartite_subgraph_half_edges {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    ∃ G₂ : SimpleGraph (Fin n), ∃ _ : DecidableRel G₂.Adj,
      G₂ ≤ G ∧ G₂.IsBipartite ∧ #G.edgeFinset ≤ 2 * #G₂.edgeFinset := by
  let cutGraph : Finset (Fin n) → SimpleGraph (Fin n) := fun A ↦
    G.between (A : Set (Fin n)) ((Aᶜ : Finset (Fin n)) : Set (Fin n))
  have h_cut_edge : ∀ e ∈ G.edgeFinset,
      2 * #(Finset.univ.filter (fun A : Finset (Fin n) ↦ e ∈ (cutGraph A).edgeFinset)) =
        #(Finset.univ : Finset (Finset (Fin n))) := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e with
    | h u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      have huv : u ≠ v := G.ne_of_adj he
      have h_pred_iff : ∀ A : Finset (Fin n),
          s(u, v) ∈ (cutGraph A).edgeFinset ↔ ((u ∈ A ∧ v ∉ A) ∨ (u ∉ A ∧ v ∈ A)) := by
        intro A
        simp [cutGraph, SimpleGraph.mem_edgeFinset, SimpleGraph.between_adj, he]
      simp_rw [h_pred_iff]
      let toggle : Finset (Fin n) → Finset (Fin n) := fun A ↦
        if u ∈ A then A.erase u else insert u A
      have h_eq_compl :
          #(Finset.univ.filter (fun A : Finset (Fin n) ↦ (u ∈ A ∧ v ∉ A) ∨ (u ∉ A ∧ v ∈ A))) =
          #(Finset.univ.filter (fun A : Finset (Fin n) ↦ ¬((u ∈ A ∧ v ∉ A) ∨ (u ∉ A ∧ v ∈ A)))) := by
        refine Finset.card_bij (fun A _ ↦ toggle A) ?_ ?_ ?_
        · intro A hA
          rw [Finset.mem_filter] at hA ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;>
            simp [toggle, hu, hv, huv.symm] at hA ⊢
        · intro A₁ _ A₂ _ h_eq
          have h_inv : ∀ A : Finset (Fin n), toggle (toggle A) = A := by
            intro A
            by_cases hu : u ∈ A
            · have hu' : u ∉ A.erase u := Finset.notMem_erase u A
              simp [toggle, hu, hu', Finset.insert_erase hu]
            · have hu' : u ∈ insert u A := Finset.mem_insert_self u A
              simp [toggle, hu, hu', Finset.erase_insert hu]
          calc
            A₁ = toggle (toggle A₁) := (h_inv A₁).symm
            _ = toggle (toggle A₂) := by rw [h_eq]
            _ = A₂ := h_inv A₂
        · intro B hB
          rw [Finset.mem_filter] at hB
          refine ⟨toggle B, ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            by_cases hu : u ∈ B <;> by_cases hv : v ∈ B <;>
              simp [toggle, hu, hv, huv.symm] at hB ⊢
          · by_cases hu : u ∈ B
            · have hu' : u ∉ B.erase u := Finset.notMem_erase u B
              simp [toggle, hu, hu', Finset.insert_erase hu]
            · have hu' : u ∈ insert u B := Finset.mem_insert_self u B
              simp [toggle, hu, hu', Finset.erase_insert hu]
      have h_add := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Finset (Fin n))))
        (p := fun A : Finset (Fin n) ↦ (u ∈ A ∧ v ∉ A) ∨ (u ∉ A ∧ v ∈ A))
      omega
  have h_sum_eq : ∑ A : Finset (Fin n), 2 * #(cutGraph A).edgeFinset =
      ∑ _A : Finset (Fin n), #G.edgeFinset := by
    have h_card_filter : ∀ A : Finset (Fin n),
        #(cutGraph A).edgeFinset = #(G.edgeFinset.filter (fun e ↦ e ∈ (cutGraph A).edgeFinset)) := by
      intro A
      congr 1
      ext e
      rw [Finset.mem_filter]
      refine ⟨fun he ↦ ⟨?_, he⟩, fun h ↦ h.2⟩
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact SimpleGraph.edgeSet_mono SimpleGraph.between_le he
    calc
      ∑ A : Finset (Fin n), 2 * #(cutGraph A).edgeFinset
        = 2 * ∑ A : Finset (Fin n), #(cutGraph A).edgeFinset := (Finset.mul_sum _ _ _).symm
      _ = 2 * ∑ e ∈ G.edgeFinset,
            #(Finset.univ.filter (fun A : Finset (Fin n) ↦ e ∈ (cutGraph A).edgeFinset)) := by
          congr 1
          simp_rw [h_card_filter, Finset.card_eq_sum_ones, Finset.sum_filter]
          rw [Finset.sum_comm]
      _ = ∑ e ∈ G.edgeFinset,
            2 * #(Finset.univ.filter (fun A : Finset (Fin n) ↦ e ∈ (cutGraph A).edgeFinset)) :=
          Finset.mul_sum _ _ _
      _ = ∑ _e ∈ G.edgeFinset, #(Finset.univ : Finset (Finset (Fin n))) :=
          Finset.sum_congr rfl h_cut_edge
      _ = #(Finset.univ : Finset (Finset (Fin n))) * #G.edgeFinset := by
          simp [Nat.mul_comm]
      _ = ∑ _A : Finset (Fin n), #G.edgeFinset := by simp
  have h_univ_nonempty : (Finset.univ : Finset (Finset (Fin n))).Nonempty :=
    ⟨∅, Finset.mem_univ ∅⟩
  obtain ⟨A, _, hA_le⟩ := Finset.exists_le_of_sum_le h_univ_nonempty h_sum_eq.symm.le
  refine ⟨cutGraph A, inferInstance, SimpleGraph.between_le, ?_, hA_le⟩
  have h_disj : Disjoint (A : Set (Fin n)) ((Aᶜ : Finset (Fin n)) : Set (Fin n)) := by
    rw [Finset.coe_compl]
    exact disjoint_compl_right
  exact SimpleGraph.between_isBipartite h_disj

private lemma exists_min_degree_induced_subgraph {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ V_star : Finset (Fin n),
      (#G.edgeFinset : ℝ) - (n : ℝ) * δ ≤
        (#(G.induce (V_star : Set (Fin n))).edgeFinset : ℝ) ∧
      ∀ v : V_star, δ ≤ ((G.induce (V_star : Set (Fin n))).degree v : ℝ) := by
  classical
  let Inv : Finset (Fin n) → Prop := fun W_set ↦
    (#G.edgeFinset : ℝ) - ((n - #W_set : ℕ) : ℝ) * δ ≤
      (#(G.induce (W_set : Set (Fin n))).edgeFinset : ℝ)
  have h_univ_inv : Inv Finset.univ := by
    have h_edges : #(G.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n))).edgeFinset =
        #G.edgeFinset := by
      rw [← G.card_filter_edgeFinset_toFinset_subset Finset.univ]
      congr 1
      ext e
      simp
    simp [Inv, h_edges]
  let goodSets : Finset (Finset (Fin n)) := Finset.univ.filter Inv
  have h_good_nonempty : goodSets.Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_univ_inv⟩⟩
  obtain ⟨V_star, hV_mem, hV_min⟩ := Finset.exists_min_image goodSets Finset.card h_good_nonempty
  have hV_inv : Inv V_star := (Finset.mem_filter.mp hV_mem).2
  refine ⟨V_star, ?_, ?_⟩
  · have h_sub_le : ((n - #V_star : ℕ) : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr (Nat.sub_le n #V_star)
    have h_mul_le : ((n - #V_star : ℕ) : ℝ) * δ ≤ (n : ℝ) * δ :=
      mul_le_mul_of_nonneg_right h_sub_le hδ
    linarith [hV_inv]
  · intro v
    by_contra! hdeg_lt
    have hv_mem : v.val ∈ V_star := v.prop
    have h_deg_eq : (G.induce (V_star : Set (Fin n))).degree v =
        #(G.neighborFinset v.val ∩ V_star) := by
      have hmap := congrArg Finset.card (G.map_neighborFinset_induce (s := (V_star : Set (Fin n))) v)
      rw [Finset.card_map, Finset.toFinset_coe] at hmap
      rw [← (G.induce (V_star : Set (Fin n))).card_neighborFinset_eq_degree v]
      convert hmap
    have h_edge_drop : #(G.induce (V_star : Set (Fin n))).edgeFinset ≤
        #(G.induce ((V_star.erase v.val : Finset (Fin n)) : Set (Fin n))).edgeFinset +
          (G.induce (V_star : Set (Fin n))).degree v := by
      rw [← G.card_filter_edgeFinset_toFinset_subset V_star,
        ← G.card_filter_edgeFinset_toFinset_subset (V_star.erase v.val), h_deg_eq]
      let incSet : Finset (Sym2 (Fin n)) :=
        (G.neighborFinset v.val ∩ V_star).image (fun u ↦ s(v.val, u))
      have h_sub_union : {e ∈ G.edgeFinset | e.toFinset ⊆ V_star} ⊆
          {e ∈ G.edgeFinset | e.toFinset ⊆ V_star.erase v.val} ∪ incSet := by
        intro e he
        rw [Finset.mem_filter] at he
        rcases he with ⟨heG, heV⟩
        rw [SimpleGraph.mem_edgeFinset] at heG
        induction e with
        | h x y =>
          rw [SimpleGraph.mem_edgeSet] at heG
          have hxV : x ∈ V_star := heV (by simp)
          have hyV : y ∈ V_star := heV (by simp)
          by_cases hxv : x = v.val
          · subst hxv
            apply Finset.mem_union_right
            rw [Finset.mem_image]
            refine ⟨y, Finset.mem_inter.mpr ⟨?_, hyV⟩, rfl⟩
            rwa [SimpleGraph.mem_neighborFinset]
          · by_cases hyv : y = v.val
            · subst hyv
              apply Finset.mem_union_right
              rw [Finset.mem_image]
              refine ⟨x, Finset.mem_inter.mpr ⟨?_, hxV⟩, Sym2.eq_swap⟩
              rwa [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
            · apply Finset.mem_union_left
              rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
              refine ⟨heG, ?_⟩
              intro z hz
              simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_erase.mpr ⟨hxv, hxV⟩
              · exact Finset.mem_erase.mpr ⟨hyv, hyV⟩
      calc
        #{e ∈ G.edgeFinset | e.toFinset ⊆ V_star}
          ≤ #({e ∈ G.edgeFinset | e.toFinset ⊆ V_star.erase v.val} ∪ incSet) :=
            Finset.card_le_card h_sub_union
        _ ≤ #{e ∈ G.edgeFinset | e.toFinset ⊆ V_star.erase v.val} + #incSet :=
            Finset.card_union_le _ _
        _ ≤ #{e ∈ G.edgeFinset | e.toFinset ⊆ V_star.erase v.val} +
              #(G.neighborFinset v.val ∩ V_star) :=
            Nat.add_le_add_left Finset.card_image_le _
    have hV_le_n : #V_star ≤ n := by
      simpa using V_star.card_le_univ
    have hV_pos : 1 ≤ #V_star := Finset.card_pos.mpr ⟨v.val, hv_mem⟩
    have h_erase_card : #(V_star.erase v.val) = #V_star - 1 := Finset.card_erase_of_mem hv_mem
    have h_sub_succ : ((n - #(V_star.erase v.val) : ℕ) : ℝ) =
        ((n - #V_star : ℕ) : ℝ) + 1 := by
      have h_nat : n - #(V_star.erase v.val) = (n - #V_star) + 1 := by omega
      exact_mod_cast h_nat
    have h_erase_inv : Inv (V_star.erase v.val) := by
      dsimp [Inv] at hV_inv ⊢
      have h_drop_real : (#(G.induce (V_star : Set (Fin n))).edgeFinset : ℝ) ≤
          (#(G.induce ((V_star.erase v.val : Finset (Fin n)) : Set (Fin n))).edgeFinset : ℝ) +
            ((G.induce (V_star : Set (Fin n))).degree v : ℝ) := by
        exact_mod_cast h_edge_drop
      rw [h_sub_succ]
      linarith
    have h_erase_mem : V_star.erase v.val ∈ goodSets :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_erase_inv⟩
    have h_min_le := hV_min (V_star.erase v.val) h_erase_mem
    omega

private lemma prune_high_degree_subgraph {n L : ℕ} (G₀ : SimpleGraph (Fin n))
    [DecidableRel G₀.Adj] {α C : ℝ} (hα0 : 0 < α) (hC_pos : 0 < C)
    (hL32 : 32 ≤ L) (hn_ge_8L : 8 * L + 20 ≤ n)
    (h9L_bound : (9 / (L : ℝ)) ^ (1 + α) ≤ 1 / (4 * (L : ℝ)))
    (h4L_bound : (4 / (L : ℝ)) ^ (1 + α) ≤ 1 / 8)
    (hG₀_gt : C * (n : ℝ) ^ (1 + α) < (#G₀.edgeFinset : ℝ))
    (hG₀_le_2C : (#G₀.edgeFinset : ℝ) ≤ 2 * C * (n : ℝ) ^ (1 + α))
    (h_ind_strict : ∀ U : Finset (Fin n), #U < n →
      (#(G₀.induce (U : Set (Fin n))).edgeFinset : ℝ) ≤ C * (#U : ℝ) ^ (1 + α)) :
    ∃ G₁ : SimpleGraph (Fin n), ∃ _ : DecidableRel G₁.Adj,
      G₁ ≤ G₀ ∧
      (1 / 2) * C * (n : ℝ) ^ (1 + α) < (#G₁.edgeFinset : ℝ) ∧
      ∀ v : Fin n, (G₁.degree v : ℝ) ≤ (L : ℝ) * C * (n : ℝ) ^ α := by
  classical
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := by omega
    positivity
  let S : Finset (Fin n) := Finset.univ.filter
    (fun v : Fin n ↦ (L : ℝ) * C * (n : ℝ) ^ α < (G₀.degree v : ℝ))
  have hS_le_real : (L : ℝ) * (#S : ℝ) ≤ 4 * (n : ℝ) := by
    have h_sum_S : (L : ℝ) * C * (n : ℝ) ^ α * (#S : ℝ) ≤ ∑ v ∈ S, (G₀.degree v : ℝ) := by
      calc
        (L : ℝ) * C * (n : ℝ) ^ α * (#S : ℝ)
          = ∑ _v ∈ S, (L : ℝ) * C * (n : ℝ) ^ α := by
              rw [Finset.sum_const, nsmul_eq_mul]
              ring
        _ ≤ ∑ v ∈ S, (G₀.degree v : ℝ) := by
            refine Finset.sum_le_sum fun v hv ↦ ?_
            exact le_of_lt (Finset.mem_filter.mp hv).2
    have h_sum_all : ∑ v ∈ S, (G₀.degree v : ℝ) ≤ 4 * C * (n : ℝ) ^ (1 + α) := by
      have h_sub : ∑ v ∈ S, G₀.degree v ≤ ∑ v : Fin n, G₀.degree v :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      have h_cast : ∑ v ∈ S, (G₀.degree v : ℝ) ≤ 2 * (#G₀.edgeFinset : ℝ) := by
        have h_hand := G₀.sum_degrees_eq_twice_card_edges
        exact_mod_cast h_sub.trans h_hand.le
      linarith
    have h_n1a : (n : ℝ) ^ (1 + α) = (n : ℝ) ^ α * (n : ℝ) := by
      rw [add_comm, Real.rpow_add hn_pos, Real.rpow_one]
    have hCn_pos : 0 < C * (n : ℝ) ^ α := mul_pos hC_pos (Real.rpow_pos_of_pos hn_pos α)
    nlinarith
  have hS_mul_nat : L * #S ≤ 4 * n := by exact_mod_cast hS_le_real
  have hS_lt_n : #S < n := by
    have h32S : 32 * #S ≤ 4 * n := le_trans (Nat.mul_le_mul_right #S hL32) hS_mul_nat
    omega
  have h_S_internal : (#(G₀.induce (S : Set (Fin n))).edgeFinset : ℝ) ≤
      (1 / 8) * C * (n : ℝ) ^ (1 + α) := by
    have hS_div : (#S : ℝ) ≤ (4 / (L : ℝ)) * (n : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hL_pos]
      linarith
    calc
      (#(G₀.induce (S : Set (Fin n))).edgeFinset : ℝ)
        ≤ C * (#S : ℝ) ^ (1 + α) := h_ind_strict S hS_lt_n
      _ ≤ C * ((4 / (L : ℝ)) * (n : ℝ)) ^ (1 + α) := by
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hC_pos)
          exact Real.rpow_le_rpow (Nat.cast_nonneg _) hS_div (by linarith)
      _ = C * ((4 / (L : ℝ)) ^ (1 + α) * (n : ℝ) ^ (1 + α)) := by
          rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _)]
      _ ≤ (1 / 8) * C * (n : ℝ) ^ (1 + α) := by
          have hn_rpow_nonneg : 0 ≤ C * (n : ℝ) ^ (1 + α) := by positivity
          nlinarith
  have h_S_cross :
      (#(G₀.between (S : Set (Fin n)) ((Sᶜ : Finset (Fin n)) : Set (Fin n))).edgeFinset : ℝ) <
      (1 / 4) * C * (n : ℝ) ^ (1 + α) := by
    by_contra! h_cross_ge
    let k_q : ℕ := 4 * n / L
    let q : ℕ := k_q + 1
    have hLk : L * k_q ≤ 4 * n := Nat.mul_div_le (4 * n) L
    have h32k : 32 * k_q ≤ 4 * n := le_trans (Nat.mul_le_mul_right k_q hL32) hLk
    have h32S : 32 * #S ≤ 4 * n := le_trans (Nat.mul_le_mul_right #S hL32) hS_mul_nat
    have hSc_card : #Sᶜ = n - #S := by
      rw [Finset.card_compl, Fintype.card_fin]
    have hq1 : 1 ≤ q := by omega
    have hqSc : q ≤ #Sᶜ := by omega
    have hSc_pos_nat : 0 < #Sᶜ := by omega
    have hSc_pos : (0 : ℝ) < (#Sᶜ : ℝ) := by positivity
    have hq_gt_real : 4 * (n : ℝ) / (L : ℝ) < (q : ℝ) := by
      have h_mod : 4 * n < L * q := by
        have h1 := Nat.div_add_mod (4 * n) L
        have h2 : (4 * n) % L < L := Nat.mod_lt (4 * n) (by omega)
        dsimp [q, k_q]
        linarith
      rw [div_lt_iff₀ hL_pos]
      have h_cast : (4 : ℝ) * (n : ℝ) < (L : ℝ) * (q : ℝ) := by exact_mod_cast h_mod
      linarith
    obtain ⟨T', hT'_mem, hT'_edges⟩ := exists_subset_cross_edges_ge G₀ S hq1 hqSc
    have hT'_card : #T' = q := (Finset.mem_powersetCard.mp hT'_mem).2
    have h_union_le : #(S ∪ T') ≤ #S + q := by
      calc
        #(S ∪ T') ≤ #S + #T' := Finset.card_union_le S T'
        _ = #S + q := by rw [hT'_card]
    have h_union_lt_n : #(S ∪ T') < n := by omega
    have h_union_9n : (#(S ∪ T') : ℝ) ≤ (9 / (L : ℝ)) * (n : ℝ) := by
      have h_L_mul : L * (#S + q) ≤ 9 * n := by
        calc
          L * (#S + q) = L * #S + L * k_q + L := by dsimp [q]; ring
          _ ≤ 4 * n + 4 * n + L := by omega
          _ ≤ 9 * n := by omega
      have h_cast : (L : ℝ) * (#(S ∪ T') : ℝ) ≤ 9 * (n : ℝ) := by
        have h1 : L * #(S ∪ T') ≤ L * (#S + q) := Nat.mul_le_mul_left L h_union_le
        exact_mod_cast h1.trans h_L_mul
      rw [div_mul_eq_mul_div, le_div_iff₀ hL_pos]
      linarith
    have h_ind_upper : (#(G₀.induce ((S ∪ T' : Finset (Fin n)) : Set (Fin n))).edgeFinset : ℝ) ≤
        (1 / (4 * (L : ℝ))) * C * (n : ℝ) ^ (1 + α) := by
      calc
        (#(G₀.induce ((S ∪ T' : Finset (Fin n)) : Set (Fin n))).edgeFinset : ℝ)
          ≤ C * (#(S ∪ T') : ℝ) ^ (1 + α) := h_ind_strict (S ∪ T') h_union_lt_n
        _ ≤ C * ((9 / (L : ℝ)) * (n : ℝ)) ^ (1 + α) := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hC_pos)
            exact Real.rpow_le_rpow (Nat.cast_nonneg _) h_union_9n (by linarith)
        _ = C * ((9 / (L : ℝ)) ^ (1 + α) * (n : ℝ) ^ (1 + α)) := by
            rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _)]
        _ ≤ (1 / (4 * (L : ℝ))) * C * (n : ℝ) ^ (1 + α) := by
            have hn_rpow_nonneg : 0 ≤ C * (n : ℝ) ^ (1 + α) := by positivity
            nlinarith
    have h_ind_lower : (1 / (L : ℝ)) * C * (n : ℝ) ^ (1 + α) ≤
        (#(G₀.induce ((S ∪ T' : Finset (Fin n)) : Set (Fin n))).edgeFinset : ℝ) := by
      have h_real_ineq :
          (#(G₀.between (S : Set (Fin n)) ((Sᶜ : Finset (Fin n)) : Set (Fin n))).edgeFinset : ℝ) *
            (q : ℝ) ≤
          (#Sᶜ : ℝ) * (#(G₀.induce ((S ∪ T' : Finset (Fin n)) : Set (Fin n))).edgeFinset : ℝ) := by
        exact_mod_cast hT'_edges
      have hSc_le_n : (#Sᶜ : ℝ) ≤ (n : ℝ) := by
        have h1 : #Sᶜ ≤ n := by omega
        exact_mod_cast h1
      have h_q_over_Sc : 4 / (L : ℝ) ≤ (q : ℝ) / (#Sᶜ : ℝ) := by
        rw [div_le_div_iff₀ hL_pos hSc_pos]
        have h1 : 4 * (#Sᶜ : ℝ) ≤ 4 * (n : ℝ) := by linarith
        have h2 : 4 * (n : ℝ) ≤ (q : ℝ) * (L : ℝ) := by
          have := (div_lt_iff₀ hL_pos).mp hq_gt_real
          linarith
        linarith
      calc
        (1 / (L : ℝ)) * C * (n : ℝ) ^ (1 + α)
          = ((1 / 4) * C * (n : ℝ) ^ (1 + α)) * (4 / (L : ℝ)) := by ring
        _ ≤ (#(G₀.between (S : Set (Fin n)) ((Sᶜ : Finset (Fin n)) : Set (Fin n))).edgeFinset : ℝ) *
              ((q : ℝ) / (#Sᶜ : ℝ)) :=
            mul_le_mul h_cross_ge h_q_over_Sc (by positivity) (Nat.cast_nonneg _)
        _ = ((#(G₀.between (S : Set (Fin n)) ((Sᶜ : Finset (Fin n)) : Set (Fin n))).edgeFinset : ℝ) *
              (q : ℝ)) / (#Sᶜ : ℝ) := by ring
        _ ≤ (#(G₀.induce ((S ∪ T' : Finset (Fin n)) : Set (Fin n))).edgeFinset : ℝ) := by
            rw [div_le_iff₀ hSc_pos]
            linarith
    have hCn_pos : 0 < (1 / (L : ℝ)) * C * (n : ℝ) ^ (1 + α) := by positivity
    have h_quarter : (1 / (4 * (L : ℝ))) * C * (n : ℝ) ^ (1 + α) =
        (1 / 4) * ((1 / (L : ℝ)) * C * (n : ℝ) ^ (1 + α)) := by ring
    linarith
  let G₁ : SimpleGraph (Fin n) := {
    Adj := fun u v ↦ u ∈ Sᶜ ∧ v ∈ Sᶜ ∧ G₀.Adj u v
    symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩
    loopless := ⟨fun _ h ↦ G₀.loopless.irrefl _ h.2.2⟩
  }
  have hG₁_le : G₁ ≤ G₀ := fun _ _ h ↦ h.2.2
  have hG₁_deg : ∀ v : Fin n, (G₁.degree v : ℝ) ≤ (L : ℝ) * C * (n : ℝ) ^ α := by
    intro v
    by_cases hv : v ∈ S
    · have h_zero : G₁.degree v = 0 := by
        rw [SimpleGraph.degree_eq_zero_iff_notMem_support]
        intro ⟨w, hadj⟩
        exact (Finset.mem_compl.mp hadj.1) hv
      rw [h_zero, Nat.cast_zero]
      positivity
    · have hv_le : (G₀.degree v : ℝ) ≤ (L : ℝ) * C * (n : ℝ) ^ α := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv
        exact hv
      have h_deg_mono : G₁.degree v ≤ G₀.degree v := (Copy.ofLE G₁ G₀ hG₁_le).degree_le v
      exact (Nat.cast_le.mpr h_deg_mono).trans hv_le
  have hG₀_split : #G₀.edgeFinset ≤ #G₁.edgeFinset +
      #(G₀.induce (S : Set (Fin n))).edgeFinset +
      #(G₀.between (S : Set (Fin n)) ((Sᶜ : Finset (Fin n)) : Set (Fin n))).edgeFinset := by
    rw [← G₀.card_filter_edgeFinset_toFinset_subset S]
    have h_sub : G₀.edgeFinset ⊆
        (G₁.edgeFinset ∪ {e ∈ G₀.edgeFinset | e.toFinset ⊆ S}) ∪
          (G₀.between (S : Set (Fin n)) ((Sᶜ : Finset (Fin n)) : Set (Fin n))).edgeFinset := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e with
      | h u v =>
        rw [SimpleGraph.mem_edgeSet] at he
        by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
        · apply Finset.mem_union_left
          apply Finset.mem_union_right
          rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          refine ⟨he, ?_⟩
          intro z hz
          simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hz
          rcases hz with rfl | rfl <;> assumption
        · apply Finset.mem_union_right
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.between_adj]
          exact ⟨he, Or.inl ⟨hu, Finset.mem_compl.mpr hv⟩⟩
        · apply Finset.mem_union_right
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.between_adj]
          exact ⟨he, Or.inr ⟨Finset.mem_compl.mpr hu, hv⟩⟩
        · apply Finset.mem_union_left
          apply Finset.mem_union_left
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          exact ⟨Finset.mem_compl.mpr hu, Finset.mem_compl.mpr hv, he⟩
    calc
      #G₀.edgeFinset ≤ #((G₁.edgeFinset ∪ {e ∈ G₀.edgeFinset | e.toFinset ⊆ S}) ∪
          (G₀.between (S : Set (Fin n)) ((Sᶜ : Finset (Fin n)) : Set (Fin n))).edgeFinset) :=
        Finset.card_le_card h_sub
      _ ≤ #(G₁.edgeFinset ∪ {e ∈ G₀.edgeFinset | e.toFinset ⊆ S}) +
            #(G₀.between (S : Set (Fin n)) ((Sᶜ : Finset (Fin n)) : Set (Fin n))).edgeFinset :=
        Finset.card_union_le _ _
      _ ≤ #G₁.edgeFinset + #{e ∈ G₀.edgeFinset | e.toFinset ⊆ S} +
            #(G₀.between (S : Set (Fin n)) ((Sᶜ : Finset (Fin n)) : Set (Fin n))).edgeFinset :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hG₁_edges : (1 / 2) * C * (n : ℝ) ^ (1 + α) < (#G₁.edgeFinset : ℝ) := by
    have h_split_real : (#G₀.edgeFinset : ℝ) ≤ (#G₁.edgeFinset : ℝ) +
        (#(G₀.induce (S : Set (Fin n))).edgeFinset : ℝ) +
        (#(G₀.between (S : Set (Fin n)) ((Sᶜ : Finset (Fin n)) : Set (Fin n))).edgeFinset : ℝ) := by
      exact_mod_cast hG₀_split
    linarith
  exact ⟨G₁, inferInstance, hG₁_le, hG₁_edges, hG₁_deg⟩

open scoped Classical in
private lemma extract_almost_regular_host {W : Type*} (H : SimpleGraph W)
    {n L M₀ : ℕ} (G₀ G₂ : SimpleGraph (Fin n)) [DecidableRel G₀.Adj] [DecidableRel G₂.Adj]
    {α C C₀ : ℝ} (hα0 : 0 < α) (hC₀1 : 1 ≤ C₀) (hC_ge_8C0 : 8 * C₀ ≤ C)
    (hn1 : 1 ≤ n) (hn_ge_16M0 : 16 * M₀ + 1 ≤ n)
    (hG₀_free : H.Free G₀) (hG₂_le_G₀ : G₂ ≤ G₀) (hG₂_bip : G₂.IsBipartite)
    (hG₂_edges : (1 / 4) * C * (n : ℝ) ^ (1 + α) < (#G₂.edgeFinset : ℝ))
    (hG₂_deg : ∀ v : Fin n, (G₂.degree v : ℝ) ≤ (L : ℝ) * C * (n : ℝ) ^ α)
    (h_ind_all : ∀ U : Finset (Fin n),
      (#(G₀.induce (U : Set (Fin n))).edgeFinset : ℝ) ≤ 2 * C * (#U : ℝ) ^ (1 + α)) :
    ∃ (m : ℕ) (G_star : SimpleGraph (Fin m)) (δ : ℝ),
      M₀ ≤ m ∧ IsAlmostRegularBipartiteHost H α (8 * (L : ℝ)) C₀ m G_star δ := by
  classical
  have hC_pos : 0 < C := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let δ : ℝ := (1 / 8) * C * (n : ℝ) ^ α
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨V_star, hV_edges_ge, hV_min_deg⟩ :=
    exists_min_degree_induced_subgraph G₂ (le_of_lt hδ_pos)
  let G₃ : SimpleGraph V_star := G₂.induce (V_star : Set (Fin n))
  have hG₃_edges : (1 / 8) * C * (n : ℝ) ^ (1 + α) < (#G₃.edgeFinset : ℝ) := by
    have hn_delta : (n : ℝ) * δ = (1 / 8) * C * (n : ℝ) ^ (1 + α) := by
      dsimp [δ]
      have h_n1a : (n : ℝ) ^ (1 + α) = (n : ℝ) * (n : ℝ) ^ α := by
        rw [Real.rpow_add hn_pos, Real.rpow_one]
      rw [h_n1a]
      ring
    linarith [hV_edges_ge]
  let m : ℕ := #V_star
  have hG₃_le_indG₀ : (#G₃.edgeFinset : ℝ) ≤ 2 * C * (m : ℝ) ^ (1 + α) := by
    have h_sub_G₀ : #G₃.edgeFinset ≤ #(G₀.induce (V_star : Set (Fin n))).edgeFinset := by
      dsimp [G₃]
      rw [← G₂.card_filter_edgeFinset_toFinset_subset V_star,
        ← G₀.card_filter_edgeFinset_toFinset_subset V_star]
      apply Finset.card_le_card
      intro e he
      rw [Finset.mem_filter] at he ⊢
      refine ⟨?_, he.2⟩
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact SimpleGraph.edgeSet_mono hG₂_le_G₀ he.1
    exact (Nat.cast_le.mpr h_sub_G₀).trans (h_ind_all V_star)
  have hn_lt_16m : (n : ℝ) < 16 * (m : ℝ) := by
    have h_m_rpow : (1 / 16) * (n : ℝ) ^ (1 + α) < (m : ℝ) ^ (1 + α) := by
      nlinarith [hG₃_edges, hG₃_le_indG₀]
    have h16_rpow : (16 : ℝ) ≤ (16 : ℝ) ^ (1 + α) := by
      calc
        (16 : ℝ) = (16 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 16).symm
        _ ≤ (16 : ℝ) ^ (1 + α) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h_div_rpow : ((n : ℝ) / 16) ^ (1 + α) < (m : ℝ) ^ (1 + α) := by
      rw [Real.div_rpow (Nat.cast_nonneg n) (by norm_num)]
      have h_div_le : (n : ℝ) ^ (1 + α) / (16 : ℝ) ^ (1 + α) ≤
          (1 / 16) * (n : ℝ) ^ (1 + α) := by
        have h16_pos : 0 < (16 : ℝ) ^ (1 + α) := Real.rpow_pos_of_pos (by norm_num) _
        rw [div_le_iff₀ h16_pos]
        have hn1a_nonneg : 0 ≤ (n : ℝ) ^ (1 + α) := by positivity
        nlinarith
      linarith
    by_contra! hm_le
    have hm_div : (m : ℝ) ≤ (n : ℝ) / 16 := by linarith
    have hm_rpow_le : (m : ℝ) ^ (1 + α) ≤ ((n : ℝ) / 16) ^ (1 + α) :=
      Real.rpow_le_rpow (Nat.cast_nonneg m) hm_div (by linarith)
    linarith
  have hM₀_le_m : M₀ ≤ m := by
    have h_nat : n < 16 * m := by exact_mod_cast hn_lt_16m
    omega
  have hm1 : 1 ≤ m := by
    have h_nat : n < 16 * m := by exact_mod_cast hn_lt_16m
    omega
  have hm_le_n : m ≤ n := by
    dsimp [m]
    simpa using V_star.card_le_univ
  let e_fin : V_star ≃ Fin m := Fintype.equivFinOfCardEq (by simp [m])
  let G_star : SimpleGraph (Fin m) := G₃.map e_fin.toEmbedding
  let iso : G₃ ≃g G_star := SimpleGraph.Iso.map e_fin G₃
  have hGstar_bip : G_star.IsBipartite := by
    obtain ⟨c⟩ := hG₂_bip
    refine ⟨SimpleGraph.Coloring.mk (fun x : Fin m ↦ c (iso.symm x).val) ?_⟩
    intro x y hadj
    have hadj3 : G₃.Adj (iso.symm x) (iso.symm y) := iso.symm.toHom.map_adj hadj
    exact c.valid hadj3
  have hGstar_free : H.Free G_star := by
    have hG₃_free : H.Free G₃ :=
      fun h_cont ↦ hG₀_free
        ((h_cont.trans ⟨Copy.induce G₂ (V_star : Set (Fin n))⟩).mono_right hG₂_le_G₀)
    exact (SimpleGraph.free_congr_right iso).mp hG₃_free
  have h_deg_lo : C₀ * (m : ℝ) ^ α ≤ δ := by
    have hm_rpow : (m : ℝ) ^ α ≤ (n : ℝ) ^ α :=
      Real.rpow_le_rpow (Nat.cast_nonneg m) (Nat.cast_le.mpr hm_le_n) (le_of_lt hα0)
    have hn_rpow_nonneg : 0 ≤ (n : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg n) α
    dsimp [δ]
    nlinarith [hC_ge_8C0, hC₀1]
  have h_deg_bounds : ∀ v : Fin m,
      δ ≤ (G_star.degree v : ℝ) ∧ (G_star.degree v : ℝ) ≤ (8 * (L : ℝ)) * δ := by
    intro v
    have h_eq_deg : G_star.degree v = G₃.degree (iso.symm v) := by
      convert (iso.symm.degree_eq v).symm
    rw [h_eq_deg]
    refine ⟨hV_min_deg (iso.symm v), ?_⟩
    let u : V_star := iso.symm v
    have h_ind_le_G₂ : G₃.degree u ≤ G₂.degree u.val :=
      (Copy.induce G₂ (V_star : Set (Fin n))).degree_le u
    have h_le_LC : (G₃.degree u : ℝ) ≤ (L : ℝ) * C * (n : ℝ) ^ α :=
      (Nat.cast_le.mpr h_ind_le_G₂).trans (hG₂_deg u.val)
    have h_Kδ : (8 * (L : ℝ)) * δ = (L : ℝ) * C * (n : ℝ) ^ α := by
      dsimp [δ]
      ring
    rwa [h_Kδ]
  have h_ind_Gstar : ∀ U : Finset (Fin m),
      ((G_star.induce (U : Set (Fin m))).edgeFinset.card : ℝ) ≤
        256 * (δ / (m : ℝ) ^ α) * (U.card : ℝ) ^ (1 + α) := by
    intro U
    let emb : Fin m ↪ Fin n :=
      e_fin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ (V_star : Set (Fin n))))
    let U' : Finset (Fin n) := U.map emb
    have hU'_card : #U' = #U := Finset.card_map emb
    have h_edge_le : #(G_star.induce (U : Set (Fin m))).edgeFinset ≤
        #(G₀.induce (U' : Set (Fin n))).edgeFinset := by
      rw [← G_star.card_filter_edgeFinset_toFinset_subset U,
        ← G₀.card_filter_edgeFinset_toFinset_subset U']
      rw [← Finset.card_map emb.sym2Map]
      apply Finset.card_le_card
      intro e' he'
      rw [Finset.mem_map] at he'
      obtain ⟨ed, hed, rfl⟩ := he'
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at hed
      induction ed with
      | h x y =>
        rw [SimpleGraph.mem_edgeSet] at hed
        have hadj3 : G₃.Adj (iso.symm x) (iso.symm y) := iso.symm.toHom.map_adj hed.1
        have hadj0 : G₀.Adj (emb x) (emb y) := hG₂_le_G₀ hadj3
        rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        refine ⟨?_, ?_⟩
        · simpa [SimpleGraph.mem_edgeSet] using hadj0
        · intro z hz
          simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, Sym2.mem_toFinset,
            Sym2.mem_iff] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_map_of_mem emb (hed.2 (by simp))
          · exact Finset.mem_map_of_mem emb (hed.2 (by simp))
    have h_2C_le : 2 * C ≤ 256 * (δ / (m : ℝ) ^ α) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hm_rpow_pos : (0 : ℝ) < (m : ℝ) ^ α := Real.rpow_pos_of_pos hm_pos α
      have hn_rpow_pos : (0 : ℝ) < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn_pos α
      have hm_le_n_rpow : (m : ℝ) ^ α ≤ (n : ℝ) ^ α :=
        Real.rpow_le_rpow (Nat.cast_nonneg m) (Nat.cast_le.mpr hm_le_n) (le_of_lt hα0)
      have h_eq_16 : 2 * C = 16 * (δ / (n : ℝ) ^ α) := by
        dsimp [δ]
        have hne : (n : ℝ) ^ α ≠ 0 := ne_of_gt hn_rpow_pos
        field_simp [hne]
        ring
      have h_frac_le : δ / (n : ℝ) ^ α ≤ δ / (m : ℝ) ^ α :=
        div_le_div_of_nonneg_left (le_of_lt hδ_pos) hm_rpow_pos hm_le_n_rpow
      have h_δ_m_nonneg : 0 ≤ δ / (m : ℝ) ^ α := by positivity
      linarith
    calc
      ((G_star.induce (U : Set (Fin m))).edgeFinset.card : ℝ)
        ≤ (#(G₀.induce (U' : Set (Fin n))).edgeFinset : ℝ) := Nat.cast_le.mpr h_edge_le
      _ ≤ 2 * C * (#U' : ℝ) ^ (1 + α) := h_ind_all U'
      _ = (2 * C) * (U.card : ℝ) ^ (1 + α) := by rw [hU'_card]
      _ ≤ (256 * (δ / (m : ℝ) ^ α)) * (U.card : ℝ) ^ (1 + α) :=
          mul_le_mul_of_nonneg_right h_2C_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine ⟨m, G_star, δ, hM₀_le_m, ?_⟩
  exact {
    isBipartite := hGstar_bip
    free := hGstar_free
    deg_lower_bound := h_deg_lo
    degree_bounds := fun v ↦ by convert h_deg_bounds v
    induce_edge_bound := fun U ↦ by convert h_ind_Gstar U
  }

open scoped Classical in
/-- Corollary form of the deterministic bipartite almost-regularization reduction stated in terms
of `IsAlmostRegularBipartiteHost`. -/
theorem extremalNumber_upper_of_no_almost_regular_host {W : Type*} (H : SimpleGraph W)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (h_no_host : ∀ K : ℝ, 1 ≤ K →
      ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ M₀ : ℕ, ∀ (m : ℕ) (G : SimpleGraph (Fin m)) (δ : ℝ),
        M₀ ≤ m → ¬ IsAlmostRegularBipartiteHost H α K C₀ m G δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (extremalNumber n H : ℝ) ≤ C * (n : ℝ) ^ (1 + α) := by
  classical
  let B_L : ℝ := (324 : ℝ) ^ (1 / α)
  let L : ℕ := max 32 (⌈B_L⌉₊ + 1)
  have hL32 : 32 ≤ L := le_max_left _ _
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hL_rpow : 324 ≤ (L : ℝ) ^ α := by
    have hB_le : B_L ≤ (L : ℝ) := by
      have h1 : ⌈B_L⌉₊ ≤ L := le_trans (Nat.le_succ _) (le_max_right _ _)
      exact (Nat.le_ceil B_L).trans (Nat.cast_le.mpr h1)
    have hB_nonneg : 0 ≤ B_L := Real.rpow_nonneg (by norm_num) _
    calc
      (324 : ℝ) = ((324 : ℝ) ^ (1 / α)) ^ α := by
        rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (ne_of_gt hα0), Real.rpow_one]
      _ ≤ (L : ℝ) ^ α := Real.rpow_le_rpow hB_nonneg hB_le (le_of_lt hα0)
  have h9L_bound : (9 / (L : ℝ)) ^ (1 + α) ≤ 1 / (4 * (L : ℝ)) := by
    have h9_le : (9 : ℝ) ^ (1 + α) ≤ 81 := by
      calc
        (9 : ℝ) ^ (1 + α) ≤ (9 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 81 := by norm_num
    have hL_1a : 324 * (L : ℝ) ≤ (L : ℝ) ^ (1 + α) := by
      rw [add_comm, Real.rpow_add hL_pos, Real.rpow_one]
      nlinarith
    have hL1a_pos : 0 < (L : ℝ) ^ (1 + α) := Real.rpow_pos_of_pos hL_pos _
    rw [Real.div_rpow (by norm_num) (le_of_lt hL_pos), div_le_div_iff₀ hL1a_pos (by positivity)]
    nlinarith
  have h4L_bound : (4 / (L : ℝ)) ^ (1 + α) ≤ 1 / 8 := by
    have h49 : (4 / (L : ℝ)) ^ (1 + α) ≤ (9 / (L : ℝ)) ^ (1 + α) := by
      apply Real.rpow_le_rpow (by positivity)
      · exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hL_pos)
      · linarith
    have h4L_num : (1 : ℝ) / (4 * (L : ℝ)) ≤ 1 / 8 := by
      have h32_cast : (32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL32
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  have hK1 : 1 ≤ 8 * (L : ℝ) := by
    have h32_cast : (32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL32
    linarith
  obtain ⟨C₀, hC₀1, M₀, hM₀_spec⟩ := h_no_host (8 * (L : ℝ)) hK1
  let N₁ : ℕ := max (16 * M₀ + 1) (8 * L + 20)
  let C : ℝ := max (8 * C₀) ((N₁ : ℝ) ^ 2)
  have hC_ge_8C0 : 8 * C₀ ≤ C := le_max_left _ _
  have hC_ge_N1sq : (N₁ : ℝ) ^ 2 ≤ C := le_max_right _ _
  have hC8 : 8 ≤ C := by linarith
  have hC_pos : 0 < C := by linarith
  refine ⟨C, hC_pos, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1
    by_cases hnN1 : n < N₁
    · have hex_le_sq : extremalNumber n H ≤ n ^ 2 := by
        rw [← Fintype.card_fin n, extremalNumber_le_iff]
        intro G _ _
        have hsum : 2 * #G.edgeFinset ≤ n * n := by
          calc
            2 * #G.edgeFinset = ∑ v : Fin n, G.degree v := G.sum_degrees_eq_twice_card_edges.symm
            _ ≤ ∑ _v : Fin n, n := by
                refine Finset.sum_le_sum fun v _ ↦ ?_
                have hlt := G.degree_lt_card_verts v
                rw [Fintype.card_fin] at hlt
                omega
            _ = n * n := by simp
        rw [Fintype.card_fin, sq]
        omega
      have hn_le_N1 : (n : ℝ) ^ 2 ≤ (N₁ : ℝ) ^ 2 := by
        have h_cast : (n : ℝ) ≤ (N₁ : ℝ) := Nat.cast_le.mpr (le_of_lt hnN1)
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
      have h1_le_rpow : (1 : ℝ) ≤ (n : ℝ) ^ (1 + α) := by
        have hn1_cast : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        exact Real.one_le_rpow hn1_cast (by linarith)
      calc
        (extremalNumber n H : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hex_le_sq
        _ = (n : ℝ) ^ 2 := by push_cast; ring
        _ ≤ C := hn_le_N1.trans hC_ge_N1sq
        _ = C * 1 := (mul_one C).symm
        _ ≤ C * (n : ℝ) ^ (1 + α) := mul_le_mul_of_nonneg_left h1_le_rpow (le_of_lt hC_pos)
    push Not at hnN1
    have hn_ge_16M0 : 16 * M₀ + 1 ≤ n := le_trans (le_max_left _ _) hnN1
    have hn_ge_8L : 8 * L + 20 ≤ n := le_trans (le_max_right _ _) hnN1
    by_contra! h_contra
    have h_rhs_nonneg : 0 ≤ C * (n : ℝ) ^ (1 + α) := by positivity
    have h_lt_ex : C * (n : ℝ) ^ (1 + α) < (extremalNumber (Fintype.card (Fin n)) H : ℝ) := by
      simpa [Fintype.card_fin] using h_contra
    rw [lt_extremalNumber_iff_of_nonneg H h_rhs_nonneg] at h_lt_ex
    obtain ⟨G_raw, _, hGraw_free, hGraw_edges⟩ := h_lt_ex
    let target : ℕ := ⌊C * (n : ℝ) ^ (1 + α)⌋₊ + 1
    have h_target_le : target ≤ #G_raw.edgeFinset := by
      have hfl : ⌊C * (n : ℝ) ^ (1 + α)⌋₊ < #G_raw.edgeFinset :=
        (Nat.floor_lt h_rhs_nonneg).mpr hGraw_edges
      omega
    obtain ⟨E₀, hE₀_sub, hE₀_card⟩ := Finset.exists_subset_card_eq h_target_le
    let G₀ : SimpleGraph (Fin n) :=
      G_raw.deleteEdges ((G_raw.edgeFinset \ E₀ : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))
    have hG₀_le : G₀ ≤ G_raw := SimpleGraph.deleteEdges_le _
    have hG₀_free : H.Free G₀ := fun h_cont ↦ hGraw_free (h_cont.mono_right hG₀_le)
    have hG₀_edges_nat : #G₀.edgeFinset = target := by
      have h_eq : G₀.edgeFinset = E₀ := by
        dsimp [G₀]
        rw [SimpleGraph.edgeFinset_deleteEdges, Finset.sdiff_sdiff_eq_self hE₀_sub]
      rw [h_eq, hE₀_card]
    have hG₀_gt : C * (n : ℝ) ^ (1 + α) < (#G₀.edgeFinset : ℝ) := by
      rw [hG₀_edges_nat]
      dsimp [target]
      push_cast
      exact Nat.lt_floor_add_one _
    have hG₀_le_2C : (#G₀.edgeFinset : ℝ) ≤ 2 * C * (n : ℝ) ^ (1 + α) := by
      have h1_le_Cn : 1 ≤ C * (n : ℝ) ^ (1 + α) := by
        have h1_rpow : (1 : ℝ) ≤ (n : ℝ) ^ (1 + α) :=
          Real.one_le_rpow (by exact_mod_cast hn1) (by linarith)
        nlinarith
      have hfl_le : (⌊C * (n : ℝ) ^ (1 + α)⌋₊ : ℝ) ≤ C * (n : ℝ) ^ (1 + α) :=
        Nat.floor_le h_rhs_nonneg
      rw [hG₀_edges_nat]
      dsimp [target]
      push_cast
      linarith
    have h_ind_strict : ∀ U : Finset (Fin n), #U < n →
        (#(G₀.induce (U : Set (Fin n))).edgeFinset : ℝ) ≤ C * (#U : ℝ) ^ (1 + α) := by
      intro U hU_lt
      by_cases hU0 : #U = 0
      · have hU_empty : U = ∅ := Finset.card_eq_zero.mp hU0
        subst hU_empty
        have h_zero_edges : #(G₀.induce ((∅ : Finset (Fin n)) : Set (Fin n))).edgeFinset = 0 := by
          rw [← G₀.card_filter_edgeFinset_toFinset_subset ∅]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e he hsub
          rw [SimpleGraph.mem_edgeFinset] at he
          induction e with
          | h x _ => exact Finset.notMem_empty x (hsub (by simp))
        simp [h_zero_edges]
        positivity
      · have hU1 : 1 ≤ #U := by omega
        have hU_free : H.Free (G₀.induce (U : Set (Fin n))) :=
          fun h_cont ↦ hG₀_free (h_cont.trans ⟨Copy.induce G₀ (U : Set (Fin n))⟩)
        have h_ex := card_edgeFinset_le_extremalNumber hU_free
        have h_card_U : Fintype.card (U : Set (Fin n)) = #U := by simp
        rw [h_card_U] at h_ex
        exact (Nat.cast_le.mpr h_ex).trans (ih #U hU_lt hU1)
    have h_ind_all : ∀ U : Finset (Fin n),
        (#(G₀.induce (U : Set (Fin n))).edgeFinset : ℝ) ≤ 2 * C * (#U : ℝ) ^ (1 + α) := by
      intro U
      have hU_le_n : #U ≤ n := by simpa using U.card_le_univ
      rcases lt_or_eq_of_le hU_le_n with hU_lt | hU_eq
      · have h1 := h_ind_strict U hU_lt
        have h_nonneg : 0 ≤ C * (#U : ℝ) ^ (1 + α) := by positivity
        linarith
      · have h_sub_edges : #(G₀.induce (U : Set (Fin n))).edgeFinset ≤ #G₀.edgeFinset := by
          rw [← G₀.card_filter_edgeFinset_toFinset_subset U]
          exact Finset.card_filter_le _ _
        rw [hU_eq]
        exact (Nat.cast_le.mpr h_sub_edges).trans hG₀_le_2C
    obtain ⟨G₁, _, hG₁_le, hG₁_edges, hG₁_deg⟩ :=
      prune_high_degree_subgraph G₀ hα0 hC_pos hL32 hn_ge_8L h9L_bound h4L_bound
        hG₀_gt hG₀_le_2C h_ind_strict
    obtain ⟨G₂, _, hG₂_le, hG₂_bip, hG₂_half⟩ := exists_bipartite_subgraph_half_edges G₁
    have hG₂_edges : (1 / 4) * C * (n : ℝ) ^ (1 + α) < (#G₂.edgeFinset : ℝ) := by
      have h_half_real : (#G₁.edgeFinset : ℝ) ≤ 2 * (#G₂.edgeFinset : ℝ) := by
        exact_mod_cast hG₂_half
      linarith
    have hG₂_deg : ∀ v : Fin n, (G₂.degree v : ℝ) ≤ (L : ℝ) * C * (n : ℝ) ^ α := by
      intro v
      exact (Nat.cast_le.mpr ((Copy.ofLE G₂ G₁ hG₂_le).degree_le v)).trans (hG₁_deg v)
    obtain ⟨m, G_star, δ, hm_ge, h_host⟩ :=
      extract_almost_regular_host H G₀ G₂ hα0 hC₀1 hC_ge_8C0 hn1 hn_ge_16M0
        hG₀_free (hG₂_le.trans hG₁_le) hG₂_bip hG₂_edges hG₂_deg h_ind_all
    exact hM₀_spec m G_star δ hm_ge h_host

open scoped Classical in
/-- Deterministic strong-induction bipartite almost-regularization reduction for `extremalNumber`. -/
theorem extremalNumber_upper_of_bipartite_almost_regular {W : Type*} (H : SimpleGraph W)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (h_reg : ∀ K : ℝ, 1 ≤ K →
      ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ M₀ : ℕ, ∀ (m : ℕ) (G : SimpleGraph (Fin m)),
        M₀ ≤ m → G.IsBipartite → H.Free G →
        ∀ δ : ℝ, C₀ * (m : ℝ) ^ α ≤ δ →
          (∀ v : Fin m, δ ≤ (G.degree v : ℝ) ∧ (G.degree v : ℝ) ≤ K * δ) →
          (∀ U : Finset (Fin m),
            ((G.induce (U : Set (Fin m))).edgeFinset.card : ℝ) ≤
              256 * (δ / (m : ℝ) ^ α) * (U.card : ℝ) ^ (1 + α)) →
          False) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (extremalNumber n H : ℝ) ≤ C * (n : ℝ) ^ (1 + α) := by
  apply extremalNumber_upper_of_no_almost_regular_host H α hα0 hα1
  intro K hK
  obtain ⟨C₀, hC₀, M₀, hM₀⟩ := h_reg K hK
  refine ⟨C₀, hC₀, M₀, fun m G δ hm h_host ↦ ?_⟩
  exact hM₀ m G hm h_host.isBipartite h_host.free δ h_host.deg_lower_bound
    h_host.degree_bounds h_host.induce_edge_bound

end Erdos571
