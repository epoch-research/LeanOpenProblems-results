import FormalConjecturesUtil
import Submission.Regularization
import Submission.RootedGraph

/-!
# Turán Upper Bound for `Ψ^{(1)}(H)`

This file proves the Turán upper bound for the `k = 1` hub-attachment operator `psiFull 1 H`:
if `H` is a finite connected bipartite graph with `ex(n, H) ≤ C_H * n ^ (2 - 1 / ρ)` for some
`ρ ≥ 1`, then `ex(n, Ψ^{(1)}(H)) ≤ C * n ^ (2 - 1 / (ρ + 1))`.

The proof reduces via Jiang-Seiver regularization (`jiang_seiver_regularization`) to nonempty
`K`-almost-regular `Ψ^{(1)}(H)`-free graphs of minimum degree `δ ≥ 4`, counts simple 3-paths,
averages over random 4-colorings and endpoint pairs `(w₁, w₂)`, and applies the extremal bound
for `H` to the bipartite subgraph between colored neighborhoods of `w₁` and `w₂`.
-/

open SimpleGraph Finset

namespace Erdos571

/- ### Nonempty Almost-Regular Reduction -/

/-- For any `0 < ε`, there exists a natural number `p ≥ 4` such that `((p : ℝ) / 2) ^ ε ≥ 8`. -/
private lemma exists_param_p_psiOne {ε : ℝ} (hε0 : 0 < ε) :
    ∃ p : ℕ, 4 ≤ p ∧ 8 ≤ ((p : ℝ) / 2) ^ ε := by
  let k : ℕ := max 1 ⌈3 / ε⌉₊
  refine ⟨2 ^ (k + 1), ?_, ?_⟩
  · have hk1 : 1 ≤ k := le_max_left 1 _
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · have hk3 : 3 / ε ≤ (k : ℝ) := by
      calc
        3 / ε ≤ (⌈3 / ε⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (k : ℝ) := by exact_mod_cast le_max_right 1 ⌈3 / ε⌉₊
    have h3 : (3 : ℝ) ≤ (k : ℝ) * ε := by
      have := mul_le_mul_of_nonneg_right hk3 hε0.le
      rwa [div_mul_cancel₀ _ hε0.ne'] at this
    have hp_div : ((2 ^ (k + 1) : ℕ) : ℝ) / 2 = (2 : ℝ) ^ k := by
      push_cast
      rw [pow_succ, mul_div_cancel_right₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [hp_div, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((k : ℝ) * ε) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h3

/-- The cardinality of the subtype of a finset coerced to a set equals the finset cardinality. -/
private lemma fintype_card_coe_set_psiOne {V : Type*} (s : Finset V) :
    Fintype.card ↥(s : Set V) = s.card := by
  convert Fintype.card_coe s
  rfl

/-- Jiang-Seiver regularization reduction to nonempty `K`-almost-regular `H`-free graphs. -/
private theorem extremalNumber_le_of_almostRegular_nonempty
    {W : Type*} (H : SimpleGraph W) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hreg : ∀ K : ℕ, 1 ≤ K → ∃ δ₀ : ℕ, ∃ C_reg : ℝ, 0 < C_reg ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (δ : ℕ), 0 < Fintype.card V → H.Free G → δ₀ ≤ δ →
        (∀ v : V, δ ≤ G.degree v ∧ G.degree v ≤ K * δ) →
        (δ : ℝ) ≤ C_reg * (Fintype.card V : ℝ) ^ ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (extremalNumber n H : ℝ) ≤ C * (n : ℝ) ^ (1 + ε) := by
  obtain ⟨p, hp4, hp8⟩ := exists_param_p_psiOne hε0
  obtain ⟨δ₀, C_reg, hCreg_pos, hreg_K⟩ := hreg (80 * p) (by omega)
  let C : ℝ :=
    max (max 20 ((4 * (p : ℝ)) ^ (1 - ε) / 2)) (max (20 * (δ₀ : ℝ)) (20 * C_reg + 1))
  have hC20 : 20 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC_pos : 0 < C := by linarith
  have hCp : (4 * (p : ℝ)) ^ (1 - ε) ≤ 2 * C := by
    have : (4 * (p : ℝ)) ^ (1 - ε) / 2 ≤ C :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    linarith
  have hCδ₀ : 20 * (δ₀ : ℝ) ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCCreg : 20 * C_reg < C := by
    have : 20 * C_reg + 1 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  refine ⟨C, hC_pos, fun n => ?_⟩
  have hnonneg : 0 ≤ C * (n : ℝ) ^ (1 + ε) := by positivity
  conv_lhs => rw [← Fintype.card_fin n]
  rw [SimpleGraph.extremalNumber_le_iff_of_nonneg H hnonneg]
  intro G _ hfree
  by_contra hlt
  push Not at hlt
  have hE_pos : 0 < #G.edgeFinset := by
    have : (0 : ℝ) < (#G.edgeFinset : ℝ) := lt_of_le_of_lt hnonneg hlt
    exact_mod_cast this
  have hn_pos : 0 < Fintype.card (Fin n) := by
    by_contra h0
    have hn0 : n = 0 := by simpa using h0
    subst hn0
    have hempty : G.edgeFinset = ∅ := by
      ext e
      simp only [Finset.notMem_empty, iff_false]
      induction e using Sym2.ind with
      | _ a _ => exact Fin.elim0 a
    rw [hempty, Finset.card_empty] at hE_pos
    exact lt_irrefl 0 hE_pos
  have hE_le : C * (Fintype.card (Fin n) : ℝ) ^ (1 + ε) ≤ (#G.edgeFinset : ℝ) := by
    simpa [Fintype.card_fin] using hlt.le
  obtain ⟨S, δ, hS_ne, hS_deg, hS_δ⟩ :=
    jiang_seiver_regularization G hε0 hε1 hp4 hp8 hC20 hCp hn_pos hE_le
  have hS_free : H.Free (G.induce (S : Set (Fin n))) := by
    intro hcont
    exact hfree (hcont.trans ⟨SimpleGraph.Copy.induce G (S : Set (Fin n))⟩)
  have hS_card_pos : 0 < Fintype.card ↥(S : Set (Fin n)) := by
    rw [fintype_card_coe_set_psiOne]
    exact Finset.card_pos.mpr hS_ne
  have hS_card_ge1 : (1 : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast Finset.one_le_card.mpr hS_ne
  have hS_rpow_ge1 : (1 : ℝ) ≤ (S.card : ℝ) ^ ε :=
    Real.one_le_rpow hS_card_ge1 hε0.le
  have hδ₀_le_δ : δ₀ ≤ δ := by
    have : (δ₀ : ℝ) ≤ (δ : ℝ) := by
      calc
        (δ₀ : ℝ) ≤ C / 20 := by linarith
        _ = (C / 20) * 1 := by ring
        _ ≤ (C / 20) * (S.card : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_left hS_rpow_ge1 (by positivity)
        _ ≤ (δ : ℝ) := hS_δ
    exact_mod_cast this
  have hδ_le := hreg_K ↥(S : Set (Fin n)) (G.induce (S : Set (Fin n))) δ
    hS_card_pos hS_free hδ₀_le_δ hS_deg
  rw [fintype_card_coe_set_psiOne] at hδ_le
  have hS_rpow_pos : (0 : ℝ) < (S.card : ℝ) ^ ε := by
    have : (0 : ℝ) < (S.card : ℝ) := by linarith
    exact Real.rpow_pos_of_pos this ε
  have hC_le_Creg : C / 20 ≤ C_reg :=
    le_of_mul_le_mul_right (hS_δ.trans hδ_le) hS_rpow_pos
  linarith

/- ### Step A: Counting Simple 3-Paths -/

/-- Ordered simple 3-paths `(v₀, v₁, v₂, v₃)` in `G` (all four vertices pairwise distinct). -/
private def simpleP3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (V × V × V × V) :=
  Finset.univ.filter fun p =>
    G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2.1 ∧ G.Adj p.2.2.1 p.2.2.2 ∧
    p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2 ∧ p.2.1 ≠ p.2.2.2

private lemma sub_one_le_card_erase {α : Type*} [DecidableEq α] (s : Finset α) (a : α) :
    s.card - 1 ≤ (s.erase a).card := by
  by_cases ha : a ∈ s
  · rw [Finset.card_erase_of_mem ha]
  · rw [Finset.erase_eq_of_notMem ha]; omega

/-- A graph of minimum degree `δ ≥ 4` on `n` vertices contains at least `n * δ^3 / 4`
ordered simple 3-paths. -/
private lemma card_simpleP3_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ : ℕ} (hδ4 : 4 ≤ δ)
    (hmin : ∀ v : V, δ ≤ G.degree v) :
    Fintype.card V * δ ^ 3 ≤ 4 * (simpleP3 G).card := by
  let T : Finset (Σ _v0 : V, Σ _v1 : V, Σ _v2 : V, V) :=
    Finset.univ.sigma fun v0 : V =>
      (G.neighborFinset v0).sigma fun v1 =>
        ((G.neighborFinset v1).erase v0).sigma fun v2 =>
          ((G.neighborFinset v2).erase v0).erase v1
  have hT_le : T.card ≤ (simpleP3 G).card := by
    refine Finset.card_le_card_of_injOn
      (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2)) ?_ ?_
    · intro x hx
      simp only [T, Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_erase,
        SimpleGraph.mem_neighborFinset] at hx
      rcases hx with ⟨h01, ⟨h20, h12⟩, ⟨h31, h30, h23⟩⟩
      simp only [simpleP3, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨h01, h12, h23, h20.symm, h30.symm, h31.symm⟩
    · intro x _ y _ hxy
      rcases x with ⟨x0, x1, x2, x3⟩
      rcases y with ⟨y0, y1, y2, y3⟩
      simp only [Prod.mk.injEq] at hxy
      rcases hxy with ⟨rfl, rfl, rfl, rfl⟩
      rfl
  have hT_ge : Fintype.card V * (δ * ((δ - 1) * (δ - 2))) ≤ T.card := by
    simp only [T, Finset.card_sigma]
    calc
      Fintype.card V * (δ * ((δ - 1) * (δ - 2)))
        = ∑ _v0 : V, δ * ((δ - 1) * (δ - 2)) := by simp
      _ ≤ ∑ v0 : V, ∑ v1 ∈ G.neighborFinset v0,
            ∑ v2 ∈ (G.neighborFinset v1).erase v0,
              (((G.neighborFinset v2).erase v0).erase v1).card := by
          refine Finset.sum_le_sum fun v0 _ => ?_
          have h0 : δ ≤ (G.neighborFinset v0).card := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hmin v0
          calc
            δ * ((δ - 1) * (δ - 2))
              ≤ (G.neighborFinset v0).card * ((δ - 1) * (δ - 2)) :=
                Nat.mul_le_mul_right _ h0
            _ = ∑ _v1 ∈ G.neighborFinset v0, (δ - 1) * (δ - 2) := by simp
            _ ≤ ∑ v1 ∈ G.neighborFinset v0,
                  ∑ v2 ∈ (G.neighborFinset v1).erase v0,
                    (((G.neighborFinset v2).erase v0).erase v1).card := by
                refine Finset.sum_le_sum fun v1 _ => ?_
                have h1 : δ - 1 ≤ ((G.neighborFinset v1).erase v0).card := by
                  have hdeg1 := hmin v1
                  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg1
                  have he1 := sub_one_le_card_erase (G.neighborFinset v1) v0
                  omega
                calc
                  (δ - 1) * (δ - 2)
                    ≤ ((G.neighborFinset v1).erase v0).card * (δ - 2) :=
                      Nat.mul_le_mul_right _ h1
                  _ = ∑ _v2 ∈ (G.neighborFinset v1).erase v0, (δ - 2) := by simp
                  _ ≤ ∑ v2 ∈ (G.neighborFinset v1).erase v0,
                        (((G.neighborFinset v2).erase v0).erase v1).card := by
                      refine Finset.sum_le_sum fun v2 _ => ?_
                      have hdeg2 := hmin v2
                      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg2
                      have he1 := sub_one_le_card_erase (G.neighborFinset v2) v0
                      have he2 := sub_one_le_card_erase ((G.neighborFinset v2).erase v0) v1
                      omega
  have hpoly : δ ^ 3 ≤ 4 * (δ * ((δ - 1) * (δ - 2))) := by
    rcases Nat.exists_eq_add_of_le hδ4 with ⟨m, rfl⟩
    have hsub1 : 4 + m - 1 = 3 + m := by omega
    have hsub2 : 4 + m - 2 = 2 + m := by omega
    rw [hsub1, hsub2]
    have hsq : (4 + m) ^ 2 ≤ 4 * ((3 + m) * (2 + m)) := by nlinarith
    calc
      (4 + m) ^ 3 = (4 + m) * (4 + m) ^ 2 := by ring
      _ ≤ (4 + m) * (4 * ((3 + m) * (2 + m))) := Nat.mul_le_mul_left _ hsq
      _ = 4 * ((4 + m) * ((3 + m) * (2 + m))) := by ring
  calc
    Fintype.card V * δ ^ 3
      ≤ Fintype.card V * (4 * (δ * ((δ - 1) * (δ - 2)))) := Nat.mul_le_mul_left _ hpoly
    _ = 4 * (Fintype.card V * (δ * ((δ - 1) * (δ - 2)))) := by ring
    _ ≤ 4 * T.card := Nat.mul_le_mul_left 4 hT_ge
    _ ≤ 4 * (simpleP3 G).card := Nat.mul_le_mul_left 4 hT_le

/- ### Step B: Averaging Over 4-Colorings -/

/-- Simple 3-paths properly colored `0 - 1 - 2 - 3` by `χ : V → Fin 4`. -/
private def coloredP3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : V → Fin 4) : Finset (V × V × V × V) :=
  (simpleP3 G).filter fun p =>
    χ p.1 = 0 ∧ χ p.2.1 = 1 ∧ χ p.2.2.1 = 2 ∧ χ p.2.2.2 = 3

/-- The number of 4-colorings `χ : V → Fin 4` sending four pairwise distinct vertices to
`0, 1, 2, 3` satisfies `256 * count = 4 ^ |V|`. -/
private lemma card_colorings_fixing_four {V : Type*} [Fintype V] [DecidableEq V]
    {v0 v1 v2 v3 : V} (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3) :
    256 * (Finset.univ.filter fun χ : V → Fin 4 =>
      χ v0 = 0 ∧ χ v1 = 1 ∧ χ v2 = 2 ∧ χ v3 = 3).card = 4 ^ Fintype.card V := by
  let Q : Finset V := {v0, v1, v2, v3}
  have hQ_card : Q.card = 4 := by
    simp [Q, h01, h02, h03, h12, h13, h23]
  have hbij :
      (Finset.univ.filter fun χ : V → Fin 4 =>
        χ v0 = 0 ∧ χ v1 = 1 ∧ χ v2 = 2 ∧ χ v3 = 3).card =
      (Finset.univ : Finset ({v : V // v ∉ Q} → Fin 4)).card := by
    refine Finset.card_bij (fun χ _ x => χ x.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro χ₁ hχ₁ χ₂ hχ₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ₁ hχ₂
      funext v
      by_cases hv0 : v = v0
      · subst hv0; rw [hχ₁.1, hχ₂.1]
      · by_cases hv1 : v = v1
        · subst hv1; rw [hχ₁.2.1, hχ₂.2.1]
        · by_cases hv2 : v = v2
          · subst hv2; rw [hχ₁.2.2.1, hχ₂.2.2.1]
          · by_cases hv3 : v = v3
            · subst hv3; rw [hχ₁.2.2.2, hχ₂.2.2.2]
            · have hvQ : v ∉ Q := by simp [Q, hv0, hv1, hv2, hv3]
              exact congrFun heq ⟨v, hvQ⟩
    · intro g _
      let χ : V → Fin 4 := fun v =>
        if v = v0 then 0
        else if v = v1 then 1
        else if v = v2 then 2
        else if v = v3 then 3
        else if hv : v ∉ Q then g ⟨v, hv⟩ else 0
      refine ⟨χ, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp [χ]
        · simp [χ, h01.symm]
        · simp [χ, h02.symm, h12.symm]
        · simp [χ, h03.symm, h13.symm, h23.symm]
      · funext ⟨v, hv⟩
        have hv0 : v ≠ v0 := fun h => hv (by simp [Q, h])
        have hv1 : v ≠ v1 := fun h => hv (by simp [Q, h])
        have hv2 : v ≠ v2 := fun h => hv (by simp [Q, h])
        have hv3 : v ≠ v3 := fun h => hv (by simp [Q, h])
        simp [χ, hv0, hv1, hv2, hv3, hv]
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hsum : Q.card + Fintype.card {v : V // v ∉ Q} = Fintype.card V := by
    have hc := Fintype.card_subtype_compl (fun v : V => v ∈ Q)
    have hq : Fintype.card {v : V // v ∈ Q} = Q.card := Fintype.card_coe Q
    have hle : Q.card ≤ Fintype.card V := by simpa using Finset.card_le_univ Q
    omega
  rw [hQ_card] at hsum
  calc
    256 * 4 ^ Fintype.card {v : V // v ∉ Q}
      = 4 ^ 4 * 4 ^ Fintype.card {v : V // v ∉ Q} := by norm_num
    _ = 4 ^ (4 + Fintype.card {v : V // v ∉ Q}) := (pow_add 4 4 _).symm
    _ = 4 ^ Fintype.card V := by rw [hsum]

/-- There exists a 4-coloring `χ : V → Fin 4` capturing at least `|V| * δ^3 / 1024`
ordered simple 3-paths. -/
private lemma exists_coloring_coloredP3_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ : ℕ} (hδ4 : 4 ≤ δ)
    (hmin : ∀ v : V, δ ≤ G.degree v) :
    ∃ χ : V → Fin 4, Fintype.card V * δ ^ 3 ≤ 1024 * (coloredP3 G χ).card := by
  have hdouble :
      256 * ∑ χ : V → Fin 4, (coloredP3 G χ).card =
        (simpleP3 G).card * 4 ^ Fintype.card V := by
    have hswap :
        ∑ χ : V → Fin 4, (coloredP3 G χ).card =
          ∑ p ∈ simpleP3 G, (Finset.univ.filter fun χ : V → Fin 4 =>
            χ p.1 = 0 ∧ χ p.2.1 = 1 ∧ χ p.2.2.1 = 2 ∧ χ p.2.2.2 = 3).card := by
      simp_rw [coloredP3, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hswap, Finset.mul_sum]
    have hterm :
        ∀ p ∈ simpleP3 G,
          256 * (Finset.univ.filter fun χ : V → Fin 4 =>
            χ p.1 = 0 ∧ χ p.2.1 = 1 ∧ χ p.2.2.1 = 2 ∧ χ p.2.2.2 = 3).card =
            4 ^ Fintype.card V := by
      intro p hp
      simp only [simpleP3, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨h01, h12, h23, hne02, hne03, hne13⟩
      exact card_colorings_fixing_four
        (G.ne_of_adj h01) hne02 hne03 (G.ne_of_adj h12) hne13 (G.ne_of_adj h23)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  obtain ⟨χ, _, hχ_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (V → Fin 4))
      (fun χ => (coloredP3 G χ).card) Finset.univ_nonempty
  have hsum_le :
      ∑ χ' : V → Fin 4, (coloredP3 G χ').card ≤ 4 ^ Fintype.card V * (coloredP3 G χ).card := by
    calc
      ∑ χ' : V → Fin 4, (coloredP3 G χ').card
        ≤ ∑ _χ' : V → Fin 4, (coloredP3 G χ).card :=
          Finset.sum_le_sum fun χ' _ => hχ_max χ' (Finset.mem_univ χ')
      _ = Fintype.card (V → Fin 4) * (coloredP3 G χ).card := by simp
      _ = 4 ^ Fintype.card V * (coloredP3 G χ).card := by
          rw [Fintype.card_fun, Fintype.card_fin]
  have hP3_le : (simpleP3 G).card ≤ 256 * (coloredP3 G χ).card := by
    have hmul :
        (simpleP3 G).card * 4 ^ Fintype.card V ≤
          (256 * (coloredP3 G χ).card) * 4 ^ Fintype.card V := by
      calc
        (simpleP3 G).card * 4 ^ Fintype.card V
          = 256 * ∑ χ' : V → Fin 4, (coloredP3 G χ').card := hdouble.symm
        _ ≤ 256 * (4 ^ Fintype.card V * (coloredP3 G χ).card) := Nat.mul_le_mul_left 256 hsum_le
        _ = (256 * (coloredP3 G χ).card) * 4 ^ Fintype.card V := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  have hbase := card_simpleP3_ge G hδ4 hmin
  refine ⟨χ, ?_⟩
  calc
    Fintype.card V * δ ^ 3 ≤ 4 * (simpleP3 G).card := hbase
    _ ≤ 4 * (256 * (coloredP3 G χ).card) := Nat.mul_le_mul_left 4 hP3_le
    _ = 1024 * (coloredP3 G χ).card := by ring

/- ### Step C: Averaging Over Endpoint Pairs -/

/-- Oriented edges `(u, v)` between color-1 neighbors of `w₁` and color-2 neighbors of `w₂`. -/
private def midEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : V → Fin 4) (w1 w2 : V) : Finset (V × V) :=
  (G.neighborFinset w1 ×ˢ G.neighborFinset w2).filter fun uv =>
    χ uv.1 = 1 ∧ χ uv.2 = 2 ∧ G.Adj uv.1 uv.2

/-- Averaging over endpoint pairs `(w₁, w₂) ∈ V₀ × V₃` finds a pair whose colored neighborhoods
have at least `δ^3 / (1024 * n)` edges between them. -/
private lemma exists_endpoints_midEdges_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : V → Fin 4) {δ : ℕ}
    (hV : 0 < Fintype.card V) (hδ4 : 4 ≤ δ)
    (hcol : Fintype.card V * δ ^ 3 ≤ 1024 * (coloredP3 G χ).card) :
    ∃ w1 w2 : V, χ w1 = 0 ∧ χ w2 = 3 ∧
      δ ^ 3 ≤ 1024 * Fintype.card V * (midEdges G χ w1 w2).card := by
  let V0 : Finset V := Finset.univ.filter fun v : V => χ v = 0
  let V3 : Finset V := Finset.univ.filter fun v : V => χ v = 3
  let M : Finset (Σ _w : V × V, V × V) :=
    (V0 ×ˢ V3).sigma fun w => midEdges G χ w.1 w.2
  have hcol_le_M : (coloredP3 G χ).card ≤ M.card := by
    refine Finset.card_le_card_of_injOn
      (fun p => ⟨(p.1, p.2.2.2), (p.2.1, p.2.2.1)⟩) ?_ ?_
    · intro p hp
      simp only [coloredP3, simpleP3, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp
      rcases hp with ⟨⟨h01, h12, h23, _, _, _⟩, hχ0, hχ1, hχ2, hχ3⟩
      simp only [M, V0, V3, midEdges, Finset.mem_coe, Finset.mem_sigma, Finset.mem_product,
        Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      exact ⟨⟨hχ0, hχ3⟩, ⟨h01, h23.symm⟩, hχ1, hχ2, h12⟩
    · intro p₁ _ p₂ _ h
      rcases p₁ with ⟨a0, a1, a2, a3⟩
      rcases p₂ with ⟨b0, b1, b2, b3⟩
      simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at h
      rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      rfl
  have hM_card : M.card = ∑ w ∈ V0 ×ˢ V3, (midEdges G χ w.1 w.2).card := by
    simp [M]
  have hne : (V0 ×ˢ V3).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hM0 : M.card = 0 := by rw [hM_card, hempty, Finset.sum_empty]
    have hcol0 : (coloredP3 G χ).card = 0 := Nat.le_zero.mp (hcol_le_M.trans_eq hM0)
    rw [hcol0, mul_zero] at hcol
    have hpos : 0 < Fintype.card V * δ ^ 3 := by positivity
    omega
  obtain ⟨w, hw_mem, hw_max⟩ :=
    Finset.exists_max_image (V0 ×ˢ V3) (fun w => (midEdges G χ w.1 w.2).card) hne
  have hV03_le : (V0 ×ˢ V3).card ≤ Fintype.card V * Fintype.card V := by
    rw [Finset.card_product]
    exact Nat.mul_le_mul (Finset.card_le_univ V0) (Finset.card_le_univ V3)
  have hcol_le :
      (coloredP3 G χ).card ≤ Fintype.card V * Fintype.card V * (midEdges G χ w.1 w.2).card := by
    calc
      (coloredP3 G χ).card ≤ M.card := hcol_le_M
      _ = ∑ w' ∈ V0 ×ˢ V3, (midEdges G χ w'.1 w'.2).card := hM_card
      _ ≤ ∑ _w' ∈ V0 ×ˢ V3, (midEdges G χ w.1 w.2).card :=
          Finset.sum_le_sum fun w' hw' => hw_max w' hw'
      _ = (V0 ×ˢ V3).card * (midEdges G χ w.1 w.2).card := by simp
      _ ≤ Fintype.card V * Fintype.card V * (midEdges G χ w.1 w.2).card :=
          Nat.mul_le_mul_right _ hV03_le
  have hmul :
      Fintype.card V * δ ^ 3 ≤
        Fintype.card V * (1024 * Fintype.card V * (midEdges G χ w.1 w.2).card) := by
    calc
      Fintype.card V * δ ^ 3 ≤ 1024 * (coloredP3 G χ).card := hcol
      _ ≤ 1024 * (Fintype.card V * Fintype.card V * (midEdges G χ w.1 w.2).card) :=
          Nat.mul_le_mul_left 1024 hcol_le
      _ = Fintype.card V * (1024 * Fintype.card V * (midEdges G χ w.1 w.2).card) := by ring
  simp only [V0, V3, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hw_mem
  exact ⟨w.1, w.2, hw_mem.1, hw_mem.2, Nat.le_of_mul_le_mul_left hmul hV⟩

/- ### Step D: The Bipartite Neighborhood Graph Is `H`-Free -/

/-- The bipartite subgraph of `G` on `U ∪ W` keeping only edges between `U` and `W`. -/
private def midGraph {V : Type*} [DecidableEq V] (G : SimpleGraph V) (U W : Finset V) :
    SimpleGraph ↥(U ∪ W) where
  Adj x y := (x.1 ∈ U ∧ y.1 ∈ W ∧ G.Adj x.1 y.1) ∨ (x.1 ∈ W ∧ y.1 ∈ U ∧ G.Adj x.1 y.1)
  symm := ⟨by
    intro x y h
    rcases h with ⟨hx, hy, hadj⟩ | ⟨hx, hy, hadj⟩
    · exact Or.inr ⟨hy, hx, hadj.symm⟩
    · exact Or.inl ⟨hy, hx, hadj.symm⟩⟩
  loopless := ⟨by
    intro x h
    rcases h with ⟨_, _, hadj⟩ | ⟨_, _, hadj⟩ <;> exact G.loopless.irrefl x.1 hadj⟩

private instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U W : Finset V) : DecidableRel (midGraph G U W).Adj := by
  intro x y
  unfold midGraph
  dsimp only
  infer_instance

/-- When `U = N(w₁) ∩ χ⁻¹(1)` and `W = N(w₂) ∩ χ⁻¹(2)`, the edges of `midGraph G U W` are in
bijection with `midEdges G χ w₁ w₂`. -/
private lemma card_edgeFinset_midGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : V → Fin 4) (w1 w2 : V) :
    let U := (G.neighborFinset w1).filter (fun u => χ u = 1)
    let W := (G.neighborFinset w2).filter (fun v => χ v = 2)
    (midEdges G χ w1 w2).card = #(midGraph G U W).edgeFinset := by
  intro U W
  have hdisj : Disjoint U W := by
    rw [Finset.disjoint_left]
    intro x hxU hxW
    have h1 : χ x = 1 := (Finset.mem_filter.mp hxU).2
    have h2 : χ x = 2 := (Finset.mem_filter.mp hxW).2
    rw [h1] at h2
    exact absurd h2 (by decide)
  refine Finset.card_bij
    (fun uv huv =>
      have hu : uv.1 ∈ U := by
        simp only [midEdges, Finset.mem_filter, Finset.mem_product] at huv
        exact Finset.mem_filter.mpr ⟨huv.1.1, huv.2.1⟩
      have hv : uv.2 ∈ W := by
        simp only [midEdges, Finset.mem_filter, Finset.mem_product] at huv
        exact Finset.mem_filter.mpr ⟨huv.1.2, huv.2.2.1⟩
      s(⟨uv.1, Finset.mem_union_left W hu⟩, ⟨uv.2, Finset.mem_union_right U hv⟩))
    ?_ ?_ ?_
  · intro uv huv
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    simp only [midEdges, Finset.mem_filter, Finset.mem_product] at huv
    exact Or.inl ⟨Finset.mem_filter.mpr ⟨huv.1.1, huv.2.1⟩,
      Finset.mem_filter.mpr ⟨huv.1.2, huv.2.2.1⟩, huv.2.2.2⟩
  · intro uv₁ huv₁ uv₂ huv₂ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2)
    · have hu1 : uv₁.1 ∈ U := by
        simp only [midEdges, Finset.mem_filter, Finset.mem_product] at huv₁
        exact Finset.mem_filter.mpr ⟨huv₁.1.1, huv₁.2.1⟩
      have hv2 : uv₂.2 ∈ W := by
        simp only [midEdges, Finset.mem_filter, Finset.mem_product] at huv₂
        exact Finset.mem_filter.mpr ⟨huv₂.1.2, huv₂.2.2.1⟩
      have hval : uv₁.1 = uv₂.2 := congrArg Subtype.val h1
      exact False.elim (Finset.disjoint_left.mp hdisj hu1 (hval ▸ hv2))
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeSet] at he
      rcases he with ⟨hxU, hyW, hadj⟩ | ⟨hxW, hyU, hadj⟩
      · refine ⟨(x.1, y.1), ?_, ?_⟩
        · simp only [midEdges, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨(Finset.mem_filter.mp hxU).1, (Finset.mem_filter.mp hyW).1⟩,
            (Finset.mem_filter.mp hxU).2, (Finset.mem_filter.mp hyW).2, hadj⟩
        · rfl
      · refine ⟨(y.1, x.1), ?_, ?_⟩
        · simp only [midEdges, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨(Finset.mem_filter.mp hyU).1, (Finset.mem_filter.mp hxW).1⟩,
            (Finset.mem_filter.mp hyU).2, (Finset.mem_filter.mp hxW).2, hadj.symm⟩
        · exact Sym2.eq_swap

/-- Lifting a copy of `H` in `midGraph G U W` whose sides are adjacent to two distinct external
hubs `hub1, hub2 ∉ U ∪ W` to a copy of `psiFull 1 H` in `G`. -/
private def copy_psiFull_one_of_copy_midGraph
    (H : BipartiteGraph) {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U W : Finset V} {hub1 hub2 : V}
    (hhub_ne : hub1 ≠ hub2)
    (hhub1_notMem : hub1 ∉ U ∪ W)
    (hhub2_notMem : hub2 ∉ U ∪ W)
    (φ : Copy H.graph (midGraph G U W))
    (hA : ∀ u ∈ H.sideA, G.Adj (φ u).1 hub1)
    (hB : ∀ v ∈ H.sideB, G.Adj (φ v).1 hub2) :
    Copy (psiFull 1 H) G where
  toHom :=
    { toFun := fun
        | Sum.inl v => (φ v).1
        | Sum.inr (Sum.inl (_, i)) => Fin.elim0 i
        | Sum.inr (Sum.inr false) => hub1
        | Sum.inr (Sum.inr true) => hub2
      map_rel' := by
        intro x y hxy
        rcases x with u | ⟨_, i⟩ | b <;> rcases y with v | ⟨_, j⟩ | b'
        · have hadj := φ.toHom.map_rel hxy.2
          rcases hadj with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact h
        · exact Fin.elim0 j
        · cases b' with
          | false => exact hA u hxy
          | true => exact hB u hxy
        · exact Fin.elim0 i
        · exact Fin.elim0 i
        · exact Fin.elim0 i
        · cases b with
          | false => exact (hA v hxy).symm
          | true => exact (hB v hxy).symm
        · exact Fin.elim0 j
        · cases b <;> cases b' <;> exact False.elim hxy }
  injective' := by
    intro x y hxy
    rcases x with u | ⟨_, i⟩ | b <;> rcases y with v | ⟨_, j⟩ | b'
    · exact congrArg Sum.inl (φ.injective (Subtype.ext hxy))
    · exact Fin.elim0 j
    · cases b' with
      | false =>
        change (φ u).1 = hub1 at hxy
        exact False.elim (hhub1_notMem (hxy ▸ (φ u).2))
      | true =>
        change (φ u).1 = hub2 at hxy
        exact False.elim (hhub2_notMem (hxy ▸ (φ u).2))
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · cases b with
      | false =>
        change hub1 = (φ v).1 at hxy
        exact False.elim (hhub1_notMem (hxy.symm ▸ (φ v).2))
      | true =>
        change hub2 = (φ v).1 at hxy
        exact False.elim (hhub2_notMem (hxy.symm ▸ (φ v).2))
    · exact Fin.elim0 j
    · cases b <;> cases b'
      · rfl
      · exact False.elim (hhub_ne hxy)
      · exact False.elim (hhub_ne hxy.symm)
      · rfl

/-- If `G` is `Ψ^{(1)}(H)`-free, then the bipartite neighborhood graph `midGraph G U W` between
color-1 neighbors of `w₁` (color 0) and color-2 neighbors of `w₂` (color 3) is `H`-free. -/
private lemma free_midGraph_of_free_psiFull_one
    (H : BipartiteGraph) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : V → Fin 4) {w1 w2 : V}
    (hw1 : χ w1 = 0) (hw2 : χ w2 = 3)
    (hfree : (psiFull 1 H).Free G) :
    let U := (G.neighborFinset w1).filter (fun u => χ u = 1)
    let W := (G.neighborFinset w2).filter (fun v => χ v = 2)
    H.graph.Free (midGraph G U W) := by
  intro U W ⟨φ⟩
  have hdisj : Disjoint U W := by
    rw [Finset.disjoint_left]
    intro x hxU hxW
    have h1 : χ x = 1 := (Finset.mem_filter.mp hxU).2
    have h2 : χ x = 2 := (Finset.mem_filter.mp hxW).2
    rw [h1] at h2
    exact absurd h2 (by decide)
  have hw_ne : w1 ≠ w2 := by
    intro h; rw [h, hw2] at hw1; exact absurd hw1 (by decide)
  have hw1_notMem : w1 ∉ U ∪ W := by
    simp only [U, W, Finset.mem_union, Finset.mem_filter, hw1]
    rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact absurd h (by decide)
  have hw2_notMem : w2 ∉ U ∪ W := by
    simp only [U, W, Finset.mem_union, Finset.mem_filter, hw2]
    rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact absurd h (by decide)
  -- Along every edge of `H`, both `· ∈ H.sideA` and `(φ ·).1 ∈ U` flip truth values,
  -- so their equivalence is invariant along walks of the connected graph `H`.
  let P : H.V → Prop := fun v => v ∈ H.sideA ↔ (φ v).1 ∈ U
  have hP_step : ∀ {a b : H.V}, H.graph.Adj a b → (P a ↔ P b) := by
    intro a b hab
    have hside : a ∈ H.sideA ↔ b ∉ H.sideA := by
      rcases H.bipartite_adj a b hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨fun _ => H.not_mem_sideA_of_mem_sideB hb, fun _ => ha⟩
      · exact ⟨fun h => False.elim (H.not_mem_sideA_of_mem_sideB ha h), fun h => False.elim (h hb)⟩
    have hφ : (φ a).1 ∈ U ↔ (φ b).1 ∉ U := by
      rcases φ.toHom.map_rel hab with ⟨haU, hbW, _⟩ | ⟨haW, hbU, _⟩
      · exact ⟨fun _ => Finset.disjoint_right.mp hdisj hbW, fun _ => haU⟩
      · exact ⟨fun h => False.elim (Finset.disjoint_right.mp hdisj haW h),
          fun h => False.elim (h hbU)⟩
    show (a ∈ H.sideA ↔ (φ a).1 ∈ U) ↔ (b ∈ H.sideA ↔ (φ b).1 ∈ U)
    rw [hside, hφ, not_iff_not]
  have hP_walk : ∀ {a b : H.V}, H.graph.Walk a b → (P a ↔ P b) := by
    intro a b p
    induction p with
    | nil => exact Iff.rfl
    | cons hadj _ ih => exact (hP_step hadj).trans ih
  obtain ⟨v₀⟩ := H.connected.nonempty
  have hP_all : ∀ v : H.V, P v₀ ↔ P v := fun v =>
    (H.connected v₀ v).elim hP_walk
  have hU_adj : ∀ {x : ↥(U ∪ W)}, x.1 ∈ U → G.Adj x.1 w1 := by
    intro x hxU
    exact ((G.mem_neighborFinset w1 x.1).mp (Finset.mem_filter.mp hxU).1).symm
  have hW_adj : ∀ {x : ↥(U ∪ W)}, x.1 ∈ W → G.Adj x.1 w2 := by
    intro x hxW
    exact ((G.mem_neighborFinset w2 x.1).mp (Finset.mem_filter.mp hxW).1).symm
  have hnotU_W : ∀ {x : ↥(U ∪ W)}, x.1 ∉ U → x.1 ∈ W := by
    intro x hx
    exact (Finset.mem_union.mp x.2).resolve_left hx
  by_cases h0 : P v₀
  · refine hfree ⟨copy_psiFull_one_of_copy_midGraph H hw_ne hw1_notMem hw2_notMem φ ?_ ?_⟩
    · intro u huA
      exact hU_adj (((hP_all u).mp h0).mp huA)
    · intro v hvB
      have hv_notA : v ∉ H.sideA := H.not_mem_sideA_of_mem_sideB hvB
      have hv_notU : (φ v).1 ∉ U := fun h => hv_notA (((hP_all v).mp h0).mpr h)
      exact hW_adj (hnotU_W hv_notU)
  · refine hfree ⟨copy_psiFull_one_of_copy_midGraph H hw_ne.symm hw2_notMem hw1_notMem φ ?_ ?_⟩
    · intro u huA
      have hu_notP : ¬ P u := fun h => h0 ((hP_all u).mpr h)
      have hu_notU : (φ u).1 ∉ U := fun h => hu_notP ⟨fun _ => h, fun _ => huA⟩
      exact hW_adj (hnotU_W hu_notU)
    · intro v hvB
      have hv_notA : v ∉ H.sideA := H.not_mem_sideA_of_mem_sideB hvB
      have hv_notP : ¬ P v := fun h => h0 ((hP_all v).mpr h)
      have hv_U : (φ v).1 ∈ U := by
        by_contra hv_notU
        exact hv_notP ⟨fun h => False.elim (hv_notA h), fun h => False.elim (hv_notU h)⟩
      exact hU_adj hv_U

/- ### Step E: Main Theorem `psiOne_extremalNumber_upper` -/

/-- If a connected bipartite graph `H` satisfies `ex(n, H) ≤ C_H * n ^ (2 - 1 / ρ)` for some
`ρ ≥ 1`, then `ex(n, Ψ^{(1)}(H)) ≤ C * n ^ (2 - 1 / (ρ + 1))`. -/
theorem psiOne_extremalNumber_upper
    (H : BipartiteGraph) {ρ : ℝ} (hρ : 1 ≤ ρ) {C_H : ℝ} (hCH : 0 < C_H)
    (hH : ∀ n : ℕ, (extremalNumber n H.graph : ℝ) ≤ C_H * (n : ℝ) ^ (2 - 1 / ρ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (extremalNumber n (psiFull 1 H) : ℝ) ≤ C * (n : ℝ) ^ (2 - 1 / (ρ + 1)) := by
  let ε : ℝ := ρ / (ρ + 1)
  have hρ_pos : 0 < ρ := by linarith
  have hρ1_pos : 0 < ρ + 1 := by linarith
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by
    dsimp only [ε]
    rw [div_lt_one hρ1_pos]
    linarith
  have hexp_eq : 1 + ε = 2 - 1 / (ρ + 1) := by
    dsimp only [ε]
    field_simp [hρ1_pos.ne']
    ring
  have hexp_H_nonneg : 0 ≤ 2 - 1 / ρ := by
    have hinv : 1 / ρ ≤ 1 := by rw [div_le_one hρ_pos]; exact hρ
    linarith
  suffices h : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (extremalNumber n (psiFull 1 H) : ℝ) ≤ C * (n : ℝ) ^ (1 + ε) by
    simpa only [hexp_eq] using h
  refine extremalNumber_le_of_almostRegular_nonempty (psiFull 1 H) hε0 hε1 ?_
  intro K hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  let A : ℝ := 1024 * C_H * (2 * (K : ℝ)) ^ (2 - 1 / ρ)
  have hA_pos : 0 < A := by positivity
  refine ⟨4, A ^ ε, Real.rpow_pos_of_pos hA_pos ε, ?_⟩
  intro V _ _ G _ δ hV hfree hδ4 hdeg
  obtain ⟨χ, hcol⟩ := exists_coloring_coloredP3_ge G hδ4 (fun v => (hdeg v).1)
  obtain ⟨w1, w2, hw1, hw2, hmid⟩ := exists_endpoints_midEdges_ge G χ hV hδ4 hcol
  let U := (G.neighborFinset w1).filter (fun u => χ u = 1)
  let W := (G.neighborFinset w2).filter (fun v => χ v = 2)
  have hfree_mid : H.graph.Free (midGraph G U W) :=
    free_midGraph_of_free_psiFull_one H G χ hw1 hw2 hfree
  have hmid_edges : (midEdges G χ w1 w2).card ≤ extremalNumber (U ∪ W).card H.graph := by
    rw [card_edgeFinset_midGraph G χ w1 w2]
    have hle := SimpleGraph.card_edgeFinset_le_extremalNumber (G := midGraph G U W) hfree_mid
    rwa [Fintype.card_coe] at hle
  have hcard_UW : (U ∪ W).card ≤ 2 * K * δ := by
    have hU : U.card ≤ K * δ := by
      calc
        U.card ≤ (G.neighborFinset w1).card := Finset.card_filter_le _ _
        _ = G.degree w1 := G.card_neighborFinset_eq_degree w1
        _ ≤ K * δ := (hdeg w1).2
    have hW : W.card ≤ K * δ := by
      calc
        W.card ≤ (G.neighborFinset w2).card := Finset.card_filter_le _ _
        _ = G.degree w2 := G.card_neighborFinset_eq_degree w2
        _ ≤ K * δ := (hdeg w2).2
    calc
      (U ∪ W).card ≤ U.card + W.card := Finset.card_union_le U W
      _ ≤ K * δ + K * δ := Nat.add_le_add hU hW
      _ = 2 * K * δ := by ring
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast (by omega : 0 < δ)
  have hmid_real :
      ((midEdges G χ w1 w2).card : ℝ) ≤
        C_H * ((2 * (K : ℝ)) ^ (2 - 1 / ρ) * (δ : ℝ) ^ (2 - 1 / ρ)) := by
    have h1 : ((midEdges G χ w1 w2).card : ℝ) ≤ (extremalNumber (U ∪ W).card H.graph : ℝ) := by
      exact_mod_cast hmid_edges
    have h2 : (extremalNumber (U ∪ W).card H.graph : ℝ) ≤
        C_H * ((U ∪ W).card : ℝ) ^ (2 - 1 / ρ) := hH (U ∪ W).card
    have h3 : ((U ∪ W).card : ℝ) ≤ 2 * (K : ℝ) * (δ : ℝ) := by
      exact_mod_cast hcard_UW
    have h4 : ((U ∪ W).card : ℝ) ^ (2 - 1 / ρ) ≤ (2 * (K : ℝ) * (δ : ℝ)) ^ (2 - 1 / ρ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) h3 hexp_H_nonneg
    rw [Real.mul_rpow (by positivity) hδ_pos.le] at h4
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h4 hCH.le))
  have hδ3_real : (δ : ℝ) ^ 3 ≤ (A * (Fintype.card V : ℝ)) * (δ : ℝ) ^ (2 - 1 / ρ) := by
    have h0 : (δ : ℝ) ^ 3 ≤ 1024 * (Fintype.card V : ℝ) * ((midEdges G χ w1 w2).card : ℝ) := by
      exact_mod_cast hmid
    calc
      (δ : ℝ) ^ 3
        ≤ 1024 * (Fintype.card V : ℝ) * ((midEdges G χ w1 w2).card : ℝ) := h0
      _ ≤ 1024 * (Fintype.card V : ℝ) *
            (C_H * ((2 * (K : ℝ)) ^ (2 - 1 / ρ) * (δ : ℝ) ^ (2 - 1 / ρ))) :=
          mul_le_mul_of_nonneg_left hmid_real (by positivity)
      _ = (A * (Fintype.card V : ℝ)) * (δ : ℝ) ^ (2 - 1 / ρ) := by dsimp only [A]; ring
  have hδ3_split : (δ : ℝ) ^ 3 = (δ : ℝ) ^ (1 + 1 / ρ) * (δ : ℝ) ^ (2 - 1 / ρ) := by
    rw [← Real.rpow_add hδ_pos]
    have h3 : (1 + 1 / ρ) + (2 - 1 / ρ) = (3 : ℝ) := by ring
    rw [h3]
    exact (Real.rpow_natCast (δ : ℝ) 3).symm
  rw [hδ3_split] at hδ3_real
  have hδ_pow : (δ : ℝ) ^ (1 + 1 / ρ) ≤ A * (Fintype.card V : ℝ) :=
    le_of_mul_le_mul_right hδ3_real (Real.rpow_pos_of_pos hδ_pos _)
  have hpow_le :=
    Real.rpow_le_rpow (Real.rpow_nonneg hδ_pos.le _) hδ_pow hε0.le
  rw [← Real.rpow_mul hδ_pos.le, Real.mul_rpow hA_pos.le (Nat.cast_nonneg _)] at hpow_le
  have hexp_mul : (1 + 1 / ρ) * ε = 1 := by
    dsimp only [ε]
    field_simp [hρ_pos.ne', hρ1_pos.ne']
  rw [hexp_mul, Real.rpow_one] at hpow_le
  exact hpow_le

end Erdos571
