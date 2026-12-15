import FormalConjecturesUtil
import Submission.Regularization
import Submission.RootedGraph
import Submission.GoodPaths
import Submission.PsiOneUpper

/-!
# Turán Upper Bound for `Ψ^{(k)}(H)` (`k ≥ 2`) and `rootedForRat`

This file proves:
1. `psiK_extremalNumber_upper`: for `k ≥ 2` and any connected bipartite graph `H` satisfying
   `ex(n, H) ≤ C_H * n ^ (2 - 1 / ρ)` (`ρ ≥ 1`),
   `ex(n, Ψ^{(k)}(H)) ≤ C * n ^ (2 - (1 + (k - 1) * ρ) / (1 + k * ρ))`.
2. `rootedForRat_upper`: for all `0 < a ≤ b` and `t ≥ 1`,
   `ex(n, (rootedForRat a b).blowup t) ≤ C * n ^ (2 - a / b)`.
-/

open SimpleGraph Finset

namespace Erdos571

/- ### Nonempty Almost-Regular Reduction -/

/-- For any `0 < ε`, there exists a natural number `p ≥ 4` such that `((p : ℝ) / 2) ^ ε ≥ 8`. -/
private lemma exists_param_p_psiK {ε : ℝ} (hε0 : 0 < ε) :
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
private lemma fintype_card_coe_set_psiK {V : Type*} (s : Finset V) :
    Fintype.card ↥(s : Set V) = s.card := by
  convert Fintype.card_coe s
  rfl

/-- Jiang-Seiver regularization reduction to nonempty `K`-almost-regular `H`-free graphs. -/
private theorem extremalNumber_le_of_almostRegular_nonempty_psiK
    {W : Type*} (H : SimpleGraph W) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hreg : ∀ K : ℕ, 1 ≤ K → ∃ δ₀ : ℕ, ∃ C_reg : ℝ, 0 < C_reg ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (δ : ℕ), 0 < Fintype.card V → H.Free G → δ₀ ≤ δ →
        (∀ v : V, δ ≤ G.degree v ∧ G.degree v ≤ K * δ) →
        (δ : ℝ) ≤ C_reg * (Fintype.card V : ℝ) ^ ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (extremalNumber n H : ℝ) ≤ C * (n : ℝ) ^ (1 + ε) := by
  obtain ⟨p, hp4, hp8⟩ := exists_param_p_psiK hε0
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
    rw [fintype_card_coe_set_psiK]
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
  rw [fintype_card_coe_set_psiK] at hδ_le
  have hS_rpow_pos : (0 : ℝ) < (S.card : ℝ) ^ ε := by
    have : (0 : ℝ) < (S.card : ℝ) := by linarith
    exact Real.rpow_pos_of_pos this ε
  have hC_le_Creg : C / 20 ≤ C_reg :=
    le_of_mul_le_mul_right (hS_δ.trans hδ_le) hS_rpow_pos
  linarith

/- ### Part 1: `Ψ^{(k)}(H)`-Free Implies `¬ HasPsiKComplete` -/

/-- If `G` is `Ψ^{(k)}(H)`-free (`k ≥ 2`), then `G` does not contain `Ψ^{(k)}(K_{M, M})`
for `M = max 1 |V(H)|`. -/
private lemma not_hasPsiKComplete_of_free_psiFull
    (k : ℕ) (hk : 2 ≤ k) (H : BipartiteGraph)
    {V : Type*} (G : SimpleGraph V)
    (hfree : (psiFull k H).Free G) :
    ¬ HasPsiKComplete G k (max 1 (Fintype.card H.V)) := by
  intro hpsi
  let M : ℕ := max 1 (Fintype.card H.V)
  rcases hpsi with ⟨w₁, w₂, a, b, P, hw_ne, ha_inj, hb_inj, ha_prop, hb_prop, hab_ne,
    hP_path, hP_disj_base, hP_disj_int⟩
  let ι : H.V → Fin M := fun v =>
    Fin.castLE (le_max_right 1 (Fintype.card H.V)) (Fintype.equivFin H.V v)
  have hι_inj : Function.Injective ι :=
    (Fin.castLE_injective (le_max_right 1 (Fintype.card H.V))).comp
      (Fintype.equivFin H.V).injective
  let f : PsiVert H.V H.DirEdge k → V := fun x =>
    match x with
    | Sum.inl v => if v ∈ H.sideA then a (ι v) else b (ι v)
    | Sum.inr (Sum.inl (e, j)) => P (ι e.1.1) (ι e.1.2) ⟨j.val + 1, by omega⟩
    | Sum.inr (Sum.inr false) => w₁
    | Sum.inr (Sum.inr true) => w₂
  have hf_adj_inl_int : ∀ (u : H.V) (e : H.DirEdge) (j : Fin (k - 1)),
      ((u = e.1.1 ∧ j.val = 0) ∨ (u = e.1.2 ∧ j.val + 2 = k)) →
      G.Adj (f (Sum.inl u)) (f (Sum.inr (Sum.inl (e, j)))) := by
    intro u e j hcase
    rcases hcase with ⟨rfl, hj0⟩ | ⟨rfl, hjk⟩
    · have huA : e.1.1 ∈ H.sideA := e.2.1
      have h1 : f (Sum.inl e.1.1) = P (ι e.1.1) (ι e.1.2) 0 := by
        simp only [f, huA, ↓reduceIte, (hP_path (ι e.1.1) (ι e.1.2)).2.1]
      have h2 : f (Sum.inr (Sum.inl (e, j))) =
          P (ι e.1.1) (ι e.1.2) (⟨0, by omega⟩ : Fin k).succ := by
        simp only [f]
        congr 1
        exact Fin.ext (by simp only [Fin.val_succ]; omega)
      rw [h1, h2]
      exact (hP_path (ι e.1.1) (ι e.1.2)).1.2 ⟨0, by omega⟩
    · have huB : e.1.2 ∈ H.sideB := e.2.2.1
      have huNotA : e.1.2 ∉ H.sideA := H.not_mem_sideA_of_mem_sideB huB
      have h1 : f (Sum.inl e.1.2) =
          P (ι e.1.1) (ι e.1.2) (⟨k - 1, by omega⟩ : Fin k).succ := by
        simp only [f, huNotA, ↓reduceIte]
        rw [← (hP_path (ι e.1.1) (ι e.1.2)).2.2]
        congr 1
        exact Fin.ext (by simp only [Fin.val_last, Fin.val_succ]; omega)
      have h2 : f (Sum.inr (Sum.inl (e, j))) =
          P (ι e.1.1) (ι e.1.2) (⟨k - 1, by omega⟩ : Fin k).castSucc := by
        simp only [f]
        congr 1
        exact Fin.ext (by simp only [Fin.val_castSucc]; omega)
      rw [h1, h2]
      exact ((hP_path (ι e.1.1) (ι e.1.2)).1.2 ⟨k - 1, by omega⟩).symm
  refine hfree ⟨{
    toHom := {
      toFun := f
      map_rel' := by
        intro x y hxy
        rcases x with u | ⟨e, i⟩ | (_ | _) <;> rcases y with v | ⟨e', j⟩ | (_ | _)
        all_goals dsimp only [psiFull, psiGraph, psiAdj] at hxy
        · omega
        · exact hf_adj_inl_int u e' j hxy.2
        · simp only [f, hxy, ↓reduceIte]
          exact (ha_prop (ι u)).2.2.symm
        · have huNotA : u ∉ H.sideA := H.not_mem_sideA_of_mem_sideB hxy
          simp only [f, huNotA, ↓reduceIte]
          exact (hb_prop (ι u)).2.2.symm
        · exact (hf_adj_inl_int v e i hxy.2).symm
        · rcases hxy with ⟨rfl, hij | hji⟩
          · have h1 : f (Sum.inr (Sum.inl (e, i))) =
                P (ι e.1.1) (ι e.1.2) (⟨i.val + 1, by omega⟩ : Fin k).castSucc := by
              simp only [f]; congr 1
            have h2 : f (Sum.inr (Sum.inl (e, j))) =
                P (ι e.1.1) (ι e.1.2) (⟨i.val + 1, by omega⟩ : Fin k).succ := by
              simp only [f]; congr 1
              exact Fin.ext (by simp only [Fin.val_succ]; omega)
            rw [h1, h2]
            exact (hP_path (ι e.1.1) (ι e.1.2)).1.2 ⟨i.val + 1, by omega⟩
          · have h1 : f (Sum.inr (Sum.inl (e, i))) =
                P (ι e.1.1) (ι e.1.2) (⟨j.val + 1, by omega⟩ : Fin k).succ := by
              simp only [f]; congr 1
              exact Fin.ext (by simp only [Fin.val_succ]; omega)
            have h2 : f (Sum.inr (Sum.inl (e, j))) =
                P (ι e.1.1) (ι e.1.2) (⟨j.val + 1, by omega⟩ : Fin k).castSucc := by
              simp only [f]; congr 1
            rw [h1, h2]
            exact ((hP_path (ι e.1.1) (ι e.1.2)).1.2 ⟨j.val + 1, by omega⟩).symm
        · simp only [f, hxy, ↓reduceIte]
          exact (ha_prop (ι v)).2.2
        · have hvNotA : v ∉ H.sideA := H.not_mem_sideA_of_mem_sideB hxy
          simp only [f, hvNotA, ↓reduceIte]
          exact (hb_prop (ι v)).2.2
    }
    injective' := by
      intro x y hxy
      change f x = f y at hxy
      rcases x with u | ⟨e, i⟩ | (_ | _) <;> rcases y with v | ⟨e', j⟩ | (_ | _)
      all_goals dsimp only [f] at hxy
      · by_cases hu : u ∈ H.sideA <;> by_cases hv : v ∈ H.sideA
        · simp only [hu, hv, ↓reduceIte] at hxy
          exact congrArg Sum.inl (hι_inj (ha_inj hxy))
        · simp only [hu, hv, ↓reduceIte] at hxy
          exact False.elim (hab_ne (ι u) (ι v) hxy)
        · simp only [hu, hv, ↓reduceIte] at hxy
          exact False.elim (hab_ne (ι v) (ι u) hxy.symm)
        · simp only [hu, hv, ↓reduceIte] at hxy
          exact congrArg Sum.inl (hι_inj (hb_inj hxy))
      · have hdisj := hP_disj_base (ι e'.1.1) (ι e'.1.2) ⟨j.val + 1, by omega⟩
          (by dsimp only; omega) (by dsimp only; omega)
        by_cases hu : u ∈ H.sideA
        · simp only [hu, ↓reduceIte] at hxy
          exact False.elim (hdisj.2.2.1 (ι u) hxy.symm)
        · simp only [hu, ↓reduceIte] at hxy
          exact False.elim (hdisj.2.2.2 (ι u) hxy.symm)
      · by_cases hu : u ∈ H.sideA
        · simp only [hu, ↓reduceIte] at hxy
          exact False.elim ((ha_prop (ι u)).1 hxy)
        · simp only [hu, ↓reduceIte] at hxy
          exact False.elim ((hb_prop (ι u)).1 hxy)
      · by_cases hu : u ∈ H.sideA
        · simp only [hu, ↓reduceIte] at hxy
          exact False.elim ((ha_prop (ι u)).2.1 hxy)
        · simp only [hu, ↓reduceIte] at hxy
          exact False.elim ((hb_prop (ι u)).2.1 hxy)
      · have hdisj := hP_disj_base (ι e.1.1) (ι e.1.2) ⟨i.val + 1, by omega⟩
          (by dsimp only; omega) (by dsimp only; omega)
        by_cases hv : v ∈ H.sideA
        · simp only [hv, ↓reduceIte] at hxy
          exact False.elim (hdisj.2.2.1 (ι v) hxy)
        · simp only [hv, ↓reduceIte] at hxy
          exact False.elim (hdisj.2.2.2 (ι v) hxy)
      · have hint := hP_disj_int (ι e.1.1) (ι e.1.2) (ι e'.1.1) (ι e'.1.2)
          ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
          (by dsimp only; omega) (by dsimp only; omega)
          (by dsimp only; omega) (by dsimp only; omega) hxy
        have he1 : e.1.1 = e'.1.1 := hι_inj hint.1
        have he2 : e.1.2 = e'.1.2 := hι_inj hint.2.1
        have he : e = e' := Subtype.ext (Prod.ext he1 he2)
        have hij : i = j := by
          have hv : i.val + 1 = j.val + 1 := congrArg Fin.val hint.2.2
          exact Fin.ext (by omega)
        rw [he, hij]
      · have hdisj := hP_disj_base (ι e.1.1) (ι e.1.2) ⟨i.val + 1, by omega⟩
          (by dsimp only; omega) (by dsimp only; omega)
        exact False.elim (hdisj.1 hxy)
      · have hdisj := hP_disj_base (ι e.1.1) (ι e.1.2) ⟨i.val + 1, by omega⟩
          (by dsimp only; omega) (by dsimp only; omega)
        exact False.elim (hdisj.2.1 hxy)
      · by_cases hv : v ∈ H.sideA
        · simp only [hv, ↓reduceIte] at hxy
          exact False.elim ((ha_prop (ι v)).1 hxy.symm)
        · simp only [hv, ↓reduceIte] at hxy
          exact False.elim ((hb_prop (ι v)).1 hxy.symm)
      · have hdisj := hP_disj_base (ι e'.1.1) (ι e'.1.2) ⟨j.val + 1, by omega⟩
          (by dsimp only; omega) (by dsimp only; omega)
        exact False.elim (hdisj.1 hxy.symm)
      · rfl
      · exact False.elim (hw_ne hxy)
      · by_cases hv : v ∈ H.sideA
        · simp only [hv, ↓reduceIte] at hxy
          exact False.elim ((ha_prop (ι v)).2.1 hxy.symm)
        · simp only [hv, ↓reduceIte] at hxy
          exact False.elim ((hb_prop (ι v)).2.1 hxy.symm)
      · have hdisj := hP_disj_base (ι e'.1.1) (ι e'.1.2) ⟨j.val + 1, by omega⟩
          (by dsimp only; omega) (by dsimp only; omega)
        exact False.elim (hdisj.2.1 hxy.symm)
      · exact False.elim (hw_ne hxy.symm)
      · rfl
  }⟩

/- ### Part 2: Counting Clean Simple `(k + 2)`-Paths -/

/-- A simple `(k + 2)`-path `P` is `L`-clean if all three of its length-`k` subpaths
(at offsets `0, 1, 2`) are `L`-good. -/
private def IsCleanPath {V : Type*} [Fintype V] (G : SimpleGraph V) (L k : ℕ)
    (P : Fin (k + 3) → V) : Prop :=
  IsSimplePath G (k + 2) P ∧
  IsGoodPath G L k (subPath P 0 k (Nat.zero_le k) (by omega)) ∧
  IsGoodPath G L k (subPath P 1 (k + 1) (by omega) (by omega)) ∧
  IsGoodPath G L k (subPath P 2 (k + 2) (by omega) (by omega))

open Classical in
/-- In a graph of minimum degree `≥ δ`, the number of ordered simple `m`-paths is at least
`|V| * ∏_{j < m} (δ - j)`. -/
private lemma card_simplePaths_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ : ℕ}
    (hmin : ∀ v : V, δ ≤ G.degree v) (m : ℕ) :
    Fintype.card V * (∏ j ∈ Finset.range m, (δ - j)) ≤
      (Finset.univ.filter (fun P : Fin (m + 1) → V => IsSimplePath G m P)).card := by
  induction m with
  | zero =>
    have hall :
        Finset.univ.filter (fun P : Fin 1 → V => IsSimplePath G 0 P) = Finset.univ := by
      ext P
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      refine ⟨fun r₁ r₂ _ => Fin.ext (by omega), fun i => Fin.elim0 i⟩
    rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    simp
  | succ m ih =>
    set Sm := Finset.univ.filter (fun P : Fin (m + 1) → V => IsSimplePath G m P)
    set Ext : (Fin (m + 1) → V) → Finset V := fun P =>
      G.neighborFinset (P (Fin.last m)) \
        ((Finset.univ : Finset (Fin m)).image (fun i : Fin m => P i.castSucc))
    have hExt_card : ∀ P ∈ Sm, δ - m ≤ (Ext P).card := by
      intro P _
      have hdeg : δ ≤ (G.neighborFinset (P (Fin.last m))).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        exact hmin (P (Fin.last m))
      have himg : ((Finset.univ : Finset (Fin m)).image (fun i : Fin m => P i.castSucc)).card ≤ m := by
        calc
          ((Finset.univ : Finset (Fin m)).image (fun i : Fin m => P i.castSucc)).card
              ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
          _ = m := Finset.card_fin m
      have hsdiff := Finset.le_card_sdiff
        ((Finset.univ : Finset (Fin m)).image (fun i : Fin m => P i.castSucc))
        (G.neighborFinset (P (Fin.last m)))
      dsimp only [Ext]
      omega
    have hsigma_le :
        (Sm.sigma Ext).card ≤
          (Finset.univ.filter (fun P : Fin (m + 2) → V => IsSimplePath G (m + 1) P)).card := by
      refine Finset.card_le_card_of_injOn
        (fun x : Σ _P : Fin (m + 1) → V, V => Fin.snoc x.1 x.2) ?_ ?_
      · intro ⟨P, v⟩ hPv
        simp only [Finset.mem_coe, Finset.mem_sigma, Sm, Ext, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_image,
          not_exists] at hPv ⊢
        rcases hPv with ⟨hP, hadj, hnot⟩
        have hv_ne : ∀ r : Fin (m + 1), P r ≠ v := by
          intro r
          refine Fin.lastCases ?_ ?_ r
          · exact G.ne_of_adj hadj
          · intro j
            exact hnot j
        refine ⟨?_, ?_⟩
        · intro r₁ r₂
          refine Fin.lastCases ?_ ?_ r₁
          · refine Fin.lastCases ?_ ?_ r₂
            · intro _; rfl
            · intro j₂ heq
              simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq
              exact False.elim (hv_ne j₂ heq.symm)
          · intro j₁
            refine Fin.lastCases ?_ ?_ r₂
            · intro heq
              simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq
              exact False.elim (hv_ne j₁ heq)
            · intro j₂ heq
              simp only [Fin.snoc_castSucc] at heq
              exact congrArg Fin.castSucc (hP.1 heq)
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · have h1 : (Fin.last m : Fin (m + 1)).castSucc = (Fin.last m).castSucc := rfl
            have h2 : (Fin.last m : Fin (m + 1)).succ = Fin.last (m + 1) := Fin.succ_last m
            rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_last]
            exact hadj
          · intro j
            have h1 : (j.castSucc : Fin (m + 1)).castSucc = (j.castSucc : Fin (m + 1)).castSucc := rfl
            have h2 : (j.castSucc : Fin (m + 1)).succ = j.succ.castSucc := Fin.succ_castSucc j
            rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hP.2 j
      · intro ⟨P₁, v₁⟩ _ ⟨P₂, v₂⟩ _ heq
        have hPeq : P₁ = P₂ := by
          funext i
          have := congrFun heq i.castSucc
          simpa only [Fin.snoc_castSucc] using this
        have hveq : v₁ = v₂ := by
          have := congrFun heq (Fin.last (m + 1))
          simpa only [Fin.snoc_last] using this
        subst hPeq; subst hveq; rfl
    calc
      Fintype.card V * (∏ j ∈ Finset.range (m + 1), (δ - j))
          = Fintype.card V * ((∏ j ∈ Finset.range m, (δ - j)) * (δ - m)) := by
            rw [Finset.prod_range_succ]
      _ = (Fintype.card V * ∏ j ∈ Finset.range m, (δ - j)) * (δ - m) := by ring
      _ ≤ Sm.card * (δ - m) := Nat.mul_le_mul_right (δ - m) ih
      _ = ∑ _P ∈ Sm, (δ - m) := by simp
      _ ≤ ∑ P ∈ Sm, (Ext P).card := Finset.sum_le_sum hExt_card
      _ = (Sm.sigma Ext).card := (Finset.card_sigma Sm Ext).symm
      _ ≤ (Finset.univ.filter (fun P : Fin (m + 2) → V => IsSimplePath G (m + 1) P)).card :=
          hsigma_le

/-- Elementary arithmetic bound: for `δ ≥ 2 * (k + 2) ^ 2`,
`δ ^ (k + 2) ≤ 2 * ∏_{j < k + 2} (δ - j)`. -/
private lemma pow_le_two_mul_prod_sub (k δ : ℕ) (hδ : 2 * (k + 2) ^ 2 ≤ δ) :
    δ ^ (k + 2) ≤ 2 * ∏ j ∈ Finset.range (k + 2), (δ - j) := by
  have hstep : ∀ r : ℕ, r ≤ k + 2 →
      (2 * (k + 2) - r) * δ ^ r ≤ 2 * (k + 2) * (δ - (k + 1)) ^ r := by
    intro r
    induction r with
    | zero =>
      intro _
      simp
    | succ r ih =>
      intro hr
      have hfactor : (2 * (k + 2) - (r + 1)) * δ ≤ (2 * (k + 2) - r) * (δ - (k + 1)) := by
        have h1 : (2 * (k + 2) - r) * (k + 1) ≤ δ := by
          have : (2 * (k + 2) - r) * (k + 1) ≤ (2 * (k + 2)) * (k + 2) :=
            Nat.mul_le_mul (Nat.sub_le _ _) (by omega)
          calc
            (2 * (k + 2) - r) * (k + 1) ≤ 2 * (k + 2) * (k + 2) := this
            _ = 2 * (k + 2) ^ 2 := by ring
            _ ≤ δ := hδ
        have h2 : k + 1 ≤ δ := by
          have : k + 1 ≤ 2 * (k + 2) ^ 2 := by nlinarith
          omega
        have h3 : (2 * (k + 2) - r) = (2 * (k + 2) - (r + 1)) + 1 := by omega
        have h4 : (2 * (k + 2) - r) * (δ - (k + 1)) + (2 * (k + 2) - r) * (k + 1) =
            (2 * (k + 2) - r) * δ := by
          rw [← Nat.mul_add, Nat.sub_add_cancel h2]
        have h5 : (2 * (k + 2) - r) * δ = (2 * (k + 2) - (r + 1)) * δ + δ := by
          rw [h3, Nat.add_mul, one_mul]
        omega
      calc
        (2 * (k + 2) - (r + 1)) * δ ^ (r + 1)
            = ((2 * (k + 2) - (r + 1)) * δ) * δ ^ r := by rw [pow_succ]; ring
        _ ≤ ((2 * (k + 2) - r) * (δ - (k + 1))) * δ ^ r := Nat.mul_le_mul_right _ hfactor
        _ = ((2 * (k + 2) - r) * δ ^ r) * (δ - (k + 1)) := by ring
        _ ≤ (2 * (k + 2) * (δ - (k + 1)) ^ r) * (δ - (k + 1)) :=
            Nat.mul_le_mul_right _ (ih (by omega))
        _ = 2 * (k + 2) * (δ - (k + 1)) ^ (r + 1) := by rw [pow_succ]; ring
  have hpow : δ ^ (k + 2) ≤ 2 * (δ - (k + 1)) ^ (k + 2) := by
    have h := hstep (k + 2) le_rfl
    have hsub : 2 * (k + 2) - (k + 2) = k + 2 := by omega
    rw [hsub] at h
    have hmul : (k + 2) * δ ^ (k + 2) ≤ (k + 2) * (2 * (δ - (k + 1)) ^ (k + 2)) := by
      calc
        (k + 2) * δ ^ (k + 2) ≤ 2 * (k + 2) * (δ - (k + 1)) ^ (k + 2) := h
        _ = (k + 2) * (2 * (δ - (k + 1)) ^ (k + 2)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hprod : (δ - (k + 1)) ^ (k + 2) ≤ ∏ j ∈ Finset.range (k + 2), (δ - j) := by
    calc
      (δ - (k + 1)) ^ (k + 2) = ∏ _j ∈ Finset.range (k + 2), (δ - (k + 1)) := by simp
      _ ≤ ∏ j ∈ Finset.range (k + 2), (δ - j) := by
        refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun j hj => ?_
        rw [Finset.mem_range] at hj
        omega
  exact hpow.trans (Nat.mul_le_mul_left 2 hprod)

open Classical in
/-- In a graph of maximum degree `≤ D`, for fixed `i < j ≤ m` and a fixed `(j - i)`-path `Q`,
at most `D ^ (m - (j - i))` simple `m`-paths `P` satisfy `subPath P i j = Q`. -/
private lemma card_simplePaths_extending_subPath_le_psiK {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D m i j : ℕ}
    (hD : ∀ v : V, G.degree v ≤ D) (hij : i < j) (hj : j ≤ m)
    (Q : Fin (j - i + 1) → V) :
    (Finset.univ.filter (fun P : Fin (m + 1) → V =>
      IsSimplePath G m P ∧ subPath P i j (le_of_lt hij) hj = Q)).card ≤
      D ^ (m - (j - i)) := by
  set S₁ := Finset.univ.filter (fun P₁ : Fin (i + 1) → V => IsSimplePath G i P₁ ∧ P₁ 0 = Q 0)
  set S₂ := Finset.univ.filter (fun P₂ : Fin (m - j + 1) → V =>
    IsSimplePath G (m - j) P₂ ∧ P₂ 0 = Q (Fin.last (j - i)))
  let split : (Fin (m + 1) → V) → (Fin (i + 1) → V) × (Fin (m - j + 1) → V) := fun P =>
    (revPath (subPath P 0 i (Nat.zero_le i) (by omega)), subPath P j m hj le_rfl)
  calc
    (Finset.univ.filter (fun P : Fin (m + 1) → V =>
        IsSimplePath G m P ∧ subPath P i j (le_of_lt hij) hj = Q)).card
        ≤ (S₁ ×ˢ S₂).card := by
      refine Finset.card_le_card_of_injOn split ?_ ?_
      · intro P hP
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hP
        simp only [Finset.mem_coe, Finset.mem_product, S₁, S₂, Finset.mem_filter, Finset.mem_univ,
          true_and, split]
        refine ⟨⟨isSimplePath_revPath (isSimplePath_subPath hP.1 0 i (Nat.zero_le i) (by omega)), ?_⟩,
          ⟨isSimplePath_subPath hP.1 j m hj le_rfl, ?_⟩⟩
        · rw [revPath_zero, ← hP.2]
          simp only [subPath]
          congr 1
          exact Fin.ext (by simp only [Fin.val_last, Fin.val_zero]; omega)
        · rw [← hP.2]
          simp only [subPath]
          congr 1
          exact Fin.ext (by simp only [Fin.val_last, Fin.val_zero]; omega)
      · intro P₁ hP₁ P₂ hP₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hP₁ hP₂
        simp only [split, Prod.mk.injEq] at heq
        funext r
        by_cases hr1 : r.val ≤ i
        · have h1 := congrFun heq.1 ⟨i - r.val, by omega⟩
          simp only [revPath, subPath] at h1
          convert h1 using 2 <;> exact Fin.ext (by dsimp only; omega)
        · by_cases hr2 : r.val ≤ j
          · have hq : subPath P₁ i j (le_of_lt hij) hj = subPath P₂ i j (le_of_lt hij) hj :=
              hP₁.2.trans hP₂.2.symm
            have h2 := congrFun hq ⟨r.val - i, by omega⟩
            simp only [subPath] at h2
            convert h2 using 2 <;> exact Fin.ext (by dsimp only; omega)
          · have h3 := congrFun heq.2 ⟨r.val - j, by omega⟩
            simp only [subPath] at h3
            convert h3 using 2 <;> exact Fin.ext (by dsimp only; omega)
    _ = S₁.card * S₂.card := Finset.card_product S₁ S₂
    _ ≤ D ^ i * D ^ (m - j) :=
      Nat.mul_le_mul (card_simplePaths_from_le G hD (Q 0) i)
        (card_simplePaths_from_le G hD (Q (Fin.last (j - i))) (m - j))
    _ = D ^ (i + (m - j)) := (pow_add D i (m - j)).symm
    _ = D ^ (m - (j - i)) := by congr 1; omega

open Classical in
/-- Given a bound on non-`L`-good simple `k`-paths and sufficiently large `L` and `δ`,
at least `|V| * δ ^ (k + 2) / 4` simple `(k + 2)`-paths are `L`-clean. -/
private lemma card_cleanPaths_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k K L δ : ℕ}
    (hk : 2 ≤ k) (hL_big : 24 * (k + 1) ^ 2 * K ^ (k + 2) ≤ L) (hL1 : 1 ≤ L)
    (hδ_big : 2 * (k + 2) ^ 2 ≤ δ)
    (hdeg : ∀ v : V, δ ≤ G.degree v ∧ G.degree v ≤ K * δ)
    (hng : L * (Finset.univ.filter (fun Q : Fin (k + 1) → V =>
      IsSimplePath G k Q ∧ ¬ IsGoodPath G L k Q)).card ≤
      2 * (k + 1) ^ 2 * K ^ k * Fintype.card V * δ ^ k) :
    Fintype.card V * δ ^ (k + 2) ≤
      4 * (Finset.univ.filter (fun P : Fin (k + 3) → V => IsCleanPath G L k P)).card := by
  set AllP := Finset.univ.filter (fun P : Fin (k + 3) → V => IsSimplePath G (k + 2) P)
  set CleanP := Finset.univ.filter (fun P : Fin (k + 3) → V => IsCleanPath G L k P)
  set BadP := Finset.univ.filter (fun P : Fin (k + 3) → V =>
    IsSimplePath G (k + 2) P ∧ ¬ IsCleanPath G L k P)
  set NG := Finset.univ.filter (fun Q : Fin (k + 1) → V =>
    IsSimplePath G k Q ∧ ¬ IsGoodPath G L k Q)
  have hAll_ge : Fintype.card V * δ ^ (k + 2) ≤ 2 * AllP.card := by
    calc
      Fintype.card V * δ ^ (k + 2)
          ≤ Fintype.card V * (2 * ∏ j ∈ Finset.range (k + 2), (δ - j)) :=
            Nat.mul_le_mul_left _ (pow_le_two_mul_prod_sub k δ hδ_big)
      _ = 2 * (Fintype.card V * ∏ j ∈ Finset.range (k + 2), (δ - j)) := by ring
      _ ≤ 2 * AllP.card :=
            Nat.mul_le_mul_left 2 (card_simplePaths_ge G (fun v => (hdeg v).1) (k + 2))
  have hpart : CleanP.card + BadP.card = AllP.card := by
    have h1 : AllP.filter (fun P => IsCleanPath G L k P) = CleanP := by
      ext P
      simp only [AllP, CleanP, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
    have h2 : AllP.filter (fun P => ¬ IsCleanPath G L k P) = BadP := by
      ext P
      simp only [AllP, BadP, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← h1, ← h2]
    exact Finset.card_filter_add_card_filter_not (s := AllP) (p := fun P => IsCleanPath G L k P)
  -- Bound each offset s ∈ {0, 1, 2}
  have hoff : ∀ (i j : ℕ) (hij : i < j) (hj : j ≤ k + 2) (hdiff : j - i = k),
      (Finset.univ.filter (fun P : Fin (k + 3) → V =>
        IsSimplePath G (k + 2) P ∧
        ¬ IsGoodPath G L (j - i) (subPath P i j (le_of_lt hij) hj))).card ≤
        NG.card * (K * δ) ^ 2 := by
    intro i j hij hj hdiff
    set Bs := Finset.univ.filter (fun P : Fin (k + 3) → V =>
      IsSimplePath G (k + 2) P ∧
      ¬ IsGoodPath G L (j - i) (subPath P i j (le_of_lt hij) hj))
    set NG' := Finset.univ.filter (fun Q : Fin (j - i + 1) → V =>
      IsSimplePath G (j - i) Q ∧ ¬ IsGoodPath G L (j - i) Q)
    have hNG_eq : NG'.card = NG.card := by
      subst hdiff; rfl
    have hmaps : ∀ P ∈ Bs, subPath P i j (le_of_lt hij) hj ∈ NG' := by
      intro P hP
      simp only [Bs, NG', Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
      exact ⟨isSimplePath_subPath hP.1 i j (le_of_lt hij) hj, hP.2⟩
    calc
      Bs.card = ∑ Q ∈ NG',
          (Bs.filter (fun P => subPath P i j (le_of_lt hij) hj = Q)).card := by
        rw [← Finset.card_eq_sum_card_fiberwise hmaps]
      _ ≤ ∑ _Q ∈ NG', (K * δ) ^ 2 := by
        refine Finset.sum_le_sum fun Q _ => ?_
        calc
          (Bs.filter (fun P => subPath P i j (le_of_lt hij) hj = Q)).card
              ≤ (Finset.univ.filter (fun P : Fin (k + 3) → V =>
                  IsSimplePath G (k + 2) P ∧ subPath P i j (le_of_lt hij) hj = Q)).card := by
                refine Finset.card_le_card fun P hP => ?_
                simp only [Bs, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
                exact ⟨hP.1.1, hP.2⟩
          _ ≤ (K * δ) ^ (k + 2 - (j - i)) :=
              card_simplePaths_extending_subPath_le_psiK G (fun v => (hdeg v).2) hij hj Q
          _ = (K * δ) ^ 2 := by congr 1; omega
      _ = NG'.card * (K * δ) ^ 2 := by simp
      _ = NG.card * (K * δ) ^ 2 := by rw [hNG_eq]
  set B0 := Finset.univ.filter (fun P : Fin (k + 3) → V =>
    IsSimplePath G (k + 2) P ∧ ¬ IsGoodPath G L k (subPath P 0 k (Nat.zero_le k) (by omega)))
  set B1 := Finset.univ.filter (fun P : Fin (k + 3) → V =>
    IsSimplePath G (k + 2) P ∧ ¬ IsGoodPath G L k (subPath P 1 (k + 1) (by omega) (by omega)))
  set B2 := Finset.univ.filter (fun P : Fin (k + 3) → V =>
    IsSimplePath G (k + 2) P ∧ ¬ IsGoodPath G L k (subPath P 2 (k + 2) (by omega) (by omega)))
  have hBad_sub : BadP ⊆ B0 ∪ (B1 ∪ B2) := by
    intro P hP
    have hP' : IsSimplePath G (k + 2) P ∧ ¬ IsCleanPath G L k P := (Finset.mem_filter.mp hP).2
    simp only [B0, B1, B2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h0 : IsGoodPath G L k (subPath P 0 k (Nat.zero_le k) (by omega))
    · by_cases h1 : IsGoodPath G L k (subPath P 1 (k + 1) (by omega) (by omega))
      · right; right
        exact ⟨hP'.1, fun h2 => hP'.2 ⟨hP'.1, h0, h1, h2⟩⟩
      · right; left; exact ⟨hP'.1, h1⟩
    · left; exact ⟨hP'.1, h0⟩
  have hBad_le : BadP.card ≤ 3 * NG.card * (K * δ) ^ 2 := by
    have h0 : B0.card ≤ NG.card * (K * δ) ^ 2 := hoff 0 k (by omega) (by omega) (by omega)
    have h1 : B1.card ≤ NG.card * (K * δ) ^ 2 := hoff 1 (k + 1) (by omega) (by omega) (by omega)
    have h2 : B2.card ≤ NG.card * (K * δ) ^ 2 := hoff 2 (k + 2) (by omega) (by omega) (by omega)
    have hcard_union : BadP.card ≤ B0.card + (B1.card + B2.card) :=
      (Finset.card_le_card hBad_sub).trans
        ((Finset.card_union_le B0 (B1 ∪ B2)).trans (Nat.add_le_add_left (Finset.card_union_le B1 B2) _))
    linarith
  have hL_Bad : L * (4 * BadP.card) ≤ L * (Fintype.card V * δ ^ (k + 2)) := by
    calc
      L * (4 * BadP.card) = 4 * (L * BadP.card) := by ring
      _ ≤ 4 * (L * (3 * NG.card * (K * δ) ^ 2)) :=
          Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left L hBad_le)
      _ = 12 * (K * δ) ^ 2 * (L * NG.card) := by ring
      _ ≤ 12 * (K * δ) ^ 2 * (2 * (k + 1) ^ 2 * K ^ k * Fintype.card V * δ ^ k) :=
          Nat.mul_le_mul_left _ hng
      _ = (24 * (k + 1) ^ 2 * K ^ (k + 2)) * (Fintype.card V * δ ^ (k + 2)) := by
          rw [mul_pow]; ring
      _ ≤ L * (Fintype.card V * δ ^ (k + 2)) := Nat.mul_le_mul_right _ hL_big
  have h4Bad : 4 * BadP.card ≤ Fintype.card V * δ ^ (k + 2) :=
    Nat.le_of_mul_le_mul_left hL_Bad (by omega)
  omega

/- ### Part 3: `(k + 3)`-Coloring and Endpoint Pair Averaging -/

/-- The number of `m`-colorings `χ : V → Fin m` sending an injective tuple `P : Fin m → V`
to `(0, 1, ..., m - 1)` satisfies `m ^ m * count = m ^ |V|`. -/
private lemma card_colorings_fixing_inj {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (P : Fin m → V) (hP : Function.Injective P) :
    m ^ m * (Finset.univ.filter fun χ : V → Fin m => ∀ r : Fin m, χ (P r) = r).card =
      m ^ Fintype.card V := by
  classical
  let Q : Finset V := Finset.univ.image P
  have hQ_card : Q.card = m := by
    rw [Finset.card_image_of_injective _ hP, Finset.card_univ, Fintype.card_fin]
  have hbij :
      (Finset.univ.filter fun χ : V → Fin m => ∀ r : Fin m, χ (P r) = r).card =
        (Finset.univ : Finset ({v : V // v ∉ Q} → Fin m)).card := by
    refine Finset.card_bij (fun χ _ x => χ x.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro χ₁ hχ₁ χ₂ hχ₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ₁ hχ₂
      funext v
      by_cases hv : v ∈ Q
      · rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩
        rw [hχ₁ r, hχ₂ r]
      · exact congrFun heq ⟨v, hv⟩
    · intro g _
      let χ : V → Fin m := fun v =>
        if hv : v ∈ Q then
          Classical.choose (Finset.mem_image.mp hv)
        else
          g ⟨v, hv⟩
      refine ⟨χ, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro r
        have hmem : P r ∈ Q := Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
        simp only [χ, dif_pos hmem]
        exact hP (Classical.choose_spec (Finset.mem_image.mp hmem)).2
      · funext ⟨v, hv⟩
        simp only [χ, dif_neg hv]
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hsum : Q.card + Fintype.card {v : V // v ∉ Q} = Fintype.card V := by
    have hc := Fintype.card_subtype_compl (fun v : V => v ∈ Q)
    have hq : Fintype.card {v : V // v ∈ Q} = Q.card := Fintype.card_coe Q
    have hle : Q.card ≤ Fintype.card V := by simpa using Finset.card_le_univ Q
    omega
  rw [hQ_card] at hsum
  calc
    m ^ m * m ^ Fintype.card {v : V // v ∉ Q}
        = m ^ (m + Fintype.card {v : V // v ∉ Q}) := (pow_add m m _).symm
    _ = m ^ Fintype.card V := by rw [hsum]

open Classical in
/-- Averaging over `(k + 3)`-colorings and endpoint pairs `(w₁, w₂)` produces a coloring `χ` and
endpoints `w₁, w₂` of colors `0` and `k + 2` with many properly colored `L`-clean `(k + 2)`-paths
between them. -/
private lemma exists_coloring_endpoints_cleanPaths_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k L δ : ℕ}
    (hV : 0 < Fintype.card V) (hδ : 0 < δ)
    (hclean : Fintype.card V * δ ^ (k + 2) ≤
      4 * (Finset.univ.filter (fun P : Fin (k + 3) → V => IsCleanPath G L k P)).card) :
    ∃ (χ : V → Fin (k + 3)) (w₁ w₂ : V),
      χ w₁ = 0 ∧ χ w₂ = Fin.last (k + 2) ∧
      δ ^ (k + 2) ≤ 4 * (k + 3) ^ (k + 3) * Fintype.card V *
        (Finset.univ.filter (fun P : Fin (k + 3) → V =>
          IsCleanPath G L k P ∧ (∀ r : Fin (k + 3), χ (P r) = r) ∧
          P 0 = w₁ ∧ P (Fin.last (k + 2)) = w₂)).card := by
  set CleanP := Finset.univ.filter (fun P : Fin (k + 3) → V => IsCleanPath G L k P)
  let CleanCol : (V → Fin (k + 3)) → Finset (Fin (k + 3) → V) := fun χ =>
    CleanP.filter (fun P => ∀ r : Fin (k + 3), χ (P r) = r)
  have hdouble :
      (k + 3) ^ (k + 3) * ∑ χ : V → Fin (k + 3), (CleanCol χ).card =
        CleanP.card * (k + 3) ^ Fintype.card V := by
    have hswap :
        ∑ χ : V → Fin (k + 3), (CleanCol χ).card =
          ∑ P ∈ CleanP, (Finset.univ.filter fun χ : V → Fin (k + 3) =>
            ∀ r : Fin (k + 3), χ (P r) = r).card := by
      simp_rw [CleanCol, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hswap, Finset.mul_sum]
    have hterm : ∀ P ∈ CleanP,
        (k + 3) ^ (k + 3) * (Finset.univ.filter fun χ : V → Fin (k + 3) =>
          ∀ r : Fin (k + 3), χ (P r) = r).card = (k + 3) ^ Fintype.card V := by
      intro P hP
      simp only [CleanP, Finset.mem_filter, Finset.mem_univ, true_and] at hP
      exact card_colorings_fixing_inj P hP.1.1
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hfun_ne : (Finset.univ : Finset (V → Fin (k + 3))).Nonempty :=
    ⟨fun _ => 0, Finset.mem_univ _⟩
  obtain ⟨χ, _, hχ_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (V → Fin (k + 3)))
      (fun χ => (CleanCol χ).card) hfun_ne
  have hsum_le :
      ∑ χ' : V → Fin (k + 3), (CleanCol χ').card ≤
        (k + 3) ^ Fintype.card V * (CleanCol χ).card := by
    calc
      ∑ χ' : V → Fin (k + 3), (CleanCol χ').card
          ≤ ∑ _χ' : V → Fin (k + 3), (CleanCol χ).card :=
            Finset.sum_le_sum fun χ' _ => hχ_max χ' (Finset.mem_univ χ')
      _ = Fintype.card (V → Fin (k + 3)) * (CleanCol χ).card := by simp
      _ = (k + 3) ^ Fintype.card V * (CleanCol χ).card := by
            rw [Fintype.card_fun, Fintype.card_fin]
  have hClean_le : CleanP.card ≤ (k + 3) ^ (k + 3) * (CleanCol χ).card := by
    have hmul :
        CleanP.card * (k + 3) ^ Fintype.card V ≤
          ((k + 3) ^ (k + 3) * (CleanCol χ).card) * (k + 3) ^ Fintype.card V := by
      calc
        CleanP.card * (k + 3) ^ Fintype.card V
            = (k + 3) ^ (k + 3) * ∑ χ' : V → Fin (k + 3), (CleanCol χ').card := hdouble.symm
        _ ≤ (k + 3) ^ (k + 3) * ((k + 3) ^ Fintype.card V * (CleanCol χ).card) :=
            Nat.mul_le_mul_left _ hsum_le
        _ = ((k + 3) ^ (k + 3) * (CleanCol χ).card) * (k + 3) ^ Fintype.card V := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  have hcol_ge : Fintype.card V * δ ^ (k + 2) ≤ 4 * (k + 3) ^ (k + 3) * (CleanCol χ).card := by
    calc
      Fintype.card V * δ ^ (k + 2) ≤ 4 * CleanP.card := hclean
      _ ≤ 4 * ((k + 3) ^ (k + 3) * (CleanCol χ).card) := Nat.mul_le_mul_left 4 hClean_le
      _ = 4 * (k + 3) ^ (k + 3) * (CleanCol χ).card := by ring
  -- Average over endpoint pairs (w₁, w₂) ∈ V0 ×ˢ Vlast
  let V0 : Finset V := Finset.univ.filter (fun v : V => χ v = 0)
  let Vlast : Finset V := Finset.univ.filter (fun v : V => χ v = Fin.last (k + 2))
  let Pset : V × V → Finset (Fin (k + 3) → V) := fun w =>
    (CleanCol χ).filter (fun P => P 0 = w.1 ∧ P (Fin.last (k + 2)) = w.2)
  have hmaps : ∀ P ∈ CleanCol χ, (P 0, P (Fin.last (k + 2))) ∈ V0 ×ˢ Vlast := by
    intro P hP
    simp only [CleanCol, CleanP, Finset.mem_filter, Finset.mem_univ, true_and] at hP
    simp only [V0, Vlast, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hP.2 0, hP.2 (Fin.last (k + 2))⟩
  have hfib : (CleanCol χ).card = ∑ w ∈ V0 ×ˢ Vlast, (Pset w).card := by
    have h := Finset.card_eq_sum_card_fiberwise hmaps
    rw [h]
    refine Finset.sum_congr rfl fun w _ => ?_
    rcases w with ⟨w₁, w₂⟩
    congr 1
    ext P
    simp only [Pset, Finset.mem_filter, Prod.mk.injEq]
  have hne : (V0 ×ˢ Vlast).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : (CleanCol χ).card = 0 := by rw [hfib, hempty, Finset.sum_empty]
    rw [h0, mul_zero] at hcol_ge
    have hpos : 0 < Fintype.card V * δ ^ (k + 2) := by positivity
    omega
  obtain ⟨w, hw_mem, hw_max⟩ :=
    Finset.exists_max_image (V0 ×ˢ Vlast) (fun w => (Pset w).card) hne
  have hV0last_le : (V0 ×ˢ Vlast).card ≤ Fintype.card V * Fintype.card V := by
    rw [Finset.card_product]
    exact Nat.mul_le_mul (Finset.card_le_univ V0) (Finset.card_le_univ Vlast)
  have hcol_le : (CleanCol χ).card ≤ Fintype.card V * Fintype.card V * (Pset w).card := by
    calc
      (CleanCol χ).card = ∑ w' ∈ V0 ×ˢ Vlast, (Pset w').card := hfib
      _ ≤ ∑ _w' ∈ V0 ×ˢ Vlast, (Pset w).card := Finset.sum_le_sum fun w' hw' => hw_max w' hw'
      _ = (V0 ×ˢ Vlast).card * (Pset w).card := by simp
      _ ≤ Fintype.card V * Fintype.card V * (Pset w).card := Nat.mul_le_mul_right _ hV0last_le
  have hmul :
      Fintype.card V * δ ^ (k + 2) ≤
        Fintype.card V * (4 * (k + 3) ^ (k + 3) * Fintype.card V * (Pset w).card) := by
    calc
      Fintype.card V * δ ^ (k + 2) ≤ 4 * (k + 3) ^ (k + 3) * (CleanCol χ).card := hcol_ge
      _ ≤ 4 * (k + 3) ^ (k + 3) * (Fintype.card V * Fintype.card V * (Pset w).card) :=
          Nat.mul_le_mul_left _ hcol_le
      _ = Fintype.card V * (4 * (k + 3) ^ (k + 3) * Fintype.card V * (Pset w).card) := by ring
  have hPset_eq :
      (Pset w).card = (Finset.univ.filter (fun P : Fin (k + 3) → V =>
        IsCleanPath G L k P ∧ (∀ r : Fin (k + 3), χ (P r) = r) ∧
        P 0 = w.1 ∧ P (Fin.last (k + 2)) = w.2)).card := by
    congr 1
    ext P
    simp only [Pset, CleanCol, CleanP, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  simp only [V0, Vlast, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hw_mem
  refine ⟨χ, w.1, w.2, hw_mem.1, hw_mem.2, ?_⟩
  rw [← hPset_eq]
  exact Nat.le_of_mul_le_mul_left hmul hV

/- ### Part 4: Greedy Independent Set & Conflict-Free Witness Paths -/

open Classical in
/-- Greedy independent set lemma: any finite graph of maximum degree `≤ Δ` on a vertex finset `A`
contains an independent set `I ⊆ A` with `|A| ≤ (Δ + 1) * |I|`. -/
private lemma greedy_indep_set {α : Type*} [DecidableEq α] (A : Finset α)
    (R : α → α → Prop) (hR_symm : ∀ x y, R x y → R y x) (Δ : ℕ)
    (hdeg : ∀ x ∈ A, (A.filter (R x)).card ≤ Δ) :
    ∃ I ⊆ A, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ R x y) ∧ A.card ≤ (Δ + 1) * I.card := by
  generalize hn : A.card = n
  induction n using Nat.strong_induction_on generalizing A with
  | h n ih =>
    subst hn
    by_cases hne : A.Nonempty
    · obtain ⟨x, hxA⟩ := hne
      let A' : Finset α := A.filter (fun y => y ≠ x ∧ ¬ R x y)
      have hA'_sub : A' ⊆ A := Finset.filter_subset _ A
      have hx_not_A' : x ∉ A' := by simp [A']
      have hA'_lt : A'.card < A.card := by
        have hsub : A' ⊆ A.erase x := by
          intro y hy
          simp only [A', Finset.mem_filter] at hy
          exact Finset.mem_erase.mpr ⟨hy.2.1, hy.1⟩
        have hpos : 0 < A.card := Finset.card_pos.mpr ⟨x, hxA⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hxA] at hle
        omega
      have hdeg' : ∀ z ∈ A', (A'.filter (R z)).card ≤ Δ := by
        intro z hz
        calc
          (A'.filter (R z)).card ≤ (A.filter (R z)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ hA'_sub)
          _ ≤ Δ := hdeg z (hA'_sub hz)
      obtain ⟨I', hI'_sub, hI'_ind, hI'_card⟩ := ih A'.card hA'_lt A' hdeg' rfl
      refine ⟨insert x I', Finset.insert_subset hxA (hI'_sub.trans hA'_sub), ?_, ?_⟩
      · intro y₁ hy₁ y₂ hy₂ hne12
        rcases Finset.mem_insert.mp hy₁ with rfl | hy₁'
        · rcases Finset.mem_insert.mp hy₂ with rfl | hy₂'
          · exact absurd rfl hne12
          · exact (Finset.mem_filter.mp (hI'_sub hy₂')).2.2
        · rcases Finset.mem_insert.mp hy₂ with hy₂x | hy₂'
          · rw [hy₂x]
            intro hR
            exact (Finset.mem_filter.mp (hI'_sub hy₁')).2.2 (hR_symm y₁ x hR)
          · exact hI'_ind y₁ hy₁' y₂ hy₂' hne12
      · have hx_not_I' : x ∉ I' := fun h => hx_not_A' (hI'_sub h)
        have hcover : A ⊆ insert x (A' ∪ A.filter (R x)) := by
          intro y hy
          by_cases hyx : y = x
          · rw [hyx]; exact Finset.mem_insert_self x _
          · by_cases hR : R x y
            · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, hR⟩))
            · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨hy, hyx, hR⟩))
        have hA_le : A.card ≤ 1 + A'.card + (A.filter (R x)).card := by
          calc
            A.card ≤ (insert x (A' ∪ A.filter (R x))).card := Finset.card_le_card hcover
            _ ≤ (A' ∪ A.filter (R x)).card + 1 := Finset.card_insert_le _ _
            _ ≤ A'.card + (A.filter (R x)).card + 1 :=
                Nat.add_le_add_right (Finset.card_union_le _ _) 1
            _ = 1 + A'.card + (A.filter (R x)).card := by omega
        have hx_deg := hdeg x hxA
        rw [Finset.card_insert_of_notMem hx_not_I']
        nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨∅, Finset.Subset.rfl, by simp, by simp⟩

/- ### Part 5: Independent Bipartite Graph `Γ_ind` Is `H`-Free -/

/-- The bipartite simple graph on `U ∪ W` whose edges correspond to oriented pairs in `E ⊆ U ×ˢ W`. -/
private def indGraph {V : Type*} [DecidableEq V] (U W : Finset V) (E : Finset (V × V))
    (hdisj : Disjoint U W) : SimpleGraph ↥(U ∪ W) where
  Adj x y := (x.1 ∈ U ∧ y.1 ∈ W ∧ (x.1, y.1) ∈ E) ∨ (x.1 ∈ W ∧ y.1 ∈ U ∧ (y.1, x.1) ∈ E)
  symm := ⟨by
    intro x y h
    rcases h with ⟨hx, hy, he⟩ | ⟨hx, hy, he⟩
    · exact Or.inr ⟨hy, hx, he⟩
    · exact Or.inl ⟨hy, hx, he⟩⟩
  loopless := ⟨by
    intro x h
    rcases h with ⟨hxU, hxW, _⟩ | ⟨hxW, hxU, _⟩
    · exact Finset.disjoint_left.mp hdisj hxU hxW
    · exact Finset.disjoint_left.mp hdisj hxU hxW⟩

private instance {V : Type*} [DecidableEq V] (U W : Finset V) (E : Finset (V × V))
    (hdisj : Disjoint U W) : DecidableRel (indGraph U W E hdisj).Adj := by
  intro x y
  unfold indGraph
  dsimp only
  infer_instance

/-- When `E ⊆ U ×ˢ W` and `Disjoint U W`, the edge count of `indGraph U W E hdisj` equals `E.card`. -/
private lemma card_edgeFinset_indGraph {V : Type*} [DecidableEq V]
    (U W : Finset V) (E : Finset (V × V)) (hdisj : Disjoint U W)
    (hE_sub : E ⊆ U ×ˢ W) :
    E.card = #(indGraph U W E hdisj).edgeFinset := by
  refine Finset.card_bij
    (fun uv huv =>
      have huv' := Finset.mem_product.mp (hE_sub huv)
      s(⟨uv.1, Finset.mem_union_left W huv'.1⟩, ⟨uv.2, Finset.mem_union_right U huv'.2⟩))
    ?_ ?_ ?_
  · intro uv huv
    have huv' := Finset.mem_product.mp (hE_sub huv)
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact Or.inl ⟨huv'.1, huv'.2, huv⟩
  · intro uv₁ huv₁ uv₂ huv₂ heq
    have huv₁' := Finset.mem_product.mp (hE_sub huv₁)
    have huv₂' := Finset.mem_product.mp (hE_sub huv₂)
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2)
    · have hval : uv₁.1 = uv₂.2 := congrArg Subtype.val h1
      exact False.elim (Finset.disjoint_left.mp hdisj huv₁'.1 (hval ▸ huv₂'.2))
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      rcases he with ⟨hxU, hyW, hxy⟩ | ⟨hxW, hyU, hyx⟩
      · refine ⟨(x.1, y.1), hxy, ?_⟩
        rfl
      · refine ⟨(y.1, x.1), hyx, ?_⟩
        rw [Sym2.eq_swap]

/-- Helper constructing `Copy (psiFull k H) G` from a copy `φ` of `H` in `indGraph` in Orientation 1
(`sideA ↦ U`, `sideB ↦ W`). -/
private def copy_psiFull_of_indGraph_orient1
    {k : ℕ} (hk : 2 ≤ k) (H : BipartiteGraph)
    {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (χ : V → Fin (k + 3)) {w₁ w₂ : V} (hw₁ : χ w₁ = 0) (hw₂ : χ w₂ = Fin.last (k + 2))
    {U W : Finset V} (hdisj : Disjoint U W)
    (hU_col : ∀ u ∈ U, χ u = ⟨1, by omega⟩) (hU_adj : ∀ u ∈ U, G.Adj w₁ u)
    (hW_col : ∀ v ∈ W, χ v = ⟨k + 1, by omega⟩) (hW_adj : ∀ v ∈ W, G.Adj w₂ v)
    {E_ind : Finset (V × V)} (wit : V × V → Fin (k + 3) → V)
    (hwit_simple : ∀ e ∈ E_ind, IsSimplePath G (k + 2) (wit e))
    (hwit_col : ∀ e ∈ E_ind, ∀ r : Fin (k + 3), χ (wit e r) = r)
    (hwit_1 : ∀ e ∈ E_ind, wit e ⟨1, by omega⟩ = e.1)
    (hwit_k1 : ∀ e ∈ E_ind, wit e ⟨k + 1, by omega⟩ = e.2)
    (hE_indep : ∀ e₁ ∈ E_ind, ∀ e₂ ∈ E_ind, e₁ ≠ e₂ →
      ∀ r : Fin (k + 3), 2 ≤ r.val → r.val ≤ k → wit e₁ r ≠ wit e₂ r)
    (φ : Copy H.graph (indGraph U W E_ind hdisj))
    (hA : ∀ u ∈ H.sideA, (φ u).1 ∈ U) (hB : ∀ v ∈ H.sideB, (φ v).1 ∈ W) :
    Copy (psiFull k H) G := by
  have hedge : ∀ e : H.DirEdge, ((φ e.1.1).1, (φ e.1.2).1) ∈ E_ind := by
    intro e
    have h1 := hA e.1.1 e.2.1
    have hadj := φ.toHom.map_rel e.2.2.2
    rcases hadj with ⟨_, _, hmem⟩ | ⟨hW1, _, _⟩
    · exact hmem
    · exact False.elim (Finset.disjoint_left.mp hdisj h1 hW1)
  let ψ : PsiVert H.V H.DirEdge k → V := fun x =>
    match x with
    | Sum.inl v => (φ v).1
    | Sum.inr (Sum.inl (e, j)) => wit ((φ e.1.1).1, (φ e.1.2).1) ⟨j.val + 2, by omega⟩
    | Sum.inr (Sum.inr false) => w₁
    | Sum.inr (Sum.inr true) => w₂
  have hcol_inl : ∀ v : H.V, (χ (ψ (Sum.inl v))).val = 1 ∨ (χ (ψ (Sum.inl v))).val = k + 1 := by
    intro v
    rcases H.mem_sideA_or_sideB v with hvA | hvB
    · left; simp only [ψ, hU_col _ (hA v hvA)]
    · right; simp only [ψ, hW_col _ (hB v hvB)]
  have hcol_int : ∀ (e : H.DirEdge) (j : Fin (k - 1)),
      (χ (ψ (Sum.inr (Sum.inl (e, j))))).val = j.val + 2 := by
    intro e j
    simp only [ψ, hwit_col _ (hedge e)]
  have hadj_inl_int : ∀ (u : H.V) (e : H.DirEdge) (j : Fin (k - 1)),
      ((u = e.1.1 ∧ j.val = 0) ∨ (u = e.1.2 ∧ j.val + 2 = k)) →
      G.Adj (ψ (Sum.inl u)) (ψ (Sum.inr (Sum.inl (e, j)))) := by
    intro u e j hcase
    set p := ((φ e.1.1).1, (φ e.1.2).1)
    have hp : p ∈ E_ind := hedge e
    rcases hcase with ⟨rfl, hj0⟩ | ⟨rfl, hjk⟩
    · have h1 : ψ (Sum.inl e.1.1) = wit p (⟨1, by omega⟩ : Fin (k + 2)).castSucc := by
        simp only [ψ, p]
        exact (hwit_1 p hp).symm
      have h2 : ψ (Sum.inr (Sum.inl (e, j))) = wit p (⟨1, by omega⟩ : Fin (k + 2)).succ := by
        simp only [ψ, p]
        congr 1
        exact Fin.ext (by simp only [Fin.val_succ]; omega)
      rw [h1, h2]
      exact (hwit_simple p hp).2 ⟨1, by omega⟩
    · have h1 : ψ (Sum.inl e.1.2) = wit p (⟨k, by omega⟩ : Fin (k + 2)).succ := by
        calc
          ψ (Sum.inl e.1.2) = p.2 := rfl
          _ = wit p ⟨k + 1, by omega⟩ := (hwit_k1 p hp).symm
          _ = wit p (⟨k, by omega⟩ : Fin (k + 2)).succ := rfl
      have h2 : ψ (Sum.inr (Sum.inl (e, j))) = wit p (⟨k, by omega⟩ : Fin (k + 2)).castSucc := by
        simp only [ψ, p]
        congr 1
        exact Fin.ext (by simp only [Fin.val_castSucc]; omega)
      rw [h1, h2]
      exact ((hwit_simple p hp).2 ⟨k, by omega⟩).symm
  have hcol_f : (χ (ψ (Sum.inr (Sum.inr false)))).val = 0 := by simp [ψ, hw₁]
  have hcol_t : (χ (ψ (Sum.inr (Sum.inr true)))).val = k + 2 := by simp [ψ, hw₂]
  exact {
    toHom := {
      toFun := ψ
      map_rel' := by
        intro x y hxy
        rcases x with u | ⟨e, i⟩ | (_ | _) <;> rcases y with v | ⟨e', j⟩ | (_ | _)
        all_goals dsimp only [psiFull, psiGraph, psiAdj] at hxy
        · omega
        · exact hadj_inl_int u e' j hxy.2
        · exact (hU_adj _ (hA u hxy)).symm
        · exact (hW_adj _ (hB u hxy)).symm
        · exact (hadj_inl_int v e i hxy.2).symm
        · rcases hxy with ⟨rfl, hij | hji⟩
          · set p := ((φ e.1.1).1, (φ e.1.2).1)
            have hp : p ∈ E_ind := hedge e
            have h1 : ψ (Sum.inr (Sum.inl (e, i))) =
                wit p (⟨i.val + 2, by omega⟩ : Fin (k + 2)).castSucc := rfl
            have h2 : ψ (Sum.inr (Sum.inl (e, j))) =
                wit p (⟨i.val + 2, by omega⟩ : Fin (k + 2)).succ := by
              simp only [ψ, p]; congr 1
              exact Fin.ext (by simp only [Fin.val_succ]; omega)
            rw [h1, h2]
            exact (hwit_simple p hp).2 ⟨i.val + 2, by omega⟩
          · set p := ((φ e.1.1).1, (φ e.1.2).1)
            have hp : p ∈ E_ind := hedge e
            have h1 : ψ (Sum.inr (Sum.inl (e, i))) =
                wit p (⟨j.val + 2, by omega⟩ : Fin (k + 2)).succ := by
              simp only [ψ, p]; congr 1
              exact Fin.ext (by simp only [Fin.val_succ]; omega)
            have h2 : ψ (Sum.inr (Sum.inl (e, j))) =
                wit p (⟨j.val + 2, by omega⟩ : Fin (k + 2)).castSucc := rfl
            rw [h1, h2]
            exact ((hwit_simple p hp).2 ⟨j.val + 2, by omega⟩).symm
        · exact hU_adj _ (hA v hxy)
        · exact hW_adj _ (hB v hxy)
    }
    injective' := by
      intro x y hxy
      change ψ x = ψ y at hxy
      have hcol_eq : (χ (ψ x)).val = (χ (ψ y)).val := congrArg (fun v => (χ v).val) hxy
      rcases x with u | ⟨e, i⟩ | (_ | _) <;> rcases y with v | ⟨e', j⟩ | (_ | _)
      · exact congrArg Sum.inl (φ.injective (Subtype.ext hxy))
      · have := hcol_inl u; have := hcol_int e' j; have := j.isLt; omega
      · have := hcol_inl u; omega
      · have := hcol_inl u; omega
      · have := hcol_int e i; have := hcol_inl v; have := i.isLt; omega
      · have := hcol_int e i
        have := hcol_int e' j
        have hij : i = j := Fin.ext (by omega)
        subst hij
        have hp : ((φ e.1.1).1, (φ e.1.2).1) = ((φ e'.1.1).1, (φ e'.1.2).1) := by
          by_contra hne
          exact hE_indep _ (hedge e) _ (hedge e') hne ⟨i.val + 2, by omega⟩
            (by dsimp only; omega) (by dsimp only; omega) hxy
        have he1 : e.1.1 = e'.1.1 := φ.injective (Subtype.ext (congrArg Prod.fst hp))
        have he2 : e.1.2 = e'.1.2 := φ.injective (Subtype.ext (congrArg Prod.snd hp))
        have he : e = e' := Subtype.ext (Prod.ext he1 he2)
        rw [he]
      · have := hcol_int e i; have := i.isLt; omega
      · have := hcol_int e i; have := i.isLt; omega
      · have := hcol_inl v; omega
      · have := hcol_int e' j; have := j.isLt; omega
      · rfl
      · omega
      · have := hcol_inl v; omega
      · have := hcol_int e' j; have := j.isLt; omega
      · omega
      · rfl
  }

/-- Helper constructing `Copy (psiFull k H) G` from a copy `φ` of `H` in `indGraph` in Orientation 2
(`sideA ↦ W`, `sideB ↦ U`), swapping the hubs and reversing witness paths. -/
private def copy_psiFull_of_indGraph_orient2
    {k : ℕ} (hk : 2 ≤ k) (H : BipartiteGraph)
    {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (χ : V → Fin (k + 3)) {w₁ w₂ : V} (hw₁ : χ w₁ = 0) (hw₂ : χ w₂ = Fin.last (k + 2))
    {U W : Finset V} (hdisj : Disjoint U W)
    (hU_col : ∀ u ∈ U, χ u = ⟨1, by omega⟩) (hU_adj : ∀ u ∈ U, G.Adj w₁ u)
    (hW_col : ∀ v ∈ W, χ v = ⟨k + 1, by omega⟩) (hW_adj : ∀ v ∈ W, G.Adj w₂ v)
    {E_ind : Finset (V × V)} (wit : V × V → Fin (k + 3) → V)
    (hwit_simple : ∀ e ∈ E_ind, IsSimplePath G (k + 2) (wit e))
    (hwit_col : ∀ e ∈ E_ind, ∀ r : Fin (k + 3), χ (wit e r) = r)
    (hwit_1 : ∀ e ∈ E_ind, wit e ⟨1, by omega⟩ = e.1)
    (hwit_k1 : ∀ e ∈ E_ind, wit e ⟨k + 1, by omega⟩ = e.2)
    (hE_indep : ∀ e₁ ∈ E_ind, ∀ e₂ ∈ E_ind, e₁ ≠ e₂ →
      ∀ r : Fin (k + 3), 2 ≤ r.val → r.val ≤ k → wit e₁ r ≠ wit e₂ r)
    (φ : Copy H.graph (indGraph U W E_ind hdisj))
    (hA : ∀ u ∈ H.sideA, (φ u).1 ∈ W) (hB : ∀ v ∈ H.sideB, (φ v).1 ∈ U) :
    Copy (psiFull k H) G := by
  have hedge : ∀ e : H.DirEdge, ((φ e.1.2).1, (φ e.1.1).1) ∈ E_ind := by
    intro e
    have h1 := hA e.1.1 e.2.1
    have hadj := φ.toHom.map_rel e.2.2.2
    rcases hadj with ⟨hU1, _, _⟩ | ⟨_, _, hmem⟩
    · exact False.elim (Finset.disjoint_left.mp hdisj hU1 h1)
    · exact hmem
  let ψ : PsiVert H.V H.DirEdge k → V := fun x =>
    match x with
    | Sum.inl v => (φ v).1
    | Sum.inr (Sum.inl (e, j)) => wit ((φ e.1.2).1, (φ e.1.1).1) ⟨k - j.val, by omega⟩
    | Sum.inr (Sum.inr false) => w₂
    | Sum.inr (Sum.inr true) => w₁
  have hcol_inl : ∀ v : H.V, (χ (ψ (Sum.inl v))).val = 1 ∨ (χ (ψ (Sum.inl v))).val = k + 1 := by
    intro v
    rcases H.mem_sideA_or_sideB v with hvA | hvB
    · right; simp only [ψ, hW_col _ (hA v hvA)]
    · left; simp only [ψ, hU_col _ (hB v hvB)]
  have hcol_int : ∀ (e : H.DirEdge) (j : Fin (k - 1)),
      (χ (ψ (Sum.inr (Sum.inl (e, j))))).val = k - j.val := by
    intro e j
    simp only [ψ, hwit_col _ (hedge e)]
  have hadj_inl_int : ∀ (u : H.V) (e : H.DirEdge) (j : Fin (k - 1)),
      ((u = e.1.1 ∧ j.val = 0) ∨ (u = e.1.2 ∧ j.val + 2 = k)) →
      G.Adj (ψ (Sum.inl u)) (ψ (Sum.inr (Sum.inl (e, j)))) := by
    intro u e j hcase
    set p := ((φ e.1.2).1, (φ e.1.1).1)
    have hp : p ∈ E_ind := hedge e
    rcases hcase with ⟨rfl, hj0⟩ | ⟨rfl, hjk⟩
    · have h1 : ψ (Sum.inl e.1.1) = wit p (⟨k, by omega⟩ : Fin (k + 2)).succ := by
        calc
          ψ (Sum.inl e.1.1) = p.2 := rfl
          _ = wit p ⟨k + 1, by omega⟩ := (hwit_k1 p hp).symm
          _ = wit p (⟨k, by omega⟩ : Fin (k + 2)).succ := rfl
      have h2 : ψ (Sum.inr (Sum.inl (e, j))) = wit p (⟨k, by omega⟩ : Fin (k + 2)).castSucc := by
        simp only [ψ, p]
        congr 1
        exact Fin.ext (by simp only [Fin.val_castSucc]; omega)
      rw [h1, h2]
      exact ((hwit_simple p hp).2 ⟨k, by omega⟩).symm
    · have h1 : ψ (Sum.inl e.1.2) = wit p (⟨1, by omega⟩ : Fin (k + 2)).castSucc := by
        simp only [ψ, p]
        exact (hwit_1 p hp).symm
      have h2 : ψ (Sum.inr (Sum.inl (e, j))) = wit p (⟨1, by omega⟩ : Fin (k + 2)).succ := by
        simp only [ψ, p]
        congr 1
        exact Fin.ext (by simp only [Fin.val_succ]; omega)
      rw [h1, h2]
      exact (hwit_simple p hp).2 ⟨1, by omega⟩
  have hcol_f : (χ (ψ (Sum.inr (Sum.inr false)))).val = k + 2 := by simp [ψ, hw₂]
  have hcol_t : (χ (ψ (Sum.inr (Sum.inr true)))).val = 0 := by simp [ψ, hw₁]
  exact {
    toHom := {
      toFun := ψ
      map_rel' := by
        intro x y hxy
        rcases x with u | ⟨e, i⟩ | (_ | _) <;> rcases y with v | ⟨e', j⟩ | (_ | _)
        all_goals dsimp only [psiFull, psiGraph, psiAdj] at hxy
        · omega
        · exact hadj_inl_int u e' j hxy.2
        · exact (hW_adj _ (hA u hxy)).symm
        · exact (hU_adj _ (hB u hxy)).symm
        · exact (hadj_inl_int v e i hxy.2).symm
        · rcases hxy with ⟨rfl, hij | hji⟩
          · set p := ((φ e.1.2).1, (φ e.1.1).1)
            have hp : p ∈ E_ind := hedge e
            have h1 : ψ (Sum.inr (Sum.inl (e, i))) =
                wit p (⟨k - j.val, by omega⟩ : Fin (k + 2)).succ := by
              simp only [ψ, p]; congr 1
              exact Fin.ext (by simp only [Fin.val_succ]; omega)
            have h2 : ψ (Sum.inr (Sum.inl (e, j))) =
                wit p (⟨k - j.val, by omega⟩ : Fin (k + 2)).castSucc := rfl
            rw [h1, h2]
            exact ((hwit_simple p hp).2 ⟨k - j.val, by omega⟩).symm
          · set p := ((φ e.1.2).1, (φ e.1.1).1)
            have hp : p ∈ E_ind := hedge e
            have h1 : ψ (Sum.inr (Sum.inl (e, i))) =
                wit p (⟨k - i.val, by omega⟩ : Fin (k + 2)).castSucc := rfl
            have h2 : ψ (Sum.inr (Sum.inl (e, j))) =
                wit p (⟨k - i.val, by omega⟩ : Fin (k + 2)).succ := by
              simp only [ψ, p]; congr 1
              exact Fin.ext (by simp only [Fin.val_succ]; omega)
            rw [h1, h2]
            exact (hwit_simple p hp).2 ⟨k - i.val, by omega⟩
        · exact hW_adj _ (hA v hxy)
        · exact hU_adj _ (hB v hxy)
    }
    injective' := by
      intro x y hxy
      change ψ x = ψ y at hxy
      have hcol_eq : (χ (ψ x)).val = (χ (ψ y)).val := congrArg (fun v => (χ v).val) hxy
      rcases x with u | ⟨e, i⟩ | (_ | _) <;> rcases y with v | ⟨e', j⟩ | (_ | _)
      · exact congrArg Sum.inl (φ.injective (Subtype.ext hxy))
      · have := hcol_inl u; have := hcol_int e' j; have := j.isLt; omega
      · have := hcol_inl u; omega
      · have := hcol_inl u; omega
      · have := hcol_int e i; have := hcol_inl v; have := i.isLt; omega
      · have := hcol_int e i
        have := hcol_int e' j
        have := i.isLt
        have := j.isLt
        have hij : i = j := Fin.ext (by omega)
        subst hij
        have hp : ((φ e.1.2).1, (φ e.1.1).1) = ((φ e'.1.2).1, (φ e'.1.1).1) := by
          by_contra hne
          exact hE_indep _ (hedge e) _ (hedge e') hne ⟨k - i.val, by omega⟩
            (by dsimp only; omega) (by dsimp only; omega) hxy
        have he1 : e.1.1 = e'.1.1 := φ.injective (Subtype.ext (congrArg Prod.snd hp))
        have he2 : e.1.2 = e'.1.2 := φ.injective (Subtype.ext (congrArg Prod.fst hp))
        have he : e = e' := Subtype.ext (Prod.ext he1 he2)
        rw [he]
      · have := hcol_int e i; have := i.isLt; omega
      · have := hcol_int e i; have := i.isLt; omega
      · have := hcol_inl v; omega
      · have := hcol_int e' j; have := j.isLt; omega
      · rfl
      · omega
      · have := hcol_inl v; omega
      · have := hcol_int e' j; have := j.isLt; omega
      · omega
      · rfl
  }

/-- If `G` is `Ψ^{(k)}(H)`-free (`k ≥ 2`), then the conflict-free bipartite subgraph
`indGraph U W E_ind hdisj` is `H`-free. -/
private lemma free_indGraph_of_free_psiFull
    {k : ℕ} (hk : 2 ≤ k) (H : BipartiteGraph)
    {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (χ : V → Fin (k + 3)) {w₁ w₂ : V} (hw₁ : χ w₁ = 0) (hw₂ : χ w₂ = Fin.last (k + 2))
    {U W : Finset V} (hdisj : Disjoint U W)
    (hU_col : ∀ u ∈ U, χ u = ⟨1, by omega⟩) (hU_adj : ∀ u ∈ U, G.Adj w₁ u)
    (hW_col : ∀ v ∈ W, χ v = ⟨k + 1, by omega⟩) (hW_adj : ∀ v ∈ W, G.Adj w₂ v)
    {E_ind : Finset (V × V)} (wit : V × V → Fin (k + 3) → V)
    (hwit_simple : ∀ e ∈ E_ind, IsSimplePath G (k + 2) (wit e))
    (hwit_col : ∀ e ∈ E_ind, ∀ r : Fin (k + 3), χ (wit e r) = r)
    (hwit_1 : ∀ e ∈ E_ind, wit e ⟨1, by omega⟩ = e.1)
    (hwit_k1 : ∀ e ∈ E_ind, wit e ⟨k + 1, by omega⟩ = e.2)
    (hE_indep : ∀ e₁ ∈ E_ind, ∀ e₂ ∈ E_ind, e₁ ≠ e₂ →
      ∀ r : Fin (k + 3), 2 ≤ r.val → r.val ≤ k → wit e₁ r ≠ wit e₂ r)
    (hfree : (psiFull k H).Free G) :
    H.graph.Free (indGraph U W E_ind hdisj) := by
  intro ⟨φ⟩
  let P : H.V → Prop := fun v => v ∈ H.sideA ↔ (φ v).1 ∈ U
  have hP_step : ∀ {a b : H.V}, H.graph.Adj a b → (P a ↔ P b) := by
    intro a b hab
    have hside : a ∈ H.sideA ↔ b ∉ H.sideA := by
      rcases H.bipartite_adj a b hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨fun _ => H.not_mem_sideA_of_mem_sideB hb, fun _ => ha⟩
      · exact ⟨fun h => False.elim (H.not_mem_sideA_of_mem_sideB ha h),
          fun h => False.elim (h hb)⟩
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
  have hP_all : ∀ v : H.V, P v₀ ↔ P v := fun v => (H.connected v₀ v).elim hP_walk
  have hnotU_W : ∀ {x : ↥(U ∪ W)}, x.1 ∉ U → x.1 ∈ W := fun {x} hx =>
    (Finset.mem_union.mp x.2).resolve_left hx
  by_cases h0 : P v₀
  · refine hfree ⟨copy_psiFull_of_indGraph_orient1 hk H G χ hw₁ hw₂ hdisj
      hU_col hU_adj hW_col hW_adj wit hwit_simple hwit_col hwit_1 hwit_k1 hE_indep φ ?_ ?_⟩
    · intro u huA
      exact ((hP_all u).mp h0).mp huA
    · intro v hvB
      have hv_notA : v ∉ H.sideA := H.not_mem_sideA_of_mem_sideB hvB
      exact hnotU_W (fun h => hv_notA (((hP_all v).mp h0).mpr h))
  · refine hfree ⟨copy_psiFull_of_indGraph_orient2 hk H G χ hw₁ hw₂ hdisj
      hU_col hU_adj hW_col hW_adj wit hwit_simple hwit_col hwit_1 hwit_k1 hE_indep φ ?_ ?_⟩
    · intro u huA
      have hu_notP : ¬ P u := fun h => h0 ((hP_all u).mpr h)
      exact hnotU_W (fun h => hu_notP ⟨fun _ => h, fun _ => huA⟩)
    · intro v hvB
      have hv_notA : v ∉ H.sideA := H.not_mem_sideA_of_mem_sideB hvB
      have hv_notP : ¬ P v := fun h => h0 ((hP_all v).mpr h)
      by_contra hv_notU
      exact hv_notP ⟨fun h => False.elim (hv_notA h), fun h => False.elim (hv_notU h)⟩

/- ### Extracting the Conflict-Free Bipartite Subgraph Between Colored Neighborhoods -/

open Classical in
/-- Given endpoints `(w₁, w₂)` with many properly colored `L`-clean `(k + 2)`-paths between them,
extract a subset `E_ind ⊆ U ×ˢ W` whose witness paths are pairwise internally vertex-disjoint
and whose size is lower-bounded in terms of `δ ^ (k + 2)`. -/
private lemma exists_indep_bipartite_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k L δ : ℕ}
    (hk : 2 ≤ k) (hL1 : 1 ≤ L)
    (χ : V → Fin (k + 3)) {w₁ w₂ : V}
    (hPset_ge : δ ^ (k + 2) ≤ 4 * (k + 3) ^ (k + 3) * Fintype.card V *
      (Finset.univ.filter (fun P : Fin (k + 3) → V =>
        IsCleanPath G L k P ∧ (∀ r : Fin (k + 3), χ (P r) = r) ∧
        P 0 = w₁ ∧ P (Fin.last (k + 2)) = w₂)).card) :
    let U := (G.neighborFinset w₁).filter (fun u => χ u = ⟨1, by omega⟩)
    let W := (G.neighborFinset w₂).filter (fun v => χ v = ⟨k + 1, by omega⟩)
    ∃ (E_ind : Finset (V × V)) (wit : V × V → Fin (k + 3) → V),
      E_ind ⊆ U ×ˢ W ∧
      (∀ e ∈ E_ind, IsSimplePath G (k + 2) (wit e)) ∧
      (∀ e ∈ E_ind, ∀ r : Fin (k + 3), χ (wit e r) = r) ∧
      (∀ e ∈ E_ind, wit e ⟨1, by omega⟩ = e.1) ∧
      (∀ e ∈ E_ind, wit e ⟨k + 1, by omega⟩ = e.2) ∧
      (∀ e₁ ∈ E_ind, ∀ e₂ ∈ E_ind, e₁ ≠ e₂ →
        ∀ r : Fin (k + 3), 2 ≤ r.val → r.val ≤ k → wit e₁ r ≠ wit e₂ r) ∧
      δ ^ (k + 2) ≤
        4 * (k + 3) ^ (k + 3) * cjlF L k * ((k - 1) * (cjlF L k) ^ 2 + 1) *
          Fintype.card V * E_ind.card := by
  intro U W
  set Pset := Finset.univ.filter (fun P : Fin (k + 3) → V =>
    IsCleanPath G L k P ∧ (∀ r : Fin (k + 3), χ (P r) = r) ∧
    P 0 = w₁ ∧ P (Fin.last (k + 2)) = w₂)
  set E_Γ := (U ×ˢ W).filter (fun uv =>
    ∃ P ∈ Pset, P ⟨1, by omega⟩ = uv.1 ∧ P ⟨k + 1, by omega⟩ = uv.2)
  -- Step 1: Lower bound E_Γ.card from Pset.card
  have hmaps_E : ∀ P ∈ Pset, (P ⟨1, by omega⟩, P ⟨k + 1, by omega⟩) ∈ E_Γ := by
    intro P hP
    have hP' := (Finset.mem_filter.mp hP).2
    have hadj0 : G.Adj w₁ (P ⟨1, by omega⟩) := by
      have h := hP'.1.1.2 ⟨0, by omega⟩
      rwa [show (⟨0, by omega⟩ : Fin (k + 2)).castSucc = (0 : Fin (k + 3)) from rfl,
        hP'.2.2.1] at h
    have hadjk1 : G.Adj w₂ (P ⟨k + 1, by omega⟩) := by
      have h := hP'.1.1.2 ⟨k + 1, by omega⟩
      have hsucc : (⟨k + 1, by omega⟩ : Fin (k + 2)).succ = Fin.last (k + 2) :=
        Fin.ext (by simp only [Fin.val_succ, Fin.val_last])
      rw [hsucc, hP'.2.2.2] at h
      exact h.symm
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ⟨P, hP, rfl, rfl⟩⟩
    · exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset w₁ _).mpr hadj0, hP'.2.1 ⟨1, by omega⟩⟩
    · exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset w₂ _).mpr hadjk1,
        hP'.2.1 ⟨k + 1, by omega⟩⟩
  have hPset_le_E : Pset.card ≤ cjlF L k * E_Γ.card := by
    calc
      Pset.card = ∑ uv ∈ E_Γ,
          (Pset.filter (fun P => (P ⟨1, by omega⟩, P ⟨k + 1, by omega⟩) = uv)).card := by
        rw [← Finset.card_eq_sum_card_fiberwise hmaps_E]
      _ ≤ ∑ _uv ∈ E_Γ, cjlF L k := by
        refine Finset.sum_le_sum fun uv huv => ?_
        obtain ⟨P₀, hP₀_mem, hP₀_1, hP₀_k1⟩ := (Finset.mem_filter.mp huv).2
        have hP₀' := (Finset.mem_filter.mp hP₀_mem).2
        have hex : ∃ Q : Fin (k + 1) → V, IsGoodPath G L k Q ∧ Q 0 = uv.1 ∧ Q (Fin.last k) = uv.2 := by
          refine ⟨subPath P₀ 1 (k + 1) (by omega) (by omega), hP₀'.1.2.2.1, ?_, ?_⟩
          · simp only [subPath]
            convert hP₀_1 using 2
            exact Fin.ext (by simp)
          · simp only [subPath]
            convert hP₀_k1 using 2
            exact Fin.ext (by simp only [Fin.val_last]; omega)
        have hcard_le := card_admissible_le_of_isGoodPath hL1 (by omega : 1 ≤ k) hex
        refine le_trans ?_ hcard_le
        refine Finset.card_le_card_of_injOn (fun P => subPath P 1 (k + 1) (by omega) (by omega)) ?_ ?_
        · intro P hP
          simp only [Finset.mem_coe, Finset.mem_filter] at hP
          have hP' := (Finset.mem_filter.mp hP.1).2
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨isGoodPath_imp_isAdmissiblePath hP'.1.2.2.1, ?_, ?_⟩
          · simp only [subPath]
            convert congrArg Prod.fst hP.2 using 2
            exact Fin.ext (by simp)
          · simp only [subPath]
            convert congrArg Prod.snd hP.2 using 2
            exact Fin.ext (by simp only [Fin.val_last]; omega)
        · intro P₁ hP₁ P₂ hP₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter] at hP₁ hP₂
          have hP₁' := (Finset.mem_filter.mp hP₁.1).2
          have hP₂' := (Finset.mem_filter.mp hP₂.1).2
          funext r
          by_cases hr0 : r.val = 0
          · have hr : r = 0 := Fin.ext hr0
            rw [hr, hP₁'.2.2.1, hP₂'.2.2.1]
          · by_cases hrlast : r.val = k + 2
            · have hr : r = Fin.last (k + 2) := Fin.ext hrlast
              rw [hr, hP₁'.2.2.2, hP₂'.2.2.2]
            · have hsub := congrFun heq ⟨r.val - 1, by omega⟩
              simp only [subPath] at hsub
              convert hsub using 2 <;> exact Fin.ext (by dsimp only; omega)
      _ = E_Γ.card * cjlF L k := by simp
      _ = cjlF L k * E_Γ.card := by ring
  -- Step 2: Choose witness path `wit e` for each `e ∈ E_Γ`
  let wit : V × V → Fin (k + 3) → V := fun e =>
    if he : e ∈ E_Γ then Classical.choose (Finset.mem_filter.mp he).2 else fun _ => w₁
  have hwit_spec : ∀ e (he : e ∈ E_Γ),
      wit e ∈ Pset ∧ wit e ⟨1, by omega⟩ = e.1 ∧ wit e ⟨k + 1, by omega⟩ = e.2 := by
    intro e he
    simp only [wit, dif_pos he]
    exact Classical.choose_spec (Finset.mem_filter.mp he).2
  -- Step 3: Conflict relation & conflict degree bound
  let Conflicts : V × V → V × V → Prop := fun e₁ e₂ =>
    ∃ r : Fin (k + 3), 2 ≤ r.val ∧ r.val ≤ k ∧ wit e₁ r = wit e₂ r
  have hConf_symm : ∀ e₁ e₂, Conflicts e₁ e₂ → Conflicts e₂ e₁ := by
    intro e₁ e₂ ⟨r, hr1, hr2, heq⟩
    exact ⟨r, hr1, hr2, heq.symm⟩
  have hConf_deg : ∀ e ∈ E_Γ, (E_Γ.filter (Conflicts e)).card ≤ (k - 1) * (cjlF L k) ^ 2 := by
    intro e he
    set Ridx : Finset (Fin (k + 3)) := Finset.univ.filter (fun r : Fin (k + 3) => 2 ≤ r.val ∧ r.val ≤ k)
    have hRidx_card : Ridx.card = k - 1 := by
      rw [← Finset.card_fin (k - 1)]
      symm
      refine Finset.card_bij (fun (j : Fin (k - 1)) _ => (⟨j.val + 2, by omega⟩ : Fin (k + 3))) ?_ ?_ ?_
      · intro j _
        simp only [Ridx, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro j₁ _ j₂ _ h
        have hv : j₁.val + 2 = j₂.val + 2 := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro r hr
        simp only [Ridx, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        refine ⟨⟨r.val - 2, by omega⟩, Finset.mem_univ _, ?_⟩
        exact Fin.ext (by dsimp only; omega)
    have hcover : E_Γ.filter (Conflicts e) ⊆
        Ridx.biUnion (fun r => E_Γ.filter (fun e' => wit e' r = wit e r)) := by
      intro e' he'
      simp only [Finset.mem_filter, Conflicts] at he'
      rcases he'.2 with ⟨r, hr1, hr2, hEq⟩
      refine Finset.mem_biUnion.mpr ⟨r, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr1, hr2⟩
      · exact Finset.mem_filter.mpr ⟨he'.1, hEq.symm⟩
    have hSr_le : ∀ r ∈ Ridx,
        (E_Γ.filter (fun e' => wit e' r = wit e r)).card ≤ (cjlF L k) ^ 2 := by
      intro r hr
      simp only [Ridx, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rcases hr with ⟨hr2, hrk⟩
      set z := wit e r
      set Sr := E_Γ.filter (fun e' => wit e' r = z)
      have he_Sr : e ∈ Sr := Finset.mem_filter.mpr ⟨he, rfl⟩
      -- Helper: for any e' ∈ Sr, subPath (wit e') 0 r.val is L-good from w₁ to z
      have hleft_good : ∀ e' ∈ Sr,
          IsGoodPath G L r.val (subPath (wit e') 0 r.val (Nat.zero_le _) (by omega)) ∧
          (subPath (wit e') 0 r.val (Nat.zero_le _) (by omega)) 0 = w₁ ∧
          (subPath (wit e') 0 r.val (Nat.zero_le _) (by omega)) (Fin.last r.val) = z := by
        intro e' he'
        have he'_E : e' ∈ E_Γ := (Finset.mem_filter.mp he').1
        have he'_z : wit e' r = z := (Finset.mem_filter.mp he').2
        have hspec := hwit_spec e' he'_E
        have hP' := (Finset.mem_filter.mp hspec.1).2
        have hsub0k := hP'.1.2.1
        have hgood_sub := isGoodPath_subPath hsub0k (i := 0) (j := r.val) (by omega) hrk
        refine ⟨?_, ?_, ?_⟩
        · refine (isGoodPath_congr (by omega)
            (P₁ := subPath (subPath (wit e') 0 k (Nat.zero_le k) (by omega)) 0 r.val (Nat.zero_le _) hrk)
            (P₂ := subPath (wit e') 0 r.val (Nat.zero_le _) (by omega)) ?_).mp hgood_sub
          intro t₁ t₂ ht
          simp only [subPath]
          congr 1
          exact Fin.ext (by dsimp only; omega)
        · simp only [subPath]
          convert hP'.2.2.1 using 2
          exact Fin.ext (by simp)
        · simp only [subPath]
          convert he'_z using 2
          exact Fin.ext (by simp only [Fin.val_last]; omega)
      -- Helper: for any e' ∈ Sr, subPath (wit e') r.val (k + 2) is L-good from z to w₂
      have hright_good : ∀ e' ∈ Sr,
          IsGoodPath G L (k + 2 - r.val) (subPath (wit e') r.val (k + 2) (by omega) le_rfl) ∧
          (subPath (wit e') r.val (k + 2) (by omega) le_rfl) 0 = z ∧
          (subPath (wit e') r.val (k + 2) (by omega) le_rfl) (Fin.last (k + 2 - r.val)) = w₂ := by
        intro e' he'
        have he'_E : e' ∈ E_Γ := (Finset.mem_filter.mp he').1
        have he'_z : wit e' r = z := (Finset.mem_filter.mp he').2
        have hspec := hwit_spec e' he'_E
        have hP' := (Finset.mem_filter.mp hspec.1).2
        have hsub2 := hP'.1.2.2.2
        have hgood_sub := isGoodPath_subPath hsub2 (i := r.val - 2) (j := k) (by omega) le_rfl
        refine ⟨?_, ?_, ?_⟩
        · refine (isGoodPath_congr (by omega)
            (P₁ := subPath (subPath (wit e') 2 (k + 2) (by omega) (by omega)) (r.val - 2) k
              (by omega) le_rfl)
            (P₂ := subPath (wit e') r.val (k + 2) (by omega) le_rfl) ?_).mp hgood_sub
          intro t₁ t₂ ht
          simp only [subPath]
          congr 1
          exact Fin.ext (by dsimp only; omega)
        · simp only [subPath]
          convert he'_z using 2
          exact Fin.ext (by simp only [Fin.val_zero]; omega)
        · simp only [subPath]
          convert hP'.2.2.2 using 2
          exact Fin.ext (by simp only [Fin.val_last]; omega)
      -- Bound (Sr.image Prod.fst).card ≤ cjlF L k
      have hfst_le : (Sr.image Prod.fst).card ≤ cjlF L k := by
        have hex : ∃ Q : Fin (r.val + 1) → V,
            IsGoodPath G L r.val Q ∧ Q 0 = w₁ ∧ Q (Fin.last r.val) = z :=
          ⟨subPath (wit e) 0 r.val (Nat.zero_le _) (by omega), hleft_good e he_Sr⟩
        have hcadm := card_admissible_le_of_isGoodPath hL1 (by omega : 1 ≤ r.val) hex
        have hmono : cjlF L r.val ≤ cjlF L k := cjlF_mono hL1 (by omega) hrk
        refine le_trans ?_ (hcadm.trans hmono)
        let pickLeft : V → Fin (r.val + 1) → V := fun u =>
          if hu : u ∈ Sr.image Prod.fst then
            subPath (wit (Classical.choose (Finset.mem_image.mp hu))) 0 r.val (Nat.zero_le _) (by omega)
          else fun _ => w₁
        refine Finset.card_le_card_of_injOn pickLeft ?_ ?_
        · intro u hu
          have hu' : u ∈ Sr.image Prod.fst := hu
          have hspec := Classical.choose_spec (Finset.mem_image.mp hu')
          have hlg := hleft_good _ hspec.1
          simp only [pickLeft, dif_pos hu', Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact ⟨isGoodPath_imp_isAdmissiblePath hlg.1, hlg.2.1, hlg.2.2⟩
        · intro u₁ hu₁ u₂ hu₂ heq
          have hu₁' : u₁ ∈ Sr.image Prod.fst := hu₁
          have hu₂' : u₂ ∈ Sr.image Prod.fst := hu₂
          have hspec₁ := Classical.choose_spec (Finset.mem_image.mp hu₁')
          have hspec₂ := Classical.choose_spec (Finset.mem_image.mp hu₂')
          simp only [pickLeft, dif_pos hu₁', dif_pos hu₂'] at heq
          have h1 := congrFun heq ⟨1, by omega⟩
          simp only [subPath] at h1
          have hw1 := (hwit_spec _ (Finset.mem_filter.mp hspec₁.1).1).2.1
          have hw2 := (hwit_spec _ (Finset.mem_filter.mp hspec₂.1).1).2.1
          have heq1 : (Classical.choose (Finset.mem_image.mp hu₁')).1 =
              (Classical.choose (Finset.mem_image.mp hu₂')).1 := by
            rw [← hw1, ← hw2]
            convert h1 using 2
          rw [← hspec₁.2, ← hspec₂.2]
          exact heq1
      -- Bound (Sr.image Prod.snd).card ≤ cjlF L k
      have hsnd_le : (Sr.image Prod.snd).card ≤ cjlF L k := by
        have hex : ∃ Q : Fin (k + 2 - r.val + 1) → V,
            IsGoodPath G L (k + 2 - r.val) Q ∧ Q 0 = z ∧ Q (Fin.last (k + 2 - r.val)) = w₂ :=
          ⟨subPath (wit e) r.val (k + 2) (by omega) le_rfl, hright_good e he_Sr⟩
        have hcadm := card_admissible_le_of_isGoodPath hL1 (by omega : 1 ≤ k + 2 - r.val) hex
        have hmono : cjlF L (k + 2 - r.val) ≤ cjlF L k := cjlF_mono hL1 (by omega) (by omega)
        refine le_trans ?_ (hcadm.trans hmono)
        let pickRight : V → Fin (k + 2 - r.val + 1) → V := fun v =>
          if hv : v ∈ Sr.image Prod.snd then
            subPath (wit (Classical.choose (Finset.mem_image.mp hv))) r.val (k + 2) (by omega) le_rfl
          else fun _ => w₂
        refine Finset.card_le_card_of_injOn pickRight ?_ ?_
        · intro v hv
          have hv' : v ∈ Sr.image Prod.snd := hv
          have hspec := Classical.choose_spec (Finset.mem_image.mp hv')
          have hrg := hright_good _ hspec.1
          simp only [pickRight, dif_pos hv', Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact ⟨isGoodPath_imp_isAdmissiblePath hrg.1, hrg.2.1, hrg.2.2⟩
        · intro v₁ hv₁ v₂ hv₂ heq
          have hv₁' : v₁ ∈ Sr.image Prod.snd := hv₁
          have hv₂' : v₂ ∈ Sr.image Prod.snd := hv₂
          have hspec₁ := Classical.choose_spec (Finset.mem_image.mp hv₁')
          have hspec₂ := Classical.choose_spec (Finset.mem_image.mp hv₂')
          simp only [pickRight, dif_pos hv₁', dif_pos hv₂'] at heq
          have h1 := congrFun heq ⟨k + 1 - r.val, by omega⟩
          simp only [subPath] at h1
          have hw1 := (hwit_spec _ (Finset.mem_filter.mp hspec₁.1).1).2.2
          have hw2 := (hwit_spec _ (Finset.mem_filter.mp hspec₂.1).1).2.2
          have heq2 : (Classical.choose (Finset.mem_image.mp hv₁')).2 =
              (Classical.choose (Finset.mem_image.mp hv₂')).2 := by
            rw [← hw1, ← hw2]
            convert h1 using 2 <;> exact Fin.ext (by dsimp only; omega)
          rw [← hspec₁.2, ← hspec₂.2]
          exact heq2
      have hSr_sub : Sr ⊆ (Sr.image Prod.fst) ×ˢ (Sr.image Prod.snd) := by
        intro e' he'
        exact Finset.mem_product.mpr
          ⟨Finset.mem_image.mpr ⟨e', he', rfl⟩, Finset.mem_image.mpr ⟨e', he', rfl⟩⟩
      calc
        Sr.card ≤ ((Sr.image Prod.fst) ×ˢ (Sr.image Prod.snd)).card := Finset.card_le_card hSr_sub
        _ = (Sr.image Prod.fst).card * (Sr.image Prod.snd).card := Finset.card_product _ _
        _ ≤ cjlF L k * cjlF L k := Nat.mul_le_mul hfst_le hsnd_le
        _ = (cjlF L k) ^ 2 := by ring
    calc
      (E_Γ.filter (Conflicts e)).card
          ≤ (Ridx.biUnion (fun r => E_Γ.filter (fun e' => wit e' r = wit e r))).card :=
            Finset.card_le_card hcover
      _ ≤ ∑ r ∈ Ridx, (E_Γ.filter (fun e' => wit e' r = wit e r)).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ Ridx, (cjlF L k) ^ 2 := Finset.sum_le_sum hSr_le
      _ = Ridx.card * (cjlF L k) ^ 2 := by simp
      _ = (k - 1) * (cjlF L k) ^ 2 := by rw [hRidx_card]
  -- Step 4: Apply greedy independent set
  obtain ⟨E_ind, hE_ind_sub, hE_ind_indep, hE_card⟩ :=
    greedy_indep_set E_Γ Conflicts hConf_symm ((k - 1) * (cjlF L k) ^ 2)
      (fun e he => by convert hConf_deg e he)
  refine ⟨E_ind, wit, hE_ind_sub.trans (Finset.filter_subset _ _), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    exact ((Finset.mem_filter.mp (hwit_spec e (hE_ind_sub he)).1).2).1.1
  · intro e he r
    exact ((Finset.mem_filter.mp (hwit_spec e (hE_ind_sub he)).1).2).2.1 r
  · intro e he
    exact (hwit_spec e (hE_ind_sub he)).2.1
  · intro e he
    exact (hwit_spec e (hE_ind_sub he)).2.2
  · intro e₁ he₁ e₂ he₂ hne r hr2 hrk hEq
    exact hE_ind_indep e₁ he₁ e₂ he₂ hne ⟨r, hr2, hrk, hEq⟩
  · calc
      δ ^ (k + 2) ≤ 4 * (k + 3) ^ (k + 3) * Fintype.card V * Pset.card := hPset_ge
      _ ≤ 4 * (k + 3) ^ (k + 3) * Fintype.card V * (cjlF L k * E_Γ.card) :=
          Nat.mul_le_mul_left _ hPset_le_E
      _ ≤ 4 * (k + 3) ^ (k + 3) * Fintype.card V *
            (cjlF L k * (((k - 1) * (cjlF L k) ^ 2 + 1) * E_ind.card)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hE_card)
      _ = 4 * (k + 3) ^ (k + 3) * cjlF L k * ((k - 1) * (cjlF L k) ^ 2 + 1) *
            Fintype.card V * E_ind.card := by ring

/- ### Main Theorem 1: `psiK_extremalNumber_upper` -/

/-- If `k ≥ 2` and a connected bipartite graph `H` satisfies `ex(n, H) ≤ C_H * n ^ (2 - 1 / ρ)`
for some `ρ ≥ 1`, then
`ex(n, Ψ^{(k)}(H)) ≤ C * n ^ (2 - (1 + (k - 1) * ρ) / (1 + k * ρ))`. -/
theorem psiK_extremalNumber_upper (k : ℕ) (hk : 2 ≤ k)
    (H : BipartiteGraph) {ρ : ℝ} (hρ : 1 ≤ ρ) {C_H : ℝ} (hCH : 0 < C_H)
    (hH : ∀ n : ℕ, (extremalNumber n H.graph : ℝ) ≤ C_H * (n : ℝ) ^ (2 - 1 / ρ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (extremalNumber n (psiFull k H) : ℝ) ≤
        C * (n : ℝ) ^ (2 - (1 + ((k : ℝ) - 1) * ρ) / (1 + (k : ℝ) * ρ)) := by
  classical
  let ε : ℝ := ρ / (1 + (k : ℝ) * ρ)
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hρ_pos : 0 < ρ := by linarith
  have hden_pos : 0 < 1 + (k : ℝ) * ρ := by nlinarith
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by
    dsimp only [ε]
    rw [div_lt_one hden_pos]
    nlinarith
  have hexp_eq : 1 + ε = 2 - (1 + ((k : ℝ) - 1) * ρ) / (1 + (k : ℝ) * ρ) := by
    dsimp only [ε]
    field_simp [hden_pos.ne']
    ring
  have hexp_H_nonneg : 0 ≤ 2 - 1 / ρ := by
    have hinv : 1 / ρ ≤ 1 := by rw [div_le_one hρ_pos]; exact hρ
    linarith
  suffices h : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (extremalNumber n (psiFull k H) : ℝ) ≤ C * (n : ℝ) ^ (1 + ε) by
    simpa only [hexp_eq] using h
  refine extremalNumber_le_of_almostRegular_nonempty_psiK (psiFull k H) hε0 hε1 ?_
  intro K hK
  let M : ℕ := max 1 (Fintype.card H.V)
  have hM1 : 1 ≤ M := le_max_left 1 _
  obtain ⟨L₀, hL₀, hL_fn⟩ := card_notGood_kPaths_le k M K hk hM1 hK
  let L : ℕ := max L₀ (24 * (k + 1) ^ 2 * K ^ (k + 2) + 1)
  have hL_ge_L₀ : L₀ ≤ L := le_max_left _ _
  have hL_big : 24 * (k + 1) ^ 2 * K ^ (k + 2) ≤ L := by
    have : 24 * (k + 1) ^ 2 * K ^ (k + 2) + 1 ≤ L := le_max_right _ _
    omega
  have hL1 : 1 ≤ L := le_trans hL₀ hL_ge_L₀
  obtain ⟨δ₁, hδ₁⟩ := hL_fn L hL_ge_L₀
  let δ₀ : ℕ := max δ₁ (2 * (k + 2) ^ 2)
  let C_tot : ℕ := 4 * (k + 3) ^ (k + 3) * cjlF L k * ((k - 1) * (cjlF L k) ^ 2 + 1)
  have hCtot_pos : (0 : ℝ) < (C_tot : ℝ) := by
    have h1 : 0 < cjlF L k := cjlF_pos hL1 k
    have h2 : 0 < C_tot := by dsimp only [C_tot]; positivity
    exact_mod_cast h2
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  let A : ℝ := (C_tot : ℝ) * C_H * (2 * (K : ℝ)) ^ (2 - 1 / ρ)
  have hA_pos : 0 < A := by positivity
  refine ⟨δ₀, A ^ ε, Real.rpow_pos_of_pos hA_pos ε, ?_⟩
  intro V _ _ G _ δ hV hfree hδ hdeg
  have hδ_ge_δ₁ : δ₁ ≤ δ := le_trans (le_max_left _ _) hδ
  have hδ_big : 2 * (k + 2) ^ 2 ≤ δ := le_trans (le_max_right _ _) hδ
  have hδ_nat_pos : 0 < δ := by nlinarith
  have hnotPsi : ¬ HasPsiKComplete G k M :=
    not_hasPsiKComplete_of_free_psiFull k hk H G hfree
  have hng := hδ₁ V G δ hnotPsi hδ_ge_δ₁ hdeg
  have hclean := card_cleanPaths_ge G hk hL_big hL1 hδ_big hdeg hng
  obtain ⟨χ, w₁, w₂, hw₁, hw₂, hPset_ge⟩ :=
    exists_coloring_endpoints_cleanPaths_ge G hV hδ_nat_pos hclean
  let U := (G.neighborFinset w₁).filter (fun u => χ u = ⟨1, by omega⟩)
  let W := (G.neighborFinset w₂).filter (fun v => χ v = ⟨k + 1, by omega⟩)
  obtain ⟨E_ind, wit, hE_sub, hwit_simple, hwit_col, hwit_1, hwit_k1, hE_indep, hE_ge⟩ :=
    exists_indep_bipartite_edges G hk hL1 χ hPset_ge
  have hdisj : Disjoint U W := by
    rw [Finset.disjoint_left]
    intro x hxU hxW
    have h1 : χ x = ⟨1, by omega⟩ := (Finset.mem_filter.mp hxU).2
    have h2 : χ x = ⟨k + 1, by omega⟩ := (Finset.mem_filter.mp hxW).2
    rw [h1] at h2
    have hv : (1 : ℕ) = k + 1 := congrArg Fin.val h2
    omega
  have hU_col : ∀ u ∈ U, χ u = ⟨1, by omega⟩ := fun u hu => (Finset.mem_filter.mp hu).2
  have hU_adj : ∀ u ∈ U, G.Adj w₁ u := fun u hu =>
    (G.mem_neighborFinset w₁ u).mp (Finset.mem_filter.mp hu).1
  have hW_col : ∀ v ∈ W, χ v = ⟨k + 1, by omega⟩ := fun v hv => (Finset.mem_filter.mp hv).2
  have hW_adj : ∀ v ∈ W, G.Adj w₂ v := fun v hv =>
    (G.mem_neighborFinset w₂ v).mp (Finset.mem_filter.mp hv).1
  have hfree_ind : H.graph.Free (indGraph U W E_ind hdisj) :=
    free_indGraph_of_free_psiFull hk H G χ hw₁ hw₂ hdisj
      hU_col hU_adj hW_col hW_adj wit hwit_simple hwit_col hwit_1 hwit_k1 hE_indep hfree
  have hE_le_ex : E_ind.card ≤ extremalNumber (U ∪ W).card H.graph := by
    rw [card_edgeFinset_indGraph U W E_ind hdisj hE_sub]
    have hle := SimpleGraph.card_edgeFinset_le_extremalNumber (G := indGraph U W E_ind hdisj) hfree_ind
    rwa [Fintype.card_coe] at hle
  have hcard_UW : (U ∪ W).card ≤ 2 * K * δ := by
    have hU : U.card ≤ K * δ := by
      calc
        U.card ≤ (G.neighborFinset w₁).card := Finset.card_filter_le _ _
        _ = G.degree w₁ := G.card_neighborFinset_eq_degree w₁
        _ ≤ K * δ := (hdeg w₁).2
    have hW : W.card ≤ K * δ := by
      calc
        W.card ≤ (G.neighborFinset w₂).card := Finset.card_filter_le _ _
        _ = G.degree w₂ := G.card_neighborFinset_eq_degree w₂
        _ ≤ K * δ := (hdeg w₂).2
    calc
      (U ∪ W).card ≤ U.card + W.card := Finset.card_union_le U W
      _ ≤ K * δ + K * δ := Nat.add_le_add hU hW
      _ = 2 * K * δ := by ring
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ_nat_pos
  have hE_real :
      (E_ind.card : ℝ) ≤
        C_H * ((2 * (K : ℝ)) ^ (2 - 1 / ρ) * (δ : ℝ) ^ (2 - 1 / ρ)) := by
    have h1 : (E_ind.card : ℝ) ≤ (extremalNumber (U ∪ W).card H.graph : ℝ) := by
      exact_mod_cast hE_le_ex
    have h2 : (extremalNumber (U ∪ W).card H.graph : ℝ) ≤
        C_H * ((U ∪ W).card : ℝ) ^ (2 - 1 / ρ) := hH (U ∪ W).card
    have h3 : ((U ∪ W).card : ℝ) ≤ 2 * (K : ℝ) * (δ : ℝ) := by
      exact_mod_cast hcard_UW
    have h4 : ((U ∪ W).card : ℝ) ^ (2 - 1 / ρ) ≤ (2 * (K : ℝ) * (δ : ℝ)) ^ (2 - 1 / ρ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) h3 hexp_H_nonneg
    rw [Real.mul_rpow (by positivity) hδ_pos.le] at h4
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h4 hCH.le))
  have hδ_k2_real :
      (δ : ℝ) ^ (k + 2) ≤ (A * (Fintype.card V : ℝ)) * (δ : ℝ) ^ (2 - 1 / ρ) := by
    have h0 : (δ : ℝ) ^ (k + 2) ≤ (C_tot : ℝ) * (Fintype.card V : ℝ) * (E_ind.card : ℝ) := by
      have hnat : δ ^ (k + 2) ≤ C_tot * Fintype.card V * E_ind.card := hE_ge
      exact_mod_cast hnat
    calc
      (δ : ℝ) ^ (k + 2)
          ≤ (C_tot : ℝ) * (Fintype.card V : ℝ) * (E_ind.card : ℝ) := h0
      _ ≤ (C_tot : ℝ) * (Fintype.card V : ℝ) *
            (C_H * ((2 * (K : ℝ)) ^ (2 - 1 / ρ) * (δ : ℝ) ^ (2 - 1 / ρ))) :=
          mul_le_mul_of_nonneg_left hE_real (by positivity)
      _ = (A * (Fintype.card V : ℝ)) * (δ : ℝ) ^ (2 - 1 / ρ) := by dsimp only [A]; ring
  have hδ_split : (δ : ℝ) ^ (k + 2) = (δ : ℝ) ^ ((k : ℝ) + 1 / ρ) * (δ : ℝ) ^ (2 - 1 / ρ) := by
    rw [← Real.rpow_add hδ_pos]
    have hexp : ((k : ℝ) + 1 / ρ) + (2 - 1 / ρ) = ((k + 2 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hexp]
    exact (Real.rpow_natCast (δ : ℝ) (k + 2)).symm
  rw [hδ_split] at hδ_k2_real
  have hδ_pow : (δ : ℝ) ^ ((k : ℝ) + 1 / ρ) ≤ A * (Fintype.card V : ℝ) :=
    le_of_mul_le_mul_right hδ_k2_real (Real.rpow_pos_of_pos hδ_pos _)
  have hpow_le := Real.rpow_le_rpow (Real.rpow_nonneg hδ_pos.le _) hδ_pow hε0.le
  rw [← Real.rpow_mul hδ_pos.le, Real.mul_rpow hA_pos.le (Nat.cast_nonneg _)] at hpow_le
  have hexp_mul : ((k : ℝ) + 1 / ρ) * ε = 1 := by
    dsimp only [ε]
    field_simp [hρ_pos.ne', hden_pos.ne']
    ring
  rw [hexp_mul, Real.rpow_one] at hpow_le
  exact hpow_le

/- ### Main Theorem 2: `rootedForRat_upper` -/

/-- If `H₁` embeds as a subgraph of `H₂`, then `ex(n, H₁) ≤ ex(n, H₂)`. -/
private lemma extremalNumber_mono_of_copy {V₁ V₂ : Type*}
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} (c : Copy H₁ H₂) (n : ℕ) :
    extremalNumber n H₁ ≤ extremalNumber n H₂ := by
  conv_lhs => rw [← Fintype.card_fin n]
  rw [SimpleGraph.extremalNumber_le_iff]
  intro G _ hfree
  have hfree₂ : H₂.Free G := fun ⟨c₂⟩ => hfree ⟨c₂.comp c⟩
  have hle := SimpleGraph.card_edgeFinset_le_extremalNumber hfree₂
  simpa [Fintype.card_fin] using hle

/-- Universal Turán upper bound for `rootedForRat`: for all `0 < a ≤ b` and `t ≥ 1`,
`ex(n, (rootedForRat a b).blowup t) ≤ C * n ^ (2 - a / b)`. -/
theorem rootedForRat_upper (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) (t : ℕ) (ht : 1 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (extremalNumber n ((rootedForRat a b ha hab).blowup t) : ℝ) ≤
        C * (n : ℝ) ^ (2 - (a : ℝ) / (b : ℝ)) := by
  by_cases hEq : a = b
  · have hdef : rootedForRat a b ha hab = baseP3 := by
      rw [rootedForRat]; simp [hEq]
    rw [hdef]
    subst hEq
    refine ⟨(2 * t : ℝ), by positivity, fun n => ?_⟩
    have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hexp : 2 - (a : ℝ) / (a : ℝ) = 1 := by
      rw [div_self ha_ne]; ring
    rw [hexp, Real.rpow_one]
    have hnat := extremalNumber_baseP3_blowup_le t n
    have hreal : (extremalNumber n (baseP3.blowup t) : ℝ) ≤ ((2 * t * n : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa [Nat.cast_mul, mul_assoc] using hreal
  · by_cases h2 : 2 * a ≤ b
    · have hdef : rootedForRat a b ha hab =
          psiStar 1 le_rfl (rootedForRat a (b - a) ha (by omega)) := by
        rw [rootedForRat]; simp [hEq, h2]
      rw [hdef]
      set F₀ := rootedForRat a (b - a) ha (by omega)
      obtain ⟨C₀, hC₀, hF₀⟩ := rootedForRat_upper a (b - a) ha (by omega) t ht
      let ρ : ℝ := ((b - a : ℕ) : ℝ) / (a : ℝ)
      have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
      have hba_pos : (0 : ℝ) < ((b - a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hρ : 1 ≤ ρ := by
        dsimp only [ρ]
        rw [one_le_div ha_pos]
        exact_mod_cast (by omega : a ≤ b - a)
      have hH_bound : ∀ n : ℕ,
          (extremalNumber n (F₀.blowupBipartite t ht).graph : ℝ) ≤
            C₀ * (n : ℝ) ^ (2 - 1 / ρ) := by
        intro n
        have h1div : 1 / ρ = (a : ℝ) / ((b - a : ℕ) : ℝ) := by
          dsimp only [ρ]; exact one_div_div _ _
        rw [h1div]
        exact hF₀ n
      obtain ⟨C, hC, hPsi⟩ :=
        psiOne_extremalNumber_upper (F₀.blowupBipartite t ht) hρ hC₀ hH_bound
      have hexp : 2 - 1 / (ρ + 1) = 2 - (a : ℝ) / (b : ℝ) := by
        have hba_cast : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hab
        have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
        dsimp only [ρ]
        rw [hba_cast]
        field_simp [ha_pos.ne', hb_pos.ne']
        ring
      refine ⟨C, hC, fun n => ?_⟩
      have hmono : (extremalNumber n ((psiStar 1 le_rfl F₀).blowup t) : ℝ) ≤
          (extremalNumber n (psiFull 1 (F₀.blowupBipartite t ht)) : ℝ) := by
        exact_mod_cast extremalNumber_mono_of_copy (psiStarBlowupCopyPsiFull 1 le_rfl F₀ t ht) n
      rw [← hexp]
      exact hmono.trans (hPsi n)
    · let k : ℕ := (b - 1) / (b - a)
      have hba : 0 < b - a := by omega
      have hk2 : 2 ≤ k := by
        dsimp only [k]
        rw [Nat.le_div_iff_mul_le hba]
        omega
      have hk_le : k * (b - a) ≤ b - 1 := Nat.div_mul_le_self (b - 1) (b - a)
      have hk_gt : b - 1 < k * (b - a) + (b - a) := by
        dsimp only [k]
        exact Nat.lt_div_mul_add (a := b - 1) hba
      let a₀ : ℕ := b - k * (b - a)
      let b₀ : ℕ := b - a
      have ha₀_pos : 0 < a₀ := by dsimp only [a₀]; omega
      have ha₀_le : a₀ ≤ b₀ := by dsimp only [a₀, b₀]; omega
      have hdef : rootedForRat a b ha hab =
          psiStar k (by omega) (rootedForRat a₀ b₀ ha₀_pos ha₀_le) := by
        rw [rootedForRat]
        simp only [hEq, dite_false, h2]
        rfl
      rw [hdef]
      set F₀ := rootedForRat a₀ b₀ ha₀_pos ha₀_le
      obtain ⟨C₀, hC₀, hF₀⟩ := rootedForRat_upper a₀ b₀ ha₀_pos ha₀_le t ht
      let ρ : ℝ := (b₀ : ℝ) / (a₀ : ℝ)
      have ha₀_real_pos : (0 : ℝ) < (a₀ : ℝ) := Nat.cast_pos.mpr ha₀_pos
      have hρ : 1 ≤ ρ := by
        dsimp only [ρ]
        rw [one_le_div ha₀_real_pos]
        exact_mod_cast ha₀_le
      have hH_bound : ∀ n : ℕ,
          (extremalNumber n (F₀.blowupBipartite t ht).graph : ℝ) ≤
            C₀ * (n : ℝ) ^ (2 - 1 / ρ) := by
        intro n
        have h1div : 1 / ρ = (a₀ : ℝ) / (b₀ : ℝ) := by
          dsimp only [ρ]; exact one_div_div _ _
        rw [h1div]
        exact hF₀ n
      obtain ⟨C, hC, hPsi⟩ :=
        psiK_extremalNumber_upper k hk2 (F₀.blowupBipartite t ht) hρ hC₀ hH_bound
      have hexp : 2 - (1 + ((k : ℝ) - 1) * ρ) / (1 + (k : ℝ) * ρ) = 2 - (a : ℝ) / (b : ℝ) := by
        have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
        have hkleb : k * (b - a) ≤ b := by omega
        have ha₀_cast : (a₀ : ℝ) = (b : ℝ) - (k : ℝ) * ((b : ℝ) - (a : ℝ)) := by
          dsimp only [a₀]
          rw [Nat.cast_sub hkleb, Nat.cast_mul, Nat.cast_sub hab]
        have hb₀_cast : (b₀ : ℝ) = (b : ℝ) - (a : ℝ) := by
          dsimp only [b₀]
          exact Nat.cast_sub hab
        have hden_pos : 0 < 1 + (k : ℝ) * ρ := by positivity
        dsimp only [ρ] at hden_pos ⊢
        rw [ha₀_cast] at ha₀_real_pos hden_pos ⊢
        rw [hb₀_cast] at hden_pos ⊢
        field_simp [ha₀_real_pos.ne', hb_pos.ne', hden_pos.ne']
        ring
      refine ⟨C, hC, fun n => ?_⟩
      have hmono : (extremalNumber n ((psiStar k (by omega) F₀).blowup t) : ℝ) ≤
          (extremalNumber n (psiFull k (F₀.blowupBipartite t ht)) : ℝ) := by
        exact_mod_cast extremalNumber_mono_of_copy
          (psiStarBlowupCopyPsiFull k (by omega) F₀ t ht) n
      rw [← hexp]
      exact hmono.trans (hPsi n)
termination_by b
decreasing_by
  · omega
  · omega

end Erdos571
