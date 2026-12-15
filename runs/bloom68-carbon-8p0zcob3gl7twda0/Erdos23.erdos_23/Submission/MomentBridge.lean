import Submission.Counterexample
import Submission.FlagMoments
import Submission.EdgeFrames
import Submission.C5Stability

/-!
# Moment Bridge: Independent Factorization, Bernstein Edge-Density Bounds, and Conditional Cuts

This module bridges the finite minimal counterexample `(G, w)` (and its uniform `M`-blowup
`(blowupGraph G M, blowupWeight w M)`) to the linear, RLT, PSD, and Multi-IH inequalities of the
rational dual certificates:

1. `tupleExpect_indep_prod`: exact factorization `E[(f₁ ∘ σ₁) * (f₂ ∘ σ₂)] = E[f₁] * E[f₂]` for any
   pair of disjoint coordinate embeddings `σ₁ : Fin m₁ ↪ Fin N` and `σ₂ : Fin m₂ ↪ Fin N`,
   validating all McCormick RLT and block-factorization inequalities with zero collision error.
2. `edgeDensity G w` (`ρ = 2 e_w`): proves `4 / 25 < edgeDensity G w ≤ 1 / 2` on a minimal
   counterexample, exact disjoint-edge power moments `E[∏_{r < d} 1_{t(2r) ~ t(2r+1)}] = ρ^d`,
   and Bernstein polynomial nonnegativity `(ρ - rlo)^a * (rhi - ρ)^b ≥ 0` on every slab `[rlo, rhi]`.
3. `flagInd` & 1-vertex inductive partition-of-unity (`sum_flagInd_snoc`): clean triangle-free
   orbit-representative evaluation without enumerating `2^21` or `2^28` raw tables.
4. `tupleExpect_multi_ih_cut_ge`: integrates `exists_bool_cut_on_subset_le_multi_block_ih` over any
   nonnegative anchor observable `R : (Fin k → W) → ℝ`, establishing all individual-block and
   partition-of-unity Zero-Cushion cuts across all 6 sectors with zero `O(1 / M)` error.
-/

open SimpleGraph BigOperators

namespace Erdos23

section IndepFactorization

/-- Exact independent factorization of `tupleExpect`: if `σ₁ : Fin m₁ ↪ Fin N` and
`σ₂ : Fin m₂ ↪ Fin N` have disjoint ranges (`∀ i j, σ₁ i ≠ σ₂ j`) and `∑ v, w v = 1`, then
`tupleExpect w (fun t => f₁ (t ∘ σ₁) * f₂ (t ∘ σ₂)) = tupleExpect w f₁ * tupleExpect w f₂`. -/
lemma tupleExpect_indep_prod {V : Type*} [Fintype V] {w : V → ℝ}
    (hw_sum : ∑ v : V, w v = 1) {m₁ m₂ N : ℕ}
    (σ₁ : Fin m₁ ↪ Fin N) (σ₂ : Fin m₂ ↪ Fin N)
    (h_disj : ∀ i j, σ₁ i ≠ σ₂ j)
    (f₁ : (Fin m₁ → V) → ℝ) (f₂ : (Fin m₂ → V) → ℝ) :
    tupleExpect w (fun t : Fin N → V => f₁ (fun i => t (σ₁ i)) * f₂ (fun j => t (σ₂ j))) =
      tupleExpect w f₁ * tupleExpect w f₂ := by
  classical
  -- Embed `Fin (m₁ + m₂) ↪ Fin N` by gluing `σ₁` and `σ₂` along `finSumFinEquiv`!
  let σ_sum : Fin m₁ ⊕ Fin m₂ ↪ Fin N :=
    { toFun := Sum.elim σ₁ σ₂
      inj' := by
        rintro (i₁ | j₁) (i₂ | j₂) h
        · exact congr_arg Sum.inl (σ₁.injective h)
        · exact (h_disj i₁ j₂ h).elim
        · exact (h_disj i₂ j₁ h.symm).elim
        · exact congr_arg Sum.inr (σ₂.injective h) }
  let σ₁₂ : Fin (m₁ + m₂) ↪ Fin N := finSumFinEquiv.symm.toEmbedding.trans σ_sum
  have hσ₁ : ∀ i : Fin m₁, σ₁₂ (finSumFinEquiv (Sum.inl i)) = σ₁ i := by
    intro i
    change σ_sum (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) = σ₁ i
    rw [Equiv.symm_apply_apply]
    rfl
  have hσ₂ : ∀ j : Fin m₂, σ₁₂ (finSumFinEquiv (Sum.inr j)) = σ₂ j := by
    intro j
    change σ_sum (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = σ₂ j
    rw [Equiv.symm_apply_apply]
    rfl
  let g : (Fin (m₁ + m₂) → V) → ℝ := fun u =>
    f₁ (fun i => u (finSumFinEquiv (Sum.inl i))) *
    f₂ (fun j => u (finSumFinEquiv (Sum.inr j)))
  have h_emb :
      (fun t : Fin N → V => f₁ (fun i => t (σ₁ i)) * f₂ (fun j => t (σ₂ j))) =
      (fun t : Fin N → V => g (fun k => t (σ₁₂ k))) := by
    ext t
    dsimp only [g]
    simp_rw [hσ₁, hσ₂]
  rw [h_emb, tupleExpect_comp_embedding hw_sum σ₁₂ g]
  -- Now split `Fin (m₁ + m₂) → V` into `(Fin m₁ → V) × (Fin m₂ → V)`!
  let e_split : (Fin m₁ → V) × (Fin m₂ → V) ≃ (Fin (m₁ + m₂) → V) :=
    (Equiv.sumArrowEquivProdArrow (Fin m₁) (Fin m₂) V).symm.trans
      (finSumFinEquiv.arrowCongr (Equiv.refl V))
  unfold tupleExpect
  rw [← Equiv.sum_comp e_split, Fintype.sum_prod_type]
  have h_term : ∀ (s₁ : Fin m₁ → V) (s₂ : Fin m₂ → V),
      tupleWeight w (e_split (s₁, s₂)) * g (e_split (s₁, s₂)) =
      (tupleWeight w s₁ * f₁ s₁) * (tupleWeight w s₂ * f₂ s₂) := by
    intro s₁ s₂
    have hg₁ : (fun i : Fin m₁ => e_split (s₁, s₂) (finSumFinEquiv (Sum.inl i))) = s₁ := by
      ext i; simp [e_split]
    have hg₂ : (fun j : Fin m₂ => e_split (s₁, s₂) (finSumFinEquiv (Sum.inr j))) = s₂ := by
      ext j; simp [e_split]
    have hwt : tupleWeight w (e_split (s₁, s₂)) = tupleWeight w s₁ * tupleWeight w s₂ := by
      unfold tupleWeight
      rw [← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_; simp [e_split]
      · refine Finset.prod_congr rfl fun j _ => ?_; simp [e_split]
    dsimp only [g]
    rw [hg₁, hg₂, hwt]
    ring
  simp_rw [h_term, ← Finset.mul_sum, ← Finset.sum_mul]

/-- General McCormick RLT nonnegativity on disjoint tuple coordinates: if `0 ≤ f₁ t` for all `t`
and `L₂ ≤ tupleExpect w f₂ ≤ U₂`, then
`L₂ * tupleExpect w f₁ ≤ tupleExpect w (fun t => f₁ (t ∘ σ₁) * f₂ (t ∘ σ₂))` and
`tupleExpect w (fun t => f₁ (t ∘ σ₁) * f₂ (t ∘ σ₂)) ≤ U₂ * tupleExpect w f₁`. -/
lemma tupleExpect_rlt_bounds {V : Type*} [Fintype V] {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hw_sum : ∑ v : V, w v = 1) {m₁ m₂ N : ℕ}
    (σ₁ : Fin m₁ ↪ Fin N) (σ₂ : Fin m₂ ↪ Fin N) (h_disj : ∀ i j, σ₁ i ≠ σ₂ j)
    (f₁ : (Fin m₁ → V) → ℝ) (hf₁ : ∀ s, 0 ≤ f₁ s)
    (f₂ : (Fin m₂ → V) → ℝ) {L₂ U₂ : ℝ}
    (hL₂ : L₂ ≤ tupleExpect w f₂) (hU₂ : tupleExpect w f₂ ≤ U₂) :
    L₂ * tupleExpect w f₁ ≤
      tupleExpect w (fun t : Fin N → V => f₁ (fun i => t (σ₁ i)) * f₂ (fun j => t (σ₂ j))) ∧
    tupleExpect w (fun t : Fin N → V => f₁ (fun i => t (σ₁ i)) * f₂ (fun j => t (σ₂ j))) ≤
      U₂ * tupleExpect w f₁ := by
  rw [tupleExpect_indep_prod hw_sum σ₁ σ₂ h_disj f₁ f₂]
  have hf₁_nn : 0 ≤ tupleExpect w f₁ := tupleExpect_nonneg hw hf₁
  exact ⟨by nlinarith, by nlinarith⟩

/-- Symmetric two-sided McCormick box inequalities for `L₁ ≤ E[f₁] ≤ U₁` and `L₂ ≤ E[f₂] ≤ U₂`. -/
lemma tupleExpect_mccormick_four {V : Type*} [Fintype V] {w : V → ℝ}
    (hw_sum : ∑ v : V, w v = 1) {m₁ m₂ N : ℕ}
    (σ₁ : Fin m₁ ↪ Fin N) (σ₂ : Fin m₂ ↪ Fin N) (h_disj : ∀ i j, σ₁ i ≠ σ₂ j)
    (f₁ : (Fin m₁ → V) → ℝ) (f₂ : (Fin m₂ → V) → ℝ)
    {L₁ U₁ L₂ U₂ : ℝ}
    (hL₁ : L₁ ≤ tupleExpect w f₁) (hU₁ : tupleExpect w f₁ ≤ U₁)
    (hL₂ : L₂ ≤ tupleExpect w f₂) (hU₂ : tupleExpect w f₂ ≤ U₂) :
    let E₁ := tupleExpect w f₁
    let E₂ := tupleExpect w f₂
    let E₁₂ := tupleExpect w (fun t : Fin N → V => f₁ (fun i => t (σ₁ i)) * f₂ (fun j => t (σ₂ j)))
    0 ≤ E₁₂ - L₁ * E₂ - L₂ * E₁ + L₁ * L₂ ∧
    0 ≤ -E₁₂ + L₁ * E₂ + U₂ * E₁ - L₁ * U₂ ∧
    0 ≤ -E₁₂ + U₁ * E₂ + L₂ * E₁ - U₁ * L₂ ∧
    0 ≤ E₁₂ - U₁ * E₂ - U₂ * E₁ + U₁ * U₂ := by
  dsimp only
  rw [tupleExpect_indep_prod hw_sum σ₁ σ₂ h_disj f₁ f₂]
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

end IndepFactorization

section BernsteinRho

open scoped Classical in
/-- Twice the weighted edge sum `ρ = ∑ u, ∑ v, if G.Adj u v then w u * w v else 0 = 2 e_w`. -/
noncomputable def edgeDensity {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  ∑ u : V, ∑ v : V, if G.Adj u v then w u * w v else 0

lemma edgeDensity_eq_sum_weightedDeg {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) :
    edgeDensity G w = ∑ u : V, w u * weightedDeg G w u := by
  classical
  unfold edgeDensity weightedDeg
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

open scoped Classical in
lemma edgeDensity_eq_tupleExpect_two {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) :
    edgeDensity G w =
      tupleExpect w (fun t : Fin 2 → V => if G.Adj (t 0) (t 1) then (1 : ℝ) else 0) := by
  classical
  unfold edgeDensity tupleExpect tupleWeight
  let e2 : V × V ≃ (Fin 2 → V) :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun t => (t 0, t 1)
      left_inv := fun _ => rfl
      right_inv := fun t => by ext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [Fin.prod_univ_two]
  by_cases h : G.Adj u v
  · have he : G.Adj (e2 (u, v) 0) (e2 (u, v) 1) := h
    simp only [h, he, ↓reduceIte, mul_one]
    rfl
  · have he : ¬ G.Adj (e2 (u, v) 0) (e2 (u, v) 1) := h
    simp [h, he]

/-- On any minimal counterexample, `4 / 25 < edgeDensity G w ≤ 1 / 2`. -/
lemma edgeDensity_bounds_of_counterexample {k : ℕ} (hk : 1 ≤ k)
    (G : SimpleGraph (Fin k)) (hG : G.CliqueFree 3)
    (w : Fin k → ℝ) (hw_pos : ∀ x, 0 < w x) (hw_sum : ∑ x, w x = 1)
    (hPhi : 1 / 25 < minMonoWeight G w)
    (h_max : ∀ w' : Fin k → ℝ, (∀ x, 0 ≤ w' x) → ∑ x, w' x = 1 →
      minMonoWeight G w' ≤ minMonoWeight G w) :
    4 / 25 < edgeDensity G w ∧ edgeDensity G w ≤ 1 / 2 := by
  have hw_nn : ∀ x, 0 ≤ w x := fun x => (hw_pos x).le
  constructor
  · rw [edgeDensity_eq_sum_weightedDeg]
    have hgt : ∀ x : Fin k, w x * (4 / 25 : ℝ) < w x * weightedDeg G w x := fun x =>
      mul_lt_mul_of_pos_left
        (weightedDeg_gt_four_twentyfifths hk G w hw_pos hw_sum hPhi h_max x) (hw_pos x)
    have hsum_lt : (∑ x : Fin k, w x * (4 / 25 : ℝ)) < ∑ x : Fin k, w x * weightedDeg G w x :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun x _ => hgt x
    rw [← Finset.sum_mul, hw_sum, one_mul] at hsum_lt
    exact hsum_lt
  · unfold edgeDensity
    have hm := weighted_mantel G hG w hw_nn
    rw [hw_sum] at hm
    linarith

open scoped Classical in
/-- Exact `d`-matching moment identity: for any embedding `σ : Fin (2 * d) ↪ Fin N`, the
expectation of the product of edge indicators along the `d` disjoint pairs `(σ(2r), σ(2r+1))`
equals `(edgeDensity G w) ^ d`! -/
lemma tupleExpect_disjoint_edges_eq_pow {V : Type*} [Fintype V] (G : SimpleGraph V)
    {w : V → ℝ} (hw_sum : ∑ v : V, w v = 1) :
    ∀ (d : ℕ) {N : ℕ} (σ : Fin (2 * d) ↪ Fin N),
      tupleExpect w (fun t : Fin N → V =>
        ∏ r : Fin d, if G.Adj (t (σ ⟨2 * r.1, by omega⟩)) (t (σ ⟨2 * r.1 + 1, by omega⟩)) then
          (1 : ℝ) else 0) =
      (edgeDensity G w) ^ d
  | 0, N, _ => by
    simp [tupleExpect_const hw_sum]
  | d + 1, N, σ => by
    classical
    let σ_head : Fin (2 * d) ↪ Fin N :=
      { toFun := fun i => σ ⟨i.1, by omega⟩
        inj' := fun i j h => Fin.ext (Fin.mk.inj (σ.injective h)) }
    let σ_last : Fin 2 ↪ Fin N :=
      { toFun := fun j => σ ⟨2 * d + j.1, by omega⟩
        inj' := fun i j h => by
          have := Fin.mk.inj (σ.injective h)
          exact Fin.ext (by omega) }
    have h_disj : ∀ (i : Fin (2 * d)) (j : Fin 2), σ_head i ≠ σ_last j := by
      intro i j h
      have := Fin.mk.inj (σ.injective h)
      omega
    let f_head : (Fin (2 * d) → V) → ℝ := fun s =>
      ∏ r : Fin d, if G.Adj (s ⟨2 * r.1, by omega⟩) (s ⟨2 * r.1 + 1, by omega⟩) then (1 : ℝ) else 0
    let f_last : (Fin 2 → V) → ℝ := fun u =>
      if G.Adj (u 0) (u 1) then (1 : ℝ) else 0
    have h_fn :
        (fun t : Fin N → V =>
          ∏ r : Fin (d + 1),
            if G.Adj (t (σ ⟨2 * r.1, by omega⟩)) (t (σ ⟨2 * r.1 + 1, by omega⟩)) then
              (1 : ℝ) else 0) =
        (fun t : Fin N → V =>
          f_head (fun i => t (σ_head i)) * f_last (fun j => t (σ_last j))) := by
      ext t
      rw [Fin.prod_univ_castSucc]
      rfl
    rw [h_fn, tupleExpect_indep_prod hw_sum σ_head σ_last h_disj f_head f_last]
    have h_ih := tupleExpect_disjoint_edges_eq_pow G hw_sum d (Function.Embedding.refl (Fin (2 * d)))
    simp only [Function.Embedding.refl_apply] at h_ih
    dsimp only [f_head]
    rw [h_ih]
    have h_two : tupleExpect w f_last = edgeDensity G w :=
      (edgeDensity_eq_tupleExpect_two G w).symm
    rw [h_two, pow_succ]

/-- Degree-`≤ 4` Bernstein polynomial nonnegativity on `[rlo, rhi]`: whenever `rlo ≤ ρ ≤ rhi`,
`(ρ - rlo) ^ a * (rhi - ρ) ^ b ≥ 0` for all `a, b : ℕ`. -/
lemma bernstein_nonneg_of_mem_slab {ρ rlo rhi : ℝ} (hlo : rlo ≤ ρ) (hhi : ρ ≤ rhi) (a b : ℕ) :
    0 ≤ (ρ - rlo) ^ a * (rhi - ρ) ^ b :=
  mul_nonneg (pow_nonneg (sub_nonneg.mpr hlo) a) (pow_nonneg (sub_nonneg.mpr hhi) b)

end BernsteinRho

section FlagIndAndPartition

/-- Indicator of a labeled `n`-vertex colored graph `(adj, pat_c)` on a tuple `t : Fin n → W`. -/
def flagInd {W C : Type*} [DecidableEq C] (H : SimpleGraph W) [DecidableRel H.Adj]
    (col : W → C) {n : ℕ} (adj : Fin n → Fin n → Bool) (pat_c : Fin n → C)
    (t : Fin n → W) : ℝ :=
  if (∀ i : Fin n, col (t i) = pat_c i) ∧
     (∀ i j : Fin n, i < j → decide (H.Adj (t i) (t j)) = adj i j)
  then 1 else 0

lemma flagInd_nonneg {W C : Type*} [DecidableEq C] (H : SimpleGraph W) [DecidableRel H.Adj]
    (col : W → C) {n : ℕ} (adj : Fin n → Fin n → Bool) (pat_c : Fin n → C)
    (t : Fin n → W) :
    0 ≤ flagInd H col adj pat_c t := by
  unfold flagInd
  split_ifs <;> norm_num

/-- On a `CliqueFree 3` graph `H`, `flagInd` vanishes identically whenever `adj` contains a
triangle `i < j < l` with `adj i j = true ∧ adj i l = true ∧ adj j l = true`. -/
lemma flagInd_eq_zero_of_triangle {W C : Type*} [DecidableEq W] [DecidableEq C]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH : H.CliqueFree 3)
    (col : W → C) {n : ℕ} (adj : Fin n → Fin n → Bool) (pat_c : Fin n → C)
    {i j l : Fin n} (hij : i < j) (hjl : j < l)
    (eij : adj i j = true) (eil : adj i l = true) (ejl : adj j l = true)
    (t : Fin n → W) :
    flagInd H col adj pat_c t = 0 := by
  unfold flagInd
  refine if_neg ?_
  rintro ⟨_, hadj⟩
  have hil : i < l := hij.trans hjl
  have h1 : H.Adj (t i) (t j) := of_decide_eq_true ((hadj i j hij).trans eij)
  have h2 : H.Adj (t i) (t l) := of_decide_eq_true ((hadj i l hil).trans eil)
  have h3 : H.Adj (t j) (t l) := of_decide_eq_true ((hadj j l hjl).trans ejl)
  exact no_triangle_of_cliqueFree_three hH h1 h2 h3

/-- Extending an `n`-vertex pattern `(adj, pat_c)` by one vertex `(mask : Fin n → Bool, c_last : C)`. -/
def snocAdj {n : ℕ} (adj : Fin n → Fin n → Bool) (mask : Fin n → Bool) :
    Fin (n + 1) → Fin (n + 1) → Bool := fun i j =>
  if hi : i.1 < n then
    if hj : j.1 < n then adj ⟨i.1, hi⟩ ⟨j.1, hj⟩
    else mask ⟨i.1, hi⟩
  else
    if hj : j.1 < n then mask ⟨j.1, hj⟩
    else false

/-- Exact 1-vertex inductive partition of unity: summing `flagInd` over all `(c_last : C)` and
all adjacency masks `(mask : Fin n → Bool)` recovers `flagInd` on `Fin.init t`! -/
lemma sum_flagInd_snoc {W C : Type*} [Fintype C] [DecidableEq C]
    (H : SimpleGraph W) [DecidableRel H.Adj] (col : W → C)
    {n : ℕ} (adj : Fin n → Fin n → Bool) (pat_c : Fin n → C)
    (t : Fin (n + 1) → W) :
    (∑ c_last : C, ∑ mask : Fin n → Bool,
      flagInd H col (snocAdj adj mask) (Fin.snoc pat_c c_last) t) =
    flagInd H col adj pat_c (Fin.init t) := by
  classical
  let true_c : C := col (t (Fin.last n))
  let true_m : Fin n → Bool := fun i => decide (H.Adj (t i.castSucc) (t (Fin.last n)))
  -- Collapse the double sum to the unique matching pair `(true_c, true_m)`!
  have h_vanish : ∀ (c_last : C) (mask : Fin n → Bool),
      (c_last ≠ true_c ∨ mask ≠ true_m) →
      flagInd H col (snocAdj adj mask) (Fin.snoc pat_c c_last) t = 0 := by
    intro c_last mask hne
    unfold flagInd
    refine if_neg ?_
    rintro ⟨hcol, hadj⟩
    rcases hne with hc_ne | hm_ne
    · have hlast := hcol (Fin.last n)
      simp only [Fin.snoc_last] at hlast
      exact hc_ne hlast.symm
    · apply hm_ne
      ext i
      have hi_lt : i.castSucc < Fin.last n := Fin.castSucc_lt_last i
      have h_edge := hadj i.castSucc (Fin.last n) hi_lt
      have hi_n : (i.castSucc).1 < n := i.2
      have hlast_n : ¬ (Fin.last n).1 < n := Nat.lt_irrefl n
      simp only [snocAdj, hi_n, hlast_n, ↓reduceDIte] at h_edge
      exact h_edge.symm
  rw [Finset.sum_eq_single true_c
    (fun c _ hc => Finset.sum_eq_zero fun m _ => h_vanish c m (Or.inl hc))
    (fun hc => (hc (Finset.mem_univ true_c)).elim)]
  rw [Finset.sum_eq_single true_m
    (fun m _ hm => h_vanish true_c m (Or.inr hm))
    (fun hm => (hm (Finset.mem_univ true_m)).elim)]
  -- Check that at `(true_c, true_m)` the condition is equivalent to `Fin.init t`!
  unfold flagInd
  congr 1
  apply propext
  constructor
  · rintro ⟨hcol, hadj⟩
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · have h := hcol i.castSucc
      simp only [Fin.snoc_castSucc] at h
      exact h
    · have h := hadj i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)
      have hi_n : (i.castSucc).1 < n := i.2
      have hj_n : (j.castSucc).1 < n := j.2
      simp only [snocAdj, hi_n, hj_n, ↓reduceDIte] at h
      exact h
  · rintro ⟨hcol_init, hadj_init⟩
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · refine Fin.lastCases ?_ (fun k => ?_) i
      · simp [true_c]
      · simp only [Fin.snoc_castSucc]
        exact hcol_init k
    · revert hij
      refine Fin.lastCases (fun hij_bad => ?_) (fun i₀ => ?_) i
      · exact (Nat.not_lt_of_ge (Fin.le_last j) hij_bad).elim
      · refine Fin.lastCases ?_ (fun j₀ => ?_) j
        · intro _
          simp [snocAdj, true_m]
        · intro hij₀
          have hi_n : (i₀.castSucc).1 < n := i₀.2
          have hj_n : (j₀.castSucc).1 < n := j₀.2
          simp only [snocAdj, hi_n, hj_n, ↓reduceDIte]
          exact hadj_init i₀ j₀ (Fin.castSucc_lt_castSucc_iff.mp hij₀)

end FlagIndAndPartition

section ConditionalMultiIHCut

open Classical in
/-- **Conditional Multi-IH Global Cut Inequality (`tupleExpect_multi_ih_cut_ge`)**:
On any finite weighted graph `(H, bw)` with `∑ x, bw x = 1` and `∀ x, 0 ≤ bw x`, let
`R : (Fin k → W) → ℝ` be a nonnegative anchor observable (`∀ r, 0 ≤ R r`).
Suppose for every anchor `r : Fin k → W` with `0 < R r`, we have a block assignment
`blk r : W → Fin Q ⊕ Fin B` and fractional cut `z r : W → [-1, 1]` such that every Zero-Zone
block `q : Fin Q` admits an internal cut of weight at most
`(1 / 25) * (∑ x : W, if blk r x = Sum.inl q then bw x else 0) ^ 2`.
Then `minMonoWeight H bw * tupleExpect bw R` is bounded above by the exact `(k + 1 + 1)`-tuple
expectation matching `cut_multi_ih.c` (`E_mat • oE + B_mat • oB`) with ZERO asymptotic error! -/
lemma tupleExpect_multi_ih_cut_ge {W : Type*} [Fintype W]
    (H : SimpleGraph W) (bw : W → ℝ) (hbw : ∀ x, 0 ≤ bw x)
    {k Q B : ℕ} (R : (Fin k → W) → ℝ) (hR : ∀ r, 0 ≤ R r)
    (blk : (Fin k → W) → W → Fin Q ⊕ Fin B)
    (z : (Fin k → W) → W → ℝ)
    (hz : ∀ r, 0 < R r → ∀ x, -1 ≤ z r x ∧ z r x ≤ 1)
    (h_ih : ∀ r, 0 < R r → ∀ q : Fin Q, ∃ c_q : W → Bool,
      (1 / 2 : ℝ) * (∑ u : W, ∑ v : W,
        if blk r u = Sum.inl q ∧ blk r v = Sum.inl q ∧ H.Adj u v ∧ c_q u = c_q v then
          bw u * bw v else 0) ≤
      (1 / 25 : ℝ) * (∑ u : W, if blk r u = Sum.inl q then bw u else 0) ^ 2) :
    minMonoWeight H bw * tupleExpect bw R ≤
      ∑ r : Fin k → W, tupleWeight bw r * R r *
        (∑ u : W, ∑ v : W, bw u * bw v *
          ((∑ q : Fin Q,
              if blk r u = Sum.inl q ∧ blk r v = Sum.inl q then (1 / 25 : ℝ) else 0) +
           (if H.Adj u v then
              (1 / 4 : ℝ) *
                match blk r u, blk r v with
                | Sum.inl q₁, Sum.inl q₂ => if q₁ = q₂ then 0 else 1
                | Sum.inr b₁, Sum.inr b₂ => if b₁ = b₂ then 1 + z r u * z r v else 1
                | _, _ => 1
            else 0))) := by
  classical
  unfold tupleExpect
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  have hwt_nn : 0 ≤ tupleWeight bw r := tupleWeight_nonneg hbw r
  rcases eq_or_lt_of_le (hR r) with hR0 | hR_pos
  · rw [← hR0]
    simp
  · choose c_ih hc_ih using h_ih r hR_pos
    let M_ih : Fin Q → ℝ := fun q =>
      (1 / 25 : ℝ) * (∑ u : W, if blk r u = Sum.inl q then bw u else 0) ^ 2
    obtain ⟨c, hc⟩ := exists_bool_cut_on_subset_le_multi_block_ih
      H bw hbw Finset.univ (blk r) c_ih M_ih hc_ih (z r) (hz r hR_pos)
    have hmono_univ :
        monoWeight H bw c =
        (1 / 2 : ℝ) * ∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ,
          if H.Adj u v ∧ c u = c v then bw u * bw v else 0 := rfl
    have hmin_le : minMonoWeight H bw ≤ monoWeight H bw c := minMonoWeight_le_monoWeight H bw c
    -- Rewrite the RHS of `exists_bool_cut_on_subset_le_multi_block_ih` as `∑ u, ∑ v, bw u * bw v * (...)`!
    have h_rhs_eq :
        (∑ q : Fin Q, M_ih q) + (1 / 4 : ℝ) * (∑ u : W, ∑ v : W,
          if H.Adj u v then
            match blk r u, blk r v with
            | Sum.inl q₁, Sum.inl q₂ => if q₁ = q₂ then 0 else bw u * bw v
            | Sum.inr b₁, Sum.inr b₂ =>
              if b₁ = b₂ then bw u * bw v * (1 + z r u * z r v) else bw u * bw v
            | _, _ => bw u * bw v
          else 0) =
        ∑ u : W, ∑ v : W, bw u * bw v *
          ((∑ q : Fin Q,
              if blk r u = Sum.inl q ∧ blk r v = Sum.inl q then (1 / 25 : ℝ) else 0) +
           (if H.Adj u v then
              (1 / 4 : ℝ) *
                match blk r u, blk r v with
                | Sum.inl q₁, Sum.inl q₂ => if q₁ = q₂ then 0 else 1
                | Sum.inr b₁, Sum.inr b₂ => if b₁ = b₂ then 1 + z r u * z r v else 1
                | _, _ => 1
            else 0)) := by
      have h_M_expand : (∑ q : Fin Q, M_ih q) =
          ∑ u : W, ∑ v : W, bw u * bw v *
            (∑ q : Fin Q,
              if blk r u = Sum.inl q ∧ blk r v = Sum.inl q then (1 / 25 : ℝ) else 0) := by
        have h_each_q : ∀ q : Fin Q, M_ih q =
            ∑ u : W, ∑ v : W,
              if blk r u = Sum.inl q ∧ blk r v = Sum.inl q then
                (1 / 25 : ℝ) * (bw u * bw v) else 0 := by
          intro q
          dsimp only [M_ih]
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hu : blk r u = Sum.inl q
          · by_cases hv : blk r v = Sum.inl q
            · simp only [hu, hv, and_self, ↓reduceIte]
            · simp [hu, hv]
          · simp [hu]
        simp_rw [h_each_q]
        have h_swap :
            (∑ q : Fin Q, ∑ u : W, ∑ v : W,
              if blk r u = Sum.inl q ∧ blk r v = Sum.inl q then
                (1 / 25 : ℝ) * (bw u * bw v) else 0) =
            ∑ u : W, ∑ v : W, ∑ q : Fin Q,
              if blk r u = Sum.inl q ∧ blk r v = Sum.inl q then
                (1 / 25 : ℝ) * (bw u * bw v) else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
        rw [h_swap]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs <;> ring
      have h_E_expand :
          (1 / 4 : ℝ) * (∑ u : W, ∑ v : W,
            if H.Adj u v then
              match blk r u, blk r v with
              | Sum.inl q₁, Sum.inl q₂ => if q₁ = q₂ then 0 else bw u * bw v
              | Sum.inr b₁, Sum.inr b₂ =>
                if b₁ = b₂ then bw u * bw v * (1 + z r u * z r v) else bw u * bw v
              | _, _ => bw u * bw v
            else 0) =
          ∑ u : W, ∑ v : W, bw u * bw v *
            (if H.Adj u v then
              (1 / 4 : ℝ) *
                match blk r u, blk r v with
                | Sum.inl q₁, Sum.inl q₂ => if q₁ = q₂ then 0 else 1
                | Sum.inr b₁, Sum.inr b₂ => if b₁ = b₂ then 1 + z r u * z r v else 1
                | _, _ => 1
            else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hadj : H.Adj u v
        · simp only [hadj, ↓reduceIte]
          cases blk r u <;> cases blk r v
          · dsimp only; split_ifs <;> ring
          · dsimp only; ring
          · dsimp only; ring
          · dsimp only; split_ifs <;> ring
        · simp [hadj]
      rw [h_M_expand, h_E_expand, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    have h_le : minMonoWeight H bw ≤ _ := hmin_le.trans ((hmono_univ ▸ hc).trans_eq h_rhs_eq)
    have h_nn : 0 ≤ tupleWeight bw r * R r := mul_nonneg hwt_nn hR_pos.le
    calc minMonoWeight H bw * (tupleWeight bw r * R r)
        = (tupleWeight bw r * R r) * minMonoWeight H bw := by ring
      _ ≤ (tupleWeight bw r * R r) * _ := mul_le_mul_of_nonneg_left h_le h_nn

end ConditionalMultiIHCut

end Erdos23
