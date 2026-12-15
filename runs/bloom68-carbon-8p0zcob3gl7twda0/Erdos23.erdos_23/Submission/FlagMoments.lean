/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.Counterexample

/-!
# Homomorphism Flag Moments, Conditional SOS Cones, KKT Identities, and Multi-Block Cuts

This file formalizes the core analytic and combinatorial identities underlying the coupled
Flag Algebra + KKT + Zero-Zone IH certificate for Erdős Problem 23:

1. **Weighted i.i.d. tuple expectations (`tupleExpect`)**:
   - Normalization `sum_tupleWeight_eq_pow` and `sum_tupleWeight_eq_one`.
   - Linearity, monotonicity, and exact marginalization/permutation invariance
     `tupleExpect_comp_embedding` along any injection `σ : Fin M ↪ Fin N` with zero collision error.
2. **Exact conditional-independence SOS nonnegativity (`tupleExpect_sos_split_nonneg`)**:
   - On `(Fin k → V) × (Fin m → V) × (Fin m → V)` (equivalently `Fin (k + m + m) → V`), any
     nonnegative anchor indicator `R r ≥ 0` paired with a positive-weight quadratic form
     `∑ l, d l * (∑ i, u l i * φ i r a) * (∑ j, u l j * φ j r b)` (`d l ≥ 0`) has nonnegative
     tuple expectation on every finite weighted graph `(G, w)` with zero asymptotic error.
3. **KKT expected degree symmetry (`kkt_expected_mono_diff_eq_zero`)**:
   - For any KKT cut distribution `μ` satisfying `∀ x, ∑ c, μ c * monoDeg G w c x = 2 * Φ` and
     any uncolored tuple observable `P : (Fin m → V) → ℝ`, the expected monochromatic edge
     difference between two anchor coordinates against an independent probe vertex vanishes.
4. **Multi-block fractional + Zero-Zone IH cut rounding (`exists_bool_cut_on_subset_le_block_ih`)**:
   - Formalizes the exact finite-graph validity of `cut5col_opt`: partitioning any vertex subset
     `U : Finset V` into a Zero-Zone `Z₀ ⊆ U` (with internal cut `≤ (1 / 25) * w(Z₀) ^ 2`) and
     `B` fractional cut blocks `b : V → Fin B` with `z : V → [-1, 1]` yields a boolean cut of `G`
     whose internal monochromatic weight on `U` is at most the block-quadratic upper bound.
-/

namespace Erdos23

open SimpleGraph BigOperators

section TupleMoments

/-- Product weight `∏ i, w (t i)` of an `N`-tuple `t : Fin N → V`. -/
def tupleWeight {V : Type*} (w : V → ℝ) {N : ℕ} (t : Fin N → V) : ℝ :=
  ∏ i : Fin N, w (t i)

/-- Expected value `∑ t : Fin N → V, tupleWeight w t * f t` under `w^⊗N`. -/
def tupleExpect {V : Type*} [Fintype V] (w : V → ℝ) {N : ℕ} (f : (Fin N → V) → ℝ) : ℝ :=
  ∑ t : Fin N → V, tupleWeight w t * f t

lemma tupleWeight_nonneg {V : Type*} {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {N : ℕ}
    (t : Fin N → V) :
    0 ≤ tupleWeight w t :=
  Finset.prod_nonneg fun i _ => hw (t i)

/-- Exact product-sum identity `(∑ t : Fin N → V, ∏ i, w (t i)) = (∑ v, w v) ^ N`. -/
lemma sum_tupleWeight_eq_pow {V : Type*} [Fintype V] (w : V → ℝ) (N : ℕ) :
    (∑ t : Fin N → V, tupleWeight w t) = (∑ v : V, w v) ^ N := by
  induction N with
  | zero =>
    simp [tupleWeight]
  | succ n ih =>
    let e : V × (Fin n → V) ≃ (Fin (n + 1) → V) := Fin.consEquiv (fun _ => V)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hcons : ∀ (v : V) (t : Fin n → V),
        tupleWeight w (e (v, t)) = w v * tupleWeight w t := by
      intro v t
      simp [tupleWeight, e, Fin.prod_univ_succ]
    simp_rw [hcons, ← Finset.mul_sum, ih, ← Finset.sum_mul, pow_succ']

open Classical in
/-- For any finite index type `β`, `(∑ u : β → V, ∏ b : β, w (u b)) = (∑ v, w v) ^ card β`. -/
lemma sum_pi_prod_eq_pow {V β : Type*} [Fintype V] [Fintype β] (w : V → ℝ) :
    (∑ u : β → V, ∏ b : β, w (u b)) = (∑ v : V, w v) ^ Fintype.card β := by
  classical
  let eβ : β ≃ Fin (Fintype.card β) := Fintype.equivFin β
  let e_arr : (Fin (Fintype.card β) → V) ≃ (β → V) := eβ.symm.arrowCongr (Equiv.refl V)
  rw [← Equiv.sum_comp e_arr, ← sum_tupleWeight_eq_pow w (Fintype.card β)]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold tupleWeight
  rw [← Equiv.prod_comp eβ]
  refine Finset.prod_congr rfl fun b _ => ?_
  simp [e_arr]

lemma sum_tupleWeight_eq_one {V : Type*} [Fintype V] {w : V → ℝ}
    (hw_sum : ∑ v : V, w v = 1) (N : ℕ) :
    (∑ t : Fin N → V, tupleWeight w t) = 1 := by
  rw [sum_tupleWeight_eq_pow, hw_sum, one_pow]

lemma tupleExpect_const {V : Type*} [Fintype V] {w : V → ℝ}
    (hw_sum : ∑ v : V, w v = 1) (N : ℕ) (c : ℝ) :
    tupleExpect w (N := N) (fun _ => c) = c := by
  unfold tupleExpect
  rw [← Finset.sum_mul, sum_tupleWeight_eq_one hw_sum, one_mul]

lemma tupleExpect_add {V : Type*} [Fintype V] (w : V → ℝ) {N : ℕ}
    (f g : (Fin N → V) → ℝ) :
    tupleExpect w (fun t => f t + g t) = tupleExpect w f + tupleExpect w g := by
  unfold tupleExpect
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma tupleExpect_sub {V : Type*} [Fintype V] (w : V → ℝ) {N : ℕ}
    (f g : (Fin N → V) → ℝ) :
    tupleExpect w (fun t => f t - g t) = tupleExpect w f - tupleExpect w g := by
  unfold tupleExpect
  simp_rw [mul_sub, Finset.sum_sub_distrib]

lemma tupleExpect_smul {V : Type*} [Fintype V] (w : V → ℝ) {N : ℕ}
    (c : ℝ) (f : (Fin N → V) → ℝ) :
    tupleExpect w (fun t => c * f t) = c * tupleExpect w f := by
  unfold tupleExpect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => by ring

lemma tupleExpect_sum {V ι : Type*} [Fintype V] (w : V → ℝ) {N : ℕ}
    (s : Finset ι) (f : ι → (Fin N → V) → ℝ) :
    tupleExpect w (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, tupleExpect w (f i) := by
  unfold tupleExpect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma tupleExpect_nonneg {V : Type*} [Fintype V] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {N : ℕ}
    {f : (Fin N → V) → ℝ} (hf : ∀ t, 0 ≤ f t) :
    0 ≤ tupleExpect w f :=
  Finset.sum_nonneg fun t _ => mul_nonneg (tupleWeight_nonneg hw t) (hf t)

lemma tupleExpect_mono {V : Type*} [Fintype V] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {N : ℕ}
    {f g : (Fin N → V) → ℝ} (hfg : ∀ t, f t ≤ g t) :
    tupleExpect w f ≤ tupleExpect w g :=
  Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hfg t) (tupleWeight_nonneg hw t)

/-- Exact marginalization and permutation invariance: composing an `M`-tuple observable with ANY
injective coordinate map `σ : Fin M ↪ Fin N` leaves `tupleExpect` unchanged when `∑ v, w v = 1`. -/
lemma tupleExpect_comp_embedding {V : Type*} [Fintype V] {w : V → ℝ}
    (hw_sum : ∑ v : V, w v = 1) {M N : ℕ} (σ : Fin M ↪ Fin N)
    (g : (Fin M → V) → ℝ) :
    tupleExpect w (fun t : Fin N → V => g (fun i => t (σ i))) = tupleExpect w g := by
  classical
  let R : Set (Fin N) := Set.range σ
  let β := (Rᶜ : Set (Fin N))
  let e₁ : Fin M ≃ R := Equiv.ofInjective σ σ.injective
  let e₂ : R ⊕ β ≃ Fin N := Equiv.Set.sumCompl R
  let e_idx : Fin M ⊕ β ≃ Fin N := (e₁.sumCongr (Equiv.refl β)).trans e₂
  have he_inl : ∀ i : Fin M, e_idx (Sum.inl i) = σ i := fun _ => rfl
  let e_tot : (Fin M → V) × (β → V) ≃ (Fin N → V) :=
    (Equiv.sumArrowEquivProdArrow (Fin M) β V).symm.trans (e_idx.arrowCongr (Equiv.refl V))
  unfold tupleExpect
  rw [← Equiv.sum_comp e_tot, Fintype.sum_prod_type]
  have hterm : ∀ (s : Fin M → V) (u : β → V),
      tupleWeight w (e_tot (s, u)) * g (fun i => e_tot (s, u) (σ i)) =
      (tupleWeight w s * g s) * (∏ b : β, w (u b)) := by
    intro s u
    have hcomp : (fun i : Fin M => e_tot (s, u) (σ i)) = s := by
      ext i
      simp [e_tot, ← he_inl i]
    have hprod : tupleWeight w (e_tot (s, u)) = tupleWeight w s * ∏ b : β, w (u b) := by
      unfold tupleWeight
      rw [← Equiv.prod_comp e_idx, Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        simp [e_tot]
      · refine Finset.prod_congr rfl fun b _ => ?_
        simp [e_tot]
    rw [hcomp, hprod]
    ring
  have hβ_one : (∑ u : β → V, ∏ b : β, w (u b)) = 1 := by
    let eβ : β ≃ Fin (Fintype.card β) := Fintype.equivFin β
    let e_arr : (Fin (Fintype.card β) → V) ≃ (β → V) := eβ.symm.arrowCongr (Equiv.refl V)
    rw [← Equiv.sum_comp e_arr, ← sum_tupleWeight_eq_one hw_sum (Fintype.card β)]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold tupleWeight
    rw [← Equiv.prod_comp eβ]
    exact Finset.prod_congr rfl fun b _ => by simp [e_arr]
  simp_rw [hterm, ← Finset.mul_sum, hβ_one, mul_one]

/-- Splitting a `(k + m + m)`-tuple expectation into `(Fin k → V) × (Fin m → V) × (Fin m → V)`. -/
def splitTripleEquiv (V : Type*) (k m : ℕ) :
    (Fin k → V) × (Fin m → V) × (Fin m → V) ≃ (Fin ((k + m) + m) → V) :=
  (Equiv.prodAssoc (Fin k → V) (Fin m → V) (Fin m → V)).symm.trans <|
  (((Equiv.sumArrowEquivProdArrow (Fin k) (Fin m) V).symm.trans
    (finSumFinEquiv.arrowCongr (Equiv.refl V))).prodCongr (Equiv.refl (Fin m → V))).trans
  ((Equiv.sumArrowEquivProdArrow (Fin (k + m)) (Fin m) V).symm.trans
    (finSumFinEquiv.arrowCongr (Equiv.refl V)))

lemma tupleWeight_splitTripleEquiv {V : Type*} (w : V → ℝ) (k m : ℕ)
    (r : Fin k → V) (a b : Fin m → V) :
    tupleWeight w (splitTripleEquiv V k m (r, a, b)) =
      tupleWeight w r * tupleWeight w a * tupleWeight w b := by
  unfold tupleWeight splitTripleEquiv
  let e_km : Fin (k + m) ⊕ Fin m ≃ Fin ((k + m) + m) := finSumFinEquiv
  let e_k : Fin k ⊕ Fin m ≃ Fin (k + m) := finSumFinEquiv
  rw [← Equiv.prod_comp e_km, Fintype.prod_sum_type]
  have h_left :
      (∏ x : Fin (k + m),
        w ((splitTripleEquiv V k m (r, a, b)) (e_km (Sum.inl x)))) =
      (∏ i : Fin k, w (r i)) * (∏ j : Fin m, w (a j)) := by
    rw [← Equiv.prod_comp e_k, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp [splitTripleEquiv, e_km, e_k]
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp [splitTripleEquiv, e_km, e_k]
  have h_right :
      (∏ j : Fin m,
        w ((splitTripleEquiv V k m (r, a, b)) (e_km (Sum.inr j)))) =
      ∏ j : Fin m, w (b j) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [splitTripleEquiv, e_km]
  unfold splitTripleEquiv at h_left h_right
  rw [h_left, h_right]

/-- Exact conditional-independence SOS nonnegativity on `(k + m + m)`-tuples: for any nonnegative
anchor weight `R r ≥ 0`, extension features `φ i r a`, and positive-semidefinite rank-1 weights
`d l ≥ 0`, the `(k + m + m)`-tuple expectation of the flag product is nonnegative on `(G, w)`. -/
lemma tupleExpect_sos_split_nonneg {V ι κ : Type*} [Fintype V] [Fintype ι] [Fintype κ]
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {k m : ℕ}
    (R : (Fin k → V) → ℝ) (hR : ∀ r, 0 ≤ R r)
    (φ : ι → (Fin k → V) → (Fin m → V) → ℝ)
    (d : κ → ℝ) (hd : ∀ l, 0 ≤ d l)
    (u : κ → ι → ℝ) :
    0 ≤ tupleExpect w (fun t : Fin ((k + m) + m) → V =>
      let rab := (splitTripleEquiv V k m).symm t
      R rab.1 * ∑ l : κ, d l *
        (∑ i : ι, u l i * φ i rab.1 rab.2.1) *
        (∑ j : ι, u l j * φ j rab.1 rab.2.2)) := by
  unfold tupleExpect
  rw [← Equiv.sum_comp (splitTripleEquiv V k m), Fintype.sum_prod_type]
  refine Finset.sum_nonneg fun r _ => ?_
  rw [Fintype.sum_prod_type]
  have h_r :
      (∑ a : Fin m → V, ∑ b : Fin m → V,
        tupleWeight w (splitTripleEquiv V k m (r, a, b)) *
          (let rab := (splitTripleEquiv V k m).symm (splitTripleEquiv V k m (r, a, b))
           R rab.1 * ∑ l : κ, d l *
             (∑ i : ι, u l i * φ i rab.1 rab.2.1) *
             (∑ j : ι, u l j * φ j rab.1 rab.2.2))) =
      tupleWeight w r * R r * ∑ l : κ, d l *
        (∑ a : Fin m → V, tupleWeight w a * ∑ i : ι, u l i * φ i r a) ^ 2 := by
    simp only [Equiv.symm_apply_apply, tupleWeight_splitTripleEquiv]
    have h_ab : ∀ (a b : Fin m → V),
        tupleWeight w r * tupleWeight w a * tupleWeight w b *
          (R r * ∑ l : κ, d l *
            (∑ i : ι, u l i * φ i r a) * (∑ j : ι, u l j * φ j r b)) =
        tupleWeight w r * R r * ∑ l : κ, d l *
          ((tupleWeight w a * ∑ i : ι, u l i * φ i r a) *
           (tupleWeight w b * ∑ j : ι, u l j * φ j r b)) := by
      intro a b
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    simp_rw [h_ab, ← Finset.mul_sum]
    congr 1
    have h_swap :
        (∑ a : Fin m → V, ∑ b : Fin m → V, ∑ l : κ,
          d l * ((tupleWeight w a * ∑ i : ι, u l i * φ i r a) *
                 (tupleWeight w b * ∑ j : ι, u l j * φ j r b))) =
        ∑ l : κ, ∑ a : Fin m → V, ∑ b : Fin m → V,
          d l * ((tupleWeight w a * ∑ i : ι, u l i * φ i r a) *
                 (tupleWeight w b * ∑ j : ι, u l j * φ j r b)) := by
      have h1 :
          (∑ a : Fin m → V, ∑ b : Fin m → V, ∑ l : κ,
            d l * ((tupleWeight w a * ∑ i : ι, u l i * φ i r a) *
                   (tupleWeight w b * ∑ j : ι, u l j * φ j r b))) =
          ∑ a : Fin m → V, ∑ l : κ, ∑ b : Fin m → V,
            d l * ((tupleWeight w a * ∑ i : ι, u l i * φ i r a) *
                   (tupleWeight w b * ∑ j : ι, u l j * φ j r b)) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
      rw [h1, Finset.sum_comm]
    rw [h_swap]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [h_r]
  refine mul_nonneg (mul_nonneg (tupleWeight_nonneg hw r) (hR r)) ?_
  exact Finset.sum_nonneg fun l _ => mul_nonneg (hd l) (sq_nonneg _)

end TupleMoments

section KKTSymmetryAndBlockCut

open Classical in
/-- Exact KKT symmetry identity: for any cut distribution `μ` with constant expected monochromatic
degree `2 * Φ` and any uncolored tuple observable `P : (Fin m → V) → ℝ`, the expected difference
between monochromatic indicator edges `(t i₀, y)` and `(t i₁, y)` vanishes identically. -/
lemma kkt_expected_mono_diff_eq_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) (μ : (V → Bool) → ℝ) (Φ : ℝ)
    (h_kkt : ∀ x : V, ∑ c : V → Bool, μ c * monoDeg G w c x = 2 * Φ)
    {m : ℕ} (i₀ i₁ : Fin m) (P : (Fin m → V) → ℝ) :
    (∑ c : V → Bool, μ c *
      ∑ t : Fin m → V, ∑ y : V,
        tupleWeight w t * w y * P t *
          ((if G.Adj (t i₀) y ∧ c (t i₀) = c y then (1 : ℝ) else 0) -
           (if G.Adj (t i₁) y ∧ c (t i₁) = c y then (1 : ℝ) else 0))) = 0 := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun t _ => ?_
  have h_inner :
      (∑ c : V → Bool, ∑ y : V,
        μ c * (tupleWeight w t * w y * P t *
          ((if G.Adj (t i₀) y ∧ c (t i₀) = c y then (1 : ℝ) else 0) -
           (if G.Adj (t i₁) y ∧ c (t i₁) = c y then (1 : ℝ) else 0)))) =
      tupleWeight w t * P t *
        ((∑ c : V → Bool, μ c * monoDeg G w c (t i₀)) -
         (∑ c : V → Bool, μ c * monoDeg G w c (t i₁))) := by
    unfold monoDeg
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h_side : ∀ idx : Fin m,
        (∑ c : V → Bool, ∑ y : V,
          μ c * (tupleWeight w t * w y * P t *
            (if G.Adj (t idx) y ∧ c (t idx) = c y then (1 : ℝ) else 0))) =
        tupleWeight w t * P t *
          ∑ c : V → Bool, μ c * ∑ y : V, if G.Adj (t idx) y ∧ c (t idx) = c y then w y else 0 := by
      intro idx
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    rw [h_side i₀, h_side i₁]
  rw [h_inner, h_kkt (t i₀), h_kkt (t i₁), sub_self, mul_zero]

open Classical in
/-- Exact multi-block fractional + Zero-Zone IH cut rounding on any vertex subset `U : Finset V`:
given a Zero-Zone `Z₀ ⊆ U` admitting a boolean cut `c₀` with internal monochromatic weight on `Z₀`
at most `M₀` (e.g. `(1 / 25) * (∑ u ∈ Z₀, w u) ^ 2`), plus a block assignment `blk : V → Fin B`
and fractional cut `z : V → [-1, 1]` on `U \ Z₀`, there exists a boolean cut `c : V → Bool` whose
internal monochromatic weight on `U` is at most
`M₀ + (1 / 4) * ∑ u ∈ U, ∑ v ∈ U, ...` matching `cut5col_opt.c` identically! -/
lemma exists_bool_cut_on_subset_le_block_ih {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : V → ℝ) (_hw : ∀ v, 0 ≤ w v)
    (U Z₀ : Finset V) (_hZ₀ : Z₀ ⊆ U)
    (c₀ : V → Bool) (M₀ : ℝ)
    (hc₀ : (1 / 2 : ℝ) * (∑ u ∈ Z₀, ∑ v ∈ Z₀,
      if G.Adj u v ∧ c₀ u = c₀ v then w u * w v else 0) ≤ M₀)
    {B : ℕ} (blk : V → Fin B) (z : V → ℝ) (hz : ∀ v, -1 ≤ z v ∧ z v ≤ 1) :
    ∃ c : V → Bool,
      (1 / 2 : ℝ) * (∑ u ∈ U, ∑ v ∈ U,
        if G.Adj u v ∧ c u = c v then w u * w v else 0) ≤
      M₀ + (1 / 4 : ℝ) * (∑ u ∈ U, ∑ v ∈ U,
        if G.Adj u v then
          if u ∈ Z₀ ∧ v ∈ Z₀ then 0
          else if u ∉ Z₀ ∧ v ∉ Z₀ ∧ blk u = blk v then
            w u * w v * (1 + z u * z v)
          else
            w u * w v
        else 0) := by
  classical
  -- Restrict weight to U so `monoWeight G wU c` is the internal monochromatic weight on U!
  let wU : V → ℝ := fun v => if v ∈ U then w v else 0
  -- Average over independent ±1 signs η : Option (Fin B) → Bool (`none` for Z₀, `some b` for blk b)
  let sgn : Bool → ℝ := fun b => if b then 1 else -1
  have hsgn_sq : ∀ b : Bool, sgn b * sgn b = 1 := fun b => by cases b <;> norm_num [sgn]
  have hsgn_abs : ∀ b : Bool, -1 ≤ sgn b ∧ sgn b ≤ 1 := fun b => by cases b <;> norm_num [sgn]
  let z_eta : (Option (Fin B) → Bool) → V → ℝ := fun η v =>
    if v ∈ Z₀ then sgn (η none) * sgn (c₀ v)
    else sgn (η (some (blk v))) * z v
  have hz_eta_mem : ∀ η v, -1 ≤ z_eta η v ∧ z_eta η v ≤ 1 := by
    intro η v
    dsimp only [z_eta]
    split_ifs with hvZ
    · cases η none <;> cases c₀ v <;> norm_num [sgn]
    · cases h_eb : η (some (blk v)) <;> simp only [sgn, Bool.false_eq_true, ↓reduceIte] <;>
        constructor <;> linarith [(hz v).1, (hz v).2]
  -- Key orthogonality: for α ≠ β in Option (Fin B), ∑ η, sgn (η α) * sgn (η β) = 0!
  let card_eta : ℝ := (Fintype.card (Option (Fin B) → Bool) : ℝ)
  have hcard_pos : 0 < card_eta := by
    dsimp only [card_eta]
    exact Nat.cast_pos.mpr Fintype.card_pos
  have horth : ∀ α β : Option (Fin B), α ≠ β →
      (∑ η : Option (Fin B) → Bool, sgn (η α) * sgn (η β)) = 0 := by
    intro α β hne
    -- Flip coordinate α: involutive bijection negating `sgn (η α) * sgn (η β)`!
    let flipα : (Option (Fin B) → Bool) ≃ (Option (Fin B) → Bool) :=
      { toFun := fun η x => if x = α then !η x else η x
        invFun := fun η x => if x = α then !η x else η x
        left_inv := fun η => by ext x; by_cases h : x = α <;> simp [h]
        right_inv := fun η => by ext x; by_cases h : x = α <;> simp [h] }
    have hneg : (∑ η : Option (Fin B) → Bool, sgn (η α) * sgn (η β)) =
        -(∑ η : Option (Fin B) → Bool, sgn (η α) * sgn (η β)) := by
      conv_lhs => rw [← Equiv.sum_comp flipα]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun η _ => ?_
      have h1 : flipα η α = !η α := by simp [flipα]
      have h2 : flipα η β = η β := by simp [flipα, hne.symm]
      rw [h1, h2]
      cases η α <;> cases η β <;> norm_num [sgn]
    linarith
  -- Compute the exact average of `quadCut G wU (z_eta η)` over all η!
  have h_avg :
      (1 / card_eta) * (∑ η : Option (Fin B) → Bool, quadCut G wU (z_eta η)) ≤
      M₀ + (1 / 4 : ℝ) * (∑ u ∈ U, ∑ v ∈ U,
        if G.Adj u v then
          if u ∈ Z₀ ∧ v ∈ Z₀ then 0
          else if u ∉ Z₀ ∧ v ∉ Z₀ ∧ blk u = blk v then
            w u * w v * (1 + z u * z v)
          else
            w u * w v
        else 0) := by
    have h_sum_eta :
        (1 / card_eta) * (∑ η : Option (Fin B) → Bool, quadCut G wU (z_eta η)) =
        (1 / 2 : ℝ) * (∑ u ∈ Z₀, ∑ v ∈ Z₀,
          if G.Adj u v ∧ c₀ u = c₀ v then wU u * wU v else 0) +
        (1 / 4 : ℝ) * (∑ u ∈ U, ∑ v ∈ U,
          if G.Adj u v then
            if u ∈ Z₀ ∧ v ∈ Z₀ then 0
            else if u ∉ Z₀ ∧ v ∉ Z₀ ∧ blk u = blk v then
              w u * w v * (1 + z u * z v)
            else
              w u * w v
          else 0) := by
      unfold quadCut
      simp_rw [← Finset.mul_sum]
      have h_fub :
          (1 / card_eta) * ((1 / 4 : ℝ) * ∑ η : Option (Fin B) → Bool,
            ∑ u : V, ∑ v : V, if G.Adj u v then wU u * wU v * (1 + z_eta η u * z_eta η v) else 0) =
          (1 / 4 : ℝ) * ∑ u : V, ∑ v : V, (1 / card_eta) * ∑ η : Option (Fin B) → Bool,
            if G.Adj u v then wU u * wU v * (1 + z_eta η u * z_eta η v) else 0 := by
        have hswap1 :
            (∑ η : Option (Fin B) → Bool, ∑ u : V, ∑ v : V,
              if G.Adj u v then wU u * wU v * (1 + z_eta η u * z_eta η v) else 0) =
            ∑ u : V, ∑ v : V, ∑ η : Option (Fin B) → Bool,
              if G.Adj u v then wU u * wU v * (1 + z_eta η u * z_eta η v) else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
        rw [hswap1]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
          Finset.sum_congr rfl fun η _ => by ring
      rw [h_fub]
      -- Rewrite RHS Z₀ × Z₀ sum and U × U sum into a single V × V sum!
      have h_rhs :
          (1 / 2 : ℝ) * (∑ u ∈ Z₀, ∑ v ∈ Z₀,
            if G.Adj u v ∧ c₀ u = c₀ v then wU u * wU v else 0) +
          (1 / 4 : ℝ) * (∑ u ∈ U, ∑ v ∈ U,
            if G.Adj u v then
              if u ∈ Z₀ ∧ v ∈ Z₀ then 0
              else if u ∉ Z₀ ∧ v ∉ Z₀ ∧ blk u = blk v then
                w u * w v * (1 + z u * z v)
              else
                w u * w v
            else 0) =
          (1 / 4 : ℝ) * ∑ u : V, ∑ v : V,
            ((if u ∈ Z₀ ∧ v ∈ Z₀ then
                2 * (if G.Adj u v ∧ c₀ u = c₀ v then wU u * wU v else 0) else 0) +
             (if u ∈ U ∧ v ∈ U then
                (if G.Adj u v then
                  if u ∈ Z₀ ∧ v ∈ Z₀ then 0
                  else if u ∉ Z₀ ∧ v ∉ Z₀ ∧ blk u = blk v then
                    w u * w v * (1 + z u * z v)
                  else
                    w u * w v
                else 0) else 0)) := by
        have h_lift2 : ∀ (S : Finset V) (F : V → V → ℝ),
            (∑ u ∈ S, ∑ v ∈ S, F u v) =
            ∑ u : V, ∑ v : V, if u ∈ S ∧ v ∈ S then F u v else 0 := by
          intro S F
          have ha : ∀ u : V, (∑ v ∈ S, F u v) = ∑ v : V, if v ∈ S then F u v else 0 :=
            fun u => by simp
          simp_rw [ha]
          have hb : (∑ u ∈ S, ∑ v : V, if v ∈ S then F u v else 0) =
              ∑ u : V, if u ∈ S then (∑ v : V, if v ∈ S then F u v else 0) else 0 := by
            simp
          rw [hb]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : u ∈ S
          · simp only [hu, ↓reduceIte, true_and]
          · simp [hu]
        rw [h_lift2 Z₀, h_lift2 U]
        have h_half :
            (1 / 2 : ℝ) * (∑ u : V, ∑ v : V,
              if u ∈ Z₀ ∧ v ∈ Z₀ then
                (if G.Adj u v ∧ c₀ u = c₀ v then wU u * wU v else 0) else 0) =
            (1 / 4 : ℝ) * (∑ u : V, ∑ v : V,
              if u ∈ Z₀ ∧ v ∈ Z₀ then
                2 * (if G.Adj u v ∧ c₀ u = c₀ v then wU u * wU v else 0) else 0) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          split_ifs <;> ring
        rw [h_half, ← mul_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_add_distrib]
      rw [h_rhs]
      congr 1
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases hadj : G.Adj u v
      · by_cases huU : u ∈ U <;> by_cases hvU : v ∈ U
        · have hwU_u : wU u = w u := if_pos huU
          have hwU_v : wU v = w v := if_pos hvU
          simp only [hadj, huU, hvU, and_self, ↓reduceIte, true_and, hwU_u, hwU_v]
          by_cases huZ : u ∈ Z₀ <;> by_cases hvZ : v ∈ Z₀
          · -- Both in Z₀: z_eta η u * z_eta η v = sgn (c₀ u) * sgn (c₀ v) for every η!
            have h_zz : ∀ η, z_eta η u * z_eta η v = sgn (c₀ u) * sgn (c₀ v) := by
              intro η
              simp only [z_eta, huZ, hvZ, ↓reduceIte]
              calc sgn (η none) * sgn (c₀ u) * (sgn (η none) * sgn (c₀ v))
                  = (sgn (η none) * sgn (η none)) * (sgn (c₀ u) * sgn (c₀ v)) := by ring
                _ = sgn (c₀ u) * sgn (c₀ v) := by rw [hsgn_sq]; ring
            have h_zz_sum : (∑ η : Option (Fin B) → Bool,
                w u * w v * (1 + z_eta η u * z_eta η v)) =
                card_eta * (w u * w v * (1 + sgn (c₀ u) * sgn (c₀ v))) := by
              simp_rw [h_zz, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              dsimp only [card_eta]
            rw [h_zz_sum]
            simp only [huZ, hvZ, and_self, ↓reduceIte]
            have h_ne : card_eta ≠ 0 := hcard_pos.ne'
            cases hc_u : c₀ u <;> cases hc_v : c₀ v <;>
              simp only [sgn, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
              (field_simp; ring)
          · -- u ∈ Z₀, v ∉ Z₀: orthogonal (`none ≠ some (blk v)`)!
            have h_zv : (∑ η : Option (Fin B) → Bool,
                w u * w v * (1 + z_eta η u * z_eta η v)) =
                card_eta * (w u * w v) := by
              have h1 : ∀ η, w u * w v * (1 + z_eta η u * z_eta η v) =
                  w u * w v + (w u * w v * sgn (c₀ u) * z v) * (sgn (η none) * sgn (η (some (blk v)))) := by
                intro η; simp only [z_eta, huZ, hvZ, ↓reduceIte]; ring
              simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                nsmul_eq_mul, ← Finset.mul_sum, horth none (some (blk v)) (by simp)]
              dsimp only [card_eta]; ring
            rw [h_zv]
            simp only [huZ, hvZ, and_false, false_and, not_true_eq_false, ↓reduceIte]
            have h_ne : card_eta ≠ 0 := hcard_pos.ne'
            field_simp; ring
          · -- u ∉ Z₀, v ∈ Z₀: orthogonal (`some (blk u) ≠ none`)!
            have h_uz : (∑ η : Option (Fin B) → Bool,
                w u * w v * (1 + z_eta η u * z_eta η v)) =
                card_eta * (w u * w v) := by
              have h1 : ∀ η, w u * w v * (1 + z_eta η u * z_eta η v) =
                  w u * w v + (w u * w v * z u * sgn (c₀ v)) * (sgn (η (some (blk u))) * sgn (η none)) := by
                intro η; simp only [z_eta, huZ, hvZ, ↓reduceIte]; ring
              simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                nsmul_eq_mul, ← Finset.mul_sum, horth (some (blk u)) none (by simp)]
              dsimp only [card_eta]; ring
            rw [h_uz]
            simp only [huZ, hvZ, and_false, false_and, not_true_eq_false, ↓reduceIte]
            have h_ne : card_eta ≠ 0 := hcard_pos.ne'
            field_simp; ring
          · -- Both outside Z₀: check `blk u = blk v` vs `blk u ≠ blk v`!
            by_cases hblk : blk u = blk v
            · have h_same : ∀ η, z_eta η u * z_eta η v = z u * z v := by
                intro η
                simp only [z_eta, huZ, hvZ, ↓reduceIte, hblk]
                calc sgn (η (some (blk v))) * z u * (sgn (η (some (blk v))) * z v)
                    = (sgn (η (some (blk v))) * sgn (η (some (blk v)))) * (z u * z v) := by ring
                  _ = z u * z v := by rw [hsgn_sq]; ring
              simp_rw [h_same, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              simp only [huZ, hvZ, hblk, not_false_eq_true, and_self, ↓reduceIte]
              have h_ne : card_eta ≠ 0 := hcard_pos.ne'
              dsimp only [card_eta] at h_ne ⊢
              field_simp; ring
            · have h_diff : (∑ η : Option (Fin B) → Bool,
                  w u * w v * (1 + z_eta η u * z_eta η v)) =
                  card_eta * (w u * w v) := by
                have hne_opt : (some (blk u) : Option (Fin B)) ≠ some (blk v) := by simp [hblk]
                have h1 : ∀ η, w u * w v * (1 + z_eta η u * z_eta η v) =
                    w u * w v + (w u * w v * z u * z v) *
                      (sgn (η (some (blk u))) * sgn (η (some (blk v)))) := by
                  intro η; simp only [z_eta, huZ, hvZ, ↓reduceIte]; ring
                simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                  nsmul_eq_mul, ← Finset.mul_sum, horth _ _ hne_opt]
                dsimp only [card_eta]; ring
              rw [h_diff]
              simp only [huZ, hvZ, hblk, and_false, ↓reduceIte]
              have h_ne : card_eta ≠ 0 := hcard_pos.ne'
              field_simp; ring
        · -- u ∈ U, v ∉ U: both sides 0 since wU v = 0 and v ∉ Z₀!
          have hvZ : v ∉ Z₀ := fun h => hvU (_hZ₀ h)
          have hwU_v : wU v = 0 := if_neg hvU
          simp [hadj, hvU, hvZ, hwU_v]
        · -- u ∉ U, v ∈ U: both sides 0 since wU u = 0 and u ∉ Z₀!
          have huZ : u ∉ Z₀ := fun h => huU (_hZ₀ h)
          have hwU_u : wU u = 0 := if_neg huU
          simp [hadj, huU, huZ, hwU_u]
        · -- u ∉ U, v ∉ U: both sides 0!
          have huZ : u ∉ Z₀ := fun h => huU (_hZ₀ h)
          have hvZ : v ∉ Z₀ := fun h => hvU (_hZ₀ h)
          have hwU_u : wU u = 0 := if_neg huU
          simp [hadj, huU, huZ, hvZ, hwU_u]
      · simp [hadj]
    rw [h_sum_eta]
    have hZ_le :
        (1 / 2 : ℝ) * (∑ u ∈ Z₀, ∑ v ∈ Z₀,
          if G.Adj u v ∧ c₀ u = c₀ v then wU u * wU v else 0) ≤ M₀ := by
      have h_eq : (∑ u ∈ Z₀, ∑ v ∈ Z₀,
          if G.Adj u v ∧ c₀ u = c₀ v then wU u * wU v else 0) =
          ∑ u ∈ Z₀, ∑ v ∈ Z₀, if G.Adj u v ∧ c₀ u = c₀ v then w u * w v else 0 := by
        refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
        simp [wU, _hZ₀ hu, _hZ₀ hv]
      rw [h_eq]
      exact hc₀
    linarith
  -- Pick η* achieving ≤ the average, then round `z_eta η*` to a boolean cut via `exists_bool_cut_le_quadCut`!
  have hex_eta : ∃ η : Option (Fin B) → Bool,
      quadCut G wU (z_eta η) ≤ (1 / card_eta) * ∑ η', quadCut G wU (z_eta η') := by
    by_contra! hgt
    have hsum_gt : (∑ _ : Option (Fin B) → Bool,
        (1 / card_eta) * ∑ η', quadCut G wU (z_eta η')) <
        ∑ η : Option (Fin B) → Bool, quadCut G wU (z_eta η) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun η _ => hgt η
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_gt
    have h_ne : card_eta ≠ 0 := hcard_pos.ne'
    have hcancel : card_eta * ((1 / card_eta) * ∑ η', quadCut G wU (z_eta η')) =
        ∑ η', quadCut G wU (z_eta η') := by field_simp
    dsimp only [card_eta] at hcancel
    linarith
  obtain ⟨η_star, hη_star⟩ := hex_eta
  obtain ⟨c, hc⟩ := exists_bool_cut_le_quadCut G wU (z_eta η_star) (hz_eta_mem η_star)
  refine ⟨c, ?_⟩
  have hmono_eq : monoWeight G wU c =
      (1 / 2 : ℝ) * ∑ u ∈ U, ∑ v ∈ U, if G.Adj u v ∧ c u = c v then w u * w v else 0 := by
    unfold monoWeight
    congr 1
    have ha : ∀ u : V,
        (∑ v : V, if G.Adj u v ∧ c u = c v then wU u * wU v else 0) =
        if u ∈ U then ∑ v ∈ U, (if G.Adj u v ∧ c u = c v then w u * w v else 0) else 0 := by
      intro u
      by_cases hu : u ∈ U
      · rw [if_pos hu]
        have h_rhs_v :
            (∑ v ∈ U, if G.Adj u v ∧ c u = c v then w u * w v else 0) =
            ∑ v : V, if v ∈ U then (if G.Adj u v ∧ c u = c v then w u * w v else 0) else 0 := by
          simp
        rw [h_rhs_v]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hv : v ∈ U <;> simp [wU, hu, hv]
      · have hwU_u : wU u = 0 := if_neg hu
        simp [hu, hwU_u]
    simp_rw [ha]
    simp
  linarith [hc, hη_star, h_avg]

open Classical in
/-- **Multi-IH + Multi-Fractional Block Cut Rounding (`cut_multi_ih.c`)**:
Given a subset `U : Finset V` and a unified block assignment `blk : V → Fin Q ⊕ Fin B` partitioning
`U` into `Q` pairwise disjoint Zero-Zone IH blocks (`Sum.inl q`, each with a boolean cut `c_ih q`
of internal monochromatic weight at most `M_ih q`) and `B` fractional blocks (`Sum.inr b`, with
`z : V → [-1, 1]`), there exists a boolean cut `c : V → Bool` whose internal monochromatic weight
on `U` satisfies the exact multi-block bound of `cut_multi_ih.c`! -/
lemma exists_bool_cut_on_subset_le_multi_block_ih {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : V → ℝ) (_hw : ∀ v, 0 ≤ w v)
    (U : Finset V) {Q B : ℕ} (blk : V → Fin Q ⊕ Fin B)
    (c_ih : Fin Q → V → Bool) (M_ih : Fin Q → ℝ)
    (hc_ih : ∀ q : Fin Q,
      (1 / 2 : ℝ) * (∑ u ∈ U, ∑ v ∈ U,
        if blk u = Sum.inl q ∧ blk v = Sum.inl q ∧ G.Adj u v ∧ c_ih q u = c_ih q v then
          w u * w v
        else 0) ≤ M_ih q)
    (z : V → ℝ) (hz : ∀ v, -1 ≤ z v ∧ z v ≤ 1) :
    ∃ c : V → Bool,
      (1 / 2 : ℝ) * (∑ u ∈ U, ∑ v ∈ U,
        if G.Adj u v ∧ c u = c v then w u * w v else 0) ≤
      (∑ q : Fin Q, M_ih q) + (1 / 4 : ℝ) * (∑ u ∈ U, ∑ v ∈ U,
        if G.Adj u v then
          match blk u, blk v with
          | Sum.inl q₁, Sum.inl q₂ => if q₁ = q₂ then 0 else w u * w v
          | Sum.inr b₁, Sum.inr b₂ => if b₁ = b₂ then w u * w v * (1 + z u * z v) else w u * w v
          | _, _ => w u * w v
        else 0) := by
  classical
  let wU : V → ℝ := fun v => if v ∈ U then w v else 0
  let sgn : Bool → ℝ := fun b => if b then 1 else -1
  have hsgn_sq : ∀ b : Bool, sgn b * sgn b = 1 := fun b => by cases b <;> norm_num [sgn]
  let z_base : V → ℝ := fun v =>
    match blk v with
    | Sum.inl q => sgn (c_ih q v)
    | Sum.inr _ => z v
  have hz_base : ∀ v, -1 ≤ z_base v ∧ z_base v ≤ 1 := by
    intro v
    dsimp only [z_base]
    cases hbv : blk v with
    | inl q => dsimp only; cases c_ih q v <;> norm_num [sgn]
    | inr b => exact hz v
  let z_eta : ((Fin Q ⊕ Fin B) → Bool) → V → ℝ := fun η v =>
    sgn (η (blk v)) * z_base v
  have hz_eta_mem : ∀ η v, -1 ≤ z_eta η v ∧ z_eta η v ≤ 1 := by
    intro η v
    dsimp only [z_eta]
    cases η (blk v) <;> simp only [sgn, Bool.false_eq_true, ↓reduceIte] <;>
      constructor <;> linarith [(hz_base v).1, (hz_base v).2]
  let card_eta : ℝ := (Fintype.card ((Fin Q ⊕ Fin B) → Bool) : ℝ)
  have hcard_pos : 0 < card_eta := Nat.cast_pos.mpr Fintype.card_pos
  have horth : ∀ α β : Fin Q ⊕ Fin B, α ≠ β →
      (∑ η : (Fin Q ⊕ Fin B) → Bool, sgn (η α) * sgn (η β)) = 0 := by
    intro α β hne
    let flipα : ((Fin Q ⊕ Fin B) → Bool) ≃ ((Fin Q ⊕ Fin B) → Bool) :=
      { toFun := fun η x => if x = α then !η x else η x
        invFun := fun η x => if x = α then !η x else η x
        left_inv := fun η => by ext x; by_cases h : x = α <;> simp [h]
        right_inv := fun η => by ext x; by_cases h : x = α <;> simp [h] }
    have hneg : (∑ η : (Fin Q ⊕ Fin B) → Bool, sgn (η α) * sgn (η β)) =
        -(∑ η : (Fin Q ⊕ Fin B) → Bool, sgn (η α) * sgn (η β)) := by
      conv_lhs => rw [← Equiv.sum_comp flipα]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun η _ => ?_
      have h1 : flipα η α = !η α := by simp [flipα]
      have h2 : flipα η β = η β := by simp [flipα, hne.symm]
      rw [h1, h2]
      cases η α <;> cases η β <;> norm_num [sgn]
    linarith
  -- Pointwise expectation of `quadCut G wU (z_eta η)` for each pair `(u, v)`!
  have h_pair_avg : ∀ u v : V,
      (1 / card_eta) * (∑ η : (Fin Q ⊕ Fin B) → Bool,
        if G.Adj u v then wU u * wU v * (1 + z_eta η u * z_eta η v) else 0) =
      if u ∈ U ∧ v ∈ U then
        (∑ q : Fin Q,
          2 * (if blk u = Sum.inl q ∧ blk v = Sum.inl q ∧ G.Adj u v ∧ c_ih q u = c_ih q v then
            w u * w v else 0)) +
        (if G.Adj u v then
          match blk u, blk v with
          | Sum.inl q₁, Sum.inl q₂ => if q₁ = q₂ then 0 else w u * w v
          | Sum.inr b₁, Sum.inr b₂ => if b₁ = b₂ then w u * w v * (1 + z u * z v) else w u * w v
          | _, _ => w u * w v
        else 0)
      else 0 := by
    intro u v
    have h_ne : card_eta ≠ 0 := hcard_pos.ne'
    by_cases huvU : u ∈ U ∧ v ∈ U
    · obtain ⟨huU, hvU⟩ := huvU
      have hwU_u : wU u = w u := if_pos huU
      have hwU_v : wU v = w v := if_pos hvU
      simp only [huU, hvU, and_self, ↓reduceIte, hwU_u, hwU_v]
      by_cases hadj : G.Adj u v
      · simp only [hadj, ↓reduceIte, true_and]
        cases hbu : blk u with
        | inl q₁ =>
          cases hbv : blk v with
          | inl q₂ =>
            by_cases hq : q₁ = q₂
            · subst hq
              have h_ih_sum : (∑ q : Fin Q,
                  2 * (if (Sum.inl q₁ : Fin Q ⊕ Fin B) = Sum.inl q ∧
                    (Sum.inl q₁ : Fin Q ⊕ Fin B) = Sum.inl q ∧ c_ih q u = c_ih q v then
                    w u * w v else 0)) =
                  2 * (if c_ih q₁ u = c_ih q₁ v then w u * w v else 0) := by
                have h_one : ∀ q : Fin Q,
                    2 * (if (Sum.inl q₁ : Fin Q ⊕ Fin B) = Sum.inl q ∧
                      (Sum.inl q₁ : Fin Q ⊕ Fin B) = Sum.inl q ∧ c_ih q u = c_ih q v then
                      w u * w v else 0) =
                    if q = q₁ then 2 * (if c_ih q₁ u = c_ih q₁ v then w u * w v else 0) else 0 := by
                  intro q
                  by_cases hqq : q = q₁
                  · subst hqq; simp
                  · have hne_s : (Sum.inl q₁ : Fin Q ⊕ Fin B) ≠ Sum.inl q := by simp [Ne.symm hqq]
                    simp [hqq, hne_s]
                simp_rw [h_one]
                simp
              rw [h_ih_sum]
              have h_same : ∀ η, z_eta η u * z_eta η v = sgn (c_ih q₁ u) * sgn (c_ih q₁ v) := by
                intro η
                simp only [z_eta, z_base, hbu, hbv]
                calc sgn (η (Sum.inl q₁)) * sgn (c_ih q₁ u) * (sgn (η (Sum.inl q₁)) * sgn (c_ih q₁ v))
                    = (sgn (η (Sum.inl q₁)) * sgn (η (Sum.inl q₁))) * (sgn (c_ih q₁ u) * sgn (c_ih q₁ v)) := by ring
                  _ = sgn (c_ih q₁ u) * sgn (c_ih q₁ v) := by rw [hsgn_sq]; ring
              simp_rw [h_same, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              dsimp only [card_eta] at h_ne ⊢
              simp only [↓reduceIte]
              cases c_ih q₁ u <;> cases c_ih q₁ v <;>
                simp only [sgn, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
                (field_simp; ring)
            · have h_ih_zero : (∑ q : Fin Q,
                  2 * (if (Sum.inl q₁ : Fin Q ⊕ Fin B) = Sum.inl q ∧
                    (Sum.inl q₂ : Fin Q ⊕ Fin B) = Sum.inl q ∧ c_ih q u = c_ih q v then
                    w u * w v else 0)) = 0 := by
                refine Finset.sum_eq_zero fun q _ => ?_
                by_cases hq1 : q₁ = q
                · subst hq1; simp [Ne.symm hq]
                · simp [hq1]
              rw [h_ih_zero]
              have hne_s : (Sum.inl q₁ : Fin Q ⊕ Fin B) ≠ Sum.inl q₂ := by simp [hq]
              have h1 : ∀ η, w u * w v * (1 + z_eta η u * z_eta η v) =
                  w u * w v + (w u * w v * z_base u * z_base v) *
                    (sgn (η (Sum.inl q₁)) * sgn (η (Sum.inl q₂))) := by
                intro η; simp only [z_eta, hbu, hbv]; ring
              simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                nsmul_eq_mul, ← Finset.mul_sum, horth _ _ hne_s]
              dsimp only [card_eta] at h_ne ⊢
              simp only [hq, ↓reduceIte]
              field_simp; ring
          | inr b₂ =>
            have h_ih_zero : (∑ q : Fin Q,
                2 * (if (Sum.inl q₁ : Fin Q ⊕ Fin B) = Sum.inl q ∧
                  (Sum.inr b₂ : Fin Q ⊕ Fin B) = Sum.inl q ∧ c_ih q u = c_ih q v then
                  w u * w v else 0)) = 0 := by
              refine Finset.sum_eq_zero fun q _ => by simp
            rw [h_ih_zero]
            have hne_s : (Sum.inl q₁ : Fin Q ⊕ Fin B) ≠ Sum.inr b₂ := by simp
            have h1 : ∀ η, w u * w v * (1 + z_eta η u * z_eta η v) =
                w u * w v + (w u * w v * z_base u * z_base v) *
                  (sgn (η (Sum.inl q₁)) * sgn (η (Sum.inr b₂))) := by
              intro η; simp only [z_eta, hbu, hbv]; ring
            simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, ← Finset.mul_sum, horth _ _ hne_s]
            dsimp only [card_eta] at h_ne ⊢
            field_simp; ring
        | inr b₁ =>
          have h_ih_zero : (∑ q : Fin Q,
              2 * (if (Sum.inr b₁ : Fin Q ⊕ Fin B) = Sum.inl q ∧
                blk v = Sum.inl q ∧ c_ih q u = c_ih q v then
                w u * w v else 0)) = 0 := by
            refine Finset.sum_eq_zero fun q _ => by simp
          rw [h_ih_zero]
          cases hbv : blk v with
          | inl q₂ =>
            have hne_s : (Sum.inr b₁ : Fin Q ⊕ Fin B) ≠ Sum.inl q₂ := by simp
            have h1 : ∀ η, w u * w v * (1 + z_eta η u * z_eta η v) =
                w u * w v + (w u * w v * z_base u * z_base v) *
                  (sgn (η (Sum.inr b₁)) * sgn (η (Sum.inl q₂))) := by
              intro η; simp only [z_eta, hbu, hbv]; ring
            simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, ← Finset.mul_sum, horth _ _ hne_s]
            dsimp only [card_eta] at h_ne ⊢
            field_simp; ring
          | inr b₂ =>
            by_cases hb : b₁ = b₂
            · subst hb
              have h_same : ∀ η, z_eta η u * z_eta η v = z u * z v := by
                intro η
                simp only [z_eta, z_base, hbu, hbv]
                calc sgn (η (Sum.inr b₁)) * z u * (sgn (η (Sum.inr b₁)) * z v)
                    = (sgn (η (Sum.inr b₁)) * sgn (η (Sum.inr b₁))) * (z u * z v) := by ring
                  _ = z u * z v := by rw [hsgn_sq]; ring
              simp_rw [h_same, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              dsimp only [card_eta] at h_ne ⊢
              simp only [↓reduceIte]
              field_simp; ring
            · have hne_s : (Sum.inr b₁ : Fin Q ⊕ Fin B) ≠ Sum.inr b₂ := by simp [hb]
              have h1 : ∀ η, w u * w v * (1 + z_eta η u * z_eta η v) =
                  w u * w v + (w u * w v * z_base u * z_base v) *
                    (sgn (η (Sum.inr b₁)) * sgn (η (Sum.inr b₂))) := by
                intro η; simp only [z_eta, hbu, hbv]; ring
              simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                nsmul_eq_mul, ← Finset.mul_sum, horth _ _ hne_s]
              dsimp only [card_eta] at h_ne ⊢
              simp only [hb, ↓reduceIte]
              field_simp; ring
      · simp [hadj]
    · rw [if_neg huvU]
      have hwU_zero : wU u * wU v = 0 := by
        by_cases huU : u ∈ U
        · have hvU : v ∉ U := fun hv => huvU ⟨huU, hv⟩
          simp [wU, hvU]
        · simp [wU, huU]
      simp [hwU_zero]
  have h_avg :
      (1 / card_eta) * (∑ η : (Fin Q ⊕ Fin B) → Bool, quadCut G wU (z_eta η)) ≤
      (∑ q : Fin Q, M_ih q) + (1 / 4 : ℝ) * (∑ u ∈ U, ∑ v ∈ U,
        if G.Adj u v then
          match blk u, blk v with
          | Sum.inl q₁, Sum.inl q₂ => if q₁ = q₂ then 0 else w u * w v
          | Sum.inr b₁, Sum.inr b₂ => if b₁ = b₂ then w u * w v * (1 + z u * z v) else w u * w v
          | _, _ => w u * w v
        else 0) := by
    have h_fub :
        (1 / card_eta) * (∑ η : (Fin Q ⊕ Fin B) → Bool, quadCut G wU (z_eta η)) =
        (1 / 4 : ℝ) * ∑ u : V, ∑ v : V,
          (1 / card_eta) * (∑ η : (Fin Q ⊕ Fin B) → Bool,
            if G.Adj u v then wU u * wU v * (1 + z_eta η u * z_eta η v) else 0) := by
      unfold quadCut
      simp_rw [← Finset.mul_sum]
      have hswap :
          (∑ η : (Fin Q ⊕ Fin B) → Bool, ∑ u : V, ∑ v : V,
            if G.Adj u v then wU u * wU v * (1 + z_eta η u * z_eta η v) else 0) =
          ∑ u : V, ∑ v : V, ∑ η : (Fin Q ⊕ Fin B) → Bool,
            if G.Adj u v then wU u * wU v * (1 + z_eta η u * z_eta η v) else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
      rw [hswap]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun η _ => by ring
    rw [h_fub]
    simp_rw [h_pair_avg]
    have h_liftU : ∀ F : V → V → ℝ,
        (∑ u : V, ∑ v : V, if u ∈ U ∧ v ∈ U then F u v else 0) =
        ∑ u ∈ U, ∑ v ∈ U, F u v := by
      intro F
      have ha : ∀ u : V, (∑ v ∈ U, F u v) = ∑ v : V, if v ∈ U then F u v else 0 :=
        fun u => by simp
      have hb : (∑ u ∈ U, ∑ v ∈ U, F u v) =
          ∑ u : V, if u ∈ U then (∑ v : V, if v ∈ U then F u v else 0) else 0 := by
        simp_rw [ha]; simp
      rw [hb]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : u ∈ U
      · simp only [hu, ↓reduceIte, true_and]
      · simp [hu]
    rw [h_liftU]
    simp_rw [Finset.sum_add_distrib, mul_add]
    have h_ih_part :
        (1 / 4 : ℝ) * (∑ u ∈ U, ∑ v ∈ U, ∑ q : Fin Q,
          2 * (if blk u = Sum.inl q ∧ blk v = Sum.inl q ∧ G.Adj u v ∧ c_ih q u = c_ih q v then
            w u * w v else 0)) ≤
        ∑ q : Fin Q, M_ih q := by
      have h_sw :
          (1 / 4 : ℝ) * (∑ u ∈ U, ∑ v ∈ U, ∑ q : Fin Q,
            2 * (if blk u = Sum.inl q ∧ blk v = Sum.inl q ∧ G.Adj u v ∧ c_ih q u = c_ih q v then
              w u * w v else 0)) =
          ∑ q : Fin Q, (1 / 2 : ℝ) * (∑ u ∈ U, ∑ v ∈ U,
            if blk u = Sum.inl q ∧ blk v = Sum.inl q ∧ G.Adj u v ∧ c_ih q u = c_ih q v then
              w u * w v else 0) := by
        have hs1 :
            (∑ u ∈ U, ∑ v ∈ U, ∑ q : Fin Q,
              2 * (if blk u = Sum.inl q ∧ blk v = Sum.inl q ∧ G.Adj u v ∧ c_ih q u = c_ih q v then
                w u * w v else 0)) =
            ∑ q : Fin Q, ∑ u ∈ U, ∑ v ∈ U,
              2 * (if blk u = Sum.inl q ∧ blk v = Sum.inl q ∧ G.Adj u v ∧ c_ih q u = c_ih q v then
                w u * w v else 0) := by
          trans (∑ u ∈ U, ∑ q : Fin Q, ∑ v ∈ U,
              2 * (if blk u = Sum.inl q ∧ blk v = Sum.inl q ∧ G.Adj u v ∧ c_ih q u = c_ih q v then
                w u * w v else 0))
          · exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
          · exact Finset.sum_comm
        rw [hs1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
      rw [h_sw]
      exact Finset.sum_le_sum fun q _ => hc_ih q
    linarith
  have hex_eta : ∃ η : (Fin Q ⊕ Fin B) → Bool,
      quadCut G wU (z_eta η) ≤ (1 / card_eta) * ∑ η', quadCut G wU (z_eta η') := by
    by_contra! hgt
    have hsum_gt : (∑ _ : (Fin Q ⊕ Fin B) → Bool,
        (1 / card_eta) * ∑ η', quadCut G wU (z_eta η')) <
        ∑ η : (Fin Q ⊕ Fin B) → Bool, quadCut G wU (z_eta η) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun η _ => hgt η
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_gt
    have h_ne : card_eta ≠ 0 := hcard_pos.ne'
    have hcancel : card_eta * ((1 / card_eta) * ∑ η', quadCut G wU (z_eta η')) =
        ∑ η', quadCut G wU (z_eta η') := by field_simp
    dsimp only [card_eta] at hcancel
    linarith
  obtain ⟨η_star, hη_star⟩ := hex_eta
  obtain ⟨c, hc⟩ := exists_bool_cut_le_quadCut G wU (z_eta η_star) (hz_eta_mem η_star)
  refine ⟨c, ?_⟩
  have hmono_eq : monoWeight G wU c =
      (1 / 2 : ℝ) * ∑ u ∈ U, ∑ v ∈ U, if G.Adj u v ∧ c u = c v then w u * w v else 0 := by
    unfold monoWeight
    congr 1
    have ha : ∀ u : V,
        (∑ v : V, if G.Adj u v ∧ c u = c v then wU u * wU v else 0) =
        if u ∈ U then ∑ v ∈ U, (if G.Adj u v ∧ c u = c v then w u * w v else 0) else 0 := by
      intro u
      by_cases hu : u ∈ U
      · rw [if_pos hu]
        have h_rhs_v :
            (∑ v ∈ U, if G.Adj u v ∧ c u = c v then w u * w v else 0) =
            ∑ v : V, if v ∈ U then (if G.Adj u v ∧ c u = c v then w u * w v else 0) else 0 := by
          simp
        rw [h_rhs_v]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hv : v ∈ U <;> simp [wU, hu, hv]
      · have hwU_u : wU u = 0 := if_neg hu
        simp [hu, hwU_u]
    simp_rw [ha]
    simp
  linarith [hc, hη_star, h_avg]

end KKTSymmetryAndBlockCut

end Erdos23
