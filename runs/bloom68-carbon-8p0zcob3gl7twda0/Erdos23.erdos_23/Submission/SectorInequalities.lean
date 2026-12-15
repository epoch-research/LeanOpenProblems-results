import Submission.BlowupSectors

/-!
# Sector-Model Lifts of SOS, RLT, Bilinear Factorization, and Multi-IH Inequalities

This module lifts all moment identities and inequalities from `FlagMoments` and `MomentBridge`
to arbitrary `SectorModel` instances (`modelMono`, `modelBi`, `model6c`, `model5`, `model7`,
`model8`) with **zero `O(1/M)` error**:

1. **Linearity & Positivity (`sectorTupleExpect_nonneg`, `sectorTupleExpect_add`, `sectorTupleExpect_sub`, `sectorTupleExpect_const_mul`)**.
2. **Rooted SOS Quadratic Forms (`sectorTupleExpect_sos_split_nonneg`)**:
   Lifts `tupleExpect_sos_split_nonneg` to `SectorModel`, certifying every rank-1 or multi-rank
   SOS block across all 6 sectors.
3. **Uncolored-Observable RLT Bounds (`sectorTupleExpect_rlt_bounds`)**:
   Certifies `J7_3col_u4`, `J6c_1col_u4`, and `J7_2col_u5` against `[L8, U8]` and `[L5, U5]`.
4. **Exact Edge-Density Factorization (`sectorTupleExpect_edge_factorization`, `sectorTupleExpect_rho_bounds`)**:
   Certifies `J_vec = ρ * P_vec` across all `rho_fac_blocks` (`T5_7`, `T3_6c`, `T3_5`, `T2_m`, `T2_b`).
5. **Exact Optimal-Cut Monochromatic Factorization (`sectorTupleExpect_mono_factorization`, `sectorTupleExpect_phi_bounds`)**:
   Certifies `om_vec = Φ* * P_vec` across all 272 `phi_blocks` (`T5_7`, `T3_5`, `T2_m`, `T2_b`)
   with **zero `O(1/M)` error**.
6. **Sector Multi-IH Cut Inequality (`sectorTupleExpect_multi_ih_cut_ge`)**:
   Lifts `tupleExpect_multi_ih_cut_ge` to `SectorModel`, certifying all individual and PoU
   Multi-IH cuts across all 6 sectors.
-/

open SimpleGraph BigOperators

namespace Erdos23

section SectorAlgebra

lemma sectorTupleExpect_nonneg {W : Type*} [Fintype W] {H : SimpleGraph W} {C G_sym : Type*}
    {bw : W → ℝ} (hbw : ∀ x, 0 ≤ bw x) (S : SectorModel W H C G_sym) {n : ℕ}
    {F : (W → C) → (Fin n → W) → ℝ}
    (hF : ∀ α, 0 < S.wt α → ∀ t, 0 ≤ F (S.col α) t) :
    0 ≤ sectorTupleExpect bw S F := by
  unfold sectorTupleExpect
  refine Finset.sum_nonneg fun α _ => ?_
  rcases eq_or_lt_of_le (S.wt_nonneg α) with h0 | hpos
  · rw [← h0, zero_mul]
  · exact mul_nonneg hpos.le (tupleExpect_nonneg hbw (hF α hpos))

lemma sectorTupleExpect_eq_zero {W : Type*} [Fintype W] {H : SimpleGraph W} {C G_sym : Type*}
    (bw : W → ℝ) (S : SectorModel W H C G_sym) {n : ℕ}
    {F : (W → C) → (Fin n → W) → ℝ}
    (hF : ∀ α, 0 < S.wt α → tupleExpect bw (F (S.col α)) = 0) :
    sectorTupleExpect bw S F = 0 := by
  unfold sectorTupleExpect
  refine Finset.sum_eq_zero fun α _ => ?_
  rcases eq_or_lt_of_le (S.wt_nonneg α) with h0 | hpos
  · rw [← h0, zero_mul]
  · rw [hF α hpos, mul_zero]

lemma sectorTupleExpect_add {W : Type*} [Fintype W] {H : SimpleGraph W} {C G_sym : Type*}
    (bw : W → ℝ) (S : SectorModel W H C G_sym) {n : ℕ}
    (F₁ F₂ : (W → C) → (Fin n → W) → ℝ) :
    sectorTupleExpect bw S (fun col t => F₁ col t + F₂ col t) =
      sectorTupleExpect bw S F₁ + sectorTupleExpect bw S F₂ := by
  unfold sectorTupleExpect
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [tupleExpect_add, mul_add]

lemma sectorTupleExpect_sub {W : Type*} [Fintype W] {H : SimpleGraph W} {C G_sym : Type*}
    (bw : W → ℝ) (S : SectorModel W H C G_sym) {n : ℕ}
    (F₁ F₂ : (W → C) → (Fin n → W) → ℝ) :
    sectorTupleExpect bw S (fun col t => F₁ col t - F₂ col t) =
      sectorTupleExpect bw S F₁ - sectorTupleExpect bw S F₂ := by
  unfold sectorTupleExpect
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [tupleExpect_sub, mul_sub]

lemma sectorTupleExpect_const_mul {W : Type*} [Fintype W] {H : SimpleGraph W} {C G_sym : Type*}
    (bw : W → ℝ) (S : SectorModel W H C G_sym) {n : ℕ} (a : ℝ)
    (F : (W → C) → (Fin n → W) → ℝ) :
    sectorTupleExpect bw S (fun col t => a * F col t) =
      a * sectorTupleExpect bw S F := by
  unfold sectorTupleExpect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [tupleExpect_smul]
  ring

end SectorAlgebra

section SectorSOSAndRLT

/-- **Rooted SOS Quadratic Nonnegativity (`sectorTupleExpect_sos_split_nonneg`)**:
Any nonnegative sum of rooted squares `d l * (∑ i, u l i * φ i col r a) * (∑ j, u l j * φ j col r b)`
weighted by a nonnegative anchor observable `R col r ≥ 0` has nonnegative `sectorTupleExpect`! -/
lemma sectorTupleExpect_sos_split_nonneg {W C G_sym ι κ : Type*}
    [Fintype W] [Fintype ι] [Fintype κ] {H : SimpleGraph W}
    {bw : W → ℝ} (hbw : ∀ x, 0 ≤ bw x) (S : SectorModel W H C G_sym) {k m : ℕ}
    (R : (W → C) → (Fin k → W) → ℝ) (hR : ∀ col r, 0 ≤ R col r)
    (φ : ι → (W → C) → (Fin k → W) → (Fin m → W) → ℝ)
    (d : κ → ℝ) (hd : ∀ l, 0 ≤ d l)
    (u : κ → ι → ℝ) :
    0 ≤ sectorTupleExpect bw S (fun col (t : Fin ((k + m) + m) → W) =>
      let rab := (splitTripleEquiv W k m).symm t
      R col rab.1 * ∑ l : κ, d l *
        (∑ i : ι, u l i * φ i col rab.1 rab.2.1) *
        (∑ j : ι, u l j * φ j col rab.1 rab.2.2)) := by
  unfold sectorTupleExpect
  refine Finset.sum_nonneg fun α _ => mul_nonneg (S.wt_nonneg α) ?_
  exact tupleExpect_sos_split_nonneg hbw (R (S.col α)) (hR (S.col α))
    (fun i => φ i (S.col α)) d hd u

/-- **Exact Sector × Uncolored Factorization (`sectorTupleExpect_indep_uncol`)**:
When `f₁ col` depends on coordinates `σ₁` and an uncolored observable `f₂` (independent of `col`)
depends on disjoint coordinates `σ₂`, `sectorTupleExpect` factors into the product of
`sectorTupleExpect` and `tupleExpect`! -/
lemma sectorTupleExpect_indep_uncol {W C G_sym : Type*} [Fintype W] {H : SimpleGraph W}
    {bw : W → ℝ} (hbw_sum : ∑ x : W, bw x = 1) (S : SectorModel W H C G_sym)
    {m₁ m₂ N : ℕ} (σ₁ : Fin m₁ ↪ Fin N) (σ₂ : Fin m₂ ↪ Fin N)
    (h_disj : ∀ i j, σ₁ i ≠ σ₂ j)
    (f₁ : (W → C) → (Fin m₁ → W) → ℝ) (f₂ : (Fin m₂ → W) → ℝ) :
    sectorTupleExpect bw S
        (fun col (t : Fin N → W) => f₁ col (fun i => t (σ₁ i)) * f₂ (fun j => t (σ₂ j))) =
      sectorTupleExpect bw S f₁ * tupleExpect bw f₂ := by
  unfold sectorTupleExpect
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  dsimp only
  rw [tupleExpect_indep_prod hbw_sum σ₁ σ₂ h_disj (f₁ (S.col α)) f₂, mul_assoc]

/-- **Uncolored-Observable RLT Bounds (`sectorTupleExpect_rlt_bounds`)**:
Certifies `J7_3col_u4`, `J6c_1col_u4`, and `J7_2col_u5` against `[L₂, U₂]`. -/
lemma sectorTupleExpect_rlt_bounds {W C G_sym : Type*} [Fintype W] {H : SimpleGraph W}
    {bw : W → ℝ} (hbw : ∀ x, 0 ≤ bw x) (hbw_sum : ∑ x : W, bw x = 1)
    (S : SectorModel W H C G_sym) {m₁ m₂ N : ℕ}
    (σ₁ : Fin m₁ ↪ Fin N) (σ₂ : Fin m₂ ↪ Fin N) (h_disj : ∀ i j, σ₁ i ≠ σ₂ j)
    (f₁ : (W → C) → (Fin m₁ → W) → ℝ) (hf₁ : ∀ α, 0 < S.wt α → ∀ s, 0 ≤ f₁ (S.col α) s)
    (f₂ : (Fin m₂ → W) → ℝ) {L₂ U₂ : ℝ}
    (hL₂ : L₂ ≤ tupleExpect bw f₂) (hU₂ : tupleExpect bw f₂ ≤ U₂) :
    L₂ * sectorTupleExpect bw S f₁ ≤
      sectorTupleExpect bw S
        (fun col (t : Fin N → W) => f₁ col (fun i => t (σ₁ i)) * f₂ (fun j => t (σ₂ j))) ∧
    sectorTupleExpect bw S
        (fun col (t : Fin N → W) => f₁ col (fun i => t (σ₁ i)) * f₂ (fun j => t (σ₂ j))) ≤
      U₂ * sectorTupleExpect bw S f₁ := by
  rw [sectorTupleExpect_indep_uncol hbw_sum S σ₁ σ₂ h_disj f₁ f₂]
  have hf₁_nn : 0 ≤ sectorTupleExpect bw S f₁ := sectorTupleExpect_nonneg hbw S hf₁
  exact ⟨by nlinarith, by nlinarith⟩

end SectorSOSAndRLT

section BilinearRhoAndPhi

/-- Canonical disjoint embeddings of the first `k` coordinates and last `2` coordinates into `Fin (k + 2)`. -/
def embPrefix (k : ℕ) : Fin k ↪ Fin (k + 2) :=
  ⟨fun i => ⟨i.1, by omega⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩

def embLastTwo (k : ℕ) : Fin 2 ↪ Fin (k + 2) :=
  ⟨fun j => ⟨k + j.1, by omega⟩, fun _ _ h => Fin.ext (by have := Fin.mk.inj h; omega)⟩

@[simp] lemma embPrefix_val (k : ℕ) (i : Fin k) : (embPrefix k i).1 = i.1 := rfl
@[simp] lemma embLastTwo_val (k : ℕ) (j : Fin 2) : (embLastTwo k j).1 = k + j.1 := rfl

lemma embPrefix_disj_embLastTwo (k : ℕ) (i : Fin k) (j : Fin 2) :
    embPrefix k i ≠ embLastTwo k j := by
  intro h
  have := Fin.mk.inj h
  omega

open scoped Classical in
/-- **Exact Edge-Density Factorization (`sectorTupleExpect_edge_factorization`)**:
For any anchor observable `R col : (Fin k → W) → ℝ`, the `(k + 2)`-tuple expectation of
`R col (t_0..t_{k-1}) * 1_{H.Adj t_k t_{k+1}}` equals `edgeDensity H bw * sectorTupleExpect bw S R`
with **zero `O(1/M)` error**! -/
lemma sectorTupleExpect_edge_factorization {W C G_sym : Type*} [Fintype W] {H : SimpleGraph W}
    {bw : W → ℝ} (hbw_sum : ∑ x : W, bw x = 1) (S : SectorModel W H C G_sym) {k : ℕ}
    (R : (W → C) → (Fin k → W) → ℝ) :
    sectorTupleExpect bw S (fun col (t : Fin (k + 2) → W) =>
      R col (fun i => t (embPrefix k i)) *
        (if H.Adj (t (embLastTwo k 0)) (t (embLastTwo k 1)) then (1 : ℝ) else 0)) =
      edgeDensity H bw * sectorTupleExpect bw S R := by
  let f_ed : (Fin 2 → W) → ℝ := fun s => if H.Adj (s 0) (s 1) then 1 else 0
  have h := sectorTupleExpect_indep_uncol hbw_sum S (embPrefix k) (embLastTwo k)
    (embPrefix_disj_embLastTwo k) R f_ed
  dsimp only [f_ed] at h
  rw [h, ← edgeDensity_eq_tupleExpect_two H bw, mul_comm]

open scoped Classical in
/-- Two-sided `[rho_lo, rho_hi]` slab bounds for `rho_fac_blocks`. -/
lemma sectorTupleExpect_rho_bounds {W C G_sym : Type*} [Fintype W] {H : SimpleGraph W}
    {bw : W → ℝ} (hbw : ∀ x, 0 ≤ bw x) (hbw_sum : ∑ x : W, bw x = 1)
    (S : SectorModel W H C G_sym) {k : ℕ}
    (R : (W → C) → (Fin k → W) → ℝ) (hR : ∀ α, 0 < S.wt α → ∀ r, 0 ≤ R (S.col α) r)
    {rlo rhi : ℝ} (hlo : rlo ≤ edgeDensity H bw) (hhi : edgeDensity H bw ≤ rhi) :
    rlo * sectorTupleExpect bw S R ≤
      sectorTupleExpect bw S (fun col (t : Fin (k + 2) → W) =>
        R col (fun i => t (embPrefix k i)) *
          (if H.Adj (t (embLastTwo k 0)) (t (embLastTwo k 1)) then (1 : ℝ) else 0)) ∧
    sectorTupleExpect bw S (fun col (t : Fin (k + 2) → W) =>
        R col (fun i => t (embPrefix k i)) *
          (if H.Adj (t (embLastTwo k 0)) (t (embLastTwo k 1)) then (1 : ℝ) else 0)) ≤
      rhi * sectorTupleExpect bw S R := by
  rw [sectorTupleExpect_edge_factorization hbw_sum S R]
  have hR_nn : 0 ≤ sectorTupleExpect bw S R := sectorTupleExpect_nonneg hbw S hR
  exact ⟨by nlinarith, by nlinarith⟩

open scoped Classical in
/-- Exact `(2)`-tuple expectation of `(1 / 2) * 1_{H.Adj u v ∧ c u = c v}` equals `monoWeight H bw c`. -/
lemma monoWeight_eq_tupleExpect_two {W : Type*} [Fintype W] (H : SimpleGraph W)
    (bw : W → ℝ) (c : W → Bool) :
    monoWeight H bw c =
      tupleExpect bw (fun s : Fin 2 → W =>
        if H.Adj (s 0) (s 1) ∧ c (s 0) = c (s 1) then (1 / 2 : ℝ) else 0) := by
  unfold monoWeight tupleExpect tupleWeight
  rw [Finset.mul_sum]
  let e2 : W × W ≃ (Fin 2 → W) :=
    { toFun := fun p i => if i = 0 then p.1 else p.2
      invFun := fun s => (s 0, s 1)
      left_inv := fun _ => rfl
      right_inv := fun s => by ext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hprod : (∏ i : Fin 2, bw (e2 (u, v) i)) = bw u * bw v := by
    rw [Fin.prod_univ_two]
    rfl
  dsimp only
  rw [hprod]
  change (1 / 2 : ℝ) * (if H.Adj u v ∧ c u = c v then bw u * bw v else 0) =
    bw u * bw v * (if H.Adj u v ∧ c u = c v then (1 / 2 : ℝ) else 0)
  split_ifs <;> ring

open scoped Classical in
/-- **Exact Optimal-Cut Monochromatic Factorization (`sectorTupleExpect_mono_factorization`)**:
Whenever every active coloring `0 < S.wt α` induces a boolean cut `signOf ∘ S.col α` of exact
monochromatic weight `Φ` (which holds identically for all optimal KKT cuts in `model7`, `model5`,
`modelMono`, and `modelBi` with `Φ = minMonoWeight G w`), the `(k + 2)`-tuple expectation of
`R col (t_0..t_{k-1}) * (1/2) * 1_{H.Adj t_k t_{k+1} ∧ signOf(col t_k) = signOf(col t_{k+1})}`
equals `Φ * sectorTupleExpect bw S R` with **zero `O(1/M)` error**! -/
lemma sectorTupleExpect_mono_factorization {W C G_sym : Type*} [Fintype W] {H : SimpleGraph W}
    {bw : W → ℝ} (hbw_sum : ∑ x : W, bw x = 1) (S : SectorModel W H C G_sym)
    (signOf : C → Bool) {Φ : ℝ}
    (h_opt : ∀ α, 0 < S.wt α → monoWeight H bw (fun x => signOf (S.col α x)) = Φ)
    {k : ℕ} (R : (W → C) → (Fin k → W) → ℝ) :
    sectorTupleExpect bw S (fun col (t : Fin (k + 2) → W) =>
      R col (fun i => t (embPrefix k i)) *
        (if H.Adj (t (embLastTwo k 0)) (t (embLastTwo k 1)) ∧
            signOf (col (t (embLastTwo k 0))) = signOf (col (t (embLastTwo k 1)))
         then (1 / 2 : ℝ) else 0)) =
      Φ * sectorTupleExpect bw S R := by
  unfold sectorTupleExpect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rcases eq_or_lt_of_le (S.wt_nonneg α) with h0 | hpos
  · dsimp only
    rw [← h0]
    ring
  · dsimp only
    let f_m : (Fin 2 → W) → ℝ := fun s =>
      if H.Adj (s 0) (s 1) ∧ signOf (S.col α (s 0)) = signOf (S.col α (s 1))
      then (1 / 2 : ℝ) else 0
    have hind := tupleExpect_indep_prod hbw_sum (embPrefix k) (embLastTwo k)
      (embPrefix_disj_embLastTwo k) (R (S.col α)) f_m
    dsimp only [f_m] at hind
    rw [hind, ← monoWeight_eq_tupleExpect_two H bw (fun x => signOf (S.col α x)), h_opt α hpos]
    ring

open scoped Classical in
/-- Two-sided `[phi_lo, phi_hi]` slab bounds for all 272 `phi_blocks` (`om_vec = Φ* * P_vec`). -/
lemma sectorTupleExpect_phi_bounds {W C G_sym : Type*} [Fintype W] {H : SimpleGraph W}
    {bw : W → ℝ} (hbw : ∀ x, 0 ≤ bw x) (hbw_sum : ∑ x : W, bw x = 1)
    (S : SectorModel W H C G_sym) (signOf : C → Bool) {Φ : ℝ}
    (h_opt : ∀ α, 0 < S.wt α → monoWeight H bw (fun x => signOf (S.col α x)) = Φ)
    {k : ℕ} (R : (W → C) → (Fin k → W) → ℝ)
    (hR : ∀ α, 0 < S.wt α → ∀ r, 0 ≤ R (S.col α) r)
    {plo phi : ℝ} (hlo : plo ≤ Φ) (hhi : Φ ≤ phi) :
    plo * sectorTupleExpect bw S R ≤
      sectorTupleExpect bw S (fun col (t : Fin (k + 2) → W) =>
        R col (fun i => t (embPrefix k i)) *
          (if H.Adj (t (embLastTwo k 0)) (t (embLastTwo k 1)) ∧
              signOf (col (t (embLastTwo k 0))) = signOf (col (t (embLastTwo k 1)))
           then (1 / 2 : ℝ) else 0)) ∧
    sectorTupleExpect bw S (fun col (t : Fin (k + 2) → W) =>
        R col (fun i => t (embPrefix k i)) *
          (if H.Adj (t (embLastTwo k 0)) (t (embLastTwo k 1)) ∧
              signOf (col (t (embLastTwo k 0))) = signOf (col (t (embLastTwo k 1)))
           then (1 / 2 : ℝ) else 0)) ≤
      phi * sectorTupleExpect bw S R := by
  rw [sectorTupleExpect_mono_factorization hbw_sum S signOf h_opt R]
  have hR_nn : 0 ≤ sectorTupleExpect bw S R := sectorTupleExpect_nonneg hbw S hR
  exact ⟨by nlinarith, by nlinarith⟩

end BilinearRhoAndPhi

section SectorMultiIH

open scoped Classical in
/-- **Sector-Level Conditional Multi-IH Global Cut Inequality (`sectorTupleExpect_multi_ih_cut_ge`)**:
Lifts `tupleExpect_multi_ih_cut_ge` to any `SectorModel` with **zero `O(1/M)` error**! -/
lemma sectorTupleExpect_multi_ih_cut_ge {W C G_sym : Type*} [Fintype W]
    (H : SimpleGraph W) (bw : W → ℝ) (hbw : ∀ x, 0 ≤ bw x)
    (S : SectorModel W H C G_sym)
    {k Q B : ℕ} (R : (W → C) → (Fin k → W) → ℝ)
    (hR : ∀ α, 0 < S.wt α → ∀ r, 0 ≤ R (S.col α) r)
    (blk : (W → C) → (Fin k → W) → W → Fin Q ⊕ Fin B)
    (z : (W → C) → (Fin k → W) → W → ℝ)
    (hz : ∀ α, 0 < S.wt α → ∀ r, 0 < R (S.col α) r → ∀ x, -1 ≤ z (S.col α) r x ∧ z (S.col α) r x ≤ 1)
    (h_ih : ∀ α, 0 < S.wt α → ∀ r, 0 < R (S.col α) r → ∀ q : Fin Q, ∃ c_q : W → Bool,
      (1 / 2 : ℝ) * (∑ u : W, ∑ v : W,
        if blk (S.col α) r u = Sum.inl q ∧ blk (S.col α) r v = Sum.inl q ∧
           H.Adj u v ∧ c_q u = c_q v then
          bw u * bw v else 0) ≤
      (1 / 25 : ℝ) * (∑ u : W, if blk (S.col α) r u = Sum.inl q then bw u else 0) ^ 2) :
    minMonoWeight H bw * sectorTupleExpect bw S R ≤
      sectorTupleExpect bw S (fun col (t : Fin (k + 2) → W) =>
        let r : Fin k → W := fun i => t (embPrefix k i)
        let u : W := t (embLastTwo k 0)
        let v : W := t (embLastTwo k 1)
        R col r *
          ((∑ q : Fin Q,
              if blk col r u = Sum.inl q ∧ blk col r v = Sum.inl q then (1 / 25 : ℝ) else 0) +
           (if H.Adj u v then
              (1 / 4 : ℝ) *
                match blk col r u, blk col r v with
                | Sum.inl q₁, Sum.inl q₂ => if q₁ = q₂ then 0 else 1
                | Sum.inr b₁, Sum.inr b₂ => if b₁ = b₂ then 1 + z col r u * z col r v else 1
                | _, _ => 1
            else 0))) := by
  unfold sectorTupleExpect
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  rcases eq_or_lt_of_le (S.wt_nonneg α) with h0 | hpos
  · dsimp only
    rw [← h0]
    simp
  · dsimp only
    rw [← mul_assoc, mul_comm (minMonoWeight H bw) (S.wt α), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hpos.le
    have hmain := tupleExpect_multi_ih_cut_ge H bw hbw (R (S.col α)) (hR α hpos)
      (blk (S.col α)) (z (S.col α)) (hz α hpos) (h_ih α hpos)
    refine hmain.trans_eq ?_
    unfold tupleExpect
    let e_ruv : ((Fin k → W) × W × W) ≃ (Fin (k + 2) → W) :=
      { toFun := fun p j =>
          if hj : j.1 < k then p.1 ⟨j.1, hj⟩
          else if j.1 = k then p.2.1
          else p.2.2
        invFun := fun t => (fun i => t (embPrefix k i), t (embLastTwo k 0), t (embLastTwo k 1))
        left_inv := fun ⟨r, u, v⟩ => by
          ext i
          · simp [i.2]
          · simp
          · have hk1 : ¬ (k + 1 < k) := by omega
            simp [hk1]
        right_inv := fun t => by
          ext j
          dsimp only
          split_ifs with hj hjk
          · rfl
          · congr 1; ext; simp [hjk]
          · congr 1; ext; simp; omega }
    rw [← Equiv.sum_comp e_ruv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hr : (fun i : Fin k => e_ruv (r, u, v) (embPrefix k i)) = r :=
      congr_arg Prod.fst (e_ruv.left_inv (r, u, v))
    have hu : e_ruv (r, u, v) (embLastTwo k 0) = u :=
      congr_arg (fun p => p.2.1) (e_ruv.left_inv (r, u, v))
    have hv : e_ruv (r, u, v) (embLastTwo k 1) = v :=
      congr_arg (fun p => p.2.2) (e_ruv.left_inv (r, u, v))
    have hwt : tupleWeight bw (e_ruv (r, u, v)) = tupleWeight bw r * (bw u * bw v) := by
      unfold tupleWeight
      let e_fin : Fin k ⊕ Fin 2 ≃ Fin (k + 2) :=
        { toFun := Sum.elim (embPrefix k) (embLastTwo k)
          invFun := fun j =>
            if hj : j.1 < k then Sum.inl ⟨j.1, hj⟩
            else Sum.inr ⟨j.1 - k, by omega⟩
          left_inv := by
            rintro (i | j)
            · simp [i.2]
            · have hj_not : ¬ (k + j.1 < k) := by omega
              simp [hj_not]
          right_inv := fun j => by
            dsimp only
            split_ifs with hj
            · ext; simp
            · ext; simp; omega }
      rw [← Equiv.prod_comp e_fin, Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        change bw (e_ruv (r, u, v) (embPrefix k i)) = bw (r i)
        rw [congr_fun hr i]
      · rw [Fin.prod_univ_two]
        change bw (e_ruv (r, u, v) (embLastTwo k 0)) * bw (e_ruv (r, u, v) (embLastTwo k 1)) = bw u * bw v
        rw [hu, hv]
    dsimp only
    rw [hwt, hr, hu, hv]
    by_cases hadj : H.Adj u v
    · simp only [hadj, ↓reduceIte]; ring_nf; congr! 1
    · simp only [hadj, ↓reduceIte]; ring

end SectorMultiIH

end Erdos23
