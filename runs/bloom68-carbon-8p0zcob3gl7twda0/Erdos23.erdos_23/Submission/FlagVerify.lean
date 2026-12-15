import Submission.MomentBridge

/-!
# General Sector Models, Inductive Prefix Verification, and Dual Farkas Contradiction

This module provides the uniform verification engine for all flag-algebra sectors
(`N8_uncol`, `N7_2col`, `N5_4col`, `N5_6col`, `N4_8col_mono`, `N4_8col_bi`) and
exact rational dual Farkas/SOS certificates:

1. **Bitmask Decoders (`edgeBitIdx`, `adjOfMask`)**:
   Exact upper-triangular bit indexing matching all C flag generators (`0 ≤ i < j < n`).
2. **Sector Model (`SectorModel`)**:
   Packages a finite family of nonnegatively weighted vertex colorings `col α : W → C`
   invariant under a finite color-symmetry action `act : G_sym → C → C`, together with
   a forbidden adjacent-color predicate `forbidEdge : C → C → Bool`.
3. **Inductive 1-Vertex Extension (`StepOutcome`, `sectorExpect_step`)**:
   Replaces exponential `2^binom(n,2) * |C|^n` enumeration with a verified step-by-step
   transition from `n`-flags to `(n + 1)`-flags using `sum_flagInd_snoc`,
   `flagInd_eq_zero_of_triangle`, forbidden-color vanishing, and `S_{n+1} × G_sym`
   re-indexing (`tupleExpect_comp_embedding`).
4. **Dual Farkas/SOS Asymptotic Contradiction (`contradiction_of_asymptotic_farkas`)**:
   Combines coordinatewise `g j ≤ 0` on nonnegative flag coordinates `0 ≤ x M j` with
   `rhs_val - err_coeff / M ≤ ∑ j, g j * x M j` (`0 < rhs_val`) to derive `False` at a
   single finite blowup integer `M ≥ 1`.
-/

namespace Erdos23

section BitmaskDecoding

/-- Upper-triangular pair bit index for `0 ≤ i < j < n`:
row `0` uses `0 .. n-2`, row `1` uses `n-1 .. 2n-4`, ..., matching
`for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) pair[i][j] = pidx++`. -/
def edgeBitIdx (n i j : ℕ) : ℕ :=
  if i < j then
    i * (2 * n - 1 - i) / 2 + (j - i - 1)
  else if j < i then
    j * (2 * n - 1 - j) / 2 + (i - j - 1)
  else
    0

/-- Decode a `UInt32` adjacency bitmask into a symmetric irreflexive `Fin n → Fin n → Bool`. -/
def adjOfMask (n : ℕ) (mask : UInt32) (i j : Fin n) : Bool :=
  if i.1 = j.1 then false
  else ((mask.toNat >>> edgeBitIdx n i.1 j.1) &&& 1) == 1

lemma adjOfMask_symm (n : ℕ) (mask : UInt32) (i j : Fin n) :
    adjOfMask n mask i j = adjOfMask n mask j i := by
  unfold adjOfMask edgeBitIdx
  by_cases hij : i.1 = j.1
  · simp [hij]
  · have hji : j.1 ≠ i.1 := Ne.symm hij
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · have hnot : ¬ j.1 < i.1 := Nat.not_lt.mpr (Nat.le_of_lt hlt)
      simp [hij, hji, hlt, hnot]
    · exact absurd heq hij
    · have hnot : ¬ i.1 < j.1 := Nat.not_lt.mpr (Nat.le_of_lt hgt)
      simp [hij, hji, hgt, hnot]

lemma adjOfMask_irrefl (n : ℕ) (mask : UInt32) (i : Fin n) :
    adjOfMask n mask i i = false := by
  simp [adjOfMask]

end BitmaskDecoding

section SectorVerification

/-- A `SectorModel` on a finite weighted graph `(H, bw)` packages an indexed distribution
`(wt α, col α)` over `C`-colorings of `W` that is invariant under a color action `act` of `G_sym`
and avoids edges between `forbidEdge`-marked color pairs. -/
structure SectorModel (W : Type*) [Fintype W] (H : SimpleGraph W)
    (C G_sym : Type*) where
  Idx : Type*
  instFintypeIdx : Fintype Idx
  wt : Idx → ℝ
  wt_nonneg : ∀ α, 0 ≤ wt α
  col : Idx → W → C
  act : G_sym → C → C
  sym_inv : ∀ g : G_sym, ∃ σ : Idx ≃ Idx,
    (∀ α, wt (σ α) = wt α) ∧ (∀ α x, col (σ α) x = act g (col α x))
  forbidEdge : C → C → Bool
  forbid_sound : ∀ α, 0 < wt α → ∀ x y : W, H.Adj x y →
    forbidEdge (col α x) (col α y) = false

attribute [instance] SectorModel.instFintypeIdx

/-- Expected value of a colored `n`-tuple observable `F : (W → C) → (Fin n → W) → ℝ`
under a `SectorModel`. -/
def sectorTupleExpect {W : Type*} [Fintype W] {H : SimpleGraph W} {C G_sym : Type*}
    (bw : W → ℝ) (S : SectorModel W H C G_sym) {n : ℕ}
    (F : (W → C) → (Fin n → W) → ℝ) : ℝ :=
  ∑ α : S.Idx, S.wt α * tupleExpect bw (F (S.col α))

/-- Expected `flagInd` density of a labeled pattern `(adj, pat_c)` in a `SectorModel`. -/
def sectorFlagExpect {W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {C G_sym : Type*} [DecidableEq C]
    (bw : W → ℝ) (S : SectorModel W H C G_sym) {n : ℕ}
    (adj : Fin n → Fin n → Bool) (pat_c : Fin n → C) : ℝ :=
  sectorTupleExpect bw S (fun col t => flagInd H col adj pat_c t)

lemma sectorFlagExpect_nonneg {W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {C G_sym : Type*} [DecidableEq C]
    {bw : W → ℝ} (hbw : ∀ x, 0 ≤ bw x) (S : SectorModel W H C G_sym) {n : ℕ}
    (adj : Fin n → Fin n → Bool) (pat_c : Fin n → C) :
    0 ≤ sectorFlagExpect bw S adj pat_c := by
  unfold sectorFlagExpect sectorTupleExpect
  refine Finset.sum_nonneg fun α _ => mul_nonneg (S.wt_nonneg α) ?_
  exact tupleExpect_nonneg hbw fun t => flagInd_nonneg H (S.col α) adj pat_c t

/-- Zero-vertex base case: `sectorFlagExpect` of the unique `0`-vertex pattern equals `∑ α, S.wt α`. -/
lemma sectorFlagExpect_zero {W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {C G_sym : Type*} [DecidableEq C]
    {bw : W → ℝ} (hbw_sum : ∑ x, bw x = 1) (S : SectorModel W H C G_sym)
    (adj₀ : Fin 0 → Fin 0 → Bool) (pat₀ : Fin 0 → C) :
    sectorFlagExpect bw S adj₀ pat₀ = ∑ α : S.Idx, S.wt α := by
  unfold sectorFlagExpect sectorTupleExpect
  refine Finset.sum_congr rfl fun α _ => ?_
  have h1 : (fun t : Fin 0 → W => flagInd H (S.col α) adj₀ pat₀ t) = fun _ => (1 : ℝ) := by
    ext t
    simp [flagInd]
  dsimp only
  rw [h1, tupleExpect_const hbw_sum, mul_one]

/-- Triangle vanishing at the `SectorModel` level. -/
lemma sectorFlagExpect_eq_zero_of_triangle {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH : H.CliqueFree 3)
    {C G_sym : Type*} [DecidableEq C]
    (bw : W → ℝ) (S : SectorModel W H C G_sym) {n : ℕ}
    (adj : Fin n → Fin n → Bool) (pat_c : Fin n → C)
    (i j k : Fin n) (hij : i < j) (hjk : j < k)
    (eij : adj i j = true) (eik : adj i k = true) (ejk : adj j k = true) :
    sectorFlagExpect bw S adj pat_c = 0 := by
  classical
  unfold sectorFlagExpect sectorTupleExpect
  refine Finset.sum_eq_zero fun α _ => ?_
  have h0 : (fun t : Fin n → W => flagInd H (S.col α) adj pat_c t) = fun _ => 0 := by
    ext t
    exact flagInd_eq_zero_of_triangle hH (S.col α) adj pat_c hij hjk eij eik ejk t
  dsimp only
  simp [h0, tupleExpect]

/-- Forbidden adjacent-color vanishing at the `SectorModel` level. -/
lemma sectorFlagExpect_eq_zero_of_forbidEdge {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {C G_sym : Type*} [DecidableEq C]
    (bw : W → ℝ) (S : SectorModel W H C G_sym) {n : ℕ}
    (adj : Fin n → Fin n → Bool) (pat_c : Fin n → C)
    (i j : Fin n) (hij : i < j) (eij : adj i j = true)
    (hbad : S.forbidEdge (pat_c i) (pat_c j) = true) :
    sectorFlagExpect bw S adj pat_c = 0 := by
  unfold sectorFlagExpect sectorTupleExpect
  refine Finset.sum_eq_zero fun α _ => ?_
  rcases eq_or_lt_of_le (S.wt_nonneg α) with hwt0 | hwt_pos
  · rw [← hwt0, zero_mul]
  · have h0 : (fun t : Fin n → W => flagInd H (S.col α) adj pat_c t) = fun _ => 0 := by
      ext t
      unfold flagInd
      split_ifs with hmatch
      · rcases hmatch with ⟨hcol, hadj⟩
        have hadj_ij : decide (H.Adj (t i) (t j)) = true := by
          rw [hadj i j hij, eij]
        have hH_ij : H.Adj (t i) (t j) := of_decide_eq_true hadj_ij
        have hok := S.forbid_sound α hwt_pos (t i) (t j) hH_ij
        rw [hcol i, hcol j] at hok
        rw [hok] at hbad
        exact absurd hbad Bool.false_ne_true
      · rfl
    simp [h0, tupleExpect]

/-- `S_n × G_sym` invariance of `sectorFlagExpect`!
If `adj₁ (π i) (π j) = adj₂ i j` for `i < j` (using symmetric `adj₁`) and
`S.act g (pat₁ (π i)) = pat₂ i`, then `sectorFlagExpect` on `(adj₁, pat₁)` equals `(adj₂, pat₂)`. -/
lemma sectorFlagExpect_congr_sym {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {C G_sym : Type*} [DecidableEq C]
    {bw : W → ℝ} (hbw_sum : ∑ x, bw x = 1) (S : SectorModel W H C G_sym) {n : ℕ}
    (adj₁ adj₂ : Fin n → Fin n → Bool) (hadj₁_sym : ∀ i j, adj₁ i j = adj₁ j i)
    (pat₁ pat₂ : Fin n → C)
    (π : Fin n ≃ Fin n) (g : G_sym)
    (h_adj : ∀ i j : Fin n, i < j → adj₁ (π i) (π j) = adj₂ i j)
    (h_col : ∀ i : Fin n, S.act g (pat₁ (π i)) = pat₂ i)
    (hact_inj : Function.Injective (S.act g)) :
    sectorFlagExpect bw S adj₁ pat₁ = sectorFlagExpect bw S adj₂ pat₂ := by
  unfold sectorFlagExpect sectorTupleExpect
  obtain ⟨σ, hσ_wt, hσ_col⟩ := S.sym_inv g
  symm
  rw [← Equiv.sum_comp σ]
  symm
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [hσ_wt α]
  congr 1
  -- Re-index LHS `tupleExpect` along `π.symm : Fin n ↪ Fin n` so `t ∘ π.symm` matches!
  rw [← tupleExpect_comp_embedding hbw_sum π.symm.toEmbedding]
  congr 1
  ext t
  unfold flagInd
  refine if_congr ⟨fun ⟨hc, ha⟩ => ⟨?_, ?_⟩, fun ⟨hc, ha⟩ => ⟨?_, ?_⟩⟩ rfl rfl
  · intro i
    have hci := hc (π i)
    simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply] at hci
    rw [hσ_col α (t i), hci, h_col i]
  · intro i j hij
    rcases lt_trichotomy (π i) (π j) with hlt | heq | hgt
    · have haij := ha (π i) (π j) hlt
      simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply] at haij
      rw [haij, h_adj i j hij]
    · exact absurd (π.injective heq) (ne_of_lt hij)
    · have haji := ha (π j) (π i) hgt
      simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply] at haji
      have hsym_H : decide (H.Adj (t j) (t i)) = decide (H.Adj (t i) (t j)) := by
        simp [H.adj_comm]
      rw [hsym_H] at haji
      rw [haji, ← hadj₁_sym (π i) (π j), h_adj i j hij]
  · intro k
    have hck := hc (π.symm k)
    rw [hσ_col α (t (π.symm k)), ← h_col (π.symm k), Equiv.apply_symm_apply] at hck
    exact hact_inj hck
  · intro u v huv
    let i := π.symm u
    let j := π.symm v
    have hi : π i = u := Equiv.apply_symm_apply π u
    have hj : π j = v := Equiv.apply_symm_apply π v
    simp only [Equiv.toEmbedding_apply]
    rcases lt_trichotomy i j with hlt | heq | hgt
    · have haij := ha i j hlt
      rw [haij, ← h_adj i j hlt, hi, hj]
    · exfalso
      have : u = v := by rw [← hi, ← hj, heq]
      exact ne_of_lt huv this
    · have haji := ha j i hgt
      have hsym_H : decide (H.Adj (t i) (t j)) = decide (H.Adj (t j) (t i)) := by
        simp [H.adj_comm]
      rw [hsym_H, haji, ← h_adj j i hgt, hj, hi, hadj₁_sym v u]

/-- Single-step 1-vertex extension witness for `(fid_n, c_last, mask)`:
either a triangle `(i < j < n)`, a forbidden color edge `(i < n)`, or an isomorphism
to representative `fid'` under `(π, g)`. -/
inductive StepOutcome (n : ℕ) (G_sym : Type*) (nf_next : ℕ)
  | tri (i j : Fin n)
  | badCol (i : Fin n)
  | iso (fid_next : Fin nf_next) (π : Fin (n + 1) ≃ Fin (n + 1)) (g : G_sym)

/-- Boolean check that a `StepOutcome` validly certifies `(adj_n, pat_n, c_last, mask)`. -/
def checkStepOutcome {n nf_next : ℕ} {C G_sym : Type*} [DecidableEq C]
    (act : G_sym → C → C) (forbidEdge : C → C → Bool)
    (reps_next : Fin nf_next → (Fin (n + 1) → Fin (n + 1) → Bool) × (Fin (n + 1) → C))
    (adj_n : Fin n → Fin n → Bool) (pat_n : Fin n → C)
    (c_last : C) (mask : Fin n → Bool) :
    StepOutcome n G_sym nf_next → Bool
  | .tri i j =>
      decide (i < j) && adj_n i j && mask i && mask j
  | .badCol i =>
      mask i && forbidEdge (pat_n i) c_last
  | .iso fid' π g =>
      let adj_ext : Fin (n + 1) → Fin (n + 1) → Bool := snocAdj adj_n mask
      let pat_ext : Fin (n + 1) → C := Fin.snoc pat_n c_last
      let (adj_t, pat_t) := reps_next fid'
      decide (∀ i : Fin (n + 1), act g (pat_ext (π i)) = pat_t i) &&
      decide (∀ i j : Fin (n + 1), i < j → adj_ext (π i) (π j) = adj_t i j)

lemma snocAdj_symm {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ i j, adj i j = adj j i) (mask : Fin n → Bool)
    (i j : Fin (n + 1)) :
    snocAdj adj mask i j = snocAdj adj mask j i := by
  unfold snocAdj
  by_cases hi : i.1 < n
  · by_cases hj : j.1 < n
    · simp [hi, hj, hsym ⟨i.1, hi⟩ ⟨j.1, hj⟩]
    · simp [hi, hj]
  · by_cases hj : j.1 < n
    · simp [hi, hj]
    · simp [hi, hj]

open Classical in
/-- **Inductive 1-Vertex Flag Expansion Theorem (`sectorExpect_step`)**:
Verified `table` transitions map any linear combination of `n`-flag expectations to the exact
accumulated linear combination of `(n + 1)`-flag expectations! -/
lemma sectorExpect_step {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH : H.CliqueFree 3)
    {C G_sym : Type*} [Fintype C] [DecidableEq C]
    {bw : W → ℝ} (hbw_sum : ∑ x, bw x = 1)
    (S : SectorModel W H C G_sym) (hact_inj : ∀ g, Function.Injective (S.act g))
    {n nf_n nf_next : ℕ}
    (reps_n : Fin nf_n → (Fin n → Fin n → Bool) × (Fin n → C))
    (hadj_sym : ∀ fid i j, (reps_n fid).1 i j = (reps_n fid).1 j i)
    (reps_next : Fin nf_next → (Fin (n + 1) → Fin (n + 1) → Bool) × (Fin (n + 1) → C))
    (table : Fin nf_n → C → (Fin n → Bool) → StepOutcome n G_sym nf_next)
    (hcheck : ∀ fid c m,
      checkStepOutcome S.act S.forbidEdge reps_next
        (reps_n fid).1 (reps_n fid).2 c m (table fid c m) = true)
    (cnt : Fin nf_n → ℝ) :
    (∑ fid : Fin nf_n, cnt fid * sectorFlagExpect bw S (reps_n fid).1 (reps_n fid).2) =
    ∑ fid' : Fin nf_next,
      (∑ fid : Fin nf_n, ∑ c : C, ∑ m : Fin n → Bool,
        if match table fid c m with | .iso f _ _ => f = fid' | _ => False then cnt fid else 0) *
      sectorFlagExpect bw S (reps_next fid').1 (reps_next fid').2 := by
  classical
  -- Step 1: Expand each `sectorFlagExpect bw S (reps_n fid)` via `sum_flagInd_snoc`!
  have h_snoc_each : ∀ fid : Fin nf_n,
      sectorFlagExpect bw S (reps_n fid).1 (reps_n fid).2 =
      ∑ c : C, ∑ m : Fin n → Bool,
        sectorFlagExpect bw S (snocAdj (reps_n fid).1 m) (Fin.snoc (reps_n fid).2 c) := by
    intro fid
    unfold sectorFlagExpect sectorTupleExpect
    have h_inner : ∀ α : S.Idx,
        tupleExpect bw (flagInd H (S.col α) (reps_n fid).1 (reps_n fid).2) =
        ∑ c : C, ∑ m : Fin n → Bool,
          tupleExpect bw (flagInd H (S.col α) (snocAdj (reps_n fid).1 m) (Fin.snoc (reps_n fid).2 c)) := by
      intro α
      rw [← tupleExpect_comp_embedding hbw_sum (Fin.castSuccEmb : Fin n ↪ Fin (n + 1))]
      have h_init_eq : (fun t : Fin (n + 1) → W =>
          flagInd H (S.col α) (reps_n fid).1 (reps_n fid).2 (fun i => t (Fin.castSuccEmb i))) =
          (fun t : Fin (n + 1) → W =>
            ∑ c : C, ∑ m : Fin n → Bool,
              flagInd H (S.col α) (snocAdj (reps_n fid).1 m) (Fin.snoc (reps_n fid).2 c) t) := by
        ext t
        rw [sum_flagInd_snoc]
        rfl
      rw [h_init_eq, tupleExpect_sum]
      refine Finset.sum_congr rfl fun c _ => tupleExpect_sum bw Finset.univ _
    dsimp only
    simp_rw [h_inner, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
  -- Step 2: Evaluate each `(fid, c, m)` term using `table fid c m` and `hcheck fid c m`!
  have h_eval_cell : ∀ (fid : Fin nf_n) (c : C) (m : Fin n → Bool),
      cnt fid * sectorFlagExpect bw S (snocAdj (reps_n fid).1 m) (Fin.snoc (reps_n fid).2 c) =
      ∑ fid' : Fin nf_next,
        (if match table fid c m with | .iso f _ _ => f = fid' | _ => False then cnt fid else 0) *
        sectorFlagExpect bw S (reps_next fid').1 (reps_next fid').2 := by
    intro fid c m
    have hc := hcheck fid c m
    cases htab : table fid c m with
    | tri i j =>
      rw [htab] at hc
      simp only [checkStepOutcome, Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨⟨hij, eij⟩, mi⟩, mj⟩
      have h0 : sectorFlagExpect bw S (snocAdj (reps_n fid).1 m) (Fin.snoc (reps_n fid).2 c) = 0 := by
        refine sectorFlagExpect_eq_zero_of_triangle hH bw S _ _
          i.castSucc j.castSucc (Fin.last n)
          (Fin.castSucc_lt_castSucc_iff.mpr hij) (Fin.castSucc_lt_last j) ?_ ?_ ?_
        · simp [snocAdj, i.2, j.2, eij]
        · simp [snocAdj, i.2, mi]
        · simp [snocAdj, j.2, mj]
      simp [h0]
    | badCol i =>
      rw [htab] at hc
      simp only [checkStepOutcome, Bool.and_eq_true] at hc
      rcases hc with ⟨mi, hforb⟩
      have h0 : sectorFlagExpect bw S (snocAdj (reps_n fid).1 m) (Fin.snoc (reps_n fid).2 c) = 0 := by
        refine sectorFlagExpect_eq_zero_of_forbidEdge bw S _ _
          i.castSucc (Fin.last n) (Fin.castSucc_lt_last i) ?_ ?_
        · simp [snocAdj, i.2, mi]
        · simp [Fin.snoc_castSucc, Fin.snoc_last, hforb]
      simp [h0]
    | iso f₀ π g =>
      rw [htab] at hc
      simp only [checkStepOutcome, Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨hcol_iso, hadj_iso⟩
      have hiso := sectorFlagExpect_congr_sym hbw_sum S
        (snocAdj (reps_n fid).1 m) (reps_next f₀).1
        (snocAdj_symm (reps_n fid).1 (hadj_sym fid) m)
        (Fin.snoc (reps_n fid).2 c) (reps_next f₀).2
        π g hadj_iso hcol_iso (hact_inj g)
      rw [hiso]
      simp [Finset.sum_ite_eq]
  simp_rw [h_snoc_each, Finset.mul_sum, h_eval_cell]
  -- Pull `∑ fid'` from innermost (`m`) out past `m`, `c`, and `fid`!
  have h_pull1 : ∀ fid : Fin nf_n,
      (∑ c : C, ∑ m : Fin n → Bool, ∑ fid' : Fin nf_next,
        (if match table fid c m with | .iso f _ _ => f = fid' | _ => False then cnt fid else 0) *
        sectorFlagExpect bw S (reps_next fid').1 (reps_next fid').2) =
      ∑ fid' : Fin nf_next, ∑ c : C, ∑ m : Fin n → Bool,
        (if match table fid c m with | .iso f _ _ => f = fid' | _ => False then cnt fid else 0) *
        sectorFlagExpect bw S (reps_next fid').1 (reps_next fid').2 := by
    intro fid
    trans (∑ c : C, ∑ fid' : Fin nf_next, ∑ m : Fin n → Bool,
      (if match table fid c m with | .iso f _ _ => f = fid' | _ => False then cnt fid else 0) *
      sectorFlagExpect bw S (reps_next fid').1 (reps_next fid').2)
    · refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
    · exact Finset.sum_comm
  simp_rw [h_pull1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun fid' _ => ?_
  simp_rw [← Finset.sum_mul]

end SectorVerification

section AsymptoticFarkas

/-- **Exact Rational/Real Asymptotic Farkas Contradiction**:
Suppose for every blowup integer `M ≥ 1` (`0 < M`), there exists a nonnegative coordinate
vector `x : Fin N → ℝ` (`∀ j, 0 ≤ x j`) such that a linear functional `∑ j, g j * x j`
is bounded below by `rhs_val - err_coeff / (M : ℝ)`.
If `∀ j, g j ≤ 0` and `0 < rhs_val` (with `0 ≤ err_coeff`), then `False` follows immediately
by choosing a single integer `M > err_coeff / rhs_val`! -/
lemma contradiction_of_asymptotic_farkas {N : ℕ}
    (g : Fin N → ℝ) (hg : ∀ j, g j ≤ 0)
    (rhs_val err_coeff : ℝ) (hrhs : 0 < rhs_val)
    (h_exist : ∀ M : ℕ, 0 < M → ∃ x : Fin N → ℝ,
      (∀ j, 0 ≤ x j) ∧ rhs_val - err_coeff / (M : ℝ) ≤ ∑ j : Fin N, g j * x j) :
    False := by
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max 1 (err_coeff / rhs_val))
  have h1_lt : (1 : ℝ) < (M₀ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM₀
  have hM_pos_real : (0 : ℝ) < (M₀ : ℝ) := by linarith
  have hM_pos : 0 < M₀ := Nat.cast_pos.mp hM_pos_real
  obtain ⟨x, hx_nn, hx_lb⟩ := h_exist M₀ hM_pos
  have hx_ub : (∑ j : Fin N, g j * x j) ≤ 0 :=
    Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (hg j) (hx_nn j)
  have herr_lt : err_coeff / (M₀ : ℝ) < rhs_val := by
    have hdiv_lt : err_coeff / rhs_val < (M₀ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM₀
    rw [div_lt_iff₀ hM_pos_real]
    have := (div_lt_iff₀ hrhs).mp hdiv_lt
    linarith
  linarith

end AsymptoticFarkas

end Erdos23
