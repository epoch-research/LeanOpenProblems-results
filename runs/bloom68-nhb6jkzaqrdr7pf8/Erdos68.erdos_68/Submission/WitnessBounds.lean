import Submission.LatticeBounds

/-!
# Explicit Basis Definitions, Lower-Triangular Uniqueness, and Integer Witness Criteria

This file defines the canonical Padé basis vectors `w0Vec`, `yV00`, `wV00`, and `wFull`
from `LatticeBounds.lean`, establishes uniqueness and linearity of solutions to lower-triangular
systems (`lower_triangular_sol_unique`), proves integer-valuedness of `syncRowPivVec` and
`initVecV00`, and derives the algebraic criteria for `IsIntDiagWitness` on `wFull`.
-/

namespace Erdos68

/-- Uniqueness of solutions to `L * x = rhs` for a square lower-triangular matrix `L`
with non-zero diagonal entries. -/
theorem lower_triangular_sol_unique {n : ℕ}
    (L : Fin n → Fin n → ℝ)
    (hL_zero : ∀ (i j : Fin n), i < j → L i j = 0)
    (hL_diag : ∀ i : Fin n, L i i ≠ 0)
    (rhs : Fin n → ℝ) (x₁ x₂ : Fin n → ℝ)
    (hx₁ : ∀ i : Fin n, (∑ j : Fin n, L i j * x₁ j) = rhs i)
    (hx₂ : ∀ i : Fin n, (∑ j : Fin n, L i j * x₂ j) = rhs i) :
    x₁ = x₂ := by
  have h_diff : ∀ i : Fin n, (∑ j : Fin n, L i j * (x₁ j - x₂ j)) = 0 := by
    intro i
    have h_sub : (∑ j : Fin n, L i j * (x₁ j - x₂ j)) =
        (∑ j : Fin n, L i j * x₁ j) - (∑ j : Fin n, L i j * x₂ j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      ring
    rw [h_sub, hx₁ i, hx₂ i, sub_self]
  have h_zero := lower_triangular_eq_zero_of_mul_eq_zero L hL_zero hL_diag
    (fun j ↦ x₁ j - x₂ j) h_diff
  ext j
  linarith [h_zero j]

/-- Canonical Block-1 intermediate solution `x0Sol R hR p₀ q₀` from `exists_block1_pade_sol`. -/
noncomputable def x0Sol (R : ℕ) (hR : 4 ≤ R) (p₀ q₀ : ℝ) : Fin (4 * R - 1) → ℝ :=
  (exists_block1_pade_sol hR p₀ q₀).choose

lemma x0Sol_spec {R : ℕ} (hR : 4 ≤ R) (p₀ q₀ : ℝ) (i : Fin (4 * R - 1)) :
    (∑ k : Fin (4 * R - 1), M_low R i k * x0Sol R hR p₀ q₀ k) =
      -p₀ * rowCoeff R (i.1 + 2) (1, 0, 0) -
        q₀ * ∑ r ∈ Finset.Icc 2 R, rowCoeff R (i.1 + 2) (r, 0, 1) :=
  (exists_block1_pade_sol hR p₀ q₀).choose_spec.1 i

/-- Canonical Block-1 Padé solution `w0Vec R hR p₀ q₀` with `(1, 0, 0) ↦ p₀` and `A_val ↦ q₀`. -/
noncomputable def w0Vec (R : ℕ) (hR : 4 ≤ R) (p₀ q₀ : ℝ) (v : ℕ × ℕ × ℕ) : ℝ :=
  if v = (1, 0, 0) then p₀
  else if h : v.1 = 1 ∧ v.2.1 = 0 ∧ 1 ≤ v.2.2 ∧ v.2.2 ≤ 4 * R - 1 then
    x0Sol R hR p₀ q₀ ⟨v.2.2 - 1, by omega⟩
  else if v = (1, 0, 4 * R) then
    ((4 * R).factorial : ℝ) *
      (q₀ - p₀ - ∑ k : Fin (4 * R - 1), x0Sol R hR p₀ q₀ k / ((k.1 + 1).factorial : ℝ))
  else if 2 ≤ v.1 ∧ v.1 ≤ R ∧ v.2.1 = 0 ∧ v.2.2 = 1 then q₀
  else 0

lemma isPadeSol_w0Vec {R : ℕ} (hR : 4 ≤ R) (p₀ q₀ : ℝ) :
    IsPadeSol R (w0Vec R hR p₀ q₀) :=
  (exists_block1_pade_sol hR p₀ q₀).choose_spec.2.1

lemma w0Vec_100 {R : ℕ} (hR : 4 ≤ R) (p₀ q₀ : ℝ) :
    w0Vec R hR p₀ q₀ (1, 0, 0) = p₀ :=
  (exists_block1_pade_sol hR p₀ q₀).choose_spec.2.2.1

lemma A_val_w0Vec {R : ℕ} (hR : 4 ≤ R) (p₀ q₀ : ℝ) :
    A_val R 1 (w0Vec R hR p₀ q₀) = q₀ :=
  (exists_block1_pade_sol hR p₀ q₀).choose_spec.2.2.2

/-- Linearity of `x0Sol R hR p₀ q₀` in `(p₀, q₀)`. -/
lemma x0Sol_linear {R : ℕ} (hR : 4 ≤ R) (p₀ q₀ : ℝ) (k : Fin (4 * R - 1)) :
    x0Sol R hR p₀ q₀ k = p₀ * x0Sol R hR 1 0 k + q₀ * x0Sol R hR 0 1 k := by
  let rhs : Fin (4 * R - 1) → ℝ := fun i ↦
    -p₀ * rowCoeff R (i.1 + 2) (1, 0, 0) -
      q₀ * ∑ r ∈ Finset.Icc 2 R, rowCoeff R (i.1 + 2) (r, 0, 1)
  have h_lin : ∀ i : Fin (4 * R - 1),
      (∑ j : Fin (4 * R - 1), M_low R i j * (p₀ * x0Sol R hR 1 0 j + q₀ * x0Sol R hR 0 1 j)) =
        rhs i := by
    intro i
    have h_split : (∑ j : Fin (4 * R - 1),
        M_low R i j * (p₀ * x0Sol R hR 1 0 j + q₀ * x0Sol R hR 0 1 j)) =
        p₀ * (∑ j : Fin (4 * R - 1), M_low R i j * x0Sol R hR 1 0 j) +
          q₀ * (∑ j : Fin (4 * R - 1), M_low R i j * x0Sol R hR 0 1 j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      ring
    rw [h_split, x0Sol_spec hR 1 0 i, x0Sol_spec hR 0 1 i]
    dsimp [rhs]
    ring
  have h_eq := lower_triangular_sol_unique (M_low R) (M_low_zero_of_lt R) (M_low_diag_ne_zero R)
    rhs (x0Sol R hR p₀ q₀) (fun j ↦ p₀ * x0Sol R hR 1 0 j + q₀ * x0Sol R hR 0 1 j)
    (x0Sol_spec hR p₀ q₀) h_lin
  exact congrFun h_eq k

/-- Linearity of `w0Vec R hR p₀ q₀` in `(p₀, q₀)`:
`w0Vec R hR p₀ q₀ v = p₀ * w0Vec R hR 1 0 v + q₀ * w0Vec R hR 0 1 v`. -/
theorem w0Vec_linear {R : ℕ} (hR : 4 ≤ R) (p₀ q₀ : ℝ) (v : ℕ × ℕ × ℕ) :
    w0Vec R hR p₀ q₀ v = p₀ * w0Vec R hR 1 0 v + q₀ * w0Vec R hR 0 1 v := by
  unfold w0Vec
  split_ifs with h1 h2 h3 h4
  · ring
  · rw [x0Sol_linear hR p₀ q₀ ⟨v.2.2 - 1, by omega⟩]
  · have h_sum : (∑ k : Fin (4 * R - 1), x0Sol R hR p₀ q₀ k / ((k.1 + 1).factorial : ℝ)) =
        p₀ * (∑ k : Fin (4 * R - 1), x0Sol R hR 1 0 k / ((k.1 + 1).factorial : ℝ)) +
          q₀ * (∑ k : Fin (4 * R - 1), x0Sol R hR 0 1 k / ((k.1 + 1).factorial : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ ↦ ?_)
      rw [x0Sol_linear hR p₀ q₀ k]
      ring
    rw [h_sum]
    ring
  · ring
  · ring

/-- Canonical `M_sync R` coordinate vector `yV00 R hR m` for `m : Fin (5 * R - 4)`. -/
noncomputable def yV00 (R : ℕ) (hR : 4 ≤ R) (m : Fin (5 * R - 4)) : Fin (4 * R - 2) → ℝ :=
  (exists_sync_pade_sol hR (initVecV00 R m.1)
    (fun r _ ↦ A_val_initVecV00_eq_zero hR m.2)
    (rowSum_initVecV00_eq_zero_of_lt hR m.2 (by have := birthRowV00_ge_three R m.1; omega))).choose

lemma yV00_eq_spec {R : ℕ} (hR : 4 ≤ R) (m : Fin (5 * R - 4)) (i : Fin (4 * R - 2)) :
    (∑ k : Fin (4 * R - 2), M_sync R i k * yV00 R hR m k) =
      rowSum R (i.1 + 3) (initVecV00 R m.1) :=
  (exists_sync_pade_sol hR (initVecV00 R m.1)
    (fun r _ ↦ A_val_initVecV00_eq_zero hR m.2)
    (rowSum_initVecV00_eq_zero_of_lt hR m.2
      (by have := birthRowV00_ge_three R m.1; omega))).choose_spec.1 i

lemma yV00_zero_of_lt {R : ℕ} (hR : 4 ≤ R) (m : Fin (5 * R - 4)) (k : Fin (4 * R - 2))
    (hk : k.1 + 3 < birthRowV00 R m.1) :
    yV00 R hR m k = 0 := by
  have h_spec := (exists_sync_pade_sol hR (initVecV00 R m.1)
    (fun r _ ↦ A_val_initVecV00_eq_zero hR m.2)
    (rowSum_initVecV00_eq_zero_of_lt hR m.2
      (by have := birthRowV00_ge_three R m.1; omega))).choose_spec.2.1
  apply h_spec (birthRowV00 R m.1 - 3)
  · intro i hi
    exact rowSum_initVecV00_eq_zero_of_lt hR m.2 (by omega)
  · omega

/-- Canonical `m`-th basis vector `wV00 R hR m ∈ V_{00}` (`0 ≤ m < 5R - 4`). -/
noncomputable def wV00 (R : ℕ) (hR : 4 ≤ R) (m : Fin (5 * R - 4)) (v : ℕ × ℕ × ℕ) : ℝ :=
  initVecV00 R m.1 v - ∑ k : Fin (4 * R - 2), yV00 R hR m k * syncRowPivVec R (k.1 + 3) v

lemma isPadeSol_wV00 {R : ℕ} (hR : 4 ≤ R) (m : Fin (5 * R - 4)) :
    IsPadeSol R (wV00 R hR m) :=
  (exists_sync_pade_sol hR (initVecV00 R m.1)
    (fun r _ ↦ A_val_initVecV00_eq_zero hR m.2)
    (rowSum_initVecV00_eq_zero_of_lt hR m.2
      (by have := birthRowV00_ge_three R m.1; omega))).choose_spec.2.2.1

lemma A_val_wV00_eq_zero {R : ℕ} (hR : 4 ≤ R) (m : Fin (5 * R - 4)) {r : ℕ}
    (hr : r ∈ Finset.Icc 1 R) :
    A_val R r (wV00 R hR m) = 0 :=
  (exists_sync_pade_sol hR (initVecV00 R m.1)
    (fun r _ ↦ A_val_initVecV00_eq_zero hR m.2)
    (rowSum_initVecV00_eq_zero_of_lt hR m.2
      (by have := birthRowV00_ge_three R m.1; omega))).choose_spec.2.2.2 r hr

/-- Canonical full `(5R - 3)`-element Padé basis `wFull R hR slope` on `pivFull R`. -/
noncomputable def wFull (R : ℕ) (hR : 4 ≤ R) (slope : ℝ) (i : Fin (5 * R - 3)) :
    ℕ × ℕ × ℕ → ℝ :=
  if hi : i.1 = 0 then w0Vec R hR 1 slope else wV00 R hR ⟨i.1 - 1, by omega⟩

theorem wFull_props {R : ℕ} (hR : 4 ≤ R) (slope : ℝ) :
    (∀ k, IsPadeSol R (wFull R hR slope k)) ∧
    A_val R 1 (wFull R hR slope ⟨0, by omega⟩) = slope ∧
    (∀ i : Fin (5 * R - 3), 1 ≤ i.1 → A_val R 1 (wFull R hR slope i) = 0) ∧
    (∀ (k j : Fin (5 * R - 3)), j < k → wFull R hR slope k (pivFull R j) = 0) ∧
    (∀ k : Fin (5 * R - 3), wFull R hR slope k (pivFull R k) = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    unfold wFull
    split_ifs with hk
    · exact isPadeSol_w0Vec hR 1 slope
    · exact isPadeSol_wV00 hR ⟨k.1 - 1, by omega⟩
  · unfold wFull
    dsimp
    exact A_val_w0Vec hR 1 slope
  · intro i hi
    have hi0 : i.1 ≠ 0 := by omega
    unfold wFull
    rw [dif_neg hi0]
    exact A_val_wV00_eq_zero hR ⟨i.1 - 1, by omega⟩ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  · intro k j hjk
    have hk0 : k.1 ≠ 0 := by change j.1 < k.1 at hjk; omega
    unfold wFull pivFull
    rw [dif_neg hk0]
    split_ifs with hj0
    · exact w_V00_100_eq_zero hR (yV00 R hR ⟨k.1 - 1, by omega⟩)
    · have h_lt : j.1 - 1 < k.1 - 1 := by change j.1 < k.1 at hjk; omega
      unfold wV00
      rw [w_V00_pivV00_eq_initVecV00 hR (le_of_lt h_lt) (yV00 R hR ⟨k.1 - 1, by omega⟩)
        (yV00_zero_of_lt hR ⟨k.1 - 1, by omega⟩)]
      exact initVecV00_pivV00_zero_of_lt hR h_lt
  · intro k
    unfold wFull pivFull
    split_ifs with hk0
    · exact w0Vec_100 hR 1 slope
    · unfold wV00
      dsimp
      rw [w_V00_pivV00_eq_initVecV00 hR le_rfl (yV00 R hR ⟨k.1 - 1, by omega⟩)
        (yV00_zero_of_lt hR ⟨k.1 - 1, by omega⟩)]
      exact initVecV00_pivV00_diag hR

/-- Integer-valued standard basis indicator `stdBasisInt u v ∈ {0, 1}`. -/
def stdBasisInt (u v : ℕ × ℕ × ℕ) : ℤ :=
  if v = u then 1 else 0

lemma stdBasisInt_cast (u v : ℕ × ℕ × ℕ) :
    (stdBasisInt u v : ℝ) = stdBasis u v := by
  unfold stdBasisInt stdBasis
  split_ifs <;> simp

/-- Integer-valued sync-balanced pivot vector `syncRowPivVecInt R j`. -/
def syncRowPivVecInt (R j : ℕ) (v : ℕ × ℕ × ℕ) : ℤ :=
  if j ≤ 4 then
    stdBasisInt (rowPiv R j) v - 4 * stdBasisInt (2, 0, 2) v
  else if j ≤ 2 * R - 2 then
    stdBasisInt (rowPiv R j) v - stdBasisInt ((j + 1) / 2, 2, 1) v
  else
    stdBasisInt (rowPiv R j) v -
      (((6 / ((j + 1) / R - 1).factorial : ℕ) ^ R : ℕ) : ℤ) * stdBasisInt (R, 2, 3) v

lemma syncRowPivVecInt_cast (R j : ℕ) (v : ℕ × ℕ × ℕ) :
    (syncRowPivVecInt R j v : ℝ) = syncRowPivVec R j v := by
  unfold syncRowPivVecInt syncRowPivVec
  split_ifs
  · push_cast; simp [stdBasisInt_cast]
  · push_cast; simp [stdBasisInt_cast]
  · rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, stdBasisInt_cast, stdBasisInt_cast]

/-- Integer-valued initial vector `initVecV00Int R m` for `R ≥ 4`. -/
def initVecV00Int (R m : ℕ) (v : ℕ × ℕ × ℕ) : ℤ :=
  if m = 3 then
    stdBasisInt (2, 0, 2) v - (((R.factorial ^ 2) / 4 : ℕ) : ℤ) * stdBasisInt (2, 1, R) v
  else if 6 ≤ m ∧ m ≤ 3 * R - 6 ∧ m % 3 = 0 then
    let r₀ := m / 3 + 1
    stdBasisInt (r₀, 2, 1) v -
      ((((2 * R / r₀).factorial ^ r₀ : ℕ) : ℤ)) * stdBasisInt (r₀, r₀ - 1, (2 * R) / r₀) v
  else if m ≤ 3 * R - 6 then
    let t := m - m / 3 + 2
    stdBasisInt (1, 0, t) v - (t + 1 : ℤ) * stdBasisInt (1, 0, t + 1) v
  else
    let t := m + 4 - R
    stdBasisInt (1, 0, t) v - (t + 1 : ℤ) * stdBasisInt (1, 0, t + 1) v

lemma initVecV00Int_cast {R : ℕ} (hR : 4 ≤ R) (m : ℕ) (v : ℕ × ℕ × ℕ) :
    (initVecV00Int R m v : ℝ) = initVecV00 R m v := by
  unfold initVecV00Int initVecV00
  split_ifs with h1 h2 h3
  · have h_dvd2 : 2 ∣ R.factorial := Nat.dvd_factorial (by decide) (by omega)
    have h_dvd4 : 4 ∣ R.factorial ^ 2 := by
      change 2 ^ 2 ∣ R.factorial ^ 2
      exact pow_dvd_pow_of_dvd h_dvd2 2
    have h_mul : (R.factorial ^ 2 / 4) * 4 = R.factorial ^ 2 := Nat.div_mul_cancel h_dvd4
    have h_real : ((R.factorial ^ 2 / 4 : ℕ) : ℝ) = (R.factorial : ℝ) ^ 2 / 4 := by
      have h_cast : ((R.factorial ^ 2 / 4 : ℕ) : ℝ) * 4 = (R.factorial : ℝ) ^ 2 := by
        exact_mod_cast h_mul
      linarith
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, stdBasisInt_cast, stdBasisInt_cast, h_real]
  · dsimp; push_cast; simp [stdBasisInt_cast]
  · push_cast; simp [stdBasisInt_cast]
  · push_cast; simp [stdBasisInt_cast]

/-- Any upper-triangular integer combination `c` of `yV00 R hR` yielding an integer vector `z`
produces a valid `IsIntDiagWitness` for `wFull R hR slope` at index `m + 1`, for every `slope`. -/
theorem isIntDiagWitness_wFull_of_yV00_int {R : ℕ} (hR : 4 ≤ R) (slope : ℝ)
    (m : Fin (5 * R - 4)) (n : ℕ) (hn : 0 < n)
    (c : Fin (5 * R - 4) → ℤ)
    (hc_zero : ∀ j : Fin (5 * R - 4), j < m → c j = 0)
    (hc_diag : c m = (n : ℤ))
    (z : Fin (4 * R - 2) → ℤ)
    (hz : ∀ k : Fin (4 * R - 2),
      (∑ j : Fin (5 * R - 4), (c j : ℝ) * yV00 R hR j k) = (z k : ℝ)) :
    IsIntDiagWitness (wFull R hR slope) (pivFull R) ⟨m.1 + 1, by omega⟩ n := by
  refine ⟨hn, ?_⟩
  let g : ℕ × ℕ × ℕ → ℤ := fun v ↦
    (∑ j : Fin (5 * R - 4), c j * initVecV00Int R j.1 v) -
      ∑ k : Fin (4 * R - 2), z k * syncRowPivVecInt R (k.1 + 3) v
  have hg_real : ∀ v, (g v : ℝ) = ∑ j : Fin (5 * R - 4), (c j : ℝ) * wV00 R hR j v := by
    intro v
    dsimp [g, wV00]
    push_cast
    simp_rw [initVecV00Int_cast hR, syncRowPivVecInt_cast, ← hz, Finset.sum_mul,
      mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    ring
  use g
  have h_wFull_props := wFull_props hR slope
  rcases h_wFull_props with ⟨_, _, _, hw_zero_lt, hw_diag⟩
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun i ↦ if hi : i.1 = 0 then 0 else (c ⟨i.1 - 1, by omega⟩ : ℝ), fun v ↦ ?_⟩
    dsimp
    rw [hg_real v]
    have h_split0 : (Finset.univ : Finset (Fin (5 * R - 3))) =
        insert ⟨0, by omega⟩ (Finset.univ.filter (fun i : Fin (5 * R - 3) ↦ i.1 ≠ 0)) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      rcases eq_or_ne i.1 0 with h0 | hne
      · left; exact Fin.ext h0
      · right; exact hne
    rw [h_split0, Finset.sum_insert (by simp)]
    rw [if_pos rfl, zero_mul, zero_add]
    refine Finset.sum_bij (fun (j : Fin (5 * R - 4)) _ ↦ (⟨j.1 + 1, by omega⟩ : Fin (5 * R - 3)))
      ?_ ?_ ?_ ?_
    · intro j _; simp
    · intro j₁ _ j₂ _ h
      ext
      have : j₁.1 + 1 = j₂.1 + 1 := congrArg Fin.val h
      omega
    · intro i hi
      rw [Finset.mem_filter] at hi
      refine ⟨⟨i.1 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      ext; dsimp; have : i.1 ≠ 0 := hi.2; omega
    · intro j _
      unfold wFull
      dsimp
  · intro j hj
    have h_cast : ((g (pivFull R j) : ℤ) : ℝ) = 0 := by
      rw [hg_real (pivFull R j)]
      refine Finset.sum_eq_zero (fun k _ ↦ ?_)
      have h_w_eq : wV00 R hR k (pivFull R j) =
          wFull R hR slope ⟨k.1 + 1, by omega⟩ (pivFull R j) := by
        unfold wFull
        dsimp
      rw [h_w_eq]
      rcases lt_or_ge k.1 m.1 with h_lt | h_ge
      · have hkm : k < m := h_lt
        rw [hc_zero k hkm, Int.cast_zero, zero_mul]
      · have h_jk : j < (⟨k.1 + 1, by omega⟩ : Fin (5 * R - 3)) := by
          change j.1 < k.1 + 1
          change j.1 < m.1 + 1 at hj
          omega
        rw [hw_zero_lt ⟨k.1 + 1, by omega⟩ j h_jk, mul_zero]
    exact_mod_cast h_cast
  · have h_cast : ((g (pivFull R ⟨m.1 + 1, by omega⟩) : ℤ) : ℝ) = (n : ℝ) := by
      rw [hg_real (pivFull R ⟨m.1 + 1, by omega⟩)]
      rw [Finset.sum_eq_single m]
      · have h_w_eq : wV00 R hR m (pivFull R ⟨m.1 + 1, by omega⟩) =
            wFull R hR slope ⟨m.1 + 1, by omega⟩ (pivFull R ⟨m.1 + 1, by omega⟩) := by
          unfold wFull
          dsimp
        rw [h_w_eq, hw_diag ⟨m.1 + 1, by omega⟩, mul_one, hc_diag]
        simp
      · intro k _ hne
        rcases lt_trichotomy k.1 m.1 with h_lt | h_eq | h_gt
        · have hkm : k < m := h_lt
          rw [hc_zero k hkm, Int.cast_zero, zero_mul]
        · exact False.elim (hne (Fin.ext h_eq))
        · have h_w_eq : wV00 R hR k (pivFull R ⟨m.1 + 1, by omega⟩) =
              wFull R hR slope ⟨k.1 + 1, by omega⟩ (pivFull R ⟨m.1 + 1, by omega⟩) := by
            unfold wFull
            dsimp
          rw [h_w_eq, hw_zero_lt ⟨k.1 + 1, by omega⟩ ⟨m.1 + 1, by omega⟩
            (by change m.1 + 1 < k.1 + 1; omega), mul_zero]
      · simp
    exact_mod_cast h_cast

/-- Direct `M_sync` criterion for `IsIntDiagWitness` at index `m + 1`:
any upper-triangular integer vector `c` and integer vector `z` satisfying
`M_sync R * z = ∑ j, c j * rowSum (initVecV00 R j)` automatically yields `IsIntDiagWitness`. -/
theorem isIntDiagWitness_wFull_of_M_sync_eq {R : ℕ} (hR : 4 ≤ R) (slope : ℝ)
    (m : Fin (5 * R - 4)) (n : ℕ) (hn : 0 < n)
    (c : Fin (5 * R - 4) → ℤ)
    (hc_zero : ∀ j : Fin (5 * R - 4), j < m → c j = 0)
    (hc_diag : c m = (n : ℤ))
    (z : Fin (4 * R - 2) → ℤ)
    (hz_eq : ∀ i : Fin (4 * R - 2),
      (∑ k : Fin (4 * R - 2), M_sync R i k * (z k : ℝ)) =
        ∑ j : Fin (5 * R - 4), (c j : ℝ) * rowSum R (i.1 + 3) (initVecV00 R j.1)) :
    IsIntDiagWitness (wFull R hR slope) (pivFull R) ⟨m.1 + 1, by omega⟩ n := by
  apply isIntDiagWitness_wFull_of_yV00_int hR slope m n hn c hc_zero hc_diag z
  let rhs : Fin (4 * R - 2) → ℝ := fun i ↦
    ∑ j : Fin (5 * R - 4), (c j : ℝ) * rowSum R (i.1 + 3) (initVecV00 R j.1)
  have hy_comb : ∀ i : Fin (4 * R - 2),
      (∑ k : Fin (4 * R - 2),
        M_sync R i k * (∑ j : Fin (5 * R - 4), (c j : ℝ) * yV00 R hR j k)) = rhs i := by
    intro i
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    have h_pull : (∑ k : Fin (4 * R - 2), M_sync R i k * ((c j : ℝ) * yV00 R hR j k)) =
        (c j : ℝ) * ∑ k : Fin (4 * R - 2), M_sync R i k * yV00 R hR j k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ ↦ ?_)
      ring
    rw [h_pull, yV00_eq_spec hR j i]
  have h_uniq := lower_triangular_sol_unique (M_sync R) (M_sync_zero_of_lt hR)
    (M_sync_diag_ne_zero hR) rhs
    (fun k ↦ ∑ j : Fin (5 * R - 4), (c j : ℝ) * yV00 R hR j k)
    (fun k ↦ (z k : ℝ)) hy_comb hz_eq
  exact fun k ↦ congrFun h_uniq k

/-- Criterion for `IsIntDiagWitness` at index `0` (`pivFull R 0 = (1, 0, 0)`):
any integer vector `g` expressible as `n * w0Vec R hR 1 0 + q₀ * w0Vec R hR 0 1 + ∑ j, c j * wV00 R hR j`
automatically witnesses `IsIntDiagWitness (wFull R hR (q₀ / n)) (pivFull R) 0 n`. -/
theorem isIntDiagWitness_wFull_zero_of_linear {R : ℕ} (hR : 4 ≤ R)
    (n : ℕ) (hn : 0 < n) (q₀ : ℝ)
    (c : Fin (5 * R - 4) → ℝ)
    (g : ℕ × ℕ × ℕ → ℤ)
    (hg : ∀ v, (g v : ℝ) = (n : ℝ) * w0Vec R hR 1 0 v + q₀ * w0Vec R hR 0 1 v +
      ∑ j : Fin (5 * R - 4), c j * wV00 R hR j v) :
    IsIntDiagWitness (wFull R hR (q₀ / (n : ℝ))) (pivFull R) ⟨0, by omega⟩ n := by
  let slope : ℝ := q₀ / (n : ℝ)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_w0 : ∀ v, (n : ℝ) * w0Vec R hR 1 0 v + q₀ * w0Vec R hR 0 1 v =
      (n : ℝ) * w0Vec R hR 1 slope v := by
    intro v
    rw [w0Vec_linear hR 1 slope v]
    dsimp [slope]
    field_simp [hn_ne]
  have h_wFull_props := wFull_props hR slope
  rcases h_wFull_props with ⟨_, _, _, hw_zero_lt, hw_diag⟩
  refine ⟨hn, g, ?_, ?_, ?_⟩
  · refine ⟨fun i ↦ if hi : i.1 = 0 then (n : ℝ) else c ⟨i.1 - 1, by omega⟩, fun v ↦ ?_⟩
    dsimp
    rw [hg v, h_w0 v]
    have h_split0 : (Finset.univ : Finset (Fin (5 * R - 3))) =
        insert ⟨0, by omega⟩ (Finset.univ.filter (fun i : Fin (5 * R - 3) ↦ i.1 ≠ 0)) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      rcases eq_or_ne i.1 0 with h0 | hne
      · left; exact Fin.ext h0
      · right; exact hne
    rw [h_split0, Finset.sum_insert (by simp)]
    rw [if_pos rfl]
    have h0_eq : wFull R hR slope ⟨0, by omega⟩ v = w0Vec R hR 1 slope v := rfl
    rw [h0_eq]
    congr 1
    refine Finset.sum_bij (fun (j : Fin (5 * R - 4)) _ ↦ (⟨j.1 + 1, by omega⟩ : Fin (5 * R - 3)))
      ?_ ?_ ?_ ?_
    · intro j _; simp
    · intro j₁ _ j₂ _ h
      ext
      have : j₁.1 + 1 = j₂.1 + 1 := congrArg Fin.val h
      omega
    · intro i hi
      rw [Finset.mem_filter] at hi
      refine ⟨⟨i.1 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      ext; dsimp; have : i.1 ≠ 0 := hi.2; omega
    · intro j _
      unfold wFull
      dsimp
  · intro j hj
    change j.1 < 0 at hj
    omega
  · have h_cast : ((g (pivFull R ⟨0, by omega⟩) : ℤ) : ℝ) = (n : ℝ) := by
      rw [hg (pivFull R ⟨0, by omega⟩), h_w0 (pivFull R ⟨0, by omega⟩)]
      have h0_eq : w0Vec R hR 1 slope (pivFull R ⟨0, by omega⟩) =
          wFull R hR slope ⟨0, by omega⟩ (pivFull R ⟨0, by omega⟩) := rfl
      rw [h0_eq, hw_diag ⟨0, by omega⟩, mul_one]
      have h_sum0 : (∑ j : Fin (5 * R - 4), c j * wV00 R hR j (pivFull R ⟨0, by omega⟩)) = 0 := by
        refine Finset.sum_eq_zero (fun j _ ↦ ?_)
        have h_w_eq : wV00 R hR j (pivFull R ⟨0, by omega⟩) =
            wFull R hR slope ⟨j.1 + 1, by omega⟩ (pivFull R ⟨0, by omega⟩) := by
          unfold wFull
          dsimp
        rw [h_w_eq, hw_zero_lt ⟨j.1 + 1, by omega⟩ ⟨0, by omega⟩ (by change 0 < j.1 + 1; omega),
          mul_zero]
      rw [h_sum0, add_zero]
    exact_mod_cast h_cast



/-- Master Specialization of `exists_algebraic_pade_sol_of_witnesses_V00` to `wFull R hR slope`:
separates the `i = 0` (`w0Vec`) and `i = m + 1` (`wV00`) witness and norm conditions. -/
theorem exists_algebraic_pade_sol_of_wFull_witnesses {R : ℕ} (hR : 4 ≤ R)
    (slope : ℝ) (Δ₀ : ℕ) (Δ_v00 : Fin (5 * R - 4) → ℕ)
    (h_wit0 : IsIntDiagWitness (wFull R hR slope) (pivFull R) ⟨0, by omega⟩ Δ₀)
    (h_wit_v00 : ∀ m : Fin (5 * R - 4),
      IsIntDiagWitness (wFull R hR slope) (pivFull R) ⟨m.1 + 1, by omega⟩ (Δ_v00 m))
    (h_dom : (Δ₀ : ℝ) * (∑ v ∈ varsFinset R, |w0Vec R hR 1 slope v| * varTailBound R v) +
        (∑ m : Fin (5 * R - 4), ((Δ_v00 m : ℝ) / 2) *
          (∑ v ∈ varsFinset R, |wV00 R hR m v| * varTailBound R v)) <
      ((Δ₀ : ℝ) * slope) * (1 / ((720 : ℝ) ^ R * 719)))
    (h_up : (45 * (2 : ℝ) ^ (R - 1)) *
      (((Δ₀ : ℝ) * slope) * (3 / ((720 : ℝ) ^ R * 719))) ≤ (1 / 2 : ℝ) ^ R) :
    ∃ b : ℕ × ℕ × ℕ → ℤ,
      IsPadeSol R (fun v ↦ (b v : ℝ)) ∧
      (∑ v ∈ varsFinset R, |(b v : ℝ)| * varTailBound R v) <
        A_val R 1 (fun v ↦ (b v : ℝ)) * (1 / ((720 : ℝ) ^ R * 719)) ∧
      (45 * (2 : ℝ) ^ (R - 1)) *
        (A_val R 1 (fun v ↦ (b v : ℝ)) * (3 / ((720 : ℝ) ^ R * 719))) ≤ (1 / 2 : ℝ) ^ R := by
  let d := 5 * R - 3
  have hd : 1 ≤ d := by omega
  let Δ_nat : Fin d → ℕ := fun i ↦ if hi : i.1 = 0 then Δ₀ else Δ_v00 ⟨i.1 - 1, by omega⟩
  have h_props := wFull_props hR slope
  rcases h_props with ⟨hw_pade, hw_A, hw_zero, hw_zero_lt, hw_diag⟩
  have h_wit : ∀ i : Fin d, IsIntDiagWitness (wFull R hR slope) (pivFull R) i (Δ_nat i) := by
    intro i
    dsimp [Δ_nat]
    split_ifs with hi0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq]
      exact h_wit0
    · let m : Fin (5 * R - 4) := ⟨i.1 - 1, by omega⟩
      have hi_eq : i = ⟨m.1 + 1, by omega⟩ := by ext; dsimp [m]; omega
      change IsIntDiagWitness (wFull R hR slope) (pivFull R) i (Δ_v00 m)
      rw [hi_eq]
      exact h_wit_v00 m
  have h_sum_split : (∑ i : Fin d,
      (if i.1 = 0 then (Δ_nat i : ℝ) else (Δ_nat i : ℝ) / 2) *
        (∑ v ∈ varsFinset R, |wFull R hR slope i v| * varTailBound R v)) =
      (Δ₀ : ℝ) * (∑ v ∈ varsFinset R, |w0Vec R hR 1 slope v| * varTailBound R v) +
        (∑ m : Fin (5 * R - 4), ((Δ_v00 m : ℝ) / 2) *
          (∑ v ∈ varsFinset R, |wV00 R hR m v| * varTailBound R v)) := by
    have h_split0 : (Finset.univ : Finset (Fin d)) =
        insert ⟨0, by omega⟩ (Finset.univ.filter (fun i : Fin d ↦ i.1 ≠ 0)) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      rcases eq_or_ne i.1 0 with h0 | hne
      · left; exact Fin.ext h0
      · right; exact hne
    rw [h_split0, Finset.sum_insert (by simp)]
    have h0_eq : (if (⟨0, by omega⟩ : Fin d).1 = 0 then (Δ_nat ⟨0, by omega⟩ : ℝ)
        else (Δ_nat ⟨0, by omega⟩ : ℝ) / 2) *
        (∑ v ∈ varsFinset R, |wFull R hR slope ⟨0, by omega⟩ v| * varTailBound R v) =
        (Δ₀ : ℝ) * (∑ v ∈ varsFinset R, |w0Vec R hR 1 slope v| * varTailBound R v) := by
      dsimp [Δ_nat, wFull]
    rw [h0_eq]
    congr 1
    refine Finset.sum_bij (fun (i : Fin d) _ ↦ (⟨i.1 - 1, by
      dsimp [d] at i; omega⟩ : Fin (5 * R - 4))) ?_ ?_ ?_ ?_
    · intro i _; simp
    · intro i₁ hi₁ i₂ hi₂ h
      rw [Finset.mem_filter] at hi₁ hi₂
      ext
      have : i₁.1 - 1 = i₂.1 - 1 := congrArg Fin.val h
      omega
    · intro m _
      refine ⟨⟨m.1 + 1, by dsimp [d]; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      ext; dsimp
    · intro i hi
      rw [Finset.mem_filter] at hi
      have hi0 : i.1 ≠ 0 := hi.2
      dsimp [Δ_nat, wFull]
      rw [if_neg hi0, if_neg hi0, dif_neg hi0]
  have h_A0 : (Δ_nat ⟨0, hd⟩ : ℝ) * A_val R 1 (wFull R hR slope ⟨0, hd⟩) = (Δ₀ : ℝ) * slope := by
    dsimp [Δ_nat]
    rw [hw_A]
  apply exists_algebraic_pade_sol_of_witnesses_V00 R hd (pivFull R) (wFull R hR slope)
    hw_pade hw_zero hw_zero_lt hw_diag Δ_nat h_wit
  · rw [h_sum_split, h_A0]
    exact h_dom
  · rw [h_A0]
    exact h_up

/-- Shift identity for `w0Vec R hR 1 slope` around any reference slope `slope₀`:
`w0Vec R hR 1 slope v = w0Vec R hR 1 slope₀ v + (slope - slope₀) * w0Vec R hR 0 1 v`. -/
lemma w0Vec_shift {R : ℕ} (hR : 4 ≤ R) (slope slope₀ : ℝ) (v : ℕ × ℕ × ℕ) :
    w0Vec R hR 1 slope v =
      w0Vec R hR 1 slope₀ v + (slope - slope₀) * w0Vec R hR 0 1 v := by
  rw [w0Vec_linear hR 1 slope v, w0Vec_linear hR 1 slope₀ v]
  ring

/-- Triangle inequality for the `varTailBound` norm of `w0Vec R hR 1 slope` around `slope₀`. -/
theorem w0Vec_varTailBound_le_of_slope_shift {R : ℕ} (hR : 4 ≤ R) (slope slope₀ : ℝ) :
    (∑ v ∈ varsFinset R, |w0Vec R hR 1 slope v| * varTailBound R v) ≤
      (∑ v ∈ varsFinset R, |w0Vec R hR 1 slope₀ v| * varTailBound R v) +
        |slope - slope₀| * (∑ v ∈ varsFinset R, |w0Vec R hR 0 1 v| * varTailBound R v) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun v _ ↦ ?_)
  have h_vtb_nn : 0 ≤ varTailBound R v := by unfold varTailBound; positivity
  rw [w0Vec_shift hR slope slope₀ v]
  calc |w0Vec R hR 1 slope₀ v + (slope - slope₀) * w0Vec R hR 0 1 v| * varTailBound R v
    _ ≤ (|w0Vec R hR 1 slope₀ v| + |(slope - slope₀) * w0Vec R hR 0 1 v|) * varTailBound R v :=
      mul_le_mul_of_nonneg_right (abs_add_le _ _) h_vtb_nn
    _ = |w0Vec R hR 1 slope₀ v| * varTailBound R v +
        |slope - slope₀| * (|w0Vec R hR 0 1 v| * varTailBound R v) := by
      rw [abs_mul]; ring

/-- 1D Dirichlet Pigeonhole Principle:
For any `u : ℝ` and `M : ℕ` (`1 ≤ M`), there exist `c₀ : ℕ` and `c₁ : ℤ` such that
`1 ≤ c₀`, `c₀ ≤ M`, and `|(c₀ : ℝ) * u - (c₁ : ℝ)| ≤ 1 / (M : ℝ)`. -/
theorem dirichlet_1d_pigeonhole (u : ℝ) (M : ℕ) (hM : 1 ≤ M) :
    ∃ (c₀ : ℕ) (c₁ : ℤ),
      1 ≤ c₀ ∧ c₀ ≤ M ∧ |(c₀ : ℝ) * u - (c₁ : ℝ)| ≤ 1 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  let f : Fin (M + 1) → ℤ := fun k ↦ ⌊Int.fract ((k.1 : ℝ) * u) * (M : ℝ)⌋
  have hf_maps : ∀ k ∈ (Finset.univ : Finset (Fin (M + 1))),
      f k ∈ Finset.Ico (0 : ℤ) (M : ℤ) := by
    intro k _
    rw [Finset.mem_Ico]
    constructor
    · exact Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg _) (le_of_lt hM_pos))
    · rw [Int.floor_lt]
      calc Int.fract ((k.1 : ℝ) * u) * (M : ℝ)
        _ < 1 * (M : ℝ) := mul_lt_mul_of_pos_right (Int.fract_lt_one _) hM_pos
        _ = ((M : ℤ) : ℝ) := by simp
  have h_card : (Finset.Ico (0 : ℤ) (M : ℤ)).card < (Finset.univ : Finset (Fin (M + 1))).card := by
    simp
  obtain ⟨k₁, _, k₂, _, hne, h_eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to h_card hf_maps
  have h_diff_le : |Int.fract ((k₁.1 : ℝ) * u) - Int.fract ((k₂.1 : ℝ) * u)| ≤ 1 / (M : ℝ) := by
    have h1_lb := Int.floor_le (Int.fract ((k₁.1 : ℝ) * u) * (M : ℝ))
    have h1_ub := Int.lt_floor_add_one (Int.fract ((k₁.1 : ℝ) * u) * (M : ℝ))
    have h2_lb := Int.floor_le (Int.fract ((k₂.1 : ℝ) * u) * (M : ℝ))
    have h2_ub := Int.lt_floor_add_one (Int.fract ((k₂.1 : ℝ) * u) * (M : ℝ))
    change (f k₁ : ℝ) ≤ _ at h1_lb
    change _ < (f k₁ : ℝ) + 1 at h1_ub
    change (f k₂ : ℝ) ≤ _ at h2_lb
    change _ < (f k₂ : ℝ) + 1 at h2_ub
    rw [h_eq] at h1_lb h1_ub
    have h_abs_mul : |Int.fract ((k₁.1 : ℝ) * u) - Int.fract ((k₂.1 : ℝ) * u)| * (M : ℝ) ≤ 1 := by
      have h_in : |Int.fract ((k₁.1 : ℝ) * u) * (M : ℝ) - Int.fract ((k₂.1 : ℝ) * u) * (M : ℝ)| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      rwa [← sub_mul, abs_mul, abs_of_pos hM_pos] at h_in
    exact (le_div_iff₀ hM_pos).mpr h_abs_mul
  rcases lt_trichotomy k₁.1 k₂.1 with h_lt | h_val_eq | h_gt
  · refine ⟨k₂.1 - k₁.1, ⌊(k₂.1 : ℝ) * u⌋ - ⌊(k₁.1 : ℝ) * u⌋, by omega, by omega, ?_⟩
    have h_cast : ((k₂.1 - k₁.1 : ℕ) : ℝ) * u -
        ((⌊(k₂.1 : ℝ) * u⌋ - ⌊(k₁.1 : ℝ) * u⌋ : ℤ) : ℝ) =
        Int.fract ((k₂.1 : ℝ) * u) - Int.fract ((k₁.1 : ℝ) * u) := by
      rw [Nat.cast_sub (le_of_lt h_lt), Int.cast_sub]
      unfold Int.fract
      ring
    rw [h_cast, abs_sub_comm]
    exact h_diff_le
  · exact False.elim (hne (Fin.ext h_val_eq))
  · refine ⟨k₁.1 - k₂.1, ⌊(k₁.1 : ℝ) * u⌋ - ⌊(k₂.1 : ℝ) * u⌋, by omega, by omega, ?_⟩
    have h_cast : ((k₁.1 - k₂.1 : ℕ) : ℝ) * u -
        ((⌊(k₁.1 : ℝ) * u⌋ - ⌊(k₂.1 : ℝ) * u⌋ : ℤ) : ℝ) =
        Int.fract ((k₁.1 : ℝ) * u) - Int.fract ((k₂.1 : ℝ) * u) := by
      rw [Nat.cast_sub (le_of_lt h_gt), Int.cast_sub]
      unfold Int.fract
      ring
    rw [h_cast]
    exact h_diff_le

/-- Master Dirichlet-to-Padé Reduction Theorem:
Combines `dirichlet_1d_pigeonhole`, `isIntDiagWitness_wFull_zero_of_linear`,
`w0Vec_varTailBound_le_of_slope_shift`, and `exists_algebraic_pade_sol_of_wFull_witnesses`.
Reduces the existence of an integer Padé solution `b` to:
1. Integer witnesses `g_P` (for `D_P * w0Vec R hR 1 0`) and `g_Q` (for `D_Q * w0Vec R hR 0 1`) modulo `V_{00}`,
2. Slope-independent witnesses `Δ_v00 m` for `wV00 R hR m`, and
3. Norm bounds at a single reference `slope₀ : ℝ` with Dirichlet parameter `M ≥ 1`. -/
theorem exists_algebraic_pade_sol_of_dirichlet_witnesses {R : ℕ} (hR : 4 ≤ R)
    (D_P D_Q M : ℕ) (hDP : 1 ≤ D_P) (hDQ : 1 ≤ D_Q) (hM : 1 ≤ M)
    (c_P c_Q : Fin (5 * R - 4) → ℝ)
    (g_P g_Q : ℕ × ℕ × ℕ → ℤ)
    (hg_P : ∀ v, (g_P v : ℝ) = (D_P : ℝ) * w0Vec R hR 1 0 v +
      ∑ j : Fin (5 * R - 4), c_P j * wV00 R hR j v)
    (hg_Q : ∀ v, (g_Q v : ℝ) = (D_Q : ℝ) * w0Vec R hR 0 1 v +
      ∑ j : Fin (5 * R - 4), c_Q j * wV00 R hR j v)
    (Δ_v00 : Fin (5 * R - 4) → ℕ)
    (h_wit_v00 : ∀ (slope : ℝ) (m : Fin (5 * R - 4)),
      IsIntDiagWitness (wFull R hR slope) (pivFull R) ⟨m.1 + 1, by omega⟩ (Δ_v00 m))
    (slope₀ : ℝ)
    (h_dom_dir :
      (M : ℝ) * (D_P : ℝ) * (∑ v ∈ varsFinset R, |w0Vec R hR 1 slope₀ v| * varTailBound R v) +
        ((D_Q : ℝ) / (M : ℝ)) * (∑ v ∈ varsFinset R, |w0Vec R hR 0 1 v| * varTailBound R v) +
        (∑ m : Fin (5 * R - 4), ((Δ_v00 m : ℝ) / 2) *
          (∑ v ∈ varsFinset R, |wV00 R hR m v| * varTailBound R v)) <
      ((D_P : ℝ) * slope₀ - (D_Q : ℝ) / (M : ℝ)) * (1 / ((720 : ℝ) ^ R * 719)))
    (h_up_dir : (45 * (2 : ℝ) ^ (R - 1)) *
      ((((M : ℝ) * (D_P : ℝ) * slope₀ + (D_Q : ℝ) / (M : ℝ))) *
        (3 / ((720 : ℝ) ^ R * 719))) ≤ (1 / 2 : ℝ) ^ R) :
    ∃ b : ℕ × ℕ × ℕ → ℤ,
      IsPadeSol R (fun v ↦ (b v : ℝ)) ∧
      (∑ v ∈ varsFinset R, |(b v : ℝ)| * varTailBound R v) <
        A_val R 1 (fun v ↦ (b v : ℝ)) * (1 / ((720 : ℝ) ^ R * 719)) ∧
      (45 * (2 : ℝ) ^ (R - 1)) *
        (A_val R 1 (fun v ↦ (b v : ℝ)) * (3 / ((720 : ℝ) ^ R * 719))) ≤ (1 / 2 : ℝ) ^ R := by
  have hDQ_pos : (0 : ℝ) < (D_Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDP_pos : (0 : ℝ) < (D_P : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨c₀, c₁, hc₀_ge, hc₀_le, h_approx⟩ :=
    dirichlet_1d_pigeonhole ((D_P : ℝ) * slope₀ / (D_Q : ℝ)) M hM
  let Δ₀ : ℕ := c₀ * D_P
  have hΔ₀_pos : 0 < Δ₀ := Nat.mul_pos (by omega) (by omega)
  have hΔ₀_real_pos : (0 : ℝ) < (Δ₀ : ℝ) := Nat.cast_pos.mpr hΔ₀_pos
  let q₀ : ℝ := (c₁ : ℝ) * (D_Q : ℝ)
  let slope : ℝ := q₀ / (Δ₀ : ℝ)
  have h_wit0 : IsIntDiagWitness (wFull R hR slope) (pivFull R) ⟨0, by omega⟩ Δ₀ := by
    apply isIntDiagWitness_wFull_zero_of_linear hR Δ₀ hΔ₀_pos q₀
      (fun j ↦ (c₀ : ℝ) * c_P j + (c₁ : ℝ) * c_Q j)
      (fun v ↦ (c₀ : ℤ) * g_P v + c₁ * g_Q v)
    intro v
    push_cast
    rw [hg_P v, hg_Q v]
    dsimp [Δ₀, q₀]
    push_cast
    have h_sum_lin : (∑ j : Fin (5 * R - 4), ((c₀ : ℝ) * c_P j + (c₁ : ℝ) * c_Q j) * wV00 R hR j v) =
        (c₀ : ℝ) * (∑ j : Fin (5 * R - 4), c_P j * wV00 R hR j v) +
          (c₁ : ℝ) * (∑ j : Fin (5 * R - 4), c_Q j * wV00 R hR j v) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      ring
    rw [h_sum_lin]
    ring
  have h_Δ₀_slope : (Δ₀ : ℝ) * slope = q₀ := by
    dsimp [slope]
    exact mul_div_cancel₀ q₀ (ne_of_gt hΔ₀_real_pos)
  have h_diff_le : |(Δ₀ : ℝ) * slope - (Δ₀ : ℝ) * slope₀| ≤ (D_Q : ℝ) / (M : ℝ) := by
    have h_mul := mul_le_mul_of_nonneg_right h_approx (le_of_lt hDQ_pos)
    have h_lhs : |(c₀ : ℝ) * ((D_P : ℝ) * slope₀ / (D_Q : ℝ)) - (c₁ : ℝ)| * (D_Q : ℝ) =
        |(Δ₀ : ℝ) * slope - (Δ₀ : ℝ) * slope₀| := by
      have h_in : ((c₀ : ℝ) * ((D_P : ℝ) * slope₀ / (D_Q : ℝ)) - (c₁ : ℝ)) * (D_Q : ℝ) =
          (Δ₀ : ℝ) * slope₀ - (Δ₀ : ℝ) * slope := by
        rw [h_Δ₀_slope]
        dsimp [Δ₀, q₀]
        push_cast
        field_simp [ne_of_gt hDQ_pos]
      symm
      rw [abs_sub_comm, ← h_in, abs_mul, abs_of_pos hDQ_pos]
    have h_rhs : 1 / (M : ℝ) * (D_Q : ℝ) = (D_Q : ℝ) / (M : ℝ) := by ring
    linarith
  have h_Δ₀_diff : (Δ₀ : ℝ) * |slope - slope₀| ≤ (D_Q : ℝ) / (M : ℝ) := by
    have h_eq : (Δ₀ : ℝ) * |slope - slope₀| = |(Δ₀ : ℝ) * slope - (Δ₀ : ℝ) * slope₀| := by
      rw [← mul_sub, abs_mul, abs_of_pos hΔ₀_real_pos]
    linarith
  have h_vtb1_nn : 0 ≤ ∑ v ∈ varsFinset R, |w0Vec R hR 1 slope₀ v| * varTailBound R v :=
    Finset.sum_nonneg (fun v _ ↦ by unfold varTailBound; positivity)
  have h_vtb0_nn : 0 ≤ ∑ v ∈ varsFinset R, |w0Vec R hR 0 1 v| * varTailBound R v :=
    Finset.sum_nonneg (fun v _ ↦ by unfold varTailBound; positivity)
  have h_vtb_v00_nn : 0 ≤ ∑ m : Fin (5 * R - 4), ((Δ_v00 m : ℝ) / 2) *
      (∑ v ∈ varsFinset R, |wV00 R hR m v| * varTailBound R v) := by
    refine Finset.sum_nonneg (fun m _ ↦ mul_nonneg (by positivity) ?_)
    exact Finset.sum_nonneg (fun v _ ↦ by unfold varTailBound; positivity)
  have h_slope0_pos : 0 < (D_P : ℝ) * slope₀ := by
    have h_lhs_nn : 0 ≤ (M : ℝ) * (D_P : ℝ) *
        (∑ v ∈ varsFinset R, |w0Vec R hR 1 slope₀ v| * varTailBound R v) +
        ((D_Q : ℝ) / (M : ℝ)) * (∑ v ∈ varsFinset R, |w0Vec R hR 0 1 v| * varTailBound R v) +
        (∑ m : Fin (5 * R - 4), ((Δ_v00 m : ℝ) / 2) *
          (∑ v ∈ varsFinset R, |wV00 R hR m v| * varTailBound R v)) := by positivity
    have h_rhs_pos : 0 < ((D_P : ℝ) * slope₀ - (D_Q : ℝ) / (M : ℝ)) *
        (1 / ((720 : ℝ) ^ R * 719)) := lt_of_le_of_lt h_lhs_nn h_dom_dir
    have h_sub_pos : 0 < (D_P : ℝ) * slope₀ - (D_Q : ℝ) / (M : ℝ) :=
      (mul_pos_iff_of_pos_right (by positivity)).mp h_rhs_pos
    have h_quot_pos : 0 < (D_Q : ℝ) / (M : ℝ) := by positivity
    linarith
  have hc0_ge_one : (1 : ℝ) ≤ (c₀ : ℝ) := by exact_mod_cast hc₀_ge
  have hc0_le_M : (c₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hc₀_le
  have h_Δ₀_le : (Δ₀ : ℝ) ≤ (M : ℝ) * (D_P : ℝ) := by
    dsimp [Δ₀]; push_cast; exact mul_le_mul_of_nonneg_right hc0_le_M (by positivity)
  have h_Δ₀_ge : (D_P : ℝ) ≤ (Δ₀ : ℝ) := by
    dsimp [Δ₀]; push_cast
    calc (D_P : ℝ) = 1 * (D_P : ℝ) := by ring
      _ ≤ (c₀ : ℝ) * (D_P : ℝ) := mul_le_mul_of_nonneg_right hc0_ge_one (by positivity)
  have h_abs_bounds := abs_le.mp h_diff_le
  have h_slope_lb : (D_P : ℝ) * slope₀ - (D_Q : ℝ) / (M : ℝ) ≤ (Δ₀ : ℝ) * slope := by
    have h1 : (D_P : ℝ) * slope₀ ≤ (Δ₀ : ℝ) * slope₀ := by
      have h_s0 : 0 < slope₀ := (mul_pos_iff_of_pos_left hDP_pos).mp h_slope0_pos
      exact mul_le_mul_of_nonneg_right h_Δ₀_ge (le_of_lt h_s0)
    linarith
  have h_slope_ub : (Δ₀ : ℝ) * slope ≤ (M : ℝ) * (D_P : ℝ) * slope₀ + (D_Q : ℝ) / (M : ℝ) := by
    have h1 : (Δ₀ : ℝ) * slope₀ ≤ (M : ℝ) * (D_P : ℝ) * slope₀ := by
      have h_s0 : 0 < slope₀ := (mul_pos_iff_of_pos_left hDP_pos).mp h_slope0_pos
      exact mul_le_mul_of_nonneg_right h_Δ₀_le (le_of_lt h_s0)
    linarith
  apply exists_algebraic_pade_sol_of_wFull_witnesses hR slope Δ₀ Δ_v00 h_wit0 (h_wit_v00 slope)
  · have h_shift := mul_le_mul_of_nonneg_left
      (w0Vec_varTailBound_le_of_slope_shift hR slope slope₀) (le_of_lt hΔ₀_real_pos)
    have h_term1 : (Δ₀ : ℝ) * (∑ v ∈ varsFinset R, |w0Vec R hR 1 slope₀ v| * varTailBound R v) ≤
        (M : ℝ) * (D_P : ℝ) * (∑ v ∈ varsFinset R, |w0Vec R hR 1 slope₀ v| * varTailBound R v) :=
      mul_le_mul_of_nonneg_right h_Δ₀_le h_vtb1_nn
    have h_term2 : (Δ₀ : ℝ) * (|slope - slope₀| *
        (∑ v ∈ varsFinset R, |w0Vec R hR 0 1 v| * varTailBound R v)) ≤
        ((D_Q : ℝ) / (M : ℝ)) * (∑ v ∈ varsFinset R, |w0Vec R hR 0 1 v| * varTailBound R v) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h_Δ₀_diff h_vtb0_nn
    have h_rhs_le : ((D_P : ℝ) * slope₀ - (D_Q : ℝ) / (M : ℝ)) * (1 / ((720 : ℝ) ^ R * 719)) ≤
        ((Δ₀ : ℝ) * slope) * (1 / ((720 : ℝ) ^ R * 719)) :=
      mul_le_mul_of_nonneg_right h_slope_lb (by positivity)
    linarith
  · calc (45 * (2 : ℝ) ^ (R - 1)) * (((Δ₀ : ℝ) * slope) * (3 / ((720 : ℝ) ^ R * 719)))
      _ ≤ (45 * (2 : ℝ) ^ (R - 1)) *
          ((((M : ℝ) * (D_P : ℝ) * slope₀ + (D_Q : ℝ) / (M : ℝ))) *
            (3 / ((720 : ℝ) ^ R * 719))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right h_slope_ub (by positivity)
      _ ≤ (1 / 2 : ℝ) ^ R := h_up_dir

/-- The `k = 0` term of `varTail R v` gives the lower bound `varTailBound R v / 2 ≤ varTail R v`. -/
lemma half_varTailBound_le_varTail (R : ℕ) (v : ℕ × ℕ × ℕ) (hr : 1 ≤ v.1) :
    varTailBound R v / 2 ≤ varTail R v := by
  unfold varTail
  have h_summable : Summable (fun k : ℕ ↦ padeTerm v (k + cutoffK R v)) :=
    (summable_nat_add_iff (cutoffK R v)).mpr (summable_padeTerm v hr)
  have h0 : padeTerm v (0 + cutoffK R v) ≤ ∑' k : ℕ, padeTerm v (k + cutoffK R v) :=
    h_summable.le_tsum 0 (fun k _ ↦ by unfold padeTerm; positivity)
  have h_eq : varTailBound R v / 2 = padeTerm v (0 + cutoffK R v) := by
    unfold varTailBound padeTerm
    rw [zero_add]
    ring
  linarith

/-- For any `w ∈ V_{00}` (`IsPadeSol R w`, `A_val R 1 w = 0`, `w (1, 0, 0) = 0`) and any variable
`v₀ ∈ varsFinset R` (such as `(R, 2, 3)` or `(1, 0, 4 * R)`), the `varTailBound` contribution at `v₀`
is bounded by twice the sum over `(varsFinset R).erase v₀`, so the full `varTailBound` norm is at
most `3` times the sum over `(varsFinset R).erase v₀`. -/
theorem varTailBound_sum_le_three_mul_erase_of_V00 {R : ℕ} (hR : 1 ≤ R)
    {w : ℕ × ℕ × ℕ → ℝ} (hw : IsPadeSol R w)
    (hA : A_val R 1 w = 0) (hw0 : w (1, 0, 0) = 0)
    {v₀ : ℕ × ℕ × ℕ} (hv₀ : v₀ ∈ varsFinset R) :
    (∑ v ∈ varsFinset R, |w v| * varTailBound R v) ≤
      3 * ∑ v ∈ (varsFinset R).erase v₀, |w v| * varTailBound R v := by
  have h_id := universal_sum_identity_S_le hR hw
  rw [hA, hw0, zero_mul, zero_div, sub_self] at h_id
  have h_split := Finset.add_sum_erase (varsFinset R) (fun v ↦ w v * varTail R v) hv₀
  rw [← h_id] at h_split
  have h_neg : w v₀ * varTail R v₀ = -(∑ v ∈ (varsFinset R).erase v₀, w v * varTail R v) := by
    linarith
  have hv₀_r : 1 ≤ v₀.1 := (mem_varsFinset.mp hv₀).1
  have h_vt_nn : 0 ≤ varTail R v₀ := varTail_nonneg R v₀
  have h_abs_v₀ : |w v₀| * varTail R v₀ ≤
      ∑ v ∈ (varsFinset R).erase v₀, |w v| * varTailBound R v := by
    calc |w v₀| * varTail R v₀
      _ = |w v₀ * varTail R v₀| := by rw [abs_mul, abs_of_nonneg h_vt_nn]
      _ = |-(∑ v ∈ (varsFinset R).erase v₀, w v * varTail R v)| := by rw [h_neg]
      _ = |∑ v ∈ (varsFinset R).erase v₀, w v * varTail R v| := abs_neg _
      _ ≤ ∑ v ∈ (varsFinset R).erase v₀, |w v * varTail R v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ (varsFinset R).erase v₀, |w v| * varTailBound R v := by
        refine Finset.sum_le_sum (fun v hv ↦ ?_)
        have hv_mem : v ∈ varsFinset R := Finset.mem_of_mem_erase hv
        rw [abs_mul, abs_of_nonneg (varTail_nonneg R v)]
        exact mul_le_mul_of_nonneg_left (varTail_le R v (mem_varsFinset.mp hv_mem).1) (abs_nonneg _)
  have h_vtb_v₀ : |w v₀| * varTailBound R v₀ ≤ 2 * (|w v₀| * varTail R v₀) := by
    have h_half := mul_le_mul_of_nonneg_left (half_varTailBound_le_varTail R v₀ hv₀_r) (abs_nonneg (w v₀))
    linarith
  have h_split_vtb := (Finset.add_sum_erase (varsFinset R) (fun v ↦ |w v| * varTailBound R v) hv₀).symm
  linarith

/-- General `varTailBound` elimination of `v₀ ∈ varsFinset R` for any Padé solution `w`:
`∑ v, |w v| * varTailBound R v ≤ 2 * |A_val R 1 w * S_le R - w (1, 0, 0) / 720| + 3 * ∑_{v ≠ v₀} |w v| * varTailBound R v`. -/
theorem varTailBound_sum_le_of_isPadeSol {R : ℕ} (hR : 1 ≤ R)
    {w : ℕ × ℕ × ℕ → ℝ} (hw : IsPadeSol R w)
    {v₀ : ℕ × ℕ × ℕ} (hv₀ : v₀ ∈ varsFinset R) :
    (∑ v ∈ varsFinset R, |w v| * varTailBound R v) ≤
      2 * |A_val R 1 w * S_le R - w (1, 0, 0) / 720| +
        3 * ∑ v ∈ (varsFinset R).erase v₀, |w v| * varTailBound R v := by
  have h_id := universal_sum_identity_S_le hR hw
  have h_split := Finset.add_sum_erase (varsFinset R) (fun v ↦ w v * varTail R v) hv₀
  rw [← h_id] at h_split
  have h_eq_v₀ : w v₀ * varTail R v₀ =
      (A_val R 1 w * S_le R - w (1, 0, 0) / 720) -
        ∑ v ∈ (varsFinset R).erase v₀, w v * varTail R v := by
    linarith
  have hv₀_r : 1 ≤ v₀.1 := (mem_varsFinset.mp hv₀).1
  have h_vt_nn : 0 ≤ varTail R v₀ := varTail_nonneg R v₀
  have h_rem_le : |∑ v ∈ (varsFinset R).erase v₀, w v * varTail R v| ≤
      ∑ v ∈ (varsFinset R).erase v₀, |w v| * varTailBound R v := by
    calc |∑ v ∈ (varsFinset R).erase v₀, w v * varTail R v|
      _ ≤ ∑ v ∈ (varsFinset R).erase v₀, |w v * varTail R v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ (varsFinset R).erase v₀, |w v| * varTailBound R v := by
        refine Finset.sum_le_sum (fun v hv ↦ ?_)
        have hv_mem : v ∈ varsFinset R := Finset.mem_of_mem_erase hv
        rw [abs_mul, abs_of_nonneg (varTail_nonneg R v)]
        exact mul_le_mul_of_nonneg_left (varTail_le R v (mem_varsFinset.mp hv_mem).1) (abs_nonneg _)
  have h_abs_v₀ : |w v₀| * varTail R v₀ ≤
      |A_val R 1 w * S_le R - w (1, 0, 0) / 720| +
        ∑ v ∈ (varsFinset R).erase v₀, |w v| * varTailBound R v := by
    have h_tri := abs_sub (A_val R 1 w * S_le R - w (1, 0, 0) / 720)
      (∑ v ∈ (varsFinset R).erase v₀, w v * varTail R v)
    rw [← h_eq_v₀, abs_mul, abs_of_nonneg h_vt_nn] at h_tri
    linarith
  have h_vtb_v₀ : |w v₀| * varTailBound R v₀ ≤ 2 * (|w v₀| * varTail R v₀) := by
    have h_half := mul_le_mul_of_nonneg_left (half_varTailBound_le_varTail R v₀ hv₀_r) (abs_nonneg (w v₀))
    linarith
  have h_split_vtb := (Finset.add_sum_erase (varsFinset R) (fun v ↦ |w v| * varTailBound R v) hv₀).symm
  linarith

/-- Two-sided bounds on `S_le R` for `R ≥ 1`: `718 / (720 * 719) ≤ S_le R ≤ 2 / 719`. -/
theorem S_le_bounds {R : ℕ} (hR : 1 ≤ R) :
    (718 / (720 * 719) : ℝ) ≤ S_le R ∧ S_le R ≤ (2 / 719 : ℝ) := by
  have h0_eq : S_tail = tail_gt 0 := by
    rw [S_tail_eq_S_le_add_tail_gt 0]
    unfold S_le
    simp
  have h_Stail_lb : (1 / 719 : ℝ) ≤ S_tail := by
    rw [h0_eq]
    simpa using tail_gt_ge 0
  have h_Stail_ub : S_tail ≤ (2 / 719 : ℝ) := by
    rw [h0_eq]
    simpa using tail_gt_le 0
  have hR_eq := S_tail_eq_S_le_add_tail_gt R
  have h_tail_pos : (0 : ℝ) ≤ tail_gt R := le_trans (by positivity) (tail_gt_ge R)
  have h_pow_ge : (720 : ℝ) ^ 1 ≤ (720 : ℝ) ^ R := pow_le_pow_right₀ (by norm_num) hR
  have h_tail_ub : tail_gt R ≤ 2 / ((720 : ℝ) * 719) := by
    calc tail_gt R ≤ 2 / ((720 : ℝ) ^ R * 719) := tail_gt_le R
      _ ≤ 2 / ((720 : ℝ) ^ 1 * 719) := by
        refine div_le_div_of_nonneg_left (by norm_num) (by norm_num) ?_
        exact mul_le_mul_of_nonneg_right h_pow_ge (by norm_num)
      _ = 2 / ((720 : ℝ) * 719) := by ring
  constructor <;> linarith

/-- Canonical reference slope `slope0 R = 1 / (720 * S_le R)` where `A_val R 1 * S_le R = 1 / 720`. -/
noncomputable def slope0 (R : ℕ) : ℝ :=
  1 / (720 * S_le R)

/-- Two-sided rational bounds on `slope0 R` for `R ≥ 1`: `719 / 1440 ≤ slope0 R ≤ 719 / 718`. -/
theorem slope0_bounds {R : ℕ} (hR : 1 ≤ R) :
    (719 / 1440 : ℝ) ≤ slope0 R ∧ slope0 R ≤ (719 / 718 : ℝ) := by
  obtain ⟨h_lb, h_ub⟩ := S_le_bounds hR
  have h_pos : (0 : ℝ) < S_le R := lt_of_lt_of_le (by norm_num) h_lb
  unfold slope0
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [div_le_iff₀ (by positivity)]
    linarith

/-- Elimination of the top Block-1 coordinate `(1, 0, 4 * R)` in `w0Vec R hR 1 (slope0 R)`. -/
theorem w0Vec_slope0_varTailBound_le {R : ℕ} (hR : 4 ≤ R) :
    (∑ v ∈ varsFinset R, |w0Vec R hR 1 (slope0 R) v| * varTailBound R v) ≤
      3 * ∑ v ∈ (varsFinset R).erase (1, 0, 4 * R),
        |w0Vec R hR 1 (slope0 R) v| * varTailBound R v := by
  have hR1 : 1 ≤ R := by omega
  have h_mem : (1, 0, 4 * R) ∈ varsFinset R := mem_varsFinset_10t hR1 le_rfl
  have h_bound := varTailBound_sum_le_of_isPadeSol hR1 (isPadeSol_w0Vec hR 1 (slope0 R)) h_mem
  rw [A_val_w0Vec hR 1 (slope0 R), w0Vec_100 hR 1 (slope0 R)] at h_bound
  have h_Sle_pos : (0 : ℝ) < S_le R := lt_of_lt_of_le (by norm_num) (S_le_bounds hR1).1
  have h_cancel : slope0 R * S_le R - 1 / 720 = 0 := by
    unfold slope0
    field_simp [ne_of_gt h_Sle_pos]
    ring
  rw [h_cancel, abs_zero, mul_zero, zero_add] at h_bound
  exact h_bound

/-- Elimination of the top Block-1 coordinate `(1, 0, 4 * R)` in `w0Vec R hR 0 1`. -/
theorem w0Vec_01_varTailBound_le {R : ℕ} (hR : 4 ≤ R) :
    (∑ v ∈ varsFinset R, |w0Vec R hR 0 1 v| * varTailBound R v) ≤
      (4 / 719 : ℝ) + 3 * ∑ v ∈ (varsFinset R).erase (1, 0, 4 * R),
        |w0Vec R hR 0 1 v| * varTailBound R v := by
  have hR1 : 1 ≤ R := by omega
  have h_mem : (1, 0, 4 * R) ∈ varsFinset R := mem_varsFinset_10t hR1 le_rfl
  have h_bound := varTailBound_sum_le_of_isPadeSol hR1 (isPadeSol_w0Vec hR 0 1) h_mem
  rw [A_val_w0Vec hR 0 1, w0Vec_100 hR 0 1] at h_bound
  obtain ⟨h_lb, h_ub⟩ := S_le_bounds hR1
  have h_abs : |1 * S_le R - 0 / 720| ≤ (2 / 719 : ℝ) := by
    rw [one_mul, zero_div, sub_zero, abs_of_pos (lt_of_lt_of_le (by norm_num) h_lb)]
    exact h_ub
  linarith

/-- Elimination of the balancing coordinate `(R, 2, 3)` in `wV00 R hR m`. -/
theorem wV00_varTailBound_le {R : ℕ} (hR : 4 ≤ R) (m : Fin (5 * R - 4)) :
    (∑ v ∈ varsFinset R, |wV00 R hR m v| * varTailBound R v) ≤
      3 * ∑ v ∈ (varsFinset R).erase (R, 2, 3),
        |wV00 R hR m v| * varTailBound R v := by
  apply varTailBound_sum_le_three_mul_erase_of_V00 (by omega : 1 ≤ R)
    (isPadeSol_wV00 hR m)
    (A_val_wV00_eq_zero hR m (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
    (w_V00_100_eq_zero hR (yV00 R hR m))
    (mem_varsFinset_R23 hR)

/-- Exact closed-form evaluation of `rowCoeff R j (1, 0, t)` for `j ≤ 4 * R` and `t < 4 * R`. -/
theorem rowCoeff_block1_eq {R j t : ℕ} (hj : j ≤ 4 * R) (ht : t < 4 * R) :
    rowCoeff R j (1, 0, t) =
      if t + 1 ≤ j then 1 / ((t.factorial : ℝ) * ((j - t + 5).factorial : ℝ)) else 0 := by
  split_ifs with h_le
  · unfold rowCoeff
    have h_filt : (Finset.range (cutoffK R (1, 0, t))).filter
        (fun k ↦ rowIdx (1, 0, t) k = j) = {j - t - 1} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      have h_idx : rowIdx (1, 0, t) k = t + k + 1 := rfl
      have h_cut : cutoffK R (1, 0, t) = 4 * R - t := rfl
      rw [h_idx, h_cut]
      omega
    rw [h_filt, Finset.sum_singleton]
    unfold padeTerm
    dsimp
    rw [pow_one, pow_one, show j - t - 1 + 6 = j - t + 5 by omega]
  · exact rowCoeff_block1_eq_zero_of_lt R j t (by omega)

/-- Exact closed-form evaluation of `rowCoeff R j (r, m, t)` for `r ≥ 2`. -/
theorem rowCoeff_block_ge2_eq {R j r m t : ℕ} (hr : 2 ≤ r) :
    rowCoeff R j (r, m, t) =
      if m + r * (t + 1) ≤ j + 1 ∧ (j + 1 - m) % r = 0 ∧ (j + 1 - m) / r - 1 < sMax R r m then
        1 / (((t.factorial : ℝ) ^ r) * ((((j + 1 - m) / r - t + 5).factorial : ℝ) ^ r))
      else 0 := by
  split_ifs with h_cond
  · rcases h_cond with ⟨h_le, h_mod, h_smax⟩
    unfold rowCoeff
    have hr1 : r ≠ 1 := by omega
    set ks := (j + 1 - m) / r - (t + 1)
    have h_div_eq : r * ((j + 1 - m) / r) = j + 1 - m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h_mod)
    have h_ge_t1 : t + 1 ≤ (j + 1 - m) / r := by
      refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
      rw [Nat.mul_comm]
      omega
    have h_filt : (Finset.range (cutoffK R (r, m, t))).filter
        (fun k ↦ rowIdx (r, m, t) k = j) = {ks} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      have h_idx : rowIdx (r, m, t) k = m + r * (t + k + 1) - 1 := by
        simp [rowIdx, rowOf, hr1]
      have h_cut : cutoffK R (r, m, t) = sMax R r m - t := rfl
      rw [h_idx, h_cut]
      constructor
      · rintro ⟨_, h_eq⟩
        have h_mul_eq : r * (t + k + 1) = j + 1 - m := by
          have : 1 ≤ r * (t + k + 1) := by
            calc 1 ≤ 2 * 1 := by omega
              _ ≤ r * (t + k + 1) := Nat.mul_le_mul hr (by omega)
          omega
        have h_div_k : t + k + 1 = (j + 1 - m) / r := by
          rw [← h_mul_eq, Nat.mul_div_right _ (by omega)]
        dsimp [ks]
        omega
      · rintro rfl
        have h_ks_add : t + ks + 1 = (j + 1 - m) / r := by dsimp [ks]; omega
        refine ⟨by dsimp [ks]; omega, ?_⟩
        rw [h_ks_add, h_div_eq]
        omega
    rw [h_filt, Finset.sum_singleton]
    unfold padeTerm
    dsimp
    rw [show ks + 6 = (j + 1 - m) / r - t + 5 by dsimp [ks]; omega]
  · unfold rowCoeff
    refine Finset.sum_eq_zero (fun k hk ↦ ?_)
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hk_lt, hk_eq⟩
    have hr1 : r ≠ 1 := by omega
    have h_idx : rowIdx (r, m, t) k = m + r * (t + k + 1) - 1 := by
      simp [rowIdx, rowOf, hr1]
    have h_cut : cutoffK R (r, m, t) = sMax R r m - t := rfl
    rw [h_idx] at hk_eq
    rw [h_cut] at hk_lt
    have h_pos : 1 ≤ r * (t + k + 1) := by
      calc 1 ≤ 2 * 1 := by omega
        _ ≤ r * (t + k + 1) := Nat.mul_le_mul hr (by omega)
    have h_j1 : j + 1 = m + r * (t + k + 1) := by omega
    have h1 : m + r * (t + 1) ≤ j + 1 := by
      rw [h_j1]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left r (by omega)) m
    have h_sub : j + 1 - m = r * (t + k + 1) := by omega
    have h2 : (j + 1 - m) % r = 0 := by
      rw [h_sub, Nat.mul_mod_right]
    have h3 : (j + 1 - m) / r - 1 < sMax R r m := by
      rw [h_sub, Nat.mul_div_right _ (by omega)]
      omega
    exact False.elim (h_cond ⟨h1, h2, h3⟩)

/-- Exact integer reciprocal `((t_j! * 720) ^ r_j)` of the diagonal entry `rowCoeff R j (rowPiv R j)`. -/
def diagMultSync (R j : ℕ) : ℕ :=
  ((rowPiv R j).2.2.factorial * 720) ^ (rowPiv R j).1

lemma diagMultSync_pos (R j : ℕ) : 0 < diagMultSync R j := by
  unfold diagMultSync
  positivity

/-- Exact evaluation of the diagonal of `M_sync R`:
`M_sync R k k * (diagMultSync R (k.1 + 3) : ℝ) = 1`. -/
theorem M_sync_diag_mul_diagMultSync {R : ℕ} (hR : 4 ≤ R) (k : Fin (4 * R - 2)) :
    M_sync R k k * (diagMultSync R (k.1 + 3) : ℝ) = 1 := by
  unfold M_sync
  set j := k.1 + 3
  rw [rowSum_syncRowPivVec_eq_of_le hR (by omega) (by omega) le_rfl]
  unfold diagMultSync
  have hj2 : j ≠ 2 := by omega
  have h_piv_r : 2 ≤ (rowPiv R j).1 := by
    unfold rowPiv
    rw [if_neg hj2]
    split_ifs
    · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    · omega
  have h_row_eq : (rowPiv R j).2.1 + (rowPiv R j).1 * ((rowPiv R j).2.2 + 1) = j + 1 := by
    unfold rowPiv
    rw [if_neg hj2]
    split_ifs with hj_mid
    · dsimp
      have h_div := Nat.mod_add_div (j + 1) 2
      omega
    · dsimp
      have h_ge2 : 2 ≤ (j + 1) / R := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have h_sub : (j + 1) / R - 1 + 1 = (j + 1) / R := by omega
      have h_div := Nat.mod_add_div (j + 1) R
      rw [h_sub, h_div]
  have h_smax : (rowPiv R j).2.2 < sMax R (rowPiv R j).1 (rowPiv R j).2.1 := by
    unfold rowPiv
    rw [if_neg hj2]
    split_ifs with hj_mid
    · dsimp [sMax]
      rw [if_neg (by omega)]
      exact (Nat.lt_div_iff_mul_lt (by omega)).mpr (by omega)
    · dsimp [sMax]
      rw [if_neg (by omega)]
      have h_le : (j + 1) / R ≤ (4 * R + 1 - (j + 1) % R) / R := by
        refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
        have h_div := Nat.mod_add_div (j + 1) R
        rw [Nat.mul_comm]
        omega
      have h_ge2 : 2 ≤ (j + 1) / R := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      omega
  rcases h_piv_eq : rowPiv R j with ⟨vr, vm, vt⟩
  rw [h_piv_eq] at h_piv_r h_row_eq h_smax
  dsimp at h_piv_r h_row_eq h_smax ⊢
  rw [rowCoeff_block_ge2_eq h_piv_r]
  have h_sub : j + 1 - vm = vr * (vt + 1) := by omega
  have h_cond : vm + vr * (vt + 1) ≤ j + 1 ∧ (j + 1 - vm) % vr = 0 ∧ (j + 1 - vm) / vr - 1 < sMax R vr vm := by
    refine ⟨by omega, ?_, ?_⟩
    · rw [h_sub, Nat.mul_mod_right]
    · rw [h_sub, Nat.mul_div_right _ (by omega)]
      omega
  rw [if_pos h_cond, h_sub, Nat.mul_div_right _ (by omega)]
  have h5 : vt + 1 - vt + 5 = 6 := by omega
  have h6 : (6).factorial = 720 := by decide
  rw [h5, h6]
  push_cast
  rw [mul_pow]
  have h_nz : ((vt.factorial : ℝ) ^ vr) * ((720 : ℝ) ^ vr) ≠ 0 := by positivity
  exact one_div_mul_cancel h_nz

/-- Auxiliary induction for bounding `|x j| ≤ B j` for solutions to a lower-triangular system `L * x = rhs`. -/
lemma lower_triangular_sol_abs_le_aux {n : ℕ}
    (L : Fin n → Fin n → ℝ)
    (hL_zero : ∀ (i j : Fin n), i < j → L i j = 0)
    (hL_diag : ∀ i : Fin n, L i i ≠ 0)
    (rhs x B : Fin n → ℝ)
    (hx : ∀ i : Fin n, (∑ j : Fin n, L i j * x j) = rhs i)
    (hB : ∀ i : Fin n,
      |rhs i| + (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), |L i j| * B j) ≤
        |L i i| * B i)
    (m : ℕ) :
    ∀ i : Fin n, i.1 < m → |x i| ≤ B i := by
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    intro i hi
    rcases eq_or_lt_of_le (by omega : i.1 ≤ m) with hi_eq | hi_lt
    · have h_part : (Finset.univ : Finset (Fin n)) =
          insert i (Finset.univ.filter (fun j : Fin n ↦ j ≠ i)) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
        exact eq_or_ne j i
      have h_sum := hx i
      rw [h_part, Finset.sum_insert (by simp)] at h_sum
      have h_split_ne : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≠ i), L i j * x j) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), L i j * x j := by
        refine (Finset.sum_subset (fun j hj ↦ ?_) (fun j hj h_not_lt ↦ ?_)).symm
        · rw [Finset.mem_filter] at hj ⊢
          exact ⟨hj.1, ne_of_lt hj.2⟩
        · rw [Finset.mem_filter] at hj h_not_lt
          have hi_lt_j : i < j := lt_of_le_of_ne (not_lt.mp (fun h ↦ h_not_lt ⟨hj.1, h⟩)) hj.2.symm
          rw [hL_zero i j hi_lt_j, zero_mul]
      rw [h_split_ne] at h_sum
      have h_diag_eq : L i i * x i =
          rhs i - ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), L i j * x j := by
        linarith
      have h_sum_le : |∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), L i j * x j| ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), |L i j| * B j := by
        calc |∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), L i j * x j|
          _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), |L i j * x j| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), |L i j| * B j := by
            refine Finset.sum_le_sum (fun j hj ↦ ?_)
            rw [Finset.mem_filter] at hj
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (ih j (by have : j.1 < i.1 := hj.2; omega)) (abs_nonneg _)
      have h_abs_diag : |L i i| * |x i| ≤ |L i i| * B i := by
        have h_tri := abs_sub (rhs i) (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), L i j * x j)
        rw [← h_diag_eq, abs_mul] at h_tri
        linarith [hB i]
      have hL_pos : 0 < |L i i| := abs_pos.mpr (hL_diag i)
      exact le_of_mul_le_mul_left h_abs_diag hL_pos
    · exact ih i hi_lt

/-- General Comparison Principle for Lower-Triangular Linear Systems:
If `L` is lower-triangular with non-zero diagonal, `L * x = rhs`, and a bound vector `B` satisfies
`|rhs i| + ∑_{j < i} |L i j| * B j ≤ |L i i| * B i` for all `i`, then `|x i| ≤ B i` for all `i`. -/
theorem lower_triangular_sol_abs_le {n : ℕ}
    (L : Fin n → Fin n → ℝ)
    (hL_zero : ∀ (i j : Fin n), i < j → L i j = 0)
    (hL_diag : ∀ i : Fin n, L i i ≠ 0)
    (rhs x B : Fin n → ℝ)
    (hx : ∀ i : Fin n, (∑ j : Fin n, L i j * x j) = rhs i)
    (hB : ∀ i : Fin n,
      |rhs i| + (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), |L i j| * B j) ≤
        |L i i| * B i) :
    ∀ i : Fin n, |x i| ≤ B i :=
  fun i ↦ lower_triangular_sol_abs_le_aux L hL_zero hL_diag rhs x B hx hB n i i.2


end Erdos68

