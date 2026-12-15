import Submission.SiftedBogolyubov

/-!
# Local Bogolyubov Smoothing Relative to a Bohr Set

This module extends `Submission.SiftedBogolyubov` from the global group `G` to any ambient
Bohr set `V = bohrSet Γ ρ ⊆ G`:

1. **Monotonicity and subadditivity of Bohr sets (`bohrSet_mono`, `add_mem_bohrSet`, `sub_mem_bohrSet`):**
   Elementary containment properties of `bohrSet Γ ρ`.
2. **1-Scale Finite Telescoping Bohr-Set Lemma (`exists_regular_bohrSet_radius`):**
   Using `card_bohrSet_ge` and `one_add_mul_le_pow`, partitions `[ρ₀ / 2, ρ₀]` into
   `N₀ = m₁ * L * (2 * Γ.card) + 1` equal steps of width `δ = ρ₀ / (2 * N₀)` to find a radius
   `ρ_W ∈ [ρ₀ / 2, ρ₀]` where `|bohrSet Γ ρ_W| ≤ (1 + ε / 4) * |bohrSet Γ (ρ_W - δ)|`.
3. **Automatic Character Approximation on `largeSpectrum W (1/2)`:**
   By translation invariance `|W + x| = |W|`, every character `φ ∈ largeSpectrum W (1/2)`
   automatically satisfies `‖φ x - 1‖ ≤ ε` for all `x ∈ bohrSet Γ δ` without adding `φ` to `Γ`.
4. **Relative Dissociation and Local Chang-Sanders Lemma (`exists_relAddSpan_largeSpectrum`):**
   Uses the exact kernel `K(a) = nCorr (muSet V) (iterConv (muSet W) d (muSet W)) a`, which equals
   `|G| / |V|` identically on `bohrSet Γ (ρ / 2)` and has Fourier coefficients bounded by `2 ^ (-r)`
   outside `largeSpectrum W (1/2)`, to cover `largeSpectrum X η` by `addSpan Λ + largeSpectrum W (1/2)`
   with `|Λ| ≤ (4 / η ^ 2) * log (2 * |V| / |X|)`.
-/

open Finset
open scoped BigOperators ComplexConjugate

namespace Erdos3

/- ### 1. Elementary Containment and Translation Properties of Bohr Sets -/

lemma bohrSet_mono {G : Type*} [AddCommGroup G] [Fintype G]
    (Γ : Finset (AddChar G ℂ)) {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    bohrSet Γ ρ₁ ⊆ bohrSet Γ ρ₂ := by
  intro x hx
  simp only [bohrSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact fun γ hγ ↦ (hx γ hγ).trans hρ

lemma bohrSet_anti_left {G : Type*} [AddCommGroup G] [Fintype G]
    {Γ₁ Γ₂ : Finset (AddChar G ℂ)} (hΓ : Γ₁ ⊆ Γ₂) (ρ : ℝ) :
    bohrSet Γ₂ ρ ⊆ bohrSet Γ₁ ρ := by
  intro x hx
  simp only [bohrSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact fun γ hγ ↦ hx γ (hΓ hγ)

lemma neg_mem_bohrSet {G : Type*} [AddCommGroup G] [Fintype G]
    {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} {x : G} (hx : x ∈ bohrSet Γ ρ) :
    -x ∈ bohrSet Γ ρ := by
  simp only [bohrSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  intro γ hγ
  rw [γ.map_neg_eq_conj]
  have h_conj : conj (γ x) - 1 = conj (γ x - 1) := by simp
  rw [h_conj, RCLike.norm_conj]
  exact hx γ hγ

lemma add_mem_bohrSet {G : Type*} [AddCommGroup G] [Fintype G]
    {Γ : Finset (AddChar G ℂ)} {ρ₁ ρ₂ : ℝ} {x y : G}
    (hx : x ∈ bohrSet Γ ρ₁) (hy : y ∈ bohrSet Γ ρ₂) :
    x + y ∈ bohrSet Γ (ρ₁ + ρ₂) := by
  simp only [bohrSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
  intro γ hγ
  have h_split : γ (x + y) - 1 = (γ x - 1) * γ y + (γ y - 1) := by
    rw [γ.map_add_eq_mul]
    ring
  rw [h_split]
  calc
    ‖(γ x - 1) * γ y + (γ y - 1)‖
      ≤ ‖(γ x - 1) * γ y‖ + ‖γ y - 1‖ := norm_add_le _ _
    _ = ‖γ x - 1‖ + ‖γ y - 1‖ := by rw [norm_mul, γ.norm_apply, mul_one]
    _ ≤ ρ₁ + ρ₂ := add_le_add (hx γ hγ) (hy γ hγ)

lemma sub_mem_bohrSet {G : Type*} [AddCommGroup G] [Fintype G]
    {Γ : Finset (AddChar G ℂ)} {ρ₁ ρ₂ : ℝ} {x y : G}
    (hx : x ∈ bohrSet Γ ρ₁) (hy : y ∈ bohrSet Γ ρ₂) :
    x - y ∈ bohrSet Γ (ρ₁ + ρ₂) := by
  rw [sub_eq_add_neg]
  exact add_mem_bohrSet hx (neg_mem_bohrSet hy)

/- ### 2. 1-Scale Finite Telescoping Bohr-Set Regularity and Boundary Character Bound -/

/-- Algebraic growth helper: if `1 ≤ (m₁ : ℝ) * c`, `0 ≤ c`, and `M ≤ 2 ^ L`, then
`(M : ℝ) ^ K ≤ (1 + c) ^ (m₁ * (L * K))`. -/
lemma pow_le_one_add_pow_mul {M L K m₁ : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hm₁ : 1 ≤ (m₁ : ℝ) * c) (hML : M ≤ 2 ^ L) :
    (M : ℝ) ^ K ≤ (1 + c) ^ (m₁ * (L * K)) := by
  have h2 : (2 : ℝ) ≤ (1 + c) ^ m₁ := by
    have h_bern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ c) m₁
    linarith
  have hM_real : (M : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hML
  calc
    (M : ℝ) ^ K
      ≤ ((2 : ℝ) ^ L) ^ K := pow_le_pow_left₀ (Nat.cast_nonneg M) hM_real K
    _ = (2 : ℝ) ^ (L * K) := (pow_mul (2 : ℝ) L K).symm
    _ ≤ ((1 + c) ^ m₁) ^ (L * K) := pow_le_pow_left₀ (by positivity) h2 (L * K)
    _ = (1 + c) ^ (m₁ * (L * K)) := (pow_mul (1 + c) m₁ (L * K)).symm

/-- **1-Scale Finite Telescoping Bohr-Set Lemma:**
Given `Γ : Finset (AddChar G ℂ)`, `ρ₀ > 0`, `M ≥ 1` with `8 / M ≤ ρ₀`, `M ≤ 2 ^ L`, and `ε > 0`
with `4 ≤ m₁ * ε`, setting `N₀ = m₁ * (L * (2 * Γ.card)) + 1` and `δ = ρ₀ / (2 * N₀)`, there exists
`j < N₀` such that for `ρ_W = ρ₀ / 2 + (j + 1) * δ`, we have `ρ₀ / 2 ≤ ρ_W - δ`, `ρ_W ≤ ρ₀`, and
`((bohrSet Γ ρ_W).card : ℝ) ≤ (1 + ε / 4) * ((bohrSet Γ (ρ_W - δ)).card : ℝ)`. -/
theorem exists_regular_bohrSet_radius {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Γ : Finset (AddChar G ℂ)) {ρ₀ ε : ℝ} (hρ₀ : 0 < ρ₀) (hε : 0 < ε)
    {M L m₁ : ℕ} (hM : 0 < M) (hρM : 8 / (M : ℝ) ≤ ρ₀) (hML : M ≤ 2 ^ L)
    (hm₁ : 4 ≤ (m₁ : ℝ) * ε) :
    let N₀ : ℕ := m₁ * (L * (2 * Γ.card)) + 1
    let δ : ℝ := ρ₀ / (2 * (N₀ : ℝ))
    ∃ j < N₀,
      ρ₀ / 2 ≤ (ρ₀ / 2 + ((j + 1 : ℕ) : ℝ) * δ) - δ ∧
      ρ₀ / 2 + ((j + 1 : ℕ) : ℝ) * δ ≤ ρ₀ ∧
      ((bohrSet Γ (ρ₀ / 2 + ((j + 1 : ℕ) : ℝ) * δ)).card : ℝ) ≤
        (1 + ε / 4) * ((bohrSet Γ ((ρ₀ / 2 + ((j + 1 : ℕ) : ℝ) * δ) - δ)).card : ℝ) := by
  intro N₀ δ
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by positivity
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  let rad : ℕ → ℝ := fun j ↦ ρ₀ / 2 + (j : ℝ) * δ
  by_contra! h_all
  have h_step : ∀ j < N₀,
      (1 + ε / 4) * ((bohrSet Γ (rad j)).card : ℝ) < ((bohrSet Γ (rad (j + 1))).card : ℝ) := by
    intro j hj
    have h1 : ρ₀ / 2 ≤ rad (j + 1) - δ := by
      dsimp [rad]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) j, hδ_pos]
    have h2 : rad (j + 1) ≤ ρ₀ := by
      have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hj
      have h_mul : ((j + 1 : ℕ) : ℝ) * δ ≤ (N₀ : ℝ) * δ :=
        mul_le_mul_of_nonneg_right hj1 hδ_pos.le
      have hNδ : (N₀ : ℝ) * δ = ρ₀ / 2 := by
        dsimp [δ]
        field_simp [hN₀_pos.ne']
      dsimp [rad]
      linarith
    have h_sub : rad (j + 1) - δ = rad j := by
      dsimp [rad]
      push_cast
      ring
    have h_lt : (1 + ε / 4) * ((bohrSet Γ (rad (j + 1) - δ)).card : ℝ) <
        ((bohrSet Γ (rad (j + 1))).card : ℝ) := h_all j hj h1 h2
    rwa [h_sub] at h_lt
  have h_tele : ∀ k ≤ N₀,
      (1 + ε / 4) ^ k * ((bohrSet Γ (rad 0)).card : ℝ) ≤ ((bohrSet Γ (rad k)).card : ℝ) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < N₀ := Nat.lt_of_succ_le hk
      have ih' := ih hk_lt.le
      calc
        (1 + ε / 4) ^ (k + 1) * ((bohrSet Γ (rad 0)).card : ℝ)
          = (1 + ε / 4) * ((1 + ε / 4) ^ k * ((bohrSet Γ (rad 0)).card : ℝ)) := by
            rw [pow_succ', mul_assoc]
        _ ≤ (1 + ε / 4) * ((bohrSet Γ (rad k)).card : ℝ) := by gcongr
        _ ≤ ((bohrSet Γ (rad (k + 1))).card : ℝ) := (h_step k hk_lt).le
  have h_strict :
      (1 + ε / 4) ^ N₀ * ((bohrSet Γ (rad 0)).card : ℝ) < ((bohrSet Γ (rad N₀)).card : ℝ) := by
    have h_prev := h_tele (N₀ - 1) (Nat.sub_le N₀ 1)
    have h_last := h_step (N₀ - 1) (by omega)
    have hN₀_eq : N₀ - 1 + 1 = N₀ := by omega
    rw [hN₀_eq] at h_last
    calc
      (1 + ε / 4) ^ N₀ * ((bohrSet Γ (rad 0)).card : ℝ)
        = (1 + ε / 4) * ((1 + ε / 4) ^ (N₀ - 1) * ((bohrSet Γ (rad 0)).card : ℝ)) := by
          conv_lhs => rw [← hN₀_eq, pow_succ', mul_assoc]
      _ ≤ (1 + ε / 4) * ((bohrSet Γ (rad (N₀ - 1))).card : ℝ) := by gcongr
      _ < ((bohrSet Γ (rad N₀)).card : ℝ) := h_last
  have h_rad0 : rad 0 = ρ₀ / 2 := by simp [rad]
  have h_radN : rad N₀ = ρ₀ := by
    dsimp [rad, δ]
    field_simp [hN₀_pos.ne']
    ring
  rw [h_rad0, h_radN] at h_strict
  have h_bohr_ge : Fintype.card G ≤ M ^ (2 * Γ.card) * (bohrSet Γ (ρ₀ / 2)).card := by
    apply card_bohrSet_ge Γ hM
    have : 4 / (M : ℝ) = (8 / (M : ℝ)) / 2 := by ring
    linarith
  have h_bohr_le : (bohrSet Γ ρ₀).card ≤ M ^ (2 * Γ.card) * (bohrSet Γ (ρ₀ / 2)).card :=
    (Finset.card_le_univ _).trans h_bohr_ge
  have h_bohr_real :
      ((bohrSet Γ ρ₀).card : ℝ) ≤ (M : ℝ) ^ (2 * Γ.card) * ((bohrSet Γ (ρ₀ / 2)).card : ℝ) := by
    exact_mod_cast h_bohr_le
  have h_pow_M : (M : ℝ) ^ (2 * Γ.card) ≤ (1 + ε / 4) ^ N₀ := by
    have h_sub_N₀ : m₁ * (L * (2 * Γ.card)) ≤ N₀ := Nat.le_succ _
    calc
      (M : ℝ) ^ (2 * Γ.card)
        ≤ (1 + ε / 4) ^ (m₁ * (L * (2 * Γ.card))) :=
          pow_le_one_add_pow_mul (by positivity) (by linarith) hML
      _ ≤ (1 + ε / 4) ^ N₀ := pow_le_pow_right₀ (by linarith) h_sub_N₀
  have h_card_pos : (0 : ℝ) < ((bohrSet Γ (ρ₀ / 2)).card : ℝ) := by
    exact_mod_cast (bohrSet_nonempty Γ (by positivity)).card_pos
  have h_le_final :
      ((bohrSet Γ ρ₀).card : ℝ) ≤ (1 + ε / 4) ^ N₀ * ((bohrSet Γ (ρ₀ / 2)).card : ℝ) :=
    h_bohr_real.trans (mul_le_mul_of_nonneg_right h_pow_M h_card_pos.le)
  linarith

/- ### 3. Automatic Character Approximation on `largeSpectrum W (1/2)` -/

/-- For any finite set `W : Finset G`, character `φ : AddChar G ℂ`, and shift `x : G`,
`‖1 - conj (φ x)‖ * ‖∑ w ∈ W, conj (φ w)‖ ≤ 2 * ((W \ W.image (· + x)).card : ℝ)`. -/
lemma norm_one_sub_conj_mul_sum_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (W : Finset G) (φ : AddChar G ℂ) (x : G) :
    ‖1 - conj (φ x)‖ * ‖∑ w ∈ W, conj (φ w)‖ ≤
      2 * ((W \ W.image (· + x)).card : ℝ) := by
  let W_x : Finset G := W.image (· + x)
  have h_card_eq : W_x.card = W.card := Finset.card_image_of_injective W (add_left_injective x)
  have h_sdiff_eq : (W_x \ W).card = (W \ W_x).card := by
    have h1 := Finset.card_sdiff_add_card_inter W W_x
    have h2 := Finset.card_sdiff_add_card_inter W_x W
    rw [Finset.inter_comm W_x W, h_card_eq] at h2
    omega
  have h_mul : (1 - conj (φ x)) * (∑ w ∈ W, conj (φ w)) =
      (∑ w ∈ W, conj (φ w)) - (∑ y ∈ W_x, conj (φ y)) := by
    rw [sub_mul, one_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_image (fun a _ b _ hab ↦ add_left_injective x hab)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [φ.map_add_eq_mul, map_mul, mul_comm]
  have h_split_W : (∑ w ∈ W, conj (φ w)) =
      (∑ w ∈ W \ W_x, conj (φ w)) + (∑ w ∈ W ∩ W_x, conj (φ w)) := by
    have h_sub : W ∩ W_x ⊆ W := Finset.inter_subset_left
    have h_sum := (Finset.sum_sdiff h_sub (f := fun w ↦ conj (φ w))).symm
    rwa [Finset.sdiff_inter_self_left] at h_sum
  have h_split_Wx : (∑ y ∈ W_x, conj (φ y)) =
      (∑ y ∈ W_x \ W, conj (φ y)) + (∑ y ∈ W ∩ W_x, conj (φ y)) := by
    have h_sub : W_x ∩ W ⊆ W_x := Finset.inter_subset_left
    have h_sum := (Finset.sum_sdiff h_sub (f := fun y ↦ conj (φ y))).symm
    rwa [Finset.sdiff_inter_self_left, Finset.inter_comm W_x W] at h_sum
  have h_diff : (1 - conj (φ x)) * (∑ w ∈ W, conj (φ w)) =
      (∑ w ∈ W \ W_x, conj (φ w)) - (∑ y ∈ W_x \ W, conj (φ y)) := by
    rw [h_mul, h_split_W, h_split_Wx]
    ring
  have h_norm_W : ‖∑ w ∈ W \ W_x, conj (φ w)‖ ≤ ((W \ W_x).card : ℝ) := by
    calc
      ‖∑ w ∈ W \ W_x, conj (φ w)‖
        ≤ ∑ w ∈ W \ W_x, ‖conj (φ w)‖ := norm_sum_le _ _
      _ = ∑ _w ∈ W \ W_x, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [RCLike.norm_conj, φ.norm_apply]
      _ = ((W \ W_x).card : ℝ) := by simp
  have h_norm_Wx : ‖∑ y ∈ W_x \ W, conj (φ y)‖ ≤ ((W \ W_x).card : ℝ) := by
    calc
      ‖∑ y ∈ W_x \ W, conj (φ y)‖
        ≤ ∑ y ∈ W_x \ W, ‖conj (φ y)‖ := norm_sum_le _ _
      _ = ∑ _y ∈ W_x \ W, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [RCLike.norm_conj, φ.norm_apply]
      _ = ((W_x \ W).card : ℝ) := by simp
      _ = ((W \ W_x).card : ℝ) := by exact_mod_cast h_sdiff_eq
  rw [← norm_mul, h_diff]
  calc
    ‖(∑ w ∈ W \ W_x, conj (φ w)) - (∑ y ∈ W_x \ W, conj (φ y))‖
      ≤ ‖∑ w ∈ W \ W_x, conj (φ w)‖ + ‖∑ y ∈ W_x \ W, conj (φ y)‖ := norm_sub_le _ _
    _ ≤ ((W \ W_x).card : ℝ) + ((W \ W_x).card : ℝ) := add_le_add h_norm_W h_norm_Wx
    _ = 2 * ((W \ W_x).card : ℝ) := by ring

/-- **Automatic Character Approximation on `largeSpectrum (bohrSet Γ ρ_W) (1/2)`:**
If `0 ≤ δ ≤ ρ_W` and `((bohrSet Γ ρ_W).card : ℝ) ≤ (1 + ε / 4) * ((bohrSet Γ (ρ_W - δ)).card : ℝ)`,
then EVERY character `φ ∈ largeSpectrum (bohrSet Γ ρ_W) (1 / 2)` satisfies
`‖φ x - 1‖ ≤ ε` for all `x ∈ bohrSet Γ δ`. -/
theorem norm_apply_sub_one_le_of_mem_largeSpectrum_bohrSet
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Γ : Finset (AddChar G ℂ)) {ρ_W δ ε : ℝ} (hδ : 0 ≤ δ) (hδ_le : δ ≤ ρ_W)
    (h_reg : ((bohrSet Γ ρ_W).card : ℝ) ≤ (1 + ε / 4) * ((bohrSet Γ (ρ_W - δ)).card : ℝ))
    {φ : AddChar G ℂ} (hφ : φ ∈ largeSpectrum (bohrSet Γ ρ_W) (1 / 2))
    {x : G} (hx : x ∈ bohrSet Γ δ) :
    ‖φ x - 1‖ ≤ ε := by
  let W := bohrSet Γ ρ_W
  let W_minus := bohrSet Γ (ρ_W - δ)
  have hW_ne : W.Nonempty := bohrSet_nonempty Γ (hδ.trans hδ_le)
  have hW_pos : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast hW_ne.card_pos
  have h_sub_W : W_minus ⊆ W := bohrSet_mono Γ (by linarith)
  have h_sub_Wx : W_minus ⊆ W.image (· + x) := by
    intro w hw
    rw [Finset.mem_image]
    refine ⟨w - x, ?_, sub_add_cancel w x⟩
    have h_mem := sub_mem_bohrSet hw hx
    have h_eq : (ρ_W - δ) + δ = ρ_W := by ring
    rwa [h_eq] at h_mem
  have h_sdiff_sub : W \ W.image (· + x) ⊆ W \ W_minus :=
    Finset.sdiff_subset_sdiff (Finset.Subset.refl W) h_sub_Wx
  have h_sdiff_card : ((W \ W.image (· + x)).card : ℝ) ≤ (ε / 4) * (W.card : ℝ) := by
    have h_le1 : (W \ W.image (· + x)).card ≤ (W \ W_minus).card :=
      Finset.card_le_card h_sdiff_sub
    have h_add : (W \ W_minus).card + W_minus.card = W.card :=
      Finset.card_sdiff_add_card_eq_card h_sub_W
    have h_add_real : ((W \ W_minus).card : ℝ) + (W_minus.card : ℝ) = (W.card : ℝ) := by
      exact_mod_cast h_add
    have h_le1_real : ((W \ W.image (· + x)).card : ℝ) ≤ ((W \ W_minus).card : ℝ) := by
      exact_mod_cast h_le1
    have h_Wm_le : (W_minus.card : ℝ) ≤ (W.card : ℝ) := by
      exact_mod_cast Finset.card_le_card h_sub_W
    have hε_nonneg : 0 ≤ ε := by
      have hWm_pos : (0 : ℝ) < (W_minus.card : ℝ) := by
        exact_mod_cast (bohrSet_nonempty Γ (by linarith)).card_pos
      nlinarith
    nlinarith
  have hφ_spec : 1 / 2 ≤ ‖fourierCoeff (muSet W) φ‖ := (Finset.mem_filter.mp hφ).2
  have h_sum_ge : (1 / 2 : ℝ) * (W.card : ℝ) ≤ ‖∑ w ∈ W, conj (φ w)‖ := by
    have h_fc := fourierCoeff_muSet W φ
    rw [Finset.expect_eq_sum_div_card] at h_fc
    have h_norm_fc : ‖fourierCoeff (muSet W) φ‖ = ‖∑ w ∈ W, conj (φ w)‖ / (W.card : ℝ) := by
      rw [h_fc, norm_div, RCLike.norm_natCast]
    rw [h_norm_fc, le_div_iff₀ hW_pos] at hφ_spec
    exact hφ_spec
  have h_norm_eq : ‖1 - conj (φ x)‖ = ‖φ x - 1‖ := by
    have : 1 - conj (φ x) = -conj (φ x - 1) := by simp
    rw [this, norm_neg, RCLike.norm_conj]
  have h_main := norm_one_sub_conj_mul_sum_le W φ x
  rw [h_norm_eq] at h_main
  have h_lhs : ‖φ x - 1‖ * ((1 / 2 : ℝ) * (W.card : ℝ)) ≤
      ‖φ x - 1‖ * ‖∑ w ∈ W, conj (φ w)‖ :=
    mul_le_mul_of_nonneg_left h_sum_ge (norm_nonneg _)
  have h_rhs : 2 * ((W \ W.image (· + x)).card : ℝ) ≤ (ε / 2) * (W.card : ℝ) := by
    linarith
  have h_comb : ‖φ x - 1‖ * ((1 / 2 : ℝ) * (W.card : ℝ)) ≤ (ε / 2) * (W.card : ℝ) :=
    (h_lhs.trans h_main).trans h_rhs
  nlinarith

/- ### 4. Relative Croot-Sisask Shift-Set Lemma Inside a Bohr Set -/

/-- **Relative Croot-Sisask Shift-Set Lemma:**
Given `Γ : Finset (AddChar G ℂ)`, `0 ≤ ρ`, and a nonempty subset `B ⊆ bohrSet Γ (ρ / 4)`,
for any `ψ : G → ℝ` and `m, ℓ ≥ 1`, there exists a shift set `X ⊆ bohrSet Γ (ρ / 2)` with `0 ∈ X`
and `(bohrSet Γ (ρ / 4)).card * B.card ^ ℓ ≤ 2 * (bohrSet Γ (ρ / 2)).card ^ ℓ * X.card` such that
for all `z ∈ X`:
`𝔼 y : G, (nConv (muSet B) ψ (y - z) - nConv (muSet B) ψ y) ^ (2 * m) ≤
  8 * ((4 * m : ℝ) ^ 2 / ℓ) ^ m * (𝔼 x : G, (ψ x) ^ (2 * m))`. -/
theorem croot_sisask_shift_set_bohrSet {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Γ : Finset (AddChar G ℂ)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {B : Finset G} (hB : B.Nonempty) (hB_sub : B ⊆ bohrSet Γ (ρ / 4))
    (ψ : G → ℝ) {m ℓ : ℕ} (hm : 0 < m) (hℓ : 0 < ℓ) :
    ∃ X ⊆ bohrSet Γ (ρ / 2), 0 ∈ X ∧
      (bohrSet Γ (ρ / 4)).card * B.card ^ ℓ ≤ 2 * (bohrSet Γ (ρ / 2)).card ^ ℓ * X.card ∧
      ∀ z ∈ X,
        (𝔼 y : G, (nConv (muSet B) ψ (y - z) - nConv (muSet B) ψ y) ^ (2 * m)) ≤
          8 * ((4 * m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m * (𝔼 x : G, (ψ x) ^ (2 * m)) := by
  let W₁ : Finset G := bohrSet Γ (ρ / 4)
  let W₂ : Finset G := bohrSet Γ (ρ / 2)
  have hW₁_ne : W₁.Nonempty := bohrSet_nonempty Γ (by positivity)
  have hW₂_ne : W₂.Nonempty := bohrSet_nonempty Γ (by positivity)
  let PB : Finset (Fin ℓ → G) := Fintype.piFinset (fun _ : Fin ℓ ↦ B)
  have hPB_card : PB.card = B.card ^ ℓ := by simp [PB]
  have hPB_nonempty : PB.Nonempty := (Fintype.piFinset_nonempty).mpr (fun _ ↦ hB)
  let F : G → ℝ := nConv (muSet B) ψ
  let Φ : (Fin ℓ → G) → ℝ := fun b ↦
    𝔼 x : G, ((𝔼 j : Fin ℓ, ψ (x - b j)) - F x) ^ (2 * m)
  let M : ℝ := 2 * ((2 * m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m * (𝔼 x : G, (ψ x) ^ (2 * m))
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    have hψ_nonneg : 0 ≤ 𝔼 x : G, (ψ x) ^ (2 * m) :=
      Finset.expect_nonneg fun x _ ↦ Even.pow_nonneg (even_two_mul m) (ψ x)
    positivity
  have hΦ_nonneg : ∀ b : Fin ℓ → G, 0 ≤ Φ b :=
    fun b ↦ Finset.expect_nonneg fun x _ ↦ Even.pow_nonneg (even_two_mul m) _
  have h_avg : (𝔼 b ∈ PB, Φ b) ≤ M := croot_sisask_L2m_general hB ψ hm hℓ
  let S : Finset (Fin ℓ → G) := PB.filter (fun b ↦ Φ b ≤ 2 * M)
  have hS_card : B.card ^ ℓ ≤ 2 * S.card := by
    rw [← hPB_card]
    by_contra! h_lt
    have h_sdiff_card : PB.card < 2 * (PB \ S).card := by
      have h_sub : S ⊆ PB := Finset.filter_subset _ PB
      have h_add : (PB \ S).card + S.card = PB.card := Finset.card_sdiff_add_card_eq_card h_sub
      omega
    have h_sdiff_nonempty : (PB \ S).Nonempty := Finset.card_pos.mp (by omega)
    have h_gt : ∀ b ∈ PB \ S, 2 * M < Φ b := by
      intro b hb
      rw [Finset.mem_sdiff, Finset.mem_filter] at hb
      have hnot : ¬ Φ b ≤ 2 * M := fun h ↦ hb.2 ⟨hb.1, h⟩
      linarith
    have h_sum_lt : ((PB \ S).card : ℝ) * (2 * M) < ∑ b ∈ PB, Φ b := by
      calc
        ((PB \ S).card : ℝ) * (2 * M)
          = ∑ _b ∈ PB \ S, (2 * M) := by simp
        _ < ∑ b ∈ PB \ S, Φ b := Finset.sum_lt_sum_of_nonempty h_sdiff_nonempty h_gt
        _ ≤ ∑ b ∈ PB, Φ b :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun b _ _ ↦ hΦ_nonneg b)
    have h_sum_le : ∑ b ∈ PB, Φ b ≤ (PB.card : ℝ) * M := by
      have hPB_pos : (0 : ℝ) < (PB.card : ℝ) := by exact_mod_cast hPB_nonempty.card_pos
      rw [Finset.expect_eq_sum_div_card, div_le_iff₀ hPB_pos] at h_avg
      linarith
    have h_card_real : (PB.card : ℝ) ≤ 2 * ((PB \ S).card : ℝ) := by exact_mod_cast h_sdiff_card.le
    nlinarith
  let PW₂ : Finset (Fin ℓ → G) := Fintype.piFinset (fun _ : Fin ℓ ↦ W₂)
  have hPW₂_card : PW₂.card = W₂.card ^ ℓ := by simp [PW₂]
  have hPW₂_nonempty : PW₂.Nonempty := (Fintype.piFinset_nonempty).mpr (fun _ ↦ hW₂_ne)
  let Δ : G → (Fin ℓ → G) := fun x _ ↦ x
  let X' : (Fin ℓ → G) → Finset G :=
    fun a ↦ W₁.filter (fun x : G ↦ a - Δ x ∈ S)
  have h_sum_X' : (∑ a ∈ PW₂, (X' a).card) = W₁.card * S.card := by
    simp only [X', Finset.card_filter]
    rw [Finset.sum_comm]
    have h_inner : ∀ x ∈ W₁, (∑ a ∈ PW₂, if a - Δ x ∈ S then 1 else 0) = S.card := by
      intro x hx
      rw [← Finset.card_filter]
      have h_eq_img : PW₂.filter (fun a ↦ a - Δ x ∈ S) = S.image (· + Δ x) := by
        ext a
        rw [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨_, haS⟩
          exact ⟨a - Δ x, haS, sub_add_cancel a (Δ x)⟩
        · rintro ⟨b, hbS, rfl⟩
          refine ⟨?_, by simpa using hbS⟩
          rw [Fintype.mem_piFinset]
          intro j
          have hb_PB : b ∈ PB := (Finset.mem_filter.mp hbS).1
          have hbj_B : b j ∈ B := (Fintype.mem_piFinset.mp hb_PB) j
          have hbj_W₁ : b j ∈ W₁ := hB_sub hbj_B
          have h_add := add_mem_bohrSet hbj_W₁ hx
          have h_rad : ρ / 4 + ρ / 4 = ρ / 2 := by ring
          rwa [h_rad] at h_add
      rw [h_eq_img]
      exact Finset.card_image_of_injective S (add_left_injective (Δ x))
    rw [Finset.sum_congr rfl h_inner, Finset.sum_const, smul_eq_mul]
  have h_le_sum : ∑ _a ∈ PW₂, W₁.card * S.card ≤
      ∑ a ∈ PW₂, W₂.card ^ ℓ * (X' a).card := by
    rw [Finset.sum_const, hPW₂_card, smul_eq_mul, ← Finset.mul_sum, h_sum_X']
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_le_of_sum_le hPW₂_nonempty h_le_sum
  have hX'_card : W₁.card * B.card ^ ℓ ≤ 2 * W₂.card ^ ℓ * (X' a₀).card := by
    calc
      W₁.card * B.card ^ ℓ
        ≤ W₁.card * (2 * S.card) := Nat.mul_le_mul_left _ hS_card
      _ = 2 * (W₁.card * S.card) := by ring
      _ ≤ 2 * (W₂.card ^ ℓ * (X' a₀).card) := Nat.mul_le_mul_left 2 ha₀
      _ = 2 * W₂.card ^ ℓ * (X' a₀).card := by ring
  have hX'_nonempty : (X' a₀).Nonempty := by
    rw [← Finset.card_pos]
    have hB_pos : 0 < B.card ^ ℓ := Nat.pow_pos hB.card_pos
    have h_lhs_pos : 0 < W₁.card * B.card ^ ℓ := Nat.mul_pos hW₁_ne.card_pos hB_pos
    have h_rhs_pos : 0 < 2 * W₂.card ^ ℓ * (X' a₀).card :=
      lt_of_lt_of_le h_lhs_pos hX'_card
    exact Nat.pos_of_mul_pos_left h_rhs_pos
  rcases hX'_nonempty with ⟨x₀, hx₀⟩
  have hx₀_W₁ : x₀ ∈ W₁ := (Finset.mem_filter.mp hx₀).1
  let X : Finset G := (X' a₀).image (fun x ↦ x - x₀)
  have hX_card : X.card = (X' a₀).card :=
    Finset.card_image_of_injective _ sub_left_injective
  have hX_sub : X ⊆ W₂ := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    have hx_W₁ : x ∈ W₁ := (Finset.mem_filter.mp hx).1
    have h_sub := sub_mem_bohrSet hx_W₁ hx₀_W₁
    have h_rad : ρ / 4 + ρ / 4 = ρ / 2 := by ring
    rwa [h_rad] at h_sub
  refine ⟨X, hX_sub, ?_, ?_, ?_⟩
  · rw [Finset.mem_image]
    exact ⟨x₀, hx₀, sub_self x₀⟩
  · rwa [hX_card]
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    let b : Fin ℓ → G := a₀ - Δ x
    let b₀ : Fin ℓ → G := a₀ - Δ x₀
    have hb : Φ b ≤ 2 * M := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).2).2
    have hb₀ : Φ b₀ ≤ 2 * M := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₀).2).2
    have h_emp_eq : ∀ y : G,
        (𝔼 j : Fin ℓ, ψ ((y - (x - x₀)) - b j)) = 𝔼 j : Fin ℓ, ψ (y - b₀ j) := by
      intro y
      refine Finset.expect_congr rfl fun j _ ↦ ?_
      dsimp [b, b₀, Δ]
      congr 1
      abel
    have h_diff : ∀ y : G,
        F (y - (x - x₀)) - F y =
          ((𝔼 j : Fin ℓ, ψ (y - b₀ j)) - F y) -
            ((𝔼 j : Fin ℓ, ψ ((y - (x - x₀)) - b j)) - F (y - (x - x₀))) := by
      intro y
      rw [h_emp_eq y]
      ring
    calc
      (𝔼 y : G, (F (y - (x - x₀)) - F y) ^ (2 * m))
        ≤ 𝔼 y : G, (2 : ℝ) ^ (2 * m) *
            (((𝔼 j : Fin ℓ, ψ (y - b₀ j)) - F y) ^ (2 * m) +
              ((𝔼 j : Fin ℓ, ψ ((y - (x - x₀)) - b j)) - F (y - (x - x₀))) ^ (2 * m)) := by
          refine Finset.expect_le_expect fun y _ ↦ ?_
          rw [h_diff y]
          exact sub_pow_two_mul_le _ _ m
      _ = (2 : ℝ) ^ (2 * m) *
            (Φ b₀ + 𝔼 y : G,
              ((𝔼 j : Fin ℓ, ψ ((y - (x - x₀)) - b j)) - F (y - (x - x₀))) ^ (2 * m)) := by
          rw [← Finset.mul_expect, Finset.expect_add_distrib]
      _ = (2 : ℝ) ^ (2 * m) * (Φ b₀ + Φ b) := by
          congr 2
          exact expect_sub_right
            (fun y ↦ ((𝔼 j : Fin ℓ, ψ (y - b j)) - F y) ^ (2 * m)) (x - x₀)
      _ ≤ (2 : ℝ) ^ (2 * m) * (2 * M + 2 * M) := by gcongr
      _ = 8 * ((4 * m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m * (𝔼 x : G, (ψ x) ^ (2 * m)) := by
          dsimp [M]
          have h_four : (2 : ℝ) ^ (2 * m) = ((2 : ℝ) ^ 2) ^ m := pow_mul 2 2 m
          have h_mul : ((2 : ℝ) ^ 2) ^ m * ((2 * m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m =
              ((4 * m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m := by
            rw [← mul_pow]
            congr 1
            ring
          rw [h_four]
          linear_combination 8 * (𝔼 x : G, (ψ x) ^ (2 * m)) * h_mul

/- ### 5. Relative Dissociation, Support of Iterated Convolutions, and Local Chang-Sanders -/

/-- A subset `s : Finset α` is dissociated relative to `Δ : Finset α` if no non-empty subset
`t ⊆ s` and `u ⊆ t` has `∑ x ∈ t \ u, x - ∑ x ∈ u, x ∈ Δ`. -/
def RelAddDissociated {α : Type*} [AddCommGroup α] [DecidableEq α]
    (Δ : Finset α) (s : Finset α) : Prop :=
  ∀ t ∈ s.powerset, t.Nonempty → ∀ u ∈ t.powerset, (∑ x ∈ t \ u, x - ∑ x ∈ u, x) ∉ Δ

instance instDecidablePredRelAddDissociated {α : Type*} [AddCommGroup α] [DecidableEq α]
    (Δ : Finset α) : DecidablePred (RelAddDissociated Δ) := by
  intro s
  unfold RelAddDissociated
  infer_instance

lemma relAddDissociated_empty {α : Type*} [AddCommGroup α] [DecidableEq α] (Δ : Finset α) :
    RelAddDissociated Δ ∅ := by
  intro t ht hne
  rw [Finset.mem_powerset, Finset.subset_empty] at ht
  subst ht
  simp at hne

lemma RelAddDissociated.subset {α : Type*} [AddCommGroup α] [DecidableEq α]
    {Δ s₁ s₂ : Finset α} (h : s₁ ⊆ s₂) (hs₂ : RelAddDissociated Δ s₂) :
    RelAddDissociated Δ s₁ := by
  intro t ht hne u hu
  exact hs₂ t (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp ht).trans h)) hne u hu

/-- If every `Δ`-dissociated subset of `s` has size at most `d` (where `0 ∈ Δ` and `Δ` is symmetric),
then there exists `Λ ⊆ s` with `Λ.card ≤ d` such that `s ⊆ addSpan Λ + Δ`. -/
lemma exists_subset_relAddSpan_card_le {α : Type*} [AddCommGroup α] [Fintype α] [DecidableEq α]
    {Δ s : Finset α} (h0 : 0 ∈ Δ) (hneg : ∀ x ∈ Δ, -x ∈ Δ) {d : ℕ}
    (hs : ∀ s' ⊆ s, RelAddDissociated Δ s' → s'.card ≤ d) :
    ∃ Λ ⊆ s, Λ.card ≤ d ∧ ∀ a ∈ s, ∃ ψ₁ ∈ Finset.addSpan Λ, ∃ φ ∈ Δ, a = ψ₁ + φ := by
  obtain ⟨Λ, hΛ⟩ :=
    (s.powerset.filter (fun s' ↦ RelAddDissociated Δ s')).exists_maximal
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset s, relAddDissociated_empty Δ⟩⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at hΛ
  have hΛ_sub : Λ ⊆ s := hΛ.1.1
  have hΛ_diss : RelAddDissociated Δ Λ := hΛ.1.2
  refine ⟨Λ, hΛ_sub, hs Λ hΛ_sub hΛ_diss, fun a ha ↦ ?_⟩
  by_cases haΛ : a ∈ Λ
  · exact ⟨a, Finset.subset_addSpan haΛ, 0, h0, (add_zero a).symm⟩
  have h_not_diss : ¬ RelAddDissociated Δ (insert a Λ) := by
    intro h_diss
    exact hΛ.not_gt ⟨Finset.insert_subset_iff.mpr ⟨ha, hΛ_sub⟩, h_diss⟩ (Finset.ssubset_insert haΛ)
  unfold RelAddDissociated at h_not_diss
  push Not at h_not_diss
  rcases h_not_diss with ⟨t, ht_pow, hne, u, hu_pow, h_mem_Δ⟩
  have ht : t ⊆ insert a Λ := Finset.mem_powerset.mp ht_pow
  have hu : u ⊆ t := Finset.mem_powerset.mp hu_pow
  have hat : a ∈ t := by
    by_contra hat
    have ht_Λ : t ⊆ Λ := (Finset.subset_insert_iff_of_notMem hat).mp ht
    exact hΛ_diss t (Finset.mem_powerset.mpr ht_Λ) hne u hu_pow h_mem_Δ
  let δ : α := ∑ x ∈ t \ u, x - ∑ x ∈ u, x
  by_cases hau : a ∈ u
  · have hatu : a ∉ t \ u := Finset.notMem_sdiff_of_mem_right hau
    have htu_Λ : t \ u ⊆ Λ :=
      (Finset.subset_insert_iff_of_notMem hatu).mp (Finset.sdiff_subset.trans ht)
    have hu_erase_Λ : u.erase a ⊆ Λ :=
      Finset.subset_insert_iff.mp (hu.trans ht)
    let ψ₁ : α := ∑ x ∈ t \ u, x - ∑ x ∈ u.erase a, x
    have hψ₁ : ψ₁ ∈ Finset.addSpan Λ := Finset.sum_sub_sum_mem_addSpan htu_Λ hu_erase_Λ
    have h_sum_u : ∑ x ∈ u, x = a + ∑ x ∈ u.erase a, x :=
      (Finset.add_sum_erase u id hau).symm
    have ha_eq : a = ψ₁ + (-δ) := by
      dsimp [ψ₁, δ]
      rw [h_sum_u]
      abel
    exact ⟨ψ₁, hψ₁, -δ, hneg δ h_mem_Δ, ha_eq⟩
  · have hatu : a ∈ t \ u := Finset.mem_sdiff.mpr ⟨hat, hau⟩
    have hu_Λ : u ⊆ Λ :=
      (Finset.subset_insert_iff_of_notMem hau).mp (hu.trans ht)
    have htu_erase_Λ : (t \ u).erase a ⊆ Λ :=
      Finset.subset_insert_iff.mp (Finset.sdiff_subset.trans ht)
    let ψ₁ : α := ∑ x ∈ u, x - ∑ x ∈ (t \ u).erase a, x
    have hψ₁ : ψ₁ ∈ Finset.addSpan Λ := Finset.sum_sub_sum_mem_addSpan hu_Λ htu_erase_Λ
    have h_sum_tu : ∑ x ∈ t \ u, x = a + ∑ x ∈ (t \ u).erase a, x :=
      (Finset.add_sum_erase (t \ u) id hatu).symm
    have ha_eq : a = ψ₁ + δ := by
      dsimp [ψ₁, δ]
      rw [h_sum_tu]
      abel
    exact ⟨ψ₁, hψ₁, δ, h_mem_Δ, ha_eq⟩

/-- Non-negativity of `iterConv (muSet W) n (muSet W)`. -/
lemma iterConv_muSet_nonneg {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (W : Finset G) (n : ℕ) (y : G) :
    0 ≤ iterConv (muSet W) n (muSet W) y := by
  induction n generalizing y with
  | zero => exact muSet_nonneg W y
  | succ n ih =>
    dsimp [iterConv, nConv]
    exact Finset.expect_nonneg fun z _ ↦ mul_nonneg (muSet_nonneg W z) (ih (y - z))

/-- Expectation of `iterConv (muSet W) n (muSet W)` is `1` when `W.Nonempty`. -/
lemma expect_iterConv_muSet {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {W : Finset G} (hW : W.Nonempty) (n : ℕ) :
    (𝔼 y : G, iterConv (muSet W) n (muSet W) y) = 1 := by
  induction n with
  | zero => exact expect_muSet hW
  | succ n ih =>
    dsimp [iterConv]
    rw [expect_nConv, expect_muSet hW, ih, mul_one]

/-- Support of `iterConv (muSet W) n (muSet W)` inside `bohrSet Γ ((n + 1) * ρ_W)`
when `W ⊆ bohrSet Γ ρ_W`. -/
lemma iterConv_muSet_eq_zero_of_notMem_bohrSet
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {Γ : Finset (AddChar G ℂ)} {ρ_W : ℝ} {W : Finset G} (hW_sub : W ⊆ bohrSet Γ ρ_W)
    (n : ℕ) {y : G} (hy : y ∉ bohrSet Γ (((n + 1 : ℕ) : ℝ) * ρ_W)) :
    iterConv (muSet W) n (muSet W) y = 0 := by
  induction n generalizing y with
  | zero =>
    dsimp [iterConv, muSet]
    have hyW : y ∉ W := by
      intro hmem
      apply hy
      have h1 : (((0 + 1 : ℕ) : ℝ) * ρ_W) = ρ_W := by simp
      rw [h1]
      exact hW_sub hmem
    simp [hyW]
  | succ n ih =>
    dsimp [iterConv, nConv]
    refine Finset.expect_eq_zero fun z _ ↦ ?_
    by_cases hzW : z ∈ W
    · have hyz : y - z ∉ bohrSet Γ (((n + 1 : ℕ) : ℝ) * ρ_W) := by
        intro hmem
        apply hy
        have hz_bohr : z ∈ bohrSet Γ ρ_W := hW_sub hzW
        have h_add := add_mem_bohrSet hz_bohr hmem
        have h_eq_y : z + (y - z) = y := add_sub_cancel z y
        have h_rad : ρ_W + ((n + 1 : ℕ) : ℝ) * ρ_W = ((n + 1 + 1 : ℕ) : ℝ) * ρ_W := by
          push_cast
          ring
        rw [h_eq_y, h_rad] at h_add
        exact h_add
      rw [ih hyz, mul_zero]
    · have hz0 : muSet W z = 0 := by simp [muSet, hzW]
      rw [hz0, zero_mul]

/-- Exact value of the local kernel `K(a) = nCorr (muSet (bohrSet Γ ρ)) (iterConv (muSet W) n (muSet W)) a`
for `a ∈ bohrSet Γ (ρ / 2)`: when `W.Nonempty`, `W ⊆ bohrSet Γ ρ_W`, and `(n + 1) * ρ_W ≤ ρ / 2`,
`K(a) = (Fintype.card G : ℝ) / ((bohrSet Γ ρ).card : ℝ)` identically on `bohrSet Γ (ρ / 2)`. -/
lemma nCorr_bohrSet_iterConv_eq
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Γ : Finset (AddChar G ℂ)) {ρ ρ_W : ℝ} {W : Finset G} (hW : W.Nonempty)
    (hW_sub : W ⊆ bohrSet Γ ρ_W) (n : ℕ) (h_rad : ((n + 1 : ℕ) : ℝ) * ρ_W ≤ ρ / 2)
    {a : G} (ha : a ∈ bohrSet Γ (ρ / 2)) :
    nCorr (muSet (bohrSet Γ ρ)) (iterConv (muSet W) n (muSet W)) a =
      (Fintype.card G : ℝ) / ((bohrSet Γ ρ).card : ℝ) := by
  let V := bohrSet Γ ρ
  let H := iterConv (muSet W) n (muSet W)
  have h_pt : ∀ y : G,
      muSet V y * H (y + a) = ((Fintype.card G : ℝ) / (V.card : ℝ)) * H (y + a) := by
    intro y
    by_cases hH : H (y + a) = 0
    · rw [hH, mul_zero, mul_zero]
    · have hy_add : y + a ∈ bohrSet Γ (((n + 1 : ℕ) : ℝ) * ρ_W) := by
        by_contra hnot
        exact hH (iterConv_muSet_eq_zero_of_notMem_bohrSet hW_sub n hnot)
      have hy_half : y + a ∈ bohrSet Γ (ρ / 2) := bohrSet_mono Γ h_rad hy_add
      have hy_V : y ∈ V := by
        have h_sub := sub_mem_bohrSet hy_half ha
        have h_eq_y : (y + a) - a = y := add_sub_cancel_right y a
        have h_eq_ρ : ρ / 2 + ρ / 2 = ρ := by ring
        rwa [h_eq_y, h_eq_ρ] at h_sub
      have h_mu : muSet V y = (Fintype.card G : ℝ) / (V.card : ℝ) := by
        simp [muSet, hy_V]
      rw [h_mu]
  dsimp [nCorr]
  calc
    (𝔼 y : G, muSet V y * H (y + a))
      = 𝔼 y : G, ((Fintype.card G : ℝ) / (V.card : ℝ)) * H (y + a) :=
        Finset.expect_congr rfl fun y _ ↦ h_pt y
    _ = ((Fintype.card G : ℝ) / (V.card : ℝ)) * 𝔼 y : G, H (y + a) := by
        rw [← Finset.mul_expect]
    _ = ((Fintype.card G : ℝ) / (V.card : ℝ)) * 1 := by
        rw [expect_add_right H a, expect_iterConv_muSet hW n]
    _ = (Fintype.card G : ℝ) / (V.card : ℝ) := mul_one _

/-- Fourier bound for `K = nCorr (muSet V) (iterConv (muSet W) n (muSet W))` outside
`largeSpectrum W (1 / 2)`. -/
lemma norm_fourierCoeff_nCorr_iterConv_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (V W : Finset G) (n : ℕ) {φ : AddChar G ℂ} (hφ : φ ∉ largeSpectrum W (1 / 2)) :
    ‖fourierCoeff (nCorr (muSet V) (iterConv (muSet W) n (muSet W))) φ‖ ≤
      (1 / 2 : ℝ) ^ (n + 1) := by
  have hφ_lt : ‖fourierCoeff (muSet W) φ‖ ≤ 1 / 2 := by
    simp only [largeSpectrum, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hφ
    exact hφ.le
  rw [fourierCoeff_nCorr, fourierCoeff_iterConv]
  have h_pow : fourierCoeff (muSet W) φ ^ n * fourierCoeff (muSet W) φ =
      fourierCoeff (muSet W) φ ^ (n + 1) := (pow_succ _ n).symm
  rw [h_pow, norm_mul, RCLike.norm_conj, norm_pow]
  calc
    ‖fourierCoeff (muSet V) φ‖ * ‖fourierCoeff (muSet W) φ‖ ^ (n + 1)
      ≤ 1 * (1 / 2 : ℝ) ^ (n + 1) :=
        mul_le_mul (norm_fourierCoeff_muSet_le_one V φ)
          (pow_le_pow_left₀ (norm_nonneg _) hφ_lt (n + 1)) (by positivity) zero_le_one
    _ = (1 / 2 : ℝ) ^ (n + 1) := one_mul _

/-- Character identity for the Rudin expansion on `(u, t \ u)`. -/
lemma prod_apply_mul_prod_conj_eq_conj_sub {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (t u : Finset (AddChar G ℂ)) (a : G) :
    (∏ ψ ∈ u, ψ a) * (∏ ψ ∈ t \ u, conj (ψ a)) =
      conj ((∑ ψ ∈ t \ u, ψ - ∑ ψ ∈ u, ψ) a) := by
  simp_rw [AddChar.sub_apply, AddChar.sum_apply, AddChar.map_neg_eq_conj,
    map_mul, map_prod, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

/-- **Weighted Rudin Randomisation Lemma:**
If `S` is `Δ`-dissociated (`RelAddDissociated Δ S`), `‖fourierCoeff K 0‖ ≤ 1`, and
`∀ φ ∉ Δ, ‖fourierCoeff K φ‖ ≤ (1 / 2) ^ S.card`, then for `1 ≤ c` and `∀ ψ ∈ S, ‖d ψ‖ ≤ 1`:
`𝔼 a : G, K a * (∏ ψ ∈ S, (c + (d ψ * ψ a).re)) ≤ 2 * c ^ S.card`. -/
lemma expect_mul_prod_le_of_relAddDissociated
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {Δ S : Finset (AddChar G ℂ)} (hS : RelAddDissociated Δ S)
    (K : G → ℝ) (hK0 : ‖fourierCoeff K 0‖ ≤ 1)
    (hKΔ : ∀ φ ∉ Δ, ‖fourierCoeff K φ‖ ≤ (1 / 2 : ℝ) ^ S.card)
    {c : ℝ} (hc : 1 ≤ c) (d : AddChar G ℂ → ℂ) (hd : ∀ ψ ∈ S, ‖d ψ‖ ≤ 1) :
    (𝔼 a : G, K a * (∏ ψ ∈ S, (c + (d ψ * ψ a).re))) ≤ 2 * c ^ S.card := by
  have hc_nonneg : 0 ≤ c := by linarith
  let term : Finset (AddChar G ℂ) → Finset (AddChar G ℂ) → ℂ := fun t u ↦
    ((∏ ψ ∈ u, d ψ) * (∏ ψ ∈ t \ u, conj (d ψ))) *
      fourierCoeff K (∑ ψ ∈ t \ u, ψ - ∑ ψ ∈ u, ψ)
  let outer : Finset (AddChar G ℂ) → ℂ := fun t ↦
    ((∑ u ∈ t.powerset, term t u) / (2 : ℂ) ^ t.card) * ((c : ℂ) ^ (S \ t).card)
  let E_real : ℝ := 𝔼 a : G, K a * (∏ ψ ∈ S, (c + (d ψ * ψ a).re))
  have h_expand : (E_real : ℂ) = ∑ t ∈ S.powerset, outer t := by
    dsimp [E_real]
    push_cast
    have h_pt : ∀ a : G,
        (K a : ℂ) * (∏ ψ ∈ S, ((c : ℂ) + ↑(d ψ * ψ a).re)) =
          ∑ t ∈ S.powerset,
            ((∑ u ∈ t.powerset,
              ((∏ ψ ∈ u, d ψ) * (∏ ψ ∈ t \ u, conj (d ψ))) *
                ((K a : ℂ) * conj ((∑ ψ ∈ t \ u, ψ - ∑ ψ ∈ u, ψ) a))) /
              (2 : ℂ) ^ t.card) * ((c : ℂ) ^ (S \ t).card) := by
      intro a
      have h_re : ∀ ψ ∈ S,
          (c : ℂ) + ↑(d ψ * ψ a).re = ((d ψ * ψ a + conj (d ψ * ψ a)) / 2) + (c : ℂ) := by
        intro ψ _
        rw [Complex.re_eq_add_conj, add_comm]
      rw [Finset.prod_congr rfl h_re, Finset.prod_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.prod_const, Finset.prod_div_distrib, Finset.prod_const, Finset.prod_add]
      have h_inner :
          (∑ u ∈ t.powerset, (∏ ψ ∈ u, d ψ * ψ a) * (∏ ψ ∈ t \ u, conj (d ψ * ψ a))) =
            ∑ u ∈ t.powerset,
              ((∏ ψ ∈ u, d ψ) * (∏ ψ ∈ t \ u, conj (d ψ))) *
                conj ((∑ ψ ∈ t \ u, ψ - ∑ ψ ∈ u, ψ) a) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        simp_rw [map_mul, Finset.prod_mul_distrib]
        rw [mul_mul_mul_comm, prod_apply_mul_prod_conj_eq_conj_sub]
      rw [h_inner]
      have h_alg :
          (K a : ℂ) *
            ((∑ u ∈ t.powerset,
              ((∏ ψ ∈ u, d ψ) * (∏ ψ ∈ t \ u, conj (d ψ))) *
                conj ((∑ ψ ∈ t \ u, ψ - ∑ ψ ∈ u, ψ) a)) /
              (2 : ℂ) ^ t.card * (c : ℂ) ^ (S \ t).card) =
          ((K a : ℂ) * ∑ u ∈ t.powerset,
              ((∏ ψ ∈ u, d ψ) * (∏ ψ ∈ t \ u, conj (d ψ))) *
                conj ((∑ ψ ∈ t \ u, ψ - ∑ ψ ∈ u, ψ) a)) /
              (2 : ℂ) ^ t.card * (c : ℂ) ^ (S \ t).card := by ring
      rw [h_alg, Finset.mul_sum]
      congr 2
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      ring
    simp_rw [h_pt, Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    dsimp [outer, term]
    rw [← Finset.expect_mul, ← Finset.expect_div, Finset.expect_sum_comm]
    congr 2
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.mul_expect]
    rfl
  have h_prod_d_le : ∀ t ∈ S.powerset, ∀ u ∈ t.powerset,
      ‖(∏ ψ ∈ u, d ψ) * (∏ ψ ∈ t \ u, conj (d ψ))‖ ≤ 1 := by
    intro t ht u hu
    have htS : t ⊆ S := Finset.mem_powerset.mp ht
    have hut : u ⊆ t := Finset.mem_powerset.mp hu
    rw [norm_mul, norm_prod, norm_prod]
    have h1 : (∏ ψ ∈ u, ‖d ψ‖) ≤ 1 :=
      Finset.prod_le_one (fun _ _ ↦ norm_nonneg _) (fun ψ hψ ↦ hd ψ (htS (hut hψ)))
    have h2 : (∏ ψ ∈ t \ u, ‖conj (d ψ)‖) ≤ 1 :=
      Finset.prod_le_one (fun _ _ ↦ norm_nonneg _) (fun ψ hψ ↦ by
        rw [RCLike.norm_conj]
        exact hd ψ (htS (Finset.sdiff_subset hψ)))
    nlinarith [Finset.prod_nonneg (s := u) (fun ψ _ ↦ norm_nonneg (d ψ)),
      Finset.prod_nonneg (s := t \ u) (fun ψ _ ↦ norm_nonneg (conj (d ψ)))]
  have h_c_pow_le : ∀ t ∈ S.powerset, ‖(c : ℂ) ^ (S \ t).card‖ ≤ c ^ S.card := by
    intro t _
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hc_nonneg]
    exact pow_le_pow_right₀ hc (Finset.card_le_card Finset.sdiff_subset)
  have h_outer_empty : ‖outer ∅‖ ≤ c ^ S.card := by
    dsimp [outer, term]
    simp only [Finset.sum_singleton, Finset.prod_empty, Finset.sdiff_empty,
      one_mul, sub_self, pow_zero, div_one, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hc_nonneg]
    exact mul_le_of_le_one_left (by positivity) hK0
  have h_outer_ne : ∀ t ∈ S.powerset.erase ∅,
      ‖outer t‖ ≤ (1 / 2 : ℝ) ^ S.card * c ^ S.card := by
    intro t ht_erase
    have ht_ne : t.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase ht_erase)
    have ht_pow : t ∈ S.powerset := Finset.mem_of_mem_erase ht_erase
    have h_term_le : ∀ u ∈ t.powerset, ‖term t u‖ ≤ (1 / 2 : ℝ) ^ S.card := by
      intro u hu
      dsimp [term]
      rw [norm_mul]
      have h_not_Δ : (∑ ψ ∈ t \ u, ψ - ∑ ψ ∈ u, ψ) ∉ Δ := hS t ht_pow ht_ne u hu
      calc
        ‖(∏ ψ ∈ u, d ψ) * (∏ ψ ∈ t \ u, conj (d ψ))‖ *
            ‖fourierCoeff K (∑ ψ ∈ t \ u, ψ - ∑ ψ ∈ u, ψ)‖
          ≤ 1 * ((1 / 2 : ℝ) ^ S.card) := by
            gcongr
            · exact h_prod_d_le t ht_pow u hu
            · exact hKΔ _ h_not_Δ
        _ = (1 / 2 : ℝ) ^ S.card := one_mul _
    dsimp [outer]
    rw [norm_mul, norm_div, norm_pow, RCLike.norm_ofNat]
    have h_sum_u : ‖∑ u ∈ t.powerset, term t u‖ / (2 : ℝ) ^ t.card ≤ (1 / 2 : ℝ) ^ S.card := by
      rw [div_le_iff₀ (by positivity)]
      calc
        ‖∑ u ∈ t.powerset, term t u‖
          ≤ ∑ u ∈ t.powerset, ‖term t u‖ := norm_sum_le _ _
        _ ≤ ∑ _u ∈ t.powerset, (1 / 2 : ℝ) ^ S.card := Finset.sum_le_sum h_term_le
        _ = (1 / 2 : ℝ) ^ S.card * (2 : ℝ) ^ t.card := by
            simp [Finset.card_powerset, mul_comm]
    exact mul_le_mul h_sum_u (h_c_pow_le t ht_pow) (norm_nonneg _) (by positivity)
  have h_real_le_norm : E_real ≤ ‖(E_real : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self E_real
  have h_real_le_sum : E_real ≤ ‖∑ t ∈ S.powerset, outer t‖ := by
    rwa [h_expand] at h_real_le_norm
  have h_empty_mem : (∅ : Finset (AddChar G ℂ)) ∈ S.powerset := by
    exact Finset.empty_mem_powerset S
  have h_split_sum : (∑ t ∈ S.powerset, outer t) =
      outer ∅ + ∑ t ∈ S.powerset.erase ∅, outer t := by
    exact (Finset.add_sum_erase S.powerset outer h_empty_mem).symm
  have h_card_erase : ((S.powerset.erase ∅).card : ℝ) ≤ (2 : ℝ) ^ S.card := by
    have h_le : (S.powerset.erase ∅).card ≤ S.powerset.card := Finset.card_erase_le
    rw [Finset.card_powerset] at h_le
    exact_mod_cast h_le
  calc
    E_real
      ≤ ‖outer ∅ + ∑ t ∈ S.powerset.erase ∅, outer t‖ := by
        rw [← h_split_sum]
        exact h_real_le_sum
    _ ≤ ‖outer ∅‖ + ‖∑ t ∈ S.powerset.erase ∅, outer t‖ := norm_add_le _ _
    _ ≤ c ^ S.card + ∑ t ∈ S.powerset.erase ∅, ‖outer t‖ :=
        add_le_add h_outer_empty (norm_sum_le _ _)
    _ ≤ c ^ S.card + ∑ _t ∈ S.powerset.erase ∅, ((1 / 2 : ℝ) ^ S.card * c ^ S.card) :=
        add_le_add le_rfl (Finset.sum_le_sum h_outer_ne)
    _ = c ^ S.card + ((S.powerset.erase ∅).card : ℝ) * ((1 / 2 : ℝ) ^ S.card * c ^ S.card) := by
        simp
    _ ≤ c ^ S.card + (2 : ℝ) ^ S.card * ((1 / 2 : ℝ) ^ S.card * c ^ S.card) := by
        gcongr
    _ = 2 * c ^ S.card := by
        have h_cancel : (2 : ℝ) ^ S.card * (1 / 2 : ℝ) ^ S.card = 1 := by
          rw [← mul_pow]
          norm_num
        linear_combination (c ^ S.card) * h_cancel

/-- **Local Chang-Sanders Bound for a Relatively Dissociated Subset:**
If `X ⊆ bohrSet Γ (ρ / 2)` is nonempty, `W ⊆ bohrSet Γ ρ_W` is nonempty, `S ⊆ largeSpectrum X η`
(`0 < η ≤ 1`) is nonempty and `largeSpectrum W (1 / 2)`-dissociated, and `S.card * ρ_W ≤ ρ / 2`, then
`(X.card : ℝ) * Real.exp ((η ^ 2 / 4) * (S.card : ℝ)) ≤ 2 * ((bohrSet Γ ρ).card : ℝ)`. -/
theorem local_chang_relAddDissociated_bound
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Γ : Finset (AddChar G ℂ)) {ρ ρ_W : ℝ} (hρ : 0 ≤ ρ)
    {X W : Finset G} (hX : X.Nonempty) (hX_sub : X ⊆ bohrSet Γ (ρ / 2))
    (hW : W.Nonempty) (hW_sub : W ⊆ bohrSet Γ ρ_W)
    {S : Finset (AddChar G ℂ)} (hS_ne : S.Nonempty)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hS_spec : ∀ ψ ∈ S, η ≤ ‖fourierCoeff (muSet X) ψ‖)
    (hS_diss : RelAddDissociated (largeSpectrum W (1 / 2)) S)
    (h_rad : (S.card : ℝ) * ρ_W ≤ ρ / 2) :
    (X.card : ℝ) * Real.exp ((η ^ 2 / 4) * (S.card : ℝ)) ≤
      2 * ((bohrSet Γ ρ).card : ℝ) := by
  let V := bohrSet Γ ρ
  have hV_ne : V.Nonempty := bohrSet_nonempty Γ hρ
  have hV_pos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hV_ne.card_pos
  have hX_pos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast hX.card_pos
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    have : Nonempty G := ⟨hX.choose⟩
    positivity
  let n : ℕ := S.card - 1
  have hn_succ : n + 1 = S.card := Nat.sub_add_cancel hS_ne.card_pos
  let H : G → ℝ := iterConv (muSet W) n (muSet W)
  let K : G → ℝ := nCorr (muSet V) H
  have hK_nonneg : ∀ a : G, 0 ≤ K a := by
    intro a
    dsimp [K, nCorr]
    exact Finset.expect_nonneg fun y _ ↦
      mul_nonneg (muSet_nonneg V y) (iterConv_muSet_nonneg W n (y + a))
  have hK_on_X : ∀ a ∈ X, K a = (Fintype.card G : ℝ) / (V.card : ℝ) := by
    intro a ha
    have ha_half : a ∈ bohrSet Γ (ρ / 2) := hX_sub ha
    have h_rad_n : ((n + 1 : ℕ) : ℝ) * ρ_W ≤ ρ / 2 := by
      rwa [hn_succ]
    exact nCorr_bohrSet_iterConv_eq Γ hW hW_sub n h_rad_n ha_half
  have hK0 : ‖fourierCoeff K 0‖ ≤ 1 := by
    dsimp [K, H]
    rw [fourierCoeff_nCorr, fourierCoeff_iterConv, norm_mul, RCLike.norm_conj,
      norm_mul, norm_pow]
    have h1 := norm_fourierCoeff_muSet_le_one V 0
    have h2 := norm_fourierCoeff_muSet_le_one W 0
    have h2_pow : ‖fourierCoeff (muSet W) 0‖ ^ n ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) h2
    have h2_mul : ‖fourierCoeff (muSet W) 0‖ ^ n * ‖fourierCoeff (muSet W) 0‖ ≤ 1 :=
      mul_le_one₀ h2_pow (norm_nonneg _) h2
    exact mul_le_one₀ h1 (by positivity) h2_mul
  have hKΔ : ∀ φ ∉ largeSpectrum W (1 / 2), ‖fourierCoeff K φ‖ ≤ (1 / 2 : ℝ) ^ S.card := by
    intro φ hφ
    rw [← hn_succ]
    exact norm_fourierCoeff_nCorr_iterConv_le V W n hφ
  let t : ℝ := η / 2
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  let u : AddChar G ℂ → ℂ := fun ψ ↦
    fourierCoeff (muSet X) ψ / (‖fourierCoeff (muSet X) ψ‖ : ℂ)
  have hu_norm : ∀ ψ : AddChar G ℂ, ‖u ψ‖ ≤ 1 := by
    intro ψ
    dsimp [u]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    by_cases h0 : ‖fourierCoeff (muSet X) ψ‖ = 0
    · simp [h0]
    · exact le_of_eq (div_self h0)
  have hu_re_le : ∀ (ψ : AddChar G ℂ) (a : G), |(u ψ * ψ a).re| ≤ 1 := by
    intro ψ a
    refine (Complex.abs_re_le_norm (u ψ * ψ a)).trans ?_
    rw [norm_mul, ψ.norm_apply, mul_one]
    exact hu_norm ψ
  have hu_expect : ∀ ψ ∈ S, η ≤ 𝔼 a ∈ X, (u ψ * ψ a).re := by
    intro ψ hψ
    have h_norm_ge : η ≤ ‖fourierCoeff (muSet X) ψ‖ := hS_spec ψ hψ
    have h_norm_pos : 0 < ‖fourierCoeff (muSet X) ψ‖ := lt_of_lt_of_le hη0 h_norm_ge
    have h_pt : ∀ a : G,
        (u ψ * ψ a).re = (fourierCoeff (muSet X) ψ * ψ a).re / ‖fourierCoeff (muSet X) ψ‖ := by
      intro a
      dsimp [u]
      rw [div_mul_eq_mul_div, Complex.div_ofReal_re]
    simp_rw [h_pt, ← Finset.expect_div, expect_re_fourierCoeff_mul, sq,
      mul_div_cancel_right₀ _ h_norm_pos.ne']
    exact h_norm_ge
  let Z : G → ℝ := fun a ↦ ∑ ψ ∈ S, t * (u ψ * ψ a).re
  have hZ_expect : (η ^ 2 / 2) * (S.card : ℝ) ≤ 𝔼 a ∈ X, Z a := by
    dsimp [Z]
    rw [Finset.expect_sum_comm]
    calc
      (η ^ 2 / 2) * (S.card : ℝ)
        = ∑ _ψ ∈ S, (t * η) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          dsimp [t]
          ring
      _ ≤ ∑ ψ ∈ S, 𝔼 a ∈ X, t * (u ψ * ψ a).re := by
          refine Finset.sum_le_sum fun ψ hψ ↦ ?_
          rw [← Finset.mul_expect]
          gcongr
          exact hu_expect ψ hψ
  let d_vec : AddChar G ℂ → ℂ := fun ψ ↦ (t : ℂ) * u ψ
  have hd_norm : ∀ ψ ∈ S, ‖d_vec ψ‖ ≤ 1 := by
    intro ψ _
    dsimp [d_vec]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
    nlinarith [hu_norm ψ, norm_nonneg (u ψ)]
  have h_pt_exp : ∀ a : G,
      Real.exp (Z a) ≤ ∏ ψ ∈ S, ((1 + t ^ 2) + (d_vec ψ * ψ a).re) := by
    intro a
    dsimp [Z, d_vec]
    rw [Real.exp_sum]
    refine Finset.prod_le_prod (fun _ _ ↦ Real.exp_nonneg _) (fun ψ _ ↦ ?_)
    have h_mul_re : ((t : ℂ) * u ψ * ψ a).re = t * (u ψ * ψ a).re := by
      rw [mul_assoc, Complex.re_ofReal_mul]
    rw [h_mul_re]
    exact exp_le_one_add_sq_add (hu_re_le ψ a) ht0 ht1
  have h_exp_K :
      (𝔼 a : G, K a * Real.exp (Z a)) ≤ 2 * Real.exp (t ^ 2 * (S.card : ℝ)) := by
    calc
      (𝔼 a : G, K a * Real.exp (Z a))
        ≤ 𝔼 a : G, K a * (∏ ψ ∈ S, ((1 + t ^ 2) + (d_vec ψ * ψ a).re)) := by
          refine Finset.expect_le_expect fun a _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (h_pt_exp a) (hK_nonneg a)
      _ ≤ 2 * (1 + t ^ 2) ^ S.card :=
          expect_mul_prod_le_of_relAddDissociated hS_diss K hK0 hKΔ (by linarith [sq_nonneg t]) d_vec hd_norm
      _ ≤ 2 * (Real.exp (t ^ 2)) ^ S.card := by
          gcongr
          linarith [Real.add_one_le_exp (t ^ 2)]
      _ = 2 * Real.exp (t ^ 2 * (S.card : ℝ)) := by
          rw [← Real.exp_nat_mul, mul_comm (t ^ 2)]
  have h_lhs_le :
      ((X.card : ℝ) / (V.card : ℝ)) * Real.exp ((η ^ 2 / 2) * (S.card : ℝ)) ≤
        2 * Real.exp (t ^ 2 * (S.card : ℝ)) := by
    have h_sum_X :
        ((X.card : ℝ) / (V.card : ℝ)) * (𝔼 a ∈ X, Real.exp (Z a)) =
          (∑ a ∈ X, K a * Real.exp (Z a)) / (Fintype.card G : ℝ) := by
      rw [Finset.expect_eq_sum_div_card]
      have h_congr :
          ∑ a ∈ X, K a * Real.exp (Z a) =
            ((Fintype.card G : ℝ) / (V.card : ℝ)) * ∑ a ∈ X, Real.exp (Z a) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [hK_on_X a ha]
      rw [h_congr]
      field_simp [hV_pos.ne', hX_pos.ne', hG_pos.ne']
    calc
      ((X.card : ℝ) / (V.card : ℝ)) * Real.exp ((η ^ 2 / 2) * (S.card : ℝ))
        ≤ ((X.card : ℝ) / (V.card : ℝ)) * Real.exp (𝔼 a ∈ X, Z a) := by gcongr
      _ ≤ ((X.card : ℝ) / (V.card : ℝ)) * (𝔼 a ∈ X, Real.exp (Z a)) := by
          gcongr
          exact expect_exp_le hX Z
      _ = (∑ a ∈ X, K a * Real.exp (Z a)) / (Fintype.card G : ℝ) := h_sum_X
      _ ≤ (∑ a : G, K a * Real.exp (Z a)) / (Fintype.card G : ℝ) := by
          gcongr
          · intro a _ _
            exact mul_nonneg (hK_nonneg a) (Real.exp_nonneg _)
          · exact Finset.subset_univ X
      _ = 𝔼 a : G, K a * Real.exp (Z a) := (Fintype.expect_eq_sum_div_card _).symm
      _ ≤ 2 * Real.exp (t ^ 2 * (S.card : ℝ)) := h_exp_K
  rw [div_mul_eq_mul_div, div_le_iff₀ hV_pos] at h_lhs_le
  have h_exp_split : Real.exp ((η ^ 2 / 2) * (S.card : ℝ)) =
      Real.exp ((η ^ 2 / 4) * (S.card : ℝ)) * Real.exp (t ^ 2 * (S.card : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [t]
    ring
  rw [h_exp_split, ← mul_assoc] at h_lhs_le
  have h_exp_pos : 0 < Real.exp (t ^ 2 * (S.card : ℝ)) := Real.exp_pos _
  exact le_of_mul_le_mul_right (by linarith) h_exp_pos

lemma zero_mem_largeSpectrum {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {W : Finset G} (hW : W.Nonempty) {η : ℝ} (hη1 : η ≤ 1) :
    (0 : AddChar G ℂ) ∈ largeSpectrum W η := by
  simp only [largeSpectrum, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [fourierCoeff_muSet]
  simp [Finset.expect_const hW, hη1]

lemma neg_mem_largeSpectrum {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {W : Finset G} {η : ℝ} {φ : AddChar G ℂ} (hφ : φ ∈ largeSpectrum W η) :
    -φ ∈ largeSpectrum W η := by
  simp only [largeSpectrum, Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢
  rwa [norm_fourierCoeff_neg]

/-- **Local Chang-Sanders Spanning Theorem:**
Given `Γ : Finset (AddChar G ℂ)`, `0 ≤ ρ`, `X ⊆ bohrSet Γ (ρ / 2)` nonempty, and `0 < η ≤ 1`,
let `d = ⌊(4 / η ^ 2) * Real.log (2 * (bohrSet Γ ρ).card / X.card)⌋₊`.
For any nonempty `W ⊆ bohrSet Γ ρ_W` with `0 ≤ ρ_W` and `(d + 1) * ρ_W ≤ ρ / 2`, there exists
`Λ ⊆ largeSpectrum X η` with `Λ.card ≤ d` and
`(X.card : ℝ) * Real.exp ((η ^ 2 / 4) * (Λ.card : ℝ)) ≤ 2 * ((bohrSet Γ ρ).card : ℝ)` such that
`∀ ψ ∈ largeSpectrum X η, ∃ ψ₁ ∈ Finset.addSpan Λ, ∃ φ ∈ largeSpectrum W (1 / 2), ψ = ψ₁ + φ`. -/
theorem exists_relAddSpan_largeSpectrum
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Γ : Finset (AddChar G ℂ)) {ρ ρ_W : ℝ} (hρ : 0 ≤ ρ) (_hρ_W : 0 ≤ ρ_W)
    {X W : Finset G} (hX : X.Nonempty) (hX_sub : X ⊆ bohrSet Γ (ρ / 2))
    (hW : W.Nonempty) (hW_sub : W ⊆ bohrSet Γ ρ_W)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (h_rad : ((⌊(4 / η ^ 2) * Real.log (2 * ((bohrSet Γ ρ).card : ℝ) / (X.card : ℝ))⌋₊ + 1 : ℕ) : ℝ) *
      ρ_W ≤ ρ / 2) :
    let d : ℕ := ⌊(4 / η ^ 2) * Real.log (2 * ((bohrSet Γ ρ).card : ℝ) / (X.card : ℝ))⌋₊
    ∃ Λ ⊆ largeSpectrum X η,
      Λ.card ≤ d ∧
      (X.card : ℝ) * Real.exp ((η ^ 2 / 4) * (Λ.card : ℝ)) ≤ 2 * ((bohrSet Γ ρ).card : ℝ) ∧
      ∀ ψ ∈ largeSpectrum X η,
        ∃ ψ₁ ∈ Finset.addSpan Λ, ∃ φ ∈ largeSpectrum W (1 / 2), ψ = ψ₁ + φ := by
  intro d
  let V := bohrSet Γ ρ
  let S₀ := largeSpectrum X η
  let Δ := largeSpectrum W (1 / 2)
  have hX_pos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast hX.card_pos
  have hX_le_V : (X.card : ℝ) ≤ (V.card : ℝ) := by
    have h_sub : X ⊆ V := hX_sub.trans (bohrSet_mono Γ (by linarith))
    exact_mod_cast Finset.card_le_card h_sub
  have h_ratio_ge_one : 1 ≤ 2 * (V.card : ℝ) / (X.card : ℝ) := by
    rw [one_le_div hX_pos]
    linarith
  have h_log_nonneg : 0 ≤ Real.log (2 * (V.card : ℝ) / (X.card : ℝ)) :=
    Real.log_nonneg h_ratio_ge_one
  have h_diss_le : ∀ S' ⊆ S₀, RelAddDissociated Δ S' → S'.card ≤ d := by
    intro S' hS' h_diss
    obtain rfl | hS'_ne := S'.eq_empty_or_nonempty
    · simp
    by_contra! h_gt
    have hd1_le : d + 1 ≤ S'.card := h_gt
    obtain ⟨S'', hS''_sub, hS''_card⟩ := Finset.exists_subset_card_eq hd1_le
    have hS''_ne : S''.Nonempty := by
      rw [← Finset.card_pos, hS''_card]
      omega
    have hS''_S₀ : S'' ⊆ S₀ := hS''_sub.trans hS'
    have hS''_spec : ∀ ψ ∈ S'', η ≤ ‖fourierCoeff (muSet X) ψ‖ :=
      fun ψ hψ ↦ (Finset.mem_filter.mp (hS''_S₀ hψ)).2
    have hS''_diss : RelAddDissociated Δ S'' := h_diss.subset hS''_sub
    have hS''_rad : (S''.card : ℝ) * ρ_W ≤ ρ / 2 := by
      rw [hS''_card]
      exact h_rad
    have h_chang := local_chang_relAddDissociated_bound Γ hρ hX hX_sub hW hW_sub
      hS''_ne hη0 hη1 hS''_spec hS''_diss hS''_rad
    have h_exp_le : Real.exp ((η ^ 2 / 4) * (S''.card : ℝ)) ≤
        2 * (V.card : ℝ) / (X.card : ℝ) := by
      rw [le_div_iff₀ hX_pos, mul_comm]
      exact h_chang
    have h_log_le : (η ^ 2 / 4) * (S''.card : ℝ) ≤
        Real.log (2 * (V.card : ℝ) / (X.card : ℝ)) := by
      rw [← Real.log_exp ((η ^ 2 / 4) * (S''.card : ℝ))]
      exact Real.log_le_log (Real.exp_pos _) h_exp_le
    have h_card_real : (S''.card : ℝ) ≤
        (4 / η ^ 2) * Real.log (2 * (V.card : ℝ) / (X.card : ℝ)) := by
      have hη2_pos : 0 < η ^ 2 / 4 := by positivity
      have h_inv : 4 / η ^ 2 = (η ^ 2 / 4)⁻¹ := by ring
      rw [h_inv, ← div_eq_inv_mul, le_div_iff₀ hη2_pos, mul_comm]
      exact h_log_le
    have h_le_d : S''.card ≤ d := Nat.le_floor h_card_real
    omega
  have h0_Δ : (0 : AddChar G ℂ) ∈ Δ := zero_mem_largeSpectrum hW (by norm_num)
  have hneg_Δ : ∀ φ ∈ Δ, -φ ∈ Δ := fun _ hφ ↦ neg_mem_largeSpectrum hφ
  obtain ⟨Λ, hΛ_sub, hΛ_card, hΛ_span⟩ :=
    exists_subset_relAddSpan_card_le h0_Δ hneg_Δ h_diss_le
  have h_d_real : (Λ.card : ℝ) ≤
      (4 / η ^ 2) * Real.log (2 * (V.card : ℝ) / (X.card : ℝ)) := by
    refine (Nat.cast_le.mpr hΛ_card).trans ?_
    exact Nat.floor_le (by positivity)
  have h_exp_arg : (η ^ 2 / 4) * (Λ.card : ℝ) ≤
      Real.log (2 * (V.card : ℝ) / (X.card : ℝ)) := by
    calc
      (η ^ 2 / 4) * (Λ.card : ℝ)
        ≤ (η ^ 2 / 4) * ((4 / η ^ 2) * Real.log (2 * (V.card : ℝ) / (X.card : ℝ))) := by
          gcongr
      _ = Real.log (2 * (V.card : ℝ) / (X.card : ℝ)) := by
          field_simp [hη0.ne']
  have h_exp_le : (X.card : ℝ) * Real.exp ((η ^ 2 / 4) * (Λ.card : ℝ)) ≤
      2 * (V.card : ℝ) := by
    calc
      (X.card : ℝ) * Real.exp ((η ^ 2 / 4) * (Λ.card : ℝ))
        ≤ (X.card : ℝ) * Real.exp (Real.log (2 * (V.card : ℝ) / (X.card : ℝ))) := by
          gcongr
      _ = (X.card : ℝ) * (2 * (V.card : ℝ) / (X.card : ℝ)) := by
          rw [Real.exp_log (lt_of_lt_of_le zero_lt_one h_ratio_ge_one)]
      _ = 2 * (V.card : ℝ) := mul_div_cancel₀ _ hX_pos.ne'
  exact ⟨Λ, hΛ_sub, hΛ_card, h_exp_le, hΛ_span⟩

/- ### 6. Local Spectral Multiplier Bound and Local Bogolyubov Smoothing -/

/-- Pointwise character bound on `bohrSet (Γ ∪ Λ) δ` for `ψ = ψ₁ + φ` with `ψ₁ ∈ addSpan Λ`
and `φ ∈ largeSpectrum (bohrSet Γ ρ_W) (1 / 2)`. -/
lemma norm_apply_sub_one_le_of_relAddSpan
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Γ Λ : Finset (AddChar G ℂ)) {ρ_W δ ε : ℝ} (hδ : 0 ≤ δ) (hδ_le : δ ≤ ρ_W)
    (h_reg : ((bohrSet Γ ρ_W).card : ℝ) ≤ (1 + ε / 4) * ((bohrSet Γ (ρ_W - δ)).card : ℝ))
    {ψ₁ φ : AddChar G ℂ} (hψ₁ : ψ₁ ∈ Finset.addSpan Λ)
    (hφ : φ ∈ largeSpectrum (bohrSet Γ ρ_W) (1 / 2))
    {x : G} (hx : x ∈ bohrSet (Γ ∪ Λ) δ) :
    ‖(ψ₁ + φ) x - 1‖ ≤ (Λ.card : ℝ) * δ + ε := by
  have hx_Γ : x ∈ bohrSet Γ δ := bohrSet_anti_left Finset.subset_union_left δ hx
  have hx_Λ : x ∈ bohrSet Λ δ := bohrSet_anti_left Finset.subset_union_right δ hx
  have h1 := norm_apply_sub_one_le_of_mem_addSpan hψ₁ hx_Λ
  have h2 := norm_apply_sub_one_le_of_mem_largeSpectrum_bohrSet Γ hδ hδ_le h_reg hφ hx_Γ
  have h_split : (ψ₁ + φ) x - 1 = (ψ₁ x - 1) * φ x + (φ x - 1) := by
    rw [AddChar.add_apply]
    ring
  rw [h_split]
  calc
    ‖(ψ₁ x - 1) * φ x + (φ x - 1)‖
      ≤ ‖(ψ₁ x - 1) * φ x‖ + ‖φ x - 1‖ := norm_add_le _ _
    _ = ‖ψ₁ x - 1‖ + ‖φ x - 1‖ := by rw [norm_mul, φ.norm_apply, mul_one]
    _ ≤ (Λ.card : ℝ) * δ + ε := add_le_add h1 h2

/-- Fourier coefficient bound on `V_new = bohrSet (Γ ∪ Λ) δ` for `ψ` covered by
`addSpan Λ + largeSpectrum (bohrSet Γ ρ_W) (1 / 2)`. -/
lemma norm_one_sub_fourierCoeff_bohrSet_rel_le
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Γ Λ : Finset (AddChar G ℂ)) {ρ_W δ ε : ℝ} (hδ : 0 ≤ δ) (hδ_le : δ ≤ ρ_W)
    (h_reg : ((bohrSet Γ ρ_W).card : ℝ) ≤ (1 + ε / 4) * ((bohrSet Γ (ρ_W - δ)).card : ℝ))
    {ψ : AddChar G ℂ}
    (hψ : ∃ ψ₁ ∈ Finset.addSpan Λ, ∃ φ ∈ largeSpectrum (bohrSet Γ ρ_W) (1 / 2), ψ = ψ₁ + φ) :
    ‖1 - fourierCoeff (muSet (bohrSet (Γ ∪ Λ) δ)) ψ‖ ≤ (Λ.card : ℝ) * δ + ε := by
  rcases hψ with ⟨ψ₁, hψ₁, φ, hφ, rfl⟩
  let V := bohrSet (Γ ∪ Λ) δ
  have hV : V.Nonempty := bohrSet_nonempty (Γ ∪ Λ) hδ
  have hV_pos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hV.card_pos
  have h_fc : fourierCoeff (muSet V) (ψ₁ + φ) = 𝔼 x ∈ V, conj ((ψ₁ + φ) x) :=
    fourierCoeff_muSet V (ψ₁ + φ)
  have h_one : (1 : ℂ) = 𝔼 _x ∈ V, (1 : ℂ) := (Finset.expect_const hV (1 : ℂ)).symm
  rw [h_fc, h_one, ← Finset.expect_sub_distrib, Finset.expect_eq_sum_div_card,
    norm_div, RCLike.norm_natCast, div_le_iff₀ hV_pos]
  calc
    ‖∑ x ∈ V, (1 - conj ((ψ₁ + φ) x))‖
      ≤ ∑ x ∈ V, ‖1 - conj ((ψ₁ + φ) x)‖ := norm_sum_le _ _
    _ = ∑ x ∈ V, ‖(ψ₁ + φ) x - 1‖ := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have h_eq : 1 - conj ((ψ₁ + φ) x) = -conj ((ψ₁ + φ) x - 1) := by simp
        rw [h_eq, norm_neg, RCLike.norm_conj]
    _ ≤ ∑ _x ∈ V, ((Λ.card : ℝ) * δ + ε) :=
        Finset.sum_le_sum (fun x hx ↦ norm_apply_sub_one_le_of_relAddSpan Γ Λ hδ hδ_le h_reg hψ₁ hφ hx)
    _ = ((Λ.card : ℝ) * δ + ε) * (V.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Uniform spectral multiplier bound for `V_new = bohrSet (Γ ∪ Λ) δ` across all characters `ψ`. -/
lemma norm_pow_mul_one_sub_fourierCoeff_bohrSet_rel_le
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (X : Finset G) (Γ Λ : Finset (AddChar G ℂ)) {ρ_W δ ε : ℝ}
    (hδ : 0 ≤ δ) (hδ_le : δ ≤ ρ_W) (hε : 0 ≤ ε)
    (h_reg : ((bohrSet Γ ρ_W).card : ℝ) ≤ (1 + ε / 4) * ((bohrSet Γ (ρ_W - δ)).card : ℝ))
    (hΛ : ∀ ψ ∈ largeSpectrum X (1 / 2),
      ∃ ψ₁ ∈ Finset.addSpan Λ, ∃ φ ∈ largeSpectrum (bohrSet Γ ρ_W) (1 / 2), ψ = ψ₁ + φ)
    (t : ℕ) (ψ : AddChar G ℂ) :
    ‖fourierCoeff (muSet X) ψ‖ ^ t * ‖1 - fourierCoeff (muSet (bohrSet (Γ ∪ Λ) δ)) ψ‖ ≤
      (Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t := by
  let V := bohrSet (Γ ∪ Λ) δ
  by_cases h_mem : ψ ∈ largeSpectrum X (1 / 2)
  · have h_bohr := norm_one_sub_fourierCoeff_bohrSet_rel_le Γ Λ hδ hδ_le h_reg (hΛ ψ h_mem)
    have h_pow : ‖fourierCoeff (muSet X) ψ‖ ^ t ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (norm_fourierCoeff_muSet_le_one X ψ)
    have h_pos : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ t := by positivity
    calc
      ‖fourierCoeff (muSet X) ψ‖ ^ t * ‖1 - fourierCoeff (muSet V) ψ‖
        ≤ 1 * ((Λ.card : ℝ) * δ + ε) := by
          gcongr
      _ = (Λ.card : ℝ) * δ + ε := one_mul _
      _ ≤ (Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t := le_add_of_nonneg_right h_pos
  · have h_lt : ‖fourierCoeff (muSet X) ψ‖ < 1 / 2 := by
      simp only [largeSpectrum, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at h_mem
      exact h_mem
    have h_pow : ‖fourierCoeff (muSet X) ψ‖ ^ t ≤ 1 / (2 : ℝ) ^ t := by
      rw [← one_div_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h_lt.le t
    have h_two : ‖1 - fourierCoeff (muSet V) ψ‖ ≤ 2 := by
      calc
        ‖1 - fourierCoeff (muSet V) ψ‖
          ≤ ‖(1 : ℂ)‖ + ‖fourierCoeff (muSet V) ψ‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by
            rw [norm_one]
            linarith [norm_fourierCoeff_muSet_le_one V ψ]
        _ = 2 := by norm_num
    have h_pos : 0 ≤ (Λ.card : ℝ) * δ + ε := by positivity
    calc
      ‖fourierCoeff (muSet X) ψ‖ ^ t * ‖1 - fourierCoeff (muSet V) ψ‖
        ≤ (1 / (2 : ℝ) ^ t) * 2 := by
          gcongr
      _ = 2 / (2 : ℝ) ^ t := by ring
      _ ≤ (Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t := le_add_of_nonneg_left h_pos

/-- Pointwise Fourier-multiplier perturbation bound on `V_new = bohrSet (Γ ∪ Λ) δ` for a 2-set
convolution `nConv (muSet B₁) (muSet B₂)`. -/
lemma abs_nConv_bohrSet_iterConv_nConv_muSet_sub_rel_le
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (X : Finset G) (Γ Λ : Finset (AddChar G ℂ)) {ρ_W δ ε : ℝ}
    (hδ : 0 ≤ δ) (hδ_le : δ ≤ ρ_W) (hε : 0 ≤ ε)
    (h_reg : ((bohrSet Γ ρ_W).card : ℝ) ≤ (1 + ε / 4) * ((bohrSet Γ (ρ_W - δ)).card : ℝ))
    (hΛ : ∀ ψ ∈ largeSpectrum X (1 / 2),
      ∃ ψ₁ ∈ Finset.addSpan Λ, ∃ φ ∈ largeSpectrum (bohrSet Γ ρ_W) (1 / 2), ψ = ψ₁ + φ)
    {B₁ B₂ : Finset G} (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty)
    (t : ℕ) (y : G) :
    |nConv (muSet (bohrSet (Γ ∪ Λ) δ)) (iterConv (muSet X) t (nConv (muSet B₁) (muSet B₂))) y -
        iterConv (muSet X) t (nConv (muSet B₁) (muSet B₂)) y| ≤
      ((Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t) * ((1 / dens B₁ + 1 / dens B₂) / 2) := by
  let V := bohrSet (Γ ∪ Λ) δ
  let F := nConv (muSet B₁) (muSet B₂)
  let F_t := iterConv (muSet X) t F
  have h_inv := sum_fourierCoeff_mul_apply (nConv (muSet V) F_t - F_t) y
  have h_norm :
      |nConv (muSet V) F_t y - F_t y| =
        ‖∑ ψ : AddChar G ℂ, fourierCoeff (nConv (muSet V) F_t - F_t) ψ * ψ y‖ := by
    rw [h_inv, Pi.sub_apply, Complex.norm_real, Real.norm_eq_abs]
  rw [h_norm]
  have h_term : ∀ ψ : AddChar G ℂ,
      ‖fourierCoeff (nConv (muSet V) F_t - F_t) ψ * ψ y‖ ≤
        ((Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t) * ‖fourierCoeff F ψ‖ := by
    intro ψ
    have h_fc :
        fourierCoeff (nConv (muSet V) F_t - F_t) ψ =
          (fourierCoeff (muSet V) ψ - 1) * (fourierCoeff (muSet X) ψ) ^ t *
            fourierCoeff F ψ := by
      dsimp [F_t]
      rw [fourierCoeff_sub, fourierCoeff_nConv, fourierCoeff_iterConv]
      ring
    rw [h_fc, norm_mul, norm_mul, norm_mul, ψ.norm_apply, mul_one, norm_pow, norm_sub_rev]
    have h_mult := norm_pow_mul_one_sub_fourierCoeff_bohrSet_rel_le X Γ Λ hδ hδ_le hε h_reg hΛ t ψ
    have h_rearrange :
        ‖1 - fourierCoeff (muSet V) ψ‖ * ‖fourierCoeff (muSet X) ψ‖ ^ t * ‖fourierCoeff F ψ‖ =
          (‖fourierCoeff (muSet X) ψ‖ ^ t * ‖1 - fourierCoeff (muSet V) ψ‖) *
            ‖fourierCoeff F ψ‖ := by ring
    rw [h_rearrange]
    exact mul_le_mul_of_nonneg_right h_mult (norm_nonneg _)
  have h_pos : 0 ≤ (Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t := by positivity
  calc
    ‖∑ ψ : AddChar G ℂ, fourierCoeff (nConv (muSet V) F_t - F_t) ψ * ψ y‖
      ≤ ∑ ψ : AddChar G ℂ, ‖fourierCoeff (nConv (muSet V) F_t - F_t) ψ * ψ y‖ :=
        norm_sum_le _ _
    _ ≤ ∑ ψ : AddChar G ℂ, ((Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t) * ‖fourierCoeff F ψ‖ :=
        Finset.sum_le_sum fun ψ _ ↦ h_term ψ
    _ = ((Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t) * ∑ ψ : AddChar G ℂ, ‖fourierCoeff F ψ‖ := by
        rw [← Finset.mul_sum]
    _ ≤ ((Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t) * ((1 / dens B₁ + 1 / dens B₂) / 2) :=
        mul_le_mul_of_nonneg_left (sum_norm_fourierCoeff_nConv_muSet_le hB₁ hB₂) h_pos

/-- **`L^{2m}(G)` Local Bogolyubov Smoothing Bound for `F = nConv (muSet B₁) (muSet B₂)`:**
Combines `t`-fold iterated convolution contraction with `abs_nConv_bohrSet_iterConv_nConv_muSet_sub_rel_le`. -/
theorem expect_nConv_bohrSet_nConv_muSet_sub_pow_two_mul_rel_le
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {X : Finset G} (hX : X.Nonempty) (Γ Λ : Finset (AddChar G ℂ)) {ρ_W δ ε : ℝ}
    (hδ : 0 ≤ δ) (hδ_le : δ ≤ ρ_W) (hε : 0 ≤ ε)
    (h_reg : ((bohrSet Γ ρ_W).card : ℝ) ≤ (1 + ε / 4) * ((bohrSet Γ (ρ_W - δ)).card : ℝ))
    (hΛ : ∀ ψ ∈ largeSpectrum X (1 / 2),
      ∃ ψ₁ ∈ Finset.addSpan Λ, ∃ φ ∈ largeSpectrum (bohrSet Γ ρ_W) (1 / 2), ψ = ψ₁ + φ)
    {B₁ B₂ : Finset G} (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty)
    {m : ℕ} (hm : 0 < m) (t : ℕ) {B₀ : ℝ}
    (hF : ∀ z ∈ X, (𝔼 y : G, (nConv (muSet B₁) (muSet B₂) (y - z) -
      nConv (muSet B₁) (muSet B₂) y) ^ (2 * m)) ≤ B₀) :
    (𝔼 y : G, (nConv (muSet (bohrSet (Γ ∪ Λ) δ)) (nConv (muSet B₁) (muSet B₂)) y -
      nConv (muSet B₁) (muSet B₂) y) ^ (2 * m)) ≤
      (4 : ℝ) ^ (2 * m) *
        (2 * ((t : ℕ) : ℝ) ^ (2 * m) * B₀ +
          (((Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t) *
            ((1 / dens B₁ + 1 / dens B₂) / 2)) ^ (2 * m)) := by
  let V := bohrSet (Γ ∪ Λ) δ
  let F := nConv (muSet B₁) (muSet B₂)
  let F_t := iterConv (muSet X) t F
  let E_mid := ((Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t) * ((1 / dens B₁ + 1 / dens B₂) / 2)
  have h_pt : ∀ y : G,
      (nConv (muSet V) F y - F y) ^ (2 * m) ≤
        (4 : ℝ) ^ (2 * m) *
          ((nConv (muSet V) (F - F_t) y) ^ (2 * m) +
            E_mid ^ (2 * m) +
            (F_t y - F y) ^ (2 * m)) := by
    intro y
    have h3 := sub_pow_two_mul_three_le
      (nConv (muSet V) F y) (nConv (muSet V) F_t y) (F_t y) (F y) m
    have h_sub : nConv (muSet V) F y - nConv (muSet V) F_t y = nConv (muSet V) (F - F_t) y :=
      (nConv_sub (muSet V) F F_t y).symm
    have h_mid : (nConv (muSet V) F_t y - F_t y) ^ (2 * m) ≤ E_mid ^ (2 * m) := by
      have h_abs_pow :
          (nConv (muSet V) F_t y - F_t y) ^ (2 * m) =
            |nConv (muSet V) F_t y - F_t y| ^ (2 * m) := by
        rw [pow_mul, pow_mul, ← sq_abs]
      rw [h_abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_nConv_bohrSet_iterConv_nConv_muSet_sub_rel_le X Γ Λ hδ hδ_le hε h_reg hΛ hB₁ hB₂ t y) (2 * m)
    rw [h_sub] at h3
    refine h3.trans ?_
    gcongr
  have h_iter := expect_iterConv_muSet_sub_pow_two_mul_le hX F hm t hF
  have h_contr :
      (𝔼 y : G, (nConv (muSet V) (F - F_t) y) ^ (2 * m)) ≤
        (t : ℝ) ^ (2 * m) * B₀ := by
    have h_sym : ∀ y : G, (F y - F_t y) ^ (2 * m) = (F_t y - F y) ^ (2 * m) := by
      intro y
      have : F y - F_t y = -(F_t y - F y) := by ring
      rw [this, Even.neg_pow (even_two_mul m)]
    calc
      (𝔼 y : G, (nConv (muSet V) (F - F_t) y) ^ (2 * m))
        ≤ 𝔼 y : G, ((F - F_t) y) ^ (2 * m) :=
          expect_nConv_muSet_pow_two_mul_le V (F - F_t) m
      _ = 𝔼 y : G, (F_t y - F y) ^ (2 * m) :=
          Finset.expect_congr rfl fun y _ ↦ h_sym y
      _ ≤ (t : ℝ) ^ (2 * m) * B₀ := h_iter
  calc
    (𝔼 y : G, (nConv (muSet V) F y - F y) ^ (2 * m))
      ≤ 𝔼 y : G, (4 : ℝ) ^ (2 * m) *
          ((nConv (muSet V) (F - F_t) y) ^ (2 * m) +
            E_mid ^ (2 * m) +
            (F_t y - F y) ^ (2 * m)) :=
        Finset.expect_le_expect fun y _ ↦ h_pt y
    _ = (4 : ℝ) ^ (2 * m) *
          ((𝔼 y : G, (nConv (muSet V) (F - F_t) y) ^ (2 * m)) +
            E_mid ^ (2 * m) +
            (𝔼 y : G, (F_t y - F y) ^ (2 * m))) := by
        rw [← Finset.mul_expect, Finset.expect_add_distrib, Finset.expect_add_distrib,
          Fintype.expect_const]
    _ ≤ (4 : ℝ) ^ (2 * m) *
          ((t : ℝ) ^ (2 * m) * B₀ +
            E_mid ^ (2 * m) +
            (t : ℝ) ^ (2 * m) * B₀) := by
        gcongr
    _ = (4 : ℝ) ^ (2 * m) *
          (2 * (t : ℝ) ^ (2 * m) * B₀ + E_mid ^ (2 * m)) := by
        ring

/-- For `F = nConv (muSet B₁) f` with `𝔼 x : G, (f x) ^ 2 ≤ 1`, the `ℓ¹` sum of its Fourier
coefficients is bounded by `(1 / dens B₁ + 1) / 2 ≤ 1 / dens B₁` via AM-GM and Parseval. -/
lemma sum_norm_fourierCoeff_nConv_muSet_le_of_expect_sq_le_one
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {B₁ : Finset G} (hB₁ : B₁.Nonempty) {f : G → ℝ} (hf : (𝔼 x : G, (f x) ^ 2) ≤ 1) :
    (∑ ψ : AddChar G ℂ, ‖fourierCoeff (nConv (muSet B₁) f) ψ‖) ≤ 1 / dens B₁ := by
  have h_pt : ∀ ψ : AddChar G ℂ,
      ‖fourierCoeff (nConv (muSet B₁) f) ψ‖ ≤
        (‖fourierCoeff (muSet B₁) ψ‖ ^ 2 + ‖fourierCoeff f ψ‖ ^ 2) / 2 := by
    intro ψ
    rw [fourierCoeff_nConv, norm_mul]
    linarith [sq_nonneg (‖fourierCoeff (muSet B₁) ψ‖ - ‖fourierCoeff f ψ‖)]
  have h_dens_le_one : (B₁.dens : ℝ) ≤ 1 := by exact_mod_cast B₁.dens_le_one
  have h_dens_pos : (0 : ℝ) < (B₁.dens : ℝ) := by exact_mod_cast hB₁.dens_pos
  have h_one_le : 1 ≤ 1 / (B₁.dens : ℝ) := (one_le_div h_dens_pos).mpr h_dens_le_one
  calc
    (∑ ψ : AddChar G ℂ, ‖fourierCoeff (nConv (muSet B₁) f) ψ‖)
      ≤ ∑ ψ : AddChar G ℂ,
          (‖fourierCoeff (muSet B₁) ψ‖ ^ 2 + ‖fourierCoeff f ψ‖ ^ 2) / 2 :=
        Finset.sum_le_sum fun ψ _ ↦ h_pt ψ
    _ = ((∑ ψ : AddChar G ℂ, ‖fourierCoeff (muSet B₁) ψ‖ ^ 2) +
          (∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖ ^ 2)) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ = (1 / dens B₁ + (𝔼 x : G, (f x) ^ 2)) / 2 := by
        rw [sum_norm_fourierCoeff_muSet_sq hB₁, sum_norm_fourierCoeff_sq f]
    _ ≤ (1 / dens B₁ + 1) / 2 := by gcongr
    _ ≤ 1 / dens B₁ := by linarith

/-- Pointwise Fourier-multiplier perturbation bound on `V_new = bohrSet (Γ ∪ Λ) δ` for
`F = nConv (muSet B₁) f` with `𝔼 x : G, (f x) ^ 2 ≤ 1`. -/
lemma abs_nConv_bohrSet_iterConv_nConv_muSet_sub_rel_le_of_expect_sq_le_one
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (X : Finset G) (Γ Λ : Finset (AddChar G ℂ)) {ρ_W δ ε : ℝ}
    (hδ : 0 ≤ δ) (hδ_le : δ ≤ ρ_W) (hε : 0 ≤ ε)
    (h_reg : ((bohrSet Γ ρ_W).card : ℝ) ≤ (1 + ε / 4) * ((bohrSet Γ (ρ_W - δ)).card : ℝ))
    (hΛ : ∀ ψ ∈ largeSpectrum X (1 / 2),
      ∃ ψ₁ ∈ Finset.addSpan Λ, ∃ φ ∈ largeSpectrum (bohrSet Γ ρ_W) (1 / 2), ψ = ψ₁ + φ)
    {B₁ : Finset G} (hB₁ : B₁.Nonempty) {f : G → ℝ} (hf : (𝔼 x : G, (f x) ^ 2) ≤ 1)
    (t : ℕ) (y : G) :
    |nConv (muSet (bohrSet (Γ ∪ Λ) δ)) (iterConv (muSet X) t (nConv (muSet B₁) f)) y -
        iterConv (muSet X) t (nConv (muSet B₁) f) y| ≤
      ((Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t) * (1 / dens B₁) := by
  let V := bohrSet (Γ ∪ Λ) δ
  let F := nConv (muSet B₁) f
  let F_t := iterConv (muSet X) t F
  have h_inv := sum_fourierCoeff_mul_apply (nConv (muSet V) F_t - F_t) y
  have h_norm :
      |nConv (muSet V) F_t y - F_t y| =
        ‖∑ ψ : AddChar G ℂ, fourierCoeff (nConv (muSet V) F_t - F_t) ψ * ψ y‖ := by
    rw [h_inv, Pi.sub_apply, Complex.norm_real, Real.norm_eq_abs]
  rw [h_norm]
  have h_term : ∀ ψ : AddChar G ℂ,
      ‖fourierCoeff (nConv (muSet V) F_t - F_t) ψ * ψ y‖ ≤
        ((Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t) * ‖fourierCoeff F ψ‖ := by
    intro ψ
    have h_fc :
        fourierCoeff (nConv (muSet V) F_t - F_t) ψ =
          (fourierCoeff (muSet V) ψ - 1) * (fourierCoeff (muSet X) ψ) ^ t *
            fourierCoeff F ψ := by
      dsimp [F_t]
      rw [fourierCoeff_sub, fourierCoeff_nConv, fourierCoeff_iterConv]
      ring
    rw [h_fc, norm_mul, norm_mul, norm_mul, ψ.norm_apply, mul_one, norm_pow, norm_sub_rev]
    have h_mult := norm_pow_mul_one_sub_fourierCoeff_bohrSet_rel_le X Γ Λ hδ hδ_le hε h_reg hΛ t ψ
    have h_rearrange :
        ‖1 - fourierCoeff (muSet V) ψ‖ * ‖fourierCoeff (muSet X) ψ‖ ^ t * ‖fourierCoeff F ψ‖ =
          (‖fourierCoeff (muSet X) ψ‖ ^ t * ‖1 - fourierCoeff (muSet V) ψ‖) *
            ‖fourierCoeff F ψ‖ := by ring
    rw [h_rearrange]
    exact mul_le_mul_of_nonneg_right h_mult (norm_nonneg _)
  have h_pos : 0 ≤ (Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t := by positivity
  calc
    ‖∑ ψ : AddChar G ℂ, fourierCoeff (nConv (muSet V) F_t - F_t) ψ * ψ y‖
      ≤ ∑ ψ : AddChar G ℂ, ‖fourierCoeff (nConv (muSet V) F_t - F_t) ψ * ψ y‖ :=
        norm_sum_le _ _
    _ ≤ ∑ ψ : AddChar G ℂ, ((Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t) * ‖fourierCoeff F ψ‖ :=
        Finset.sum_le_sum fun ψ _ ↦ h_term ψ
    _ = ((Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t) * ∑ ψ : AddChar G ℂ, ‖fourierCoeff F ψ‖ := by
        rw [← Finset.mul_sum]
    _ ≤ ((Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t) * (1 / dens B₁) :=
        mul_le_mul_of_nonneg_left
          (sum_norm_fourierCoeff_nConv_muSet_le_of_expect_sq_le_one hB₁ hf) h_pos

/-- **Inner-Product Local Bogolyubov Smoothing Theorem (`inner_product_local_bogolyubov`):**
For `F = nConv (muSet B₁) f` with `𝔼 x : G, (f x) ^ 2 ≤ 1` and any `B₂ : Finset G`,
pairing `nConv (muSet (bohrSet (Γ ∪ Λ) δ)) F - F` against `muSet B₂` via `dens_mul_expect_muSet_pow_le`
bounds `(dens B₂) * (𝔼 y : G, muSet B₂ y * (nConv (muSet (bohrSet (Γ ∪ Λ) δ)) F y - F y)) ^ (2 * m)`
with zero dependence on `dens X` and only `1 / dens B₁` in the Fourier smoothing term. -/
theorem inner_product_local_bogolyubov
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {X : Finset G} (hX : X.Nonempty) (Γ Λ : Finset (AddChar G ℂ)) {ρ_W δ ε : ℝ}
    (hδ : 0 ≤ δ) (hδ_le : δ ≤ ρ_W) (hε : 0 ≤ ε)
    (h_reg : ((bohrSet Γ ρ_W).card : ℝ) ≤ (1 + ε / 4) * ((bohrSet Γ (ρ_W - δ)).card : ℝ))
    (hΛ : ∀ ψ ∈ largeSpectrum X (1 / 2),
      ∃ ψ₁ ∈ Finset.addSpan Λ, ∃ φ ∈ largeSpectrum (bohrSet Γ ρ_W) (1 / 2), ψ = ψ₁ + φ)
    {B₁ : Finset G} (hB₁ : B₁.Nonempty) (B₂ : Finset G)
    {f : G → ℝ} (hf : (𝔼 x : G, (f x) ^ 2) ≤ 1)
    {m : ℕ} (hm : 0 < m) (t : ℕ) {B₀ : ℝ}
    (hF : ∀ z ∈ X, (𝔼 y : G, (nConv (muSet B₁) f (y - z) -
      nConv (muSet B₁) f y) ^ (2 * m)) ≤ B₀) :
    (dens B₂) *
      (𝔼 y : G, muSet B₂ y *
        (nConv (muSet (bohrSet (Γ ∪ Λ) δ)) (nConv (muSet B₁) f) y -
          nConv (muSet B₁) f y)) ^ (2 * m) ≤
      (4 : ℝ) ^ (2 * m) *
        (2 * (t : ℝ) ^ (2 * m) * B₀ +
          (((Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t) * (1 / dens B₁)) ^ (2 * m)) := by
  let V := bohrSet (Γ ∪ Λ) δ
  let F := nConv (muSet B₁) f
  let F_t := iterConv (muSet X) t F
  let E_mid := ((Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t) * (1 / dens B₁)
  have h_pt : ∀ y : G,
      (nConv (muSet V) F y - F y) ^ (2 * m) ≤
        (4 : ℝ) ^ (2 * m) *
          ((nConv (muSet V) (F - F_t) y) ^ (2 * m) +
            E_mid ^ (2 * m) +
            (F_t y - F y) ^ (2 * m)) := by
    intro y
    have h3 := sub_pow_two_mul_three_le
      (nConv (muSet V) F y) (nConv (muSet V) F_t y) (F_t y) (F y) m
    have h_sub : nConv (muSet V) F y - nConv (muSet V) F_t y = nConv (muSet V) (F - F_t) y :=
      (nConv_sub (muSet V) F F_t y).symm
    have h_mid : (nConv (muSet V) F_t y - F_t y) ^ (2 * m) ≤ E_mid ^ (2 * m) := by
      have h_abs_pow :
          (nConv (muSet V) F_t y - F_t y) ^ (2 * m) =
            |nConv (muSet V) F_t y - F_t y| ^ (2 * m) := by
        rw [pow_mul, pow_mul, ← sq_abs]
      rw [h_abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_nConv_bohrSet_iterConv_nConv_muSet_sub_rel_le_of_expect_sq_le_one
          X Γ Λ hδ hδ_le hε h_reg hΛ hB₁ hf t y) (2 * m)
    rw [h_sub] at h3
    refine h3.trans ?_
    gcongr
  have h_iter := expect_iterConv_muSet_sub_pow_two_mul_le hX F hm t hF
  have h_contr :
      (𝔼 y : G, (nConv (muSet V) (F - F_t) y) ^ (2 * m)) ≤
        (t : ℝ) ^ (2 * m) * B₀ := by
    have h_sym : ∀ y : G, (F y - F_t y) ^ (2 * m) = (F_t y - F y) ^ (2 * m) := by
      intro y
      have : F y - F_t y = -(F_t y - F y) := by ring
      rw [this, Even.neg_pow (even_two_mul m)]
    calc
      (𝔼 y : G, (nConv (muSet V) (F - F_t) y) ^ (2 * m))
        ≤ 𝔼 y : G, ((F - F_t) y) ^ (2 * m) :=
          expect_nConv_muSet_pow_two_mul_le V (F - F_t) m
      _ = 𝔼 y : G, (F_t y - F y) ^ (2 * m) :=
          Finset.expect_congr rfl fun y _ ↦ h_sym y
      _ ≤ (t : ℝ) ^ (2 * m) * B₀ := h_iter
  calc
    (dens B₂ : ℝ) * (𝔼 y : G, muSet B₂ y * (nConv (muSet V) F y - F y)) ^ (2 * m)
      ≤ 𝔼 y : G, (nConv (muSet V) F y - F y) ^ (2 * m) := by
        simpa [Finset.dens] using
          dens_mul_expect_muSet_pow_le B₂ (fun y ↦ nConv (muSet V) F y - F y) m
    _ ≤ 𝔼 y : G, (4 : ℝ) ^ (2 * m) *
          ((nConv (muSet V) (F - F_t) y) ^ (2 * m) +
            E_mid ^ (2 * m) +
            (F_t y - F y) ^ (2 * m)) :=
        Finset.expect_le_expect fun y _ ↦ h_pt y
    _ = (4 : ℝ) ^ (2 * m) *
          ((𝔼 y : G, (nConv (muSet V) (F - F_t) y) ^ (2 * m)) +
            E_mid ^ (2 * m) +
            (𝔼 y : G, (F_t y - F y) ^ (2 * m))) := by
        rw [← Finset.mul_expect, Finset.expect_add_distrib, Finset.expect_add_distrib,
          Fintype.expect_const]
    _ ≤ (4 : ℝ) ^ (2 * m) *
          ((t : ℝ) ^ (2 * m) * B₀ +
            E_mid ^ (2 * m) +
            (t : ℝ) ^ (2 * m) * B₀) := by
        gcongr
    _ = (4 : ℝ) ^ (2 * m) *
          (2 * (t : ℝ) ^ (2 * m) * B₀ + E_mid ^ (2 * m)) := by
        ring

/-- Weighted AM-GM Fourier `ℓ¹` bound for `F = nConv (muSet B₁) f`: if `dens B₁ ≤ s` and
`𝔼 x : G, (f x) ^ 2 ≤ s`, then `∑ ψ, ‖fourierCoeff (nConv (muSet B₁) f) ψ‖ ≤ s / dens B₁`.
When `s = dens B₀`, `s / dens B₁ = B₀.card / B₁.card`, eliminating the ambient group size `|G|`. -/
lemma sum_norm_fourierCoeff_nConv_muSet_le_of_expect_sq_le
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {B₁ : Finset G} (hB₁ : B₁.Nonempty) {s : ℝ} (hs : (B₁.dens : ℝ) ≤ s)
    {f : G → ℝ} (hf : (𝔼 x : G, (f x) ^ 2) ≤ s) :
    (∑ ψ : AddChar G ℂ, ‖fourierCoeff (nConv (muSet B₁) f) ψ‖) ≤ s / dens B₁ := by
  have h_dens_pos : (0 : ℝ) < (B₁.dens : ℝ) := by exact_mod_cast hB₁.dens_pos
  have hs_pos : 0 < s := lt_of_lt_of_le h_dens_pos hs
  have h_pt : ∀ ψ : AddChar G ℂ,
      2 * s * ‖fourierCoeff (nConv (muSet B₁) f) ψ‖ ≤
        s ^ 2 * ‖fourierCoeff (muSet B₁) ψ‖ ^ 2 + ‖fourierCoeff f ψ‖ ^ 2 := by
    intro ψ
    rw [fourierCoeff_nConv, norm_mul]
    nlinarith [sq_nonneg (s * ‖fourierCoeff (muSet B₁) ψ‖ - ‖fourierCoeff f ψ‖)]
  have h_one_le : 1 ≤ s / (B₁.dens : ℝ) := (one_le_div h_dens_pos).mpr hs
  have hs_le : s ≤ s ^ 2 / (B₁.dens : ℝ) := by
    have h_mul := mul_le_mul_of_nonneg_left h_one_le hs_pos.le
    calc
      s = s * 1 := (mul_one s).symm
      _ ≤ s * (s / (B₁.dens : ℝ)) := h_mul
      _ = s ^ 2 / (B₁.dens : ℝ) := by ring
  have h_sum :
      2 * s * (∑ ψ : AddChar G ℂ, ‖fourierCoeff (nConv (muSet B₁) f) ψ‖) ≤
        2 * s * (s / dens B₁) := by
    calc
      2 * s * (∑ ψ : AddChar G ℂ, ‖fourierCoeff (nConv (muSet B₁) f) ψ‖)
        = ∑ ψ : AddChar G ℂ, 2 * s * ‖fourierCoeff (nConv (muSet B₁) f) ψ‖ := by
          rw [← Finset.mul_sum]
      _ ≤ ∑ ψ : AddChar G ℂ,
            (s ^ 2 * ‖fourierCoeff (muSet B₁) ψ‖ ^ 2 + ‖fourierCoeff f ψ‖ ^ 2) :=
          Finset.sum_le_sum fun ψ _ ↦ h_pt ψ
      _ = s ^ 2 * (∑ ψ : AddChar G ℂ, ‖fourierCoeff (muSet B₁) ψ‖ ^ 2) +
            (∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = s ^ 2 * (1 / dens B₁) + (𝔼 x : G, (f x) ^ 2) := by
          rw [sum_norm_fourierCoeff_muSet_sq hB₁, sum_norm_fourierCoeff_sq f]
      _ ≤ s ^ 2 / dens B₁ + s := by
          have : s ^ 2 * (1 / (B₁.dens : ℝ)) = s ^ 2 / (B₁.dens : ℝ) := by ring
          linarith
      _ ≤ 2 * s * (s / dens B₁) := by
          have : 2 * s * (s / (B₁.dens : ℝ)) = s ^ 2 / (B₁.dens : ℝ) + s ^ 2 / (B₁.dens : ℝ) := by
            ring
          linarith
  exact le_of_mul_le_mul_left h_sum (by positivity)

/-- Pointwise Fourier-multiplier perturbation bound on `V_new = bohrSet (Γ ∪ Λ) δ` for
`F = nConv (muSet B₁) f` with `dens B₁ ≤ s` and `𝔼 x : G, (f x) ^ 2 ≤ s`. -/
lemma abs_nConv_bohrSet_iterConv_nConv_muSet_sub_rel_le_of_expect_sq_le
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (X : Finset G) (Γ Λ : Finset (AddChar G ℂ)) {ρ_W δ ε : ℝ}
    (hδ : 0 ≤ δ) (hδ_le : δ ≤ ρ_W) (hε : 0 ≤ ε)
    (h_reg : ((bohrSet Γ ρ_W).card : ℝ) ≤ (1 + ε / 4) * ((bohrSet Γ (ρ_W - δ)).card : ℝ))
    (hΛ : ∀ ψ ∈ largeSpectrum X (1 / 2),
      ∃ ψ₁ ∈ Finset.addSpan Λ, ∃ φ ∈ largeSpectrum (bohrSet Γ ρ_W) (1 / 2), ψ = ψ₁ + φ)
    {B₁ : Finset G} (hB₁ : B₁.Nonempty) {s : ℝ} (hs : (B₁.dens : ℝ) ≤ s)
    {f : G → ℝ} (hf : (𝔼 x : G, (f x) ^ 2) ≤ s)
    (t : ℕ) (y : G) :
    |nConv (muSet (bohrSet (Γ ∪ Λ) δ)) (iterConv (muSet X) t (nConv (muSet B₁) f)) y -
        iterConv (muSet X) t (nConv (muSet B₁) f) y| ≤
      ((Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t) * (s / dens B₁) := by
  let V := bohrSet (Γ ∪ Λ) δ
  let F := nConv (muSet B₁) f
  let F_t := iterConv (muSet X) t F
  have h_inv := sum_fourierCoeff_mul_apply (nConv (muSet V) F_t - F_t) y
  have h_norm :
      |nConv (muSet V) F_t y - F_t y| =
        ‖∑ ψ : AddChar G ℂ, fourierCoeff (nConv (muSet V) F_t - F_t) ψ * ψ y‖ := by
    rw [h_inv, Pi.sub_apply, Complex.norm_real, Real.norm_eq_abs]
  rw [h_norm]
  have h_term : ∀ ψ : AddChar G ℂ,
      ‖fourierCoeff (nConv (muSet V) F_t - F_t) ψ * ψ y‖ ≤
        ((Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t) * ‖fourierCoeff F ψ‖ := by
    intro ψ
    have h_fc :
        fourierCoeff (nConv (muSet V) F_t - F_t) ψ =
          (fourierCoeff (muSet V) ψ - 1) * (fourierCoeff (muSet X) ψ) ^ t *
            fourierCoeff F ψ := by
      dsimp [F_t]
      rw [fourierCoeff_sub, fourierCoeff_nConv, fourierCoeff_iterConv]
      ring
    rw [h_fc, norm_mul, norm_mul, norm_mul, ψ.norm_apply, mul_one, norm_pow, norm_sub_rev]
    have h_mult := norm_pow_mul_one_sub_fourierCoeff_bohrSet_rel_le X Γ Λ hδ hδ_le hε h_reg hΛ t ψ
    have h_rearrange :
        ‖1 - fourierCoeff (muSet V) ψ‖ * ‖fourierCoeff (muSet X) ψ‖ ^ t * ‖fourierCoeff F ψ‖ =
          (‖fourierCoeff (muSet X) ψ‖ ^ t * ‖1 - fourierCoeff (muSet V) ψ‖) *
            ‖fourierCoeff F ψ‖ := by ring
    rw [h_rearrange]
    exact mul_le_mul_of_nonneg_right h_mult (norm_nonneg _)
  have h_pos : 0 ≤ (Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t := by positivity
  calc
    ‖∑ ψ : AddChar G ℂ, fourierCoeff (nConv (muSet V) F_t - F_t) ψ * ψ y‖
      ≤ ∑ ψ : AddChar G ℂ, ‖fourierCoeff (nConv (muSet V) F_t - F_t) ψ * ψ y‖ :=
        norm_sum_le _ _
    _ ≤ ∑ ψ : AddChar G ℂ, ((Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t) * ‖fourierCoeff F ψ‖ :=
        Finset.sum_le_sum fun ψ _ ↦ h_term ψ
    _ = ((Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t) * ∑ ψ : AddChar G ℂ, ‖fourierCoeff F ψ‖ := by
        rw [← Finset.mul_sum]
    _ ≤ ((Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t) * (s / dens B₁) :=
        mul_le_mul_of_nonneg_left
          (sum_norm_fourierCoeff_nConv_muSet_le_of_expect_sq_le hB₁ hs hf) h_pos

/-- For any `B₂ : Finset G`, `𝔼 y : G, muSet B₂ y ≤ 1`. -/
lemma expect_muSet_le_one {G : Type*} [Fintype G] [DecidableEq G] (B₂ : Finset G) :
    (𝔼 y : G, muSet B₂ y) ≤ 1 := by
  rcases B₂.eq_empty_or_nonempty with rfl | hB₂
  · simp [muSet]
  · exact (expect_muSet hB₂).le

/-- Pairing any function `g` with `∀ y, |g y| ≤ M` against `muSet B₂` has absolute expectation at most `M`. -/
lemma abs_expect_muSet_mul_le_of_forall_abs_le
    {G : Type*} [Fintype G] [DecidableEq G]
    (B₂ : Finset G) (g : G → ℝ) {M : ℝ} (hM : 0 ≤ M) (hg : ∀ y : G, |g y| ≤ M) :
    |𝔼 y : G, muSet B₂ y * g y| ≤ M := by
  have h_pt : ∀ y : G, |muSet B₂ y * g y| ≤ muSet B₂ y * M := by
    intro y
    rw [abs_mul, abs_of_nonneg (muSet_nonneg B₂ y)]
    exact mul_le_mul_of_nonneg_left (hg y) (muSet_nonneg B₂ y)
  calc
    |𝔼 y : G, muSet B₂ y * g y|
      ≤ 𝔼 y : G, |muSet B₂ y * g y| :=
        Finset.abs_expect_le _ _
    _ ≤ 𝔼 y : G, muSet B₂ y * M :=
        Finset.expect_le_expect fun y _ ↦ h_pt y
    _ = (𝔼 y : G, muSet B₂ y) * M := by
        rw [← Finset.expect_mul]
    _ ≤ 1 * M := mul_le_mul_of_nonneg_right (expect_muSet_le_one B₂) hM
    _ = M := one_mul M

/-- For any `a b : ℝ` and `m : ℕ`, `(a + b) ^ (2 * m) ≤ 2 ^ (2 * m) * (a ^ (2 * m) + b ^ (2 * m))`. -/
lemma add_pow_two_mul_le (a b : ℝ) (m : ℕ) :
    (a + b) ^ (2 * m) ≤ (2 : ℝ) ^ (2 * m) * (a ^ (2 * m) + b ^ (2 * m)) := by
  have h := sub_pow_two_mul_le a (-b) m
  rwa [sub_neg_eq_add, Even.neg_pow (even_two_mul m) b] at h

/-- **Relative Inner-Product Local Bogolyubov Smoothing Theorem (`inner_product_local_bogolyubov_rel`):**
By bounding the middle Fourier-multiplier term in `L^∞(G)` before applying `dens_mul_expect_muSet_pow_le`
to the tail terms, and using weighted AM-GM with weight `s` (e.g. `s = dens B₀`), both `|G|` and the
`1 / dens B₂` factor on the middle error disappear completely. -/
theorem inner_product_local_bogolyubov_rel
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {X : Finset G} (hX : X.Nonempty) (Γ Λ : Finset (AddChar G ℂ)) {ρ_W δ ε : ℝ}
    (hδ : 0 ≤ δ) (hδ_le : δ ≤ ρ_W) (hε : 0 ≤ ε)
    (h_reg : ((bohrSet Γ ρ_W).card : ℝ) ≤ (1 + ε / 4) * ((bohrSet Γ (ρ_W - δ)).card : ℝ))
    (hΛ : ∀ ψ ∈ largeSpectrum X (1 / 2),
      ∃ ψ₁ ∈ Finset.addSpan Λ, ∃ φ ∈ largeSpectrum (bohrSet Γ ρ_W) (1 / 2), ψ = ψ₁ + φ)
    {B₁ : Finset G} (hB₁ : B₁.Nonempty) (B₂ : Finset G)
    {s : ℝ} (hs : (B₁.dens : ℝ) ≤ s) {f : G → ℝ} (hf : (𝔼 x : G, (f x) ^ 2) ≤ s)
    {m : ℕ} (hm : 0 < m) (t : ℕ) {B₀ : ℝ}
    (hF : ∀ z ∈ X, (𝔼 y : G, (nConv (muSet B₁) f (y - z) -
      nConv (muSet B₁) f y) ^ (2 * m)) ≤ B₀) :
    (dens B₂) *
      (𝔼 y : G, muSet B₂ y *
        (nConv (muSet (bohrSet (Γ ∪ Λ) δ)) (nConv (muSet B₁) f) y -
          nConv (muSet B₁) f y)) ^ (2 * m) ≤
      (4 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * B₀) +
        (dens B₂) * (2 : ℝ) ^ (2 * m) *
          (((Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t) * (s / dens B₁)) ^ (2 * m) := by
  let V := bohrSet (Γ ∪ Λ) δ
  let F := nConv (muSet B₁) f
  let F_t := iterConv (muSet X) t F
  let E_mid := ((Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t) * (s / dens B₁)
  let D_tail : G → ℝ := fun y ↦ nConv (muSet V) (F - F_t) y + (F_t y - F y)
  let D_mid : G → ℝ := fun y ↦ nConv (muSet V) F_t y - F_t y
  have h_decomp :
      (𝔼 y : G, muSet B₂ y * (nConv (muSet V) F y - F y)) =
        (𝔼 y : G, muSet B₂ y * D_tail y) + (𝔼 y : G, muSet B₂ y * D_mid y) := by
    rw [← Finset.expect_add_distrib]
    refine Finset.expect_congr rfl fun y _ ↦ ?_
    have h_sub : nConv (muSet V) F y - nConv (muSet V) F_t y = nConv (muSet V) (F - F_t) y :=
      (nConv_sub (muSet V) F F_t y).symm
    dsimp [D_tail, D_mid]
    rw [← h_sub]
    ring
  have h_iter := expect_iterConv_muSet_sub_pow_two_mul_le hX F hm t hF
  have h_contr :
      (𝔼 y : G, (nConv (muSet V) (F - F_t) y) ^ (2 * m)) ≤
        (t : ℝ) ^ (2 * m) * B₀ := by
    have h_sym : ∀ y : G, (F y - F_t y) ^ (2 * m) = (F_t y - F y) ^ (2 * m) := by
      intro y
      have : F y - F_t y = -(F_t y - F y) := by ring
      rw [this, Even.neg_pow (even_two_mul m)]
    calc
      (𝔼 y : G, (nConv (muSet V) (F - F_t) y) ^ (2 * m))
        ≤ 𝔼 y : G, ((F - F_t) y) ^ (2 * m) :=
          expect_nConv_muSet_pow_two_mul_le V (F - F_t) m
      _ = 𝔼 y : G, (F_t y - F y) ^ (2 * m) :=
          Finset.expect_congr rfl fun y _ ↦ h_sym y
      _ ≤ (t : ℝ) ^ (2 * m) * B₀ := h_iter
  have h_tail_pt : ∀ y : G,
      (D_tail y) ^ (2 * m) ≤
        (2 : ℝ) ^ (2 * m) * ((nConv (muSet V) (F - F_t) y) ^ (2 * m) + (F_t y - F y) ^ (2 * m)) :=
    fun y ↦ add_pow_two_mul_le (nConv (muSet V) (F - F_t) y) (F_t y - F y) m
  have h_tail_bound :
      (dens B₂ : ℝ) * (𝔼 y : G, muSet B₂ y * D_tail y) ^ (2 * m) ≤
        (2 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * B₀) := by
    calc
      (dens B₂ : ℝ) * (𝔼 y : G, muSet B₂ y * D_tail y) ^ (2 * m)
        ≤ 𝔼 y : G, (D_tail y) ^ (2 * m) := by
          simpa [Finset.dens] using dens_mul_expect_muSet_pow_le B₂ D_tail m
      _ ≤ 𝔼 y : G, (2 : ℝ) ^ (2 * m) *
            ((nConv (muSet V) (F - F_t) y) ^ (2 * m) + (F_t y - F y) ^ (2 * m)) :=
          Finset.expect_le_expect fun y _ ↦ h_tail_pt y
      _ = (2 : ℝ) ^ (2 * m) *
            ((𝔼 y : G, (nConv (muSet V) (F - F_t) y) ^ (2 * m)) +
              (𝔼 y : G, (F_t y - F y) ^ (2 * m))) := by
          rw [← Finset.mul_expect, Finset.expect_add_distrib]
      _ ≤ (2 : ℝ) ^ (2 * m) * ((t : ℝ) ^ (2 * m) * B₀ + (t : ℝ) ^ (2 * m) * B₀) := by
          gcongr
      _ = (2 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * B₀) := by ring
  have hE_mid_nonneg : 0 ≤ E_mid := by
    have h_dens_pos : (0 : ℝ) < (B₁.dens : ℝ) := by exact_mod_cast hB₁.dens_pos
    have hs_pos : 0 < s := lt_of_lt_of_le h_dens_pos hs
    dsimp [E_mid]
    positivity
  have h_mid_abs : |𝔼 y : G, muSet B₂ y * D_mid y| ≤ E_mid :=
    abs_expect_muSet_mul_le_of_forall_abs_le B₂ D_mid hE_mid_nonneg fun y ↦
      abs_nConv_bohrSet_iterConv_nConv_muSet_sub_rel_le_of_expect_sq_le
        X Γ Λ hδ hδ_le hε h_reg hΛ hB₁ hs hf t y
  have h_mid_pow : (𝔼 y : G, muSet B₂ y * D_mid y) ^ (2 * m) ≤ E_mid ^ (2 * m) := by
    have h_eq : (𝔼 y : G, muSet B₂ y * D_mid y) ^ (2 * m) =
        |𝔼 y : G, muSet B₂ y * D_mid y| ^ (2 * m) := by
      rw [pow_mul, pow_mul, ← sq_abs]
    rw [h_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) h_mid_abs (2 * m)
  have h_dens_B₂_nonneg : (0 : ℝ) ≤ (B₂.dens : ℝ) := by positivity
  have h_split := add_pow_two_mul_le
    (𝔼 y : G, muSet B₂ y * D_tail y) (𝔼 y : G, muSet B₂ y * D_mid y) m
  calc
    (dens B₂ : ℝ) * (𝔼 y : G, muSet B₂ y * (nConv (muSet V) F y - F y)) ^ (2 * m)
      = (dens B₂ : ℝ) *
          ((𝔼 y : G, muSet B₂ y * D_tail y) + (𝔼 y : G, muSet B₂ y * D_mid y)) ^ (2 * m) := by
        rw [h_decomp]
    _ ≤ (dens B₂ : ℝ) * ((2 : ℝ) ^ (2 * m) *
          ((𝔼 y : G, muSet B₂ y * D_tail y) ^ (2 * m) +
            (𝔼 y : G, muSet B₂ y * D_mid y) ^ (2 * m))) :=
        mul_le_mul_of_nonneg_left h_split h_dens_B₂_nonneg
    _ = (2 : ℝ) ^ (2 * m) * ((dens B₂ : ℝ) * (𝔼 y : G, muSet B₂ y * D_tail y) ^ (2 * m)) +
          (dens B₂ : ℝ) * (2 : ℝ) ^ (2 * m) * (𝔼 y : G, muSet B₂ y * D_mid y) ^ (2 * m) := by
        ring
    _ ≤ (2 : ℝ) ^ (2 * m) * ((2 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * B₀)) +
          (dens B₂ : ℝ) * (2 : ℝ) ^ (2 * m) * E_mid ^ (2 * m) := by
        gcongr
    _ = (4 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * B₀) +
          (dens B₂ : ℝ) * (2 : ℝ) ^ (2 * m) * E_mid ^ (2 * m) := by
        have h4 : (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ (2 * m) := by
          rw [← mul_pow]
          norm_num
        rw [← mul_assoc ((2 : ℝ) ^ (2 * m)), h4]

/-- If `bohrSet Γ ρ_W` is `(δ₀, ε / 4)`-regular and `δ ≤ δ₀`, then `bohrSet Γ ρ_W` is also
`(δ, ε / 4)`-regular by monotonicity of `bohrSet`. -/
lemma bohrSet_regular_of_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Γ : Finset (AddChar G ℂ)) {ρ_W δ δ₀ ε : ℝ}
    (hδ : δ ≤ δ₀) (hε : 0 ≤ ε)
    (h_reg : ((bohrSet Γ ρ_W).card : ℝ) ≤ (1 + ε / 4) * ((bohrSet Γ (ρ_W - δ₀)).card : ℝ)) :
    ((bohrSet Γ ρ_W).card : ℝ) ≤ (1 + ε / 4) * ((bohrSet Γ (ρ_W - δ)).card : ℝ) := by
  have h_sub : bohrSet Γ (ρ_W - δ₀) ⊆ bohrSet Γ (ρ_W - δ) :=
    bohrSet_mono Γ (by linarith)
  have h_card : ((bohrSet Γ (ρ_W - δ₀)).card : ℝ) ≤ ((bohrSet Γ (ρ_W - δ)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card h_sub
  exact h_reg.trans (mul_le_mul_of_nonneg_left h_card (by positivity))

end Erdos3
