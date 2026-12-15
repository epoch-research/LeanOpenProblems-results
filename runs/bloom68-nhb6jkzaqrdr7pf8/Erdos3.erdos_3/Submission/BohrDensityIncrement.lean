import Submission.ProgressionSifting
import Submission.CoprimeCyclicEmbedding

/-!
# Bohr-Set Density Increment and Smoothed Progression Positivity

This file builds on `Submission.ProgressionSifting` and `Submission.CoprimeCyclicEmbedding` to prove:
1. **General-`F` Local Bogolyubov Smoothing (`abs_expect_indSet_mul_bohrSet_iterConv_sub_general_le`
   and `inner_product_indSet_general_local_bogolyubov_rel`):**
   For any function `F : G → ℝ` satisfying `𝔼 x : G, (F x) ^ 2 ≤ s` and any shift set `X` with
   `∀ z ∈ X, 𝔼 y : G, (F (y - z) - F y) ^ (2 * m) ≤ s * B_err`, the inner product of `indSet B₂`
   (with `B₂.dens ≤ s`) against `nConv (muSet (bohrSet (Γ ∪ Λ) δ)) F - F` is bounded relative to `s`.
2. **Local Smoothed `k`-AP Positivity on Bohr Sets (`lambdaAP_bohrSet_nConv_muSet_indSet_ge`):**
   Combining `card_le_sum_bohrSet_nConv_muSet_indSet` and `one_sub_sum_one_sub_le_prod`, if no
   smoothing Bohr set `V r` gives a proportional density increment `> (1 + 1 / (2 * k)) * α_deep`
   for `S`, then the smoothed `k`-AP functional on `bohrSet Γ ρ_int` is at least
   `(1 / 2) * α_deep ^ k * (bohrSet Γ ρ_int).dens`.
-/

noncomputable section

open scoped BigOperators Pointwise

namespace Erdos3

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/- ### 1. General-`F` Local Bogolyubov Smoothing Theorem -/

/-- **General-`F` Middle Fourier-Multiplier Bound (`abs_expect_indSet_mul_bohrSet_iterConv_sub_general_le`):**
For ANY function `F : G → ℝ` with `𝔼 x : G, (F x) ^ 2 ≤ s` and any `B₂ : Finset G` with `B₂.dens ≤ s`,
the inner product of `indSet B₂` against `nConv (muSet (bohrSet (Γ ∪ Λ) δ)) (iterConv (muSet X) t F) - iterConv (muSet X) t F`
is at most `((Λ.card : ℝ) * δ + ε + 2 / 2 ^ t) * s`. -/
lemma abs_expect_indSet_mul_bohrSet_iterConv_sub_general_le
    [Nonempty G] (X : Finset G) (Γ Λ : Finset (AddChar G ℂ)) {ρ_W δ ε : ℝ}
    (hδ : 0 ≤ δ) (hδ_le : δ ≤ ρ_W) (hε : 0 ≤ ε)
    (h_reg : ((bohrSet Γ ρ_W).card : ℝ) ≤ (1 + ε / 4) * ((bohrSet Γ (ρ_W - δ)).card : ℝ))
    (hΛ : ∀ ψ ∈ largeSpectrum X (1 / 2),
      ∃ ψ₁ ∈ Finset.addSpan Λ, ∃ φ ∈ largeSpectrum (bohrSet Γ ρ_W) (1 / 2), ψ = ψ₁ + φ)
    (B₂ : Finset G) {s : ℝ} (hs₂ : (B₂.dens : ℝ) ≤ s)
    {F : G → ℝ} (hF_sq : (𝔼 x : G, (F x) ^ 2) ≤ s) (t : ℕ) :
    |𝔼 y : G, indSet B₂ y *
      (nConv (muSet (bohrSet (Γ ∪ Λ) δ)) (iterConv (muSet X) t F) y -
        iterConv (muSet X) t F y)| ≤
      ((Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t) * s := by
  let V := bohrSet (Γ ∪ Λ) δ
  let F_t := iterConv (muSet X) t F
  let D_mid : G → ℝ := nConv (muSet V) F_t - F_t
  let g₂ : G → ℝ := fun y ↦ indSet B₂ (-y)
  have hg₂_sq : (𝔼 y : G, (g₂ y) ^ 2) ≤ s := by
    have h_neg := expect_neg_univ (fun y : G ↦ (indSet B₂ y) ^ 2)
    have h_sq : ∀ y : G, (indSet B₂ y) ^ 2 = indSet B₂ y := by
      intro y
      unfold indSet
      split_ifs <;> ring
    have h_dens : (𝔼 y : G, indSet B₂ y) = (B₂.dens : ℝ) := by
      rw [coe_dens_eq]
      simp [indSet, Fintype.expect_eq_sum_div_card]
    dsimp [g₂]
    rw [h_neg]
    simp_rw [h_sq]
    linarith
  have h_eq_nConv : (𝔼 y : G, indSet B₂ y * D_mid y) = nConv g₂ D_mid 0 := by
    rw [← expect_neg_univ (fun y : G ↦ indSet B₂ y * D_mid y)]
    dsimp [g₂, nConv]
    refine Finset.expect_congr rfl fun y _ ↦ ?_
    rw [zero_sub]
  change |𝔼 y : G, indSet B₂ y * D_mid y| ≤ _
  rw [h_eq_nConv]
  have h_inv := sum_fourierCoeff_mul_apply (nConv g₂ D_mid) 0
  have h_norm :
      |nConv g₂ D_mid 0| =
        ‖∑ ψ : AddChar G ℂ, fourierCoeff (nConv g₂ D_mid) ψ * ψ 0‖ := by
    rw [h_inv, Complex.norm_real, Real.norm_eq_abs]
  rw [h_norm]
  let E₀ : ℝ := (Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t
  have hE₀_nonneg : 0 ≤ E₀ := by
    dsimp [E₀]
    positivity
  have h_term : ∀ ψ : AddChar G ℂ,
      ‖fourierCoeff (nConv g₂ D_mid) ψ * ψ 0‖ ≤ E₀ * ‖fourierCoeff (nConv g₂ F) ψ‖ := by
    intro ψ
    have h_fc :
        fourierCoeff (nConv g₂ D_mid) ψ =
          (fourierCoeff (muSet V) ψ - 1) * (fourierCoeff (muSet X) ψ) ^ t *
            fourierCoeff (nConv g₂ F) ψ := by
      dsimp [D_mid, F_t]
      rw [fourierCoeff_nConv, fourierCoeff_sub, fourierCoeff_nConv, fourierCoeff_iterConv,
        fourierCoeff_nConv]
      ring
    rw [h_fc, norm_mul, norm_mul, norm_mul, ψ.norm_apply, mul_one, norm_pow, norm_sub_rev]
    have h_mult := norm_pow_mul_one_sub_fourierCoeff_bohrSet_rel_le X Γ Λ hδ hδ_le hε h_reg hΛ t ψ
    have h_rearrange :
        ‖1 - fourierCoeff (muSet V) ψ‖ * ‖fourierCoeff (muSet X) ψ‖ ^ t *
            ‖fourierCoeff (nConv g₂ F) ψ‖ =
          (‖fourierCoeff (muSet X) ψ‖ ^ t * ‖1 - fourierCoeff (muSet V) ψ‖) *
            ‖fourierCoeff (nConv g₂ F) ψ‖ := by ring
    rw [h_rearrange]
    exact mul_le_mul_of_nonneg_right h_mult (norm_nonneg _)
  calc
    ‖∑ ψ : AddChar G ℂ, fourierCoeff (nConv g₂ D_mid) ψ * ψ 0‖
      ≤ ∑ ψ : AddChar G ℂ, ‖fourierCoeff (nConv g₂ D_mid) ψ * ψ 0‖ := norm_sum_le _ _
    _ ≤ ∑ ψ : AddChar G ℂ, E₀ * ‖fourierCoeff (nConv g₂ F) ψ‖ :=
        Finset.sum_le_sum fun ψ _ ↦ h_term ψ
    _ = E₀ * ∑ ψ : AddChar G ℂ, ‖fourierCoeff (nConv g₂ F) ψ‖ := by rw [← Finset.mul_sum]
    _ ≤ E₀ * s :=
        mul_le_mul_of_nonneg_left
          (sum_norm_fourierCoeff_nConv_le_of_expect_sq_le hg₂_sq hF_sq) hE₀_nonneg

/-- **General-`F` Local Bogolyubov Theorem (`inner_product_indSet_general_local_bogolyubov_rel`):**
For ANY function `F : G → ℝ` with `𝔼 x : G, (F x) ^ 2 ≤ s` and `L^(2*m)`-almost-periodicity on `X`,
the inner product `<indSet B₂, nConv (muSet (bohrSet (Γ ∪ Λ) δ)) F - F>` normalized by `1 / s`
satisfies the scale-free Local Bogolyubov bound. -/
theorem inner_product_indSet_general_local_bogolyubov_rel
    {X : Finset G} (hX : X.Nonempty) (Γ Λ : Finset (AddChar G ℂ)) {ρ_W δ ε : ℝ}
    (hδ : 0 ≤ δ) (hδ_le : δ ≤ ρ_W) (hε : 0 ≤ ε)
    (h_reg : ((bohrSet Γ ρ_W).card : ℝ) ≤ (1 + ε / 4) * ((bohrSet Γ (ρ_W - δ)).card : ℝ))
    (hΛ : ∀ ψ ∈ largeSpectrum X (1 / 2),
      ∃ ψ₁ ∈ Finset.addSpan Λ, ∃ φ ∈ largeSpectrum (bohrSet Γ ρ_W) (1 / 2), ψ = ψ₁ + φ)
    (B₂ : Finset G) {s : ℝ} (hs_pos : 0 < s) (hs₂ : (B₂.dens : ℝ) ≤ s)
    {F : G → ℝ} (hF_sq : (𝔼 x : G, (F x) ^ 2) ≤ s)
    {m : ℕ} (hm : 0 < m) (t : ℕ) {B_err : ℝ}
    (hF : ∀ z ∈ X, (𝔼 y : G, (F (y - z) - F y) ^ (2 * m)) ≤ s * B_err) :
    ((1 / s) *
      (𝔼 y : G, indSet B₂ y *
        (nConv (muSet (bohrSet (Γ ∪ Λ) δ)) F y - F y))) ^ (2 * m) ≤
      (4 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * B_err) +
        (2 : ℝ) ^ (2 * m) * ((Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t) ^ (2 * m) := by
  have : Nonempty G := ⟨hX.choose⟩
  let V := bohrSet (Γ ∪ Λ) δ
  have hV : V.Nonempty := bohrSet_nonempty (Γ ∪ Λ) hδ
  let F_t := iterConv (muSet X) t F
  let D_tail : G → ℝ := fun y ↦ nConv (muSet V) (F - F_t) y + (F_t y - F y)
  let D_mid : G → ℝ := fun y ↦ nConv (muSet V) F_t y - F_t y
  let E₀ : ℝ := (Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t
  have hE₀_nonneg : 0 ≤ E₀ := by
    dsimp [E₀]
    positivity
  have hB_err_nonneg : 0 ≤ B_err := by
    rcases hX with ⟨z₀, hz₀⟩
    have h_nonneg : 0 ≤ 𝔼 y : G, (F (y - z₀) - F y) ^ (2 * m) :=
      Finset.expect_nonneg fun y _ ↦ Even.pow_nonneg (even_two_mul m) _
    have h_le := hF z₀ hz₀
    exact nonneg_of_mul_nonneg_right (h_nonneg.trans h_le) hs_pos
  have h_decomp :
      (1 / s) * (𝔼 y : G, indSet B₂ y * (nConv (muSet V) F y - F y)) =
        (1 / s) * (𝔼 y : G, indSet B₂ y * D_tail y) +
          (1 / s) * (𝔼 y : G, indSet B₂ y * D_mid y) := by
    rw [← mul_add, ← Finset.expect_add_distrib]
    congr 1
    refine Finset.expect_congr rfl fun y _ ↦ ?_
    have h_sub : nConv (muSet V) F y - nConv (muSet V) F_t y = nConv (muSet V) (F - F_t) y :=
      (nConv_sub (muSet V) F F_t y).symm
    dsimp [D_tail, D_mid]
    rw [← h_sub]
    ring
  have h_iter : (𝔼 y : G, (F_t y - F y) ^ (2 * m)) ≤ (t : ℝ) ^ (2 * m) * (s * B_err) :=
    expect_iterConv_muSet_sub_pow_two_mul_le hX F hm t hF
  have h_V_tail :
      (𝔼 y : G, (nConv (muSet V) (F - F_t) y) ^ (2 * m)) ≤ (t : ℝ) ^ (2 * m) * (s * B_err) := by
    have h_sym : ∀ y : G, ((F - F_t) y) ^ (2 * m) = (F_t y - F y) ^ (2 * m) := fun y ↦ by
      change (F y - F_t y) ^ (2 * m) = (F_t y - F y) ^ (2 * m)
      rw [← neg_sub (F_t y) (F y), Even.neg_pow (even_two_mul m)]
    calc
      (𝔼 y : G, (nConv (muSet V) (F - F_t) y) ^ (2 * m))
        ≤ 𝔼 y : G, ((F - F_t) y) ^ (2 * m) :=
          expect_nConv_muSet_pow_two_mul_le V (F - F_t) m
      _ = 𝔼 y : G, (F_t y - F y) ^ (2 * m) :=
          Finset.expect_congr rfl fun y _ ↦ h_sym y
      _ ≤ (t : ℝ) ^ (2 * m) * (s * B_err) := h_iter
  have h_D_tail_exp :
      (𝔼 y : G, (D_tail y) ^ (2 * m)) ≤
        (2 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * (s * B_err)) := by
    calc
      (𝔼 y : G, (D_tail y) ^ (2 * m))
        ≤ 𝔼 y : G, (2 : ℝ) ^ (2 * m) *
            ((nConv (muSet V) (F - F_t) y) ^ (2 * m) + (F_t y - F y) ^ (2 * m)) := by
          refine Finset.expect_le_expect fun y _ ↦ ?_
          exact add_pow_two_mul_le _ _ m
      _ = (2 : ℝ) ^ (2 * m) *
            ((𝔼 y : G, (nConv (muSet V) (F - F_t) y) ^ (2 * m)) +
              (𝔼 y : G, (F_t y - F y) ^ (2 * m))) := by
          rw [← Finset.mul_expect, Finset.expect_add_distrib]
      _ ≤ (2 : ℝ) ^ (2 * m) *
            ((t : ℝ) ^ (2 * m) * (s * B_err) + (t : ℝ) ^ (2 * m) * (s * B_err)) := by
          gcongr
      _ = (2 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * (s * B_err)) := by ring
  have h_tail_pow :
      ((1 / s) * (𝔼 y : G, indSet B₂ y * D_tail y)) ^ (2 * m) ≤
        (2 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * B_err) := by
    have h_ind := expect_indSet_mul_pow_two_mul_le B₂ D_tail hm
    rw [← coe_dens_eq] at h_ind
    have h_B₂_nonneg : 0 ≤ (B₂.dens : ℝ) := by positivity
    have h_r_le : ((B₂.dens : ℝ) / s) ^ (2 * m - 1) ≤ 1 :=
      pow_le_one₀ (div_nonneg h_B₂_nonneg hs_pos.le) ((div_le_one hs_pos).mpr hs₂)
    rw [mul_pow]
    calc
      (1 / s) ^ (2 * m) * (𝔼 y : G, indSet B₂ y * D_tail y) ^ (2 * m)
        ≤ (1 / s) ^ (2 * m) *
            ((B₂.dens : ℝ) ^ (2 * m - 1) *
              ((2 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * (s * B_err)))) := by
          gcongr
          exact h_ind.trans (mul_le_mul_of_nonneg_left h_D_tail_exp (by positivity))
      _ = ((B₂.dens : ℝ) / s) ^ (2 * m - 1) *
            ((2 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * B_err)) := by
          have h_pow_s : s ^ (2 * m) = s ^ (2 * m - 1) * s := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          rw [one_div_pow, div_pow, h_pow_s]
          field_simp [hs_pos.ne']
      _ ≤ 1 * ((2 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * B_err)) :=
          mul_le_mul_of_nonneg_right h_r_le (by positivity)
      _ = (2 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * B_err) := one_mul _
  have h_mid_abs : |(1 / s) * (𝔼 y : G, indSet B₂ y * D_mid y)| ≤ E₀ := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hs_pos)]
    have h_mid := abs_expect_indSet_mul_bohrSet_iterConv_sub_general_le
      X Γ Λ hδ hδ_le hε h_reg hΛ B₂ hs₂ hF_sq t
    calc
      (1 / s) * |𝔼 y : G, indSet B₂ y * D_mid y|
        ≤ (1 / s) * (E₀ * s) := mul_le_mul_of_nonneg_left h_mid (by positivity)
      _ = E₀ := by field_simp [hs_pos.ne']
  have h_mid_pow : ((1 / s) * (𝔼 y : G, indSet B₂ y * D_mid y)) ^ (2 * m) ≤ E₀ ^ (2 * m) := by
    have h_eq : ((1 / s) * (𝔼 y : G, indSet B₂ y * D_mid y)) ^ (2 * m) =
        |(1 / s) * (𝔼 y : G, indSet B₂ y * D_mid y)| ^ (2 * m) := by
      rw [pow_mul, pow_mul, ← sq_abs]
    rw [h_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) h_mid_abs (2 * m)
  rw [h_decomp]
  calc
    ((1 / s) * (𝔼 y : G, indSet B₂ y * D_tail y) +
        (1 / s) * (𝔼 y : G, indSet B₂ y * D_mid y)) ^ (2 * m)
      ≤ (2 : ℝ) ^ (2 * m) *
          (((1 / s) * (𝔼 y : G, indSet B₂ y * D_tail y)) ^ (2 * m) +
            ((1 / s) * (𝔼 y : G, indSet B₂ y * D_mid y)) ^ (2 * m)) :=
        add_pow_two_mul_le _ _ m
    _ ≤ (2 : ℝ) ^ (2 * m) *
          ((2 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * B_err) + E₀ ^ (2 * m)) := by
        gcongr
    _ = (4 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * B_err) +
          (2 : ℝ) ^ (2 * m) * E₀ ^ (2 * m) := by
        have h4 : (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ (2 * m) := by
          rw [← mul_pow]
          norm_num
        rw [mul_add, ← mul_assoc ((2 : ℝ) ^ (2 * m)), h4]

/- ### 2. Local Smoothed `k`-AP Positivity on Bohr Sets -/

omit [DecidableEq G] in
/-- For any `d ∈ bohrSet Γ ρ` and any `r : ℕ`, `r • d ∈ bohrSet Γ (r * ρ)`. -/
lemma nsmul_mem_bohrSet (Γ : Finset (AddChar G ℂ)) {ρ : ℝ}
    {d : G} (hd : d ∈ bohrSet Γ ρ) (r : ℕ) :
    r • d ∈ bohrSet Γ ((r : ℝ) * ρ) := by
  induction r with
  | zero =>
    rw [zero_nsmul, Nat.cast_zero, zero_mul]
    exact zero_mem_bohrSet Γ le_rfl
  | succ r ih =>
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact add_mem_bohrSet ih hd

/-- **Pointwise-in-`d` Smoothed `k`-AP Sum Lower Bound (`sum_bohrSet_prod_nConv_muSet_indSet_ge`):**
If `S_deep ⊆ S`, `S_deep ⊆ bohrSet Γ ρ_deep`, and for each `r < k`, `V r ⊆ bohrSet Γ ρ_V` is
nonempty and `g r = nConv (muSet (V r)) (indSet S)` satisfies `∀ z, g r z ≤ M` with `0 < M`,
then for every `d ∈ bohrSet Γ ρ₁` (where `ρ_deep + (ρ_V + k * ρ₁) ≤ ρ_int`),
`∑ x ∈ bohrSet Γ ρ_int, ∏ r ∈ Finset.range k, g r (x + r • d) ≥
  M ^ (k - 1) * ((k : ℝ) * (S_deep.card : ℝ) - ((k - 1 : ℕ) : ℝ) * M * ((bohrSet Γ ρ_int).card : ℝ))`. -/
theorem sum_bohrSet_prod_nConv_muSet_indSet_ge
    (Γ : Finset (AddChar G ℂ)) {k : ℕ} (hk : 1 ≤ k)
    {ρ_deep ρ_V ρ₁ ρ_int M : ℝ} (hρ₁ : 0 ≤ ρ₁) (hM : 0 < M)
    (h_rad : ρ_deep + (ρ_V + (k : ℝ) * ρ₁) ≤ ρ_int)
    {S_deep S : Finset G} (hS_sub : S_deep ⊆ S) (hS_bohr : S_deep ⊆ bohrSet Γ ρ_deep)
    (V : ℕ → Finset G) (hV_ne : ∀ r < k, (V r).Nonempty)
    (hV_bohr : ∀ r < k, V r ⊆ bohrSet Γ ρ_V)
    (h_upper : ∀ r < k, ∀ z : G, nConv (muSet (V r)) (indSet S) z ≤ M)
    {d : G} (hd : d ∈ bohrSet Γ ρ₁) :
    M ^ (k - 1) *
        ((k : ℝ) * (S_deep.card : ℝ) -
          ((k - 1 : ℕ) : ℝ) * M * ((bohrSet Γ ρ_int).card : ℝ)) ≤
      ∑ x ∈ bohrSet Γ ρ_int,
        ∏ r ∈ Finset.range k, nConv (muSet (V r)) (indSet S) (x + r • d) := by
  let B_int := bohrSet Γ ρ_int
  let g : ℕ → G → ℝ := fun r ↦ nConv (muSet (V r)) (indSet S)
  have hg_nonneg : ∀ r < k, ∀ z : G, 0 ≤ g r z := by
    intro r _ z
    exact Finset.expect_nonneg fun y _ ↦
      mul_nonneg (muSet_nonneg (V r) y) (indSet_nonneg S (z - y))
  have h_pt : ∀ x ∈ B_int,
      1 - (∑ r ∈ Finset.range k, (1 - g r (x + r • d) / M)) ≤
        (∏ r ∈ Finset.range k, g r (x + r • d)) / M ^ k := by
    intro x _
    have h_prod_div :
        (∏ r ∈ Finset.range k, (g r (x + r • d) / M)) =
          (∏ r ∈ Finset.range k, g r (x + r • d)) / M ^ k := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    rw [← h_prod_div]
    refine one_sub_sum_one_sub_le_prod (Finset.range k)
      (fun r hr ↦ div_nonneg (hg_nonneg r (Finset.mem_range.mp hr) _) hM.le)
      (fun r hr ↦ (div_le_one hM).mpr (h_upper r (Finset.mem_range.mp hr) _))
  have h_pt_mul : ∀ x ∈ B_int,
      M ^ (k - 1) * ((∑ r ∈ Finset.range k, g r (x + r • d)) - ((k - 1 : ℕ) : ℝ) * M) ≤
        ∏ r ∈ Finset.range k, g r (x + r • d) := by
    intro x hx
    have h1 := mul_le_mul_of_nonneg_left (h_pt x hx) (pow_pos hM k).le
    have h_rhs : M ^ k * ((∏ r ∈ Finset.range k, g r (x + r • d)) / M ^ k) =
        ∏ r ∈ Finset.range k, g r (x + r • d) :=
      mul_div_cancel₀ _ (pow_pos hM k).ne'
    have h_sum_sub :
        (∑ r ∈ Finset.range k, (1 - g r (x + r • d) / M)) =
          (k : ℝ) - (∑ r ∈ Finset.range k, g r (x + r • d)) / M := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        ← Finset.sum_div]
    have h_pow : M ^ k = M ^ (k - 1) * M := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    have h_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk, Nat.cast_one]
    rw [h_rhs, h_sum_sub, h_pow] at h1
    have h_lhs :
        M ^ (k - 1) * M * (1 - ((k : ℝ) - (∑ r ∈ Finset.range k, g r (x + r • d)) / M)) =
          M ^ (k - 1) * ((∑ r ∈ Finset.range k, g r (x + r • d)) - ((k - 1 : ℕ) : ℝ) * M) := by
      rw [h_cast]
      field_simp [hM.ne']
      ring
    linarith
  have h_sum_x := Finset.sum_le_sum h_pt_mul
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_const,
    nsmul_eq_mul] at h_sum_x
  have h_each_r : ∀ r ∈ Finset.range k,
      (S_deep.card : ℝ) ≤ ∑ x ∈ B_int, g r (x + r • d) := by
    intro r hr
    have hr_lt : r < k := Finset.mem_range.mp hr
    have hrd : r • d ∈ bohrSet Γ ((r : ℝ) * ρ₁) := nsmul_mem_bohrSet Γ hd r
    have hr_le : (r : ℝ) * ρ₁ ≤ (k : ℝ) * ρ₁ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hr_lt.le) hρ₁
    have h_rad_r : ρ_deep + (ρ_V + (r : ℝ) * ρ₁) ≤ ρ_int := by linarith
    exact card_le_sum_bohrSet_nConv_muSet_indSet Γ h_rad_r (hV_ne r hr_lt) hS_sub hS_bohr
      (hV_bohr r hr_lt) hrd
  have h_sum_r :
      (k : ℝ) * (S_deep.card : ℝ) ≤ ∑ r ∈ Finset.range k, ∑ x ∈ B_int, g r (x + r • d) := by
    calc
      (k : ℝ) * (S_deep.card : ℝ)
        = ∑ _r ∈ Finset.range k, (S_deep.card : ℝ) := by simp
      _ ≤ ∑ r ∈ Finset.range k, ∑ x ∈ B_int, g r (x + r • d) := Finset.sum_le_sum h_each_r
  have h_pow_nonneg : 0 ≤ M ^ (k - 1) := (pow_pos hM (k - 1)).le
  calc
    M ^ (k - 1) * ((k : ℝ) * (S_deep.card : ℝ) - ((k - 1 : ℕ) : ℝ) * M * (B_int.card : ℝ))
      ≤ M ^ (k - 1) *
          ((∑ r ∈ Finset.range k, ∑ x ∈ B_int, g r (x + r • d)) -
            (B_int.card : ℝ) * (((k - 1 : ℕ) : ℝ) * M)) :=
        mul_le_mul_of_nonneg_left (by linarith) h_pow_nonneg
    _ ≤ ∑ x ∈ B_int, ∏ r ∈ Finset.range k, g r (x + r • d) := h_sum_x

/-- **Local Smoothed `k`-AP Positivity on Bohr Sets (`lambdaAP_bohrSet_nConv_muSet_indSet_ge`):**
Averaging `sum_bohrSet_prod_nConv_muSet_indSet_ge` over `d ∈ bohrSet Γ ρ₁` and dividing by
`Fintype.card G` shows that `lambdaAP k (bohrSet Γ ρ₁)` with slot `0` restricted to `bohrSet Γ ρ_int`
is at least `M ^ (k - 1) * (k * S_deep.dens - (k - 1) * M * (bohrSet Γ ρ_int).dens)`. -/
theorem lambdaAP_bohrSet_nConv_muSet_indSet_ge
    [Nonempty G] (Γ : Finset (AddChar G ℂ)) {k : ℕ} (hk : 1 ≤ k)
    {ρ_deep ρ_V ρ₁ ρ_int M : ℝ} (hρ₁ : 0 ≤ ρ₁) (hM : 0 < M)
    (h_rad : ρ_deep + (ρ_V + (k : ℝ) * ρ₁) ≤ ρ_int)
    {S_deep S : Finset G} (hS_sub : S_deep ⊆ S) (hS_bohr : S_deep ⊆ bohrSet Γ ρ_deep)
    (V : ℕ → Finset G) (hV_ne : ∀ r < k, (V r).Nonempty)
    (hV_bohr : ∀ r < k, V r ⊆ bohrSet Γ ρ_V)
    (h_upper : ∀ r < k, ∀ z : G, nConv (muSet (V r)) (indSet S) z ≤ M) :
    M ^ (k - 1) *
        ((k : ℝ) * (S_deep.dens : ℝ) -
          ((k - 1 : ℕ) : ℝ) * M * ((bohrSet Γ ρ_int).dens : ℝ)) ≤
      lambdaAP k (bohrSet Γ ρ₁) (fun r z ↦
        if r = 0 then indSet (bohrSet Γ ρ_int) z * nConv (muSet (V 0)) (indSet S) z
        else nConv (muSet (V r)) (indSet S) z) := by
  let B_int := bohrSet Γ ρ_int
  let V₁ := bohrSet Γ ρ₁
  have hV₁_ne : V₁.Nonempty := bohrSet_nonempty Γ hρ₁
  let g : ℕ → G → ℝ := fun r ↦ nConv (muSet (V r)) (indSet S)
  let F : ℕ → G → ℝ := fun r z ↦ if r = 0 then indSet B_int z * g 0 z else g r z
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by positivity
  have h_prod_eq : ∀ x d : G,
      (∏ r ∈ Finset.range k, F r (x + r • d)) =
        indSet B_int x * ∏ r ∈ Finset.range k, g r (x + r • d) := by
    intro x d
    have h_range : Finset.range k = insert 0 (Finset.Ico 1 k) := by
      ext r
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have h0_notMem : (0 : ℕ) ∉ Finset.Ico 1 k := by simp
    rw [h_range, Finset.prod_insert h0_notMem, Finset.prod_insert h0_notMem, zero_nsmul, add_zero]
    have hF0 : F 0 x = indSet B_int x * g 0 x := by simp [F]
    have hF_rest :
        (∏ r ∈ Finset.Ico 1 k, F r (x + r • d)) =
          ∏ r ∈ Finset.Ico 1 k, g r (x + r • d) := by
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hr_ne : r ≠ 0 := by
        have := (Finset.mem_Ico.mp hr).1
        omega
      simp [F, hr_ne]
    rw [hF0, hF_rest, mul_assoc]
  have h_sum_univ : ∀ d : G,
      (∑ x : G, ∏ r ∈ Finset.range k, F r (x + r • d)) =
        ∑ x ∈ B_int, ∏ r ∈ Finset.range k, g r (x + r • d) := by
    intro d
    simp_rw [h_prod_eq _ d]
    simp only [indSet, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const_zero,
      add_zero]
  have h_d_ge : ∀ d ∈ V₁,
      M ^ (k - 1) *
          ((k : ℝ) * (S_deep.dens : ℝ) -
            ((k - 1 : ℕ) : ℝ) * M * (B_int.dens : ℝ)) ≤
        𝔼 x : G, ∏ r ∈ Finset.range k, F r (x + r • d) := by
    intro d hd
    rw [Fintype.expect_eq_sum_div_card, h_sum_univ d, coe_dens_eq S_deep, coe_dens_eq B_int]
    have h_sum := sum_bohrSet_prod_nConv_muSet_indSet_ge Γ hk hρ₁ hM h_rad hS_sub hS_bohr
      V hV_ne hV_bohr h_upper hd
    have h_div := div_le_div_of_nonneg_right h_sum hG_pos.le
    calc
      M ^ (k - 1) *
          ((k : ℝ) * ((S_deep.card : ℝ) / (Fintype.card G : ℝ)) -
            ((k - 1 : ℕ) : ℝ) * M * ((B_int.card : ℝ) / (Fintype.card G : ℝ)))
        = (M ^ (k - 1) *
            ((k : ℝ) * (S_deep.card : ℝ) -
              ((k - 1 : ℕ) : ℝ) * M * (B_int.card : ℝ))) /
            (Fintype.card G : ℝ) := by ring
      _ ≤ (∑ x ∈ B_int, ∏ r ∈ Finset.range k, g r (x + r • d)) / (Fintype.card G : ℝ) := h_div
  change _ ≤ lambdaAP k V₁ F
  unfold lambdaAP
  rw [Finset.expect_comm]
  calc
    M ^ (k - 1) *
        ((k : ℝ) * (S_deep.dens : ℝ) -
          ((k - 1 : ℕ) : ℝ) * M * (B_int.dens : ℝ))
      = 𝔼 _d ∈ V₁,
          (M ^ (k - 1) *
            ((k : ℝ) * (S_deep.dens : ℝ) -
              ((k - 1 : ℕ) : ℝ) * M * (B_int.dens : ℝ))) :=
        (Finset.expect_const hV₁_ne _).symm
    _ ≤ 𝔼 d ∈ V₁, 𝔼 x : G, ∏ r ∈ Finset.range k, F r (x + r • d) :=
        Finset.expect_le_expect h_d_ge

/-
## 3. Hybrid `k`-AP Telescoping and Dual Progression Function (`dualSlotAP`)

To compare the smoothed `k`-AP average
`lambdaAP k V₁ (fun r z ↦ if r = 0 then indSet B_int z * g 0 z else g r z)`
with the unsmoothed `k`-AP average
`lambdaAP k V₁ (fun r z ↦ if r = 0 then indSet B_int z * h 0 z else h r z)`,
we telescope across the `k` progression slots `j ∈ Finset.range k` and pass the `j`-th slot
difference `g j - h j` to the dual progression function `dualSlotAP k B_int V₁ g h j`.
-/

/-- Intermediate progression family taking `g r` on slots `r < j` and `h r` on slots `r ≥ j`. -/
def partialAP (g h : ℕ → G → ℝ) (j r : ℕ) (z : G) : ℝ :=
  if r < j then g r z else h r z

omit [Fintype G] [DecidableEq G] in
/-- Single-step difference of `∏ r ∈ Finset.range k, partialAP g h j r (x + r • d)` as `j`
increments to `j + 1`. -/
lemma prod_partialAP_succ_sub (k : ℕ) (g h : ℕ → G → ℝ) {j : ℕ} (hj : j < k) (x d : G) :
    (∏ r ∈ Finset.range k, partialAP g h (j + 1) r (x + r • d)) -
        (∏ r ∈ Finset.range k, partialAP g h j r (x + r • d)) =
      (g j (x + j • d) - h j (x + j • d)) *
        (∏ r ∈ Finset.range j, g r (x + r • d)) *
        (∏ r ∈ Finset.Ico (j + 1) k, h r (x + r • d)) := by
  have h_split : Finset.range k = insert j (Finset.range j ∪ Finset.Ico (j + 1) k) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico]
    omega
  have hj_notMem : j ∉ Finset.range j ∪ Finset.Ico (j + 1) k := by
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico, not_or]
    omega
  have h_disj : Disjoint (Finset.range j) (Finset.Ico (j + 1) k) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_range, Finset.mem_Ico] at hr1 hr2
    omega
  rw [h_split, Finset.prod_insert hj_notMem, Finset.prod_insert hj_notMem,
    Finset.prod_union h_disj, Finset.prod_union h_disj]
  have h_j_succ : partialAP g h (j + 1) j (x + j • d) = g j (x + j • d) := by
    simp [partialAP]
  have h_j_curr : partialAP g h j j (x + j • d) = h j (x + j • d) := by
    simp [partialAP]
  have h_lt_succ :
      (∏ r ∈ Finset.range j, partialAP g h (j + 1) r (x + r • d)) =
        ∏ r ∈ Finset.range j, g r (x + r • d) := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hr_lt : r < j + 1 := Nat.lt_succ_of_lt (Finset.mem_range.mp hr)
    simp [partialAP, hr_lt]
  have h_lt_curr :
      (∏ r ∈ Finset.range j, partialAP g h j r (x + r • d)) =
        ∏ r ∈ Finset.range j, g r (x + r • d) := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    simp [partialAP, Finset.mem_range.mp hr]
  have h_gt_succ :
      (∏ r ∈ Finset.Ico (j + 1) k, partialAP g h (j + 1) r (x + r • d)) =
        ∏ r ∈ Finset.Ico (j + 1) k, h r (x + r • d) := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hr_not_lt : ¬ r < j + 1 := not_lt.mpr (Finset.mem_Ico.mp hr).1
    simp [partialAP, hr_not_lt]
  have h_gt_curr :
      (∏ r ∈ Finset.Ico (j + 1) k, partialAP g h j r (x + r • d)) =
        ∏ r ∈ Finset.Ico (j + 1) k, h r (x + r • d) := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hr_not_lt : ¬ r < j := by
      have := (Finset.mem_Ico.mp hr).1
      omega
    simp [partialAP, hr_not_lt]
  rw [h_j_succ, h_j_curr, h_lt_succ, h_lt_curr, h_gt_succ, h_gt_curr]
  ring

omit [Fintype G] [DecidableEq G] in
/-- Telescoping decomposition of `∏ r ∈ Finset.range k, g r (x + r • d) - ∏ r ∈ Finset.range k, h r (x + r • d)`. -/
lemma prod_range_sub_eq_sum_range (k : ℕ) (g h : ℕ → G → ℝ) (x d : G) :
    (∏ r ∈ Finset.range k, g r (x + r • d)) -
        (∏ r ∈ Finset.range k, h r (x + r • d)) =
      ∑ j ∈ Finset.range k,
        (g j (x + j • d) - h j (x + j • d)) *
          (∏ r ∈ Finset.range j, g r (x + r • d)) *
          (∏ r ∈ Finset.Ico (j + 1) k, h r (x + r • d)) := by
  have h_top :
      (∏ r ∈ Finset.range k, partialAP g h k r (x + r • d)) =
        ∏ r ∈ Finset.range k, g r (x + r • d) := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    simp [partialAP, Finset.mem_range.mp hr]
  have h_bot :
      (∏ r ∈ Finset.range k, partialAP g h 0 r (x + r • d)) =
        ∏ r ∈ Finset.range k, h r (x + r • d) := by
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp [partialAP]
  rw [← h_top, ← h_bot,
    ← Finset.sum_range_sub (fun j ↦ ∏ r ∈ Finset.range k, partialAP g h j r (x + r • d)) k]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  exact prod_partialAP_succ_sub k g h (Finset.mem_range.mp hj) x d

/-- The dual progression function at slot `j`, obtained by changing variables to `z = x + j • d`
in the `j`-th hybrid progression expectation. -/
noncomputable def dualSlotAP (k : ℕ) (B_int V₁ : Finset G) (g h : ℕ → G → ℝ) (j : ℕ) (z : G) : ℝ :=
  𝔼 d ∈ V₁,
    indSet B_int (z - j • d) *
      (∏ r ∈ Finset.range j, g r (z - (j - r) • d)) *
      (∏ r ∈ Finset.Ico (j + 1) k, h r (z + (r - j) • d))

/-- **Telescoping Dual-Slot Decomposition of `lambdaAP` (`lambdaAP_slot0_indSet_sub_eq_sum_dualSlotAP`):**
The difference between `lambdaAP k V₁` evaluated on `g` (with `indSet B_int` in slot `0`) and on `h`
(with `indSet B_int` in slot `0`) equals the sum over `j ∈ Finset.range k` of the inner product of
`g j - h j` with `dualSlotAP k B_int V₁ g h j`. -/
theorem lambdaAP_slot0_indSet_sub_eq_sum_dualSlotAP
    {k : ℕ} (hk : 1 ≤ k) (B_int V₁ : Finset G) (g h : ℕ → G → ℝ) :
    lambdaAP k V₁ (fun r z ↦ if r = 0 then indSet B_int z * g 0 z else g r z) -
        lambdaAP k V₁ (fun r z ↦ if r = 0 then indSet B_int z * h 0 z else h r z) =
      ∑ j ∈ Finset.range k,
        𝔼 z : G, (g j z - h j z) * dualSlotAP k B_int V₁ g h j z := by
  let F_g : ℕ → G → ℝ := fun r z ↦ if r = 0 then indSet B_int z * g 0 z else g r z
  let F_h : ℕ → G → ℝ := fun r z ↦ if r = 0 then indSet B_int z * h 0 z else h r z
  have h_prod_slot0 : ∀ (q : ℕ → G → ℝ) (x d : G),
      (∏ r ∈ Finset.range k, (if r = 0 then indSet B_int (x + r • d) * q 0 (x + r • d) else q r (x + r • d))) =
        indSet B_int x * ∏ r ∈ Finset.range k, q r (x + r • d) := by
    intro q x d
    have h_range : Finset.range k = insert 0 (Finset.Ico 1 k) := by
      ext r
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have h0_notMem : (0 : ℕ) ∉ Finset.Ico 1 k := by simp
    rw [h_range, Finset.prod_insert h0_notMem, Finset.prod_insert h0_notMem, zero_nsmul, add_zero]
    simp only [ ↓reduceIte]
    have h_rest :
        (∏ r ∈ Finset.Ico 1 k, (if r = 0 then indSet B_int (x + r • d) * q 0 (x + r • d) else q r (x + r • d))) =
          ∏ r ∈ Finset.Ico 1 k, q r (x + r • d) := by
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hr_ne : r ≠ 0 := by
        have := (Finset.mem_Ico.mp hr).1
        omega
      simp [hr_ne]
    rw [h_rest, mul_assoc]
  have h_pointwise : ∀ x d : G,
      (∏ r ∈ Finset.range k, F_g r (x + r • d)) - (∏ r ∈ Finset.range k, F_h r (x + r • d)) =
        ∑ j ∈ Finset.range k,
          (g j (x + j • d) - h j (x + j • d)) *
            (indSet B_int x *
              (∏ r ∈ Finset.range j, g r (x + r • d)) *
              (∏ r ∈ Finset.Ico (j + 1) k, h r (x + r • d))) := by
    intro x d
    dsimp [F_g, F_h]
    rw [h_prod_slot0 g x d, h_prod_slot0 h x d, ← mul_sub,
      prod_range_sub_eq_sum_range k g h x d, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h_shift_j : ∀ j ∈ Finset.range k, ∀ d : G,
      (𝔼 x : G,
        (g j (x + j • d) - h j (x + j • d)) *
          (indSet B_int x *
            (∏ r ∈ Finset.range j, g r (x + r • d)) *
            (∏ r ∈ Finset.Ico (j + 1) k, h r (x + r • d)))) =
      𝔼 z : G,
        (g j z - h j z) *
          (indSet B_int (z - j • d) *
            (∏ r ∈ Finset.range j, g r (z - (j - r) • d)) *
            (∏ r ∈ Finset.Ico (j + 1) k, h r (z + (r - j) • d))) := by
    intro j _ d
    rw [← expect_add_right
      (fun z : G ↦
        (g j z - h j z) *
          (indSet B_int (z - j • d) *
            (∏ r ∈ Finset.range j, g r (z - (j - r) • d)) *
            (∏ r ∈ Finset.Ico (j + 1) k, h r (z + (r - j) • d))))
      (j • d)]
    refine Finset.expect_congr rfl fun x _ ↦ ?_
    have h_x : (x + j • d) - j • d = x := add_sub_cancel_right x (j • d)
    have h_lt :
        (∏ r ∈ Finset.range j, g r ((x + j • d) - (j - r) • d)) =
          ∏ r ∈ Finset.range j, g r (x + r • d) := by
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hr_le : r ≤ j := Nat.le_of_lt (Finset.mem_range.mp hr)
      have h_sub_add : (j - r) + r = j := Nat.sub_add_cancel hr_le
      have h_nsmul : j • d = (j - r) • d + r • d := by
        rw [← add_nsmul, h_sub_add]
      congr 1
      rw [h_nsmul]
      abel
    have h_gt :
        (∏ r ∈ Finset.Ico (j + 1) k, h r ((x + j • d) + (r - j) • d)) =
          ∏ r ∈ Finset.Ico (j + 1) k, h r (x + r • d) := by
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hj_le : j ≤ r := Nat.le_of_lt (Finset.mem_Ico.mp hr).1
      have h_add_sub : j + (r - j) = r := Nat.add_sub_of_le hj_le
      have h_nsmul : j • d + (r - j) • d = r • d := by
        rw [← add_nsmul, h_add_sub]
      congr 1
      rw [add_assoc, h_nsmul]
    rw [h_x, h_lt, h_gt]
  change lambdaAP k V₁ F_g - lambdaAP k V₁ F_h = _
  unfold lambdaAP
  rw [← Finset.expect_sub_distrib]
  simp_rw [← Finset.expect_sub_distrib, h_pointwise, Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.expect_comm]
  rw [Finset.expect_congr rfl fun d _ ↦ h_shift_j j hj d]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun z _ ↦ ?_
  dsimp [dualSlotAP]
  rw [Finset.mul_expect]

/-- Symmetry of `muSet (bohrSet Γ δ)` under negation enables moving `nConv (muSet (bohrSet Γ δ))`
from one factor of an expectation inner product to the other. -/
lemma expect_nConv_muSet_bohrSet_mul_eq
    (Γ : Finset (AddChar G ℂ)) (δ : ℝ) (f Φ : G → ℝ) :
    (𝔼 z : G, nConv (muSet (bohrSet Γ δ)) f z * Φ z) =
      𝔼 z : G, f z * nConv (muSet (bohrSet Γ δ)) Φ z := by
  let V := bohrSet Γ δ
  have hV_sym : ∀ y : G, muSet V (-y) = muSet V y := by
    intro y
    have h_iff : -y ∈ V ↔ y ∈ V :=
      ⟨fun h ↦ by simpa using neg_mem_bohrSet h, neg_mem_bohrSet⟩
    simp only [muSet, h_iff]
  dsimp [nConv]
  simp_rw [Finset.expect_mul, Finset.mul_expect]
  rw [Finset.expect_comm]
  have h_shift : ∀ y : G,
      (𝔼 z : G, muSet V y * f (z - y) * Φ z) =
        𝔼 w : G, muSet V y * (f w * Φ (w + y)) := by
    intro y
    rw [← expect_add_right (fun z : G ↦ muSet V y * f (z - y) * Φ z) y]
    refine Finset.expect_congr rfl fun w _ ↦ ?_
    rw [add_sub_cancel_right, mul_assoc]
  rw [Finset.expect_congr rfl fun y _ ↦ h_shift y]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun w _ ↦ ?_
  rw [← expect_neg_univ (fun y : G ↦ muSet V y * (f w * Φ (w + y)))]
  refine Finset.expect_congr rfl fun y _ ↦ ?_
  rw [hV_sym y, ← sub_eq_add_neg]
  ring

/-- Moving `nConv (muSet (bohrSet Γ δ)) f - f` across an inner product against `Φ`. -/
lemma expect_nConv_muSet_bohrSet_sub_mul_eq
    (Γ : Finset (AddChar G ℂ)) (δ : ℝ) (f Φ : G → ℝ) :
    (𝔼 z : G, (nConv (muSet (bohrSet Γ δ)) f z - f z) * Φ z) =
      𝔼 z : G, f z * (nConv (muSet (bohrSet Γ δ)) Φ z - Φ z) := by
  simp_rw [sub_mul, mul_sub, Finset.expect_sub_distrib,
    expect_nConv_muSet_bohrSet_mul_eq Γ δ f Φ]

omit [Fintype G] in
/-- When `g r` and `h r` are pointwise non-negative, `dualSlotAP k B_int V₁ g h j z ≥ 0`. -/
lemma dualSlotAP_nonneg (k : ℕ) (B_int V₁ : Finset G) (g h : ℕ → G → ℝ) (j : ℕ)
    (hg : ∀ r < j, ∀ z : G, 0 ≤ g r z)
    (hh : ∀ r ∈ Finset.Ico (j + 1) k, ∀ z : G, 0 ≤ h r z) (z : G) :
    0 ≤ dualSlotAP k B_int V₁ g h j z := by
  unfold dualSlotAP
  refine Finset.expect_nonneg fun d _ ↦ ?_
  refine mul_nonneg (mul_nonneg (indSet_nonneg B_int _) ?_) ?_
  · exact Finset.prod_nonneg fun r hr ↦ hg r (Finset.mem_range.mp hr) _
  · exact Finset.prod_nonneg fun r hr ↦ hh r hr _

/-- Pointwise Bohr-support and `L^∞` bound on `dualSlotAP`: if `B_int ⊆ bohrSet Γ ρ_int`,
`V₁ ⊆ bohrSet Γ ρ₁`, `0 ≤ g r ≤ M` for `r < j`, and `0 ≤ h r ≤ 1` for `j < r < k`, then
`dualSlotAP k B_int V₁ g h j z ≤ M ^ j * indSet (bohrSet Γ (ρ_int + j * ρ₁)) z`. -/
lemma dualSlotAP_le_mul_indSet_bohrSet
    (Γ : Finset (AddChar G ℂ)) {ρ_int ρ₁ M : ℝ} (hM : 0 ≤ M)
    (k : ℕ) {B_int V₁ : Finset G} (hB_int : B_int ⊆ bohrSet Γ ρ_int) (hV₁ : V₁ ⊆ bohrSet Γ ρ₁)
    (g h : ℕ → G → ℝ) (j : ℕ)
    (hg_nonneg : ∀ r < j, ∀ z : G, 0 ≤ g r z)
    (hg_le : ∀ r < j, ∀ z : G, g r z ≤ M)
    (hh_nonneg : ∀ r ∈ Finset.Ico (j + 1) k, ∀ z : G, 0 ≤ h r z)
    (hh_le : ∀ r ∈ Finset.Ico (j + 1) k, ∀ z : G, h r z ≤ 1) (z : G) :
    dualSlotAP k B_int V₁ g h j z ≤
      M ^ j * indSet (bohrSet Γ (ρ_int + (j : ℝ) * ρ₁)) z := by
  by_cases hz : z ∈ bohrSet Γ (ρ_int + (j : ℝ) * ρ₁)
  · simp only [indSet, if_pos hz, mul_one]
    unfold dualSlotAP
    by_cases hV₁_ne : V₁.Nonempty
    · calc
        (𝔼 d ∈ V₁,
          indSet B_int (z - j • d) *
            (∏ r ∈ Finset.range j, g r (z - (j - r) • d)) *
            (∏ r ∈ Finset.Ico (j + 1) k, h r (z + (r - j) • d)))
          ≤ 𝔼 _d ∈ V₁, M ^ j := by
            refine Finset.expect_le_expect fun d _ ↦ ?_
            have h1 : indSet B_int (z - j • d) ≤ 1 := indSet_le_one B_int _
            have h2 : (∏ r ∈ Finset.range j, g r (z - (j - r) • d)) ≤ M ^ j := by
              calc
                (∏ r ∈ Finset.range j, g r (z - (j - r) • d))
                  ≤ ∏ _r ∈ Finset.range j, M :=
                    Finset.prod_le_prod (fun r hr ↦ hg_nonneg r (Finset.mem_range.mp hr) _)
                      (fun r hr ↦ hg_le r (Finset.mem_range.mp hr) _)
                _ = M ^ j := by simp
            have h3 : (∏ r ∈ Finset.Ico (j + 1) k, h r (z + (r - j) • d)) ≤ 1 :=
              Finset.prod_le_one (fun r hr ↦ hh_nonneg r hr _) (fun r hr ↦ hh_le r hr _)
            have h2_nonneg : 0 ≤ ∏ r ∈ Finset.range j, g r (z - (j - r) • d) :=
              Finset.prod_nonneg fun r hr ↦ hg_nonneg r (Finset.mem_range.mp hr) _
            have h3_nonneg : 0 ≤ ∏ r ∈ Finset.Ico (j + 1) k, h r (z + (r - j) • d) :=
              Finset.prod_nonneg fun r hr ↦ hh_nonneg r hr _
            calc
              indSet B_int (z - j • d) *
                  (∏ r ∈ Finset.range j, g r (z - (j - r) • d)) *
                  (∏ r ∈ Finset.Ico (j + 1) k, h r (z + (r - j) • d))
                ≤ 1 * M ^ j * 1 := by
                  gcongr
              _ = M ^ j := by ring
        _ = M ^ j := Finset.expect_const hV₁_ne (M ^ j)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hV₁_ne]
      simp [pow_nonneg hM j]
  · simp only [indSet, if_neg hz, mul_zero]
    unfold dualSlotAP
    refine le_of_eq (Finset.expect_eq_zero fun d hd ↦ ?_)
    have h_notMem : z - j • d ∉ B_int := by
      intro h_in
      have h_jd : j • d ∈ bohrSet Γ ((j : ℝ) * ρ₁) := nsmul_mem_bohrSet Γ (hV₁ hd) j
      have h_add := add_mem_bohrSet (hB_int h_in) h_jd
      have h_eq : (z - j • d) + j • d = z := sub_add_cancel z (j • d)
      rw [h_eq] at h_add
      exact hz h_add
    simp [indSet, if_neg h_notMem]

/-- Second-moment (`L^2`) bound on the normalized dual progression function
`M⁻¹ ^ j * dualSlotAP k B_int V₁ g h j`: its expectation square is at most
`(bohrSet Γ (ρ_int + j * ρ₁)).dens`. -/
lemma expect_dualSlotAP_sq_le
    (Γ : Finset (AddChar G ℂ)) {ρ_int ρ₁ M : ℝ} (hM : 0 ≤ M)
    (k : ℕ) {B_int V₁ : Finset G} (hB_int : B_int ⊆ bohrSet Γ ρ_int) (hV₁ : V₁ ⊆ bohrSet Γ ρ₁)
    (g h : ℕ → G → ℝ) (j : ℕ)
    (hg_nonneg : ∀ r < j, ∀ z : G, 0 ≤ g r z)
    (hg_le : ∀ r < j, ∀ z : G, g r z ≤ M)
    (hh_nonneg : ∀ r ∈ Finset.Ico (j + 1) k, ∀ z : G, 0 ≤ h r z)
    (hh_le : ∀ r ∈ Finset.Ico (j + 1) k, ∀ z : G, h r z ≤ 1) :
    (𝔼 z : G, (dualSlotAP k B_int V₁ g h j z) ^ 2) ≤
      (M ^ j) ^ 2 * ((bohrSet Γ (ρ_int + (j : ℝ) * ρ₁)).dens : ℝ) := by
  let B_j := bohrSet Γ (ρ_int + (j : ℝ) * ρ₁)
  calc
    (𝔼 z : G, (dualSlotAP k B_int V₁ g h j z) ^ 2)
      ≤ 𝔼 z : G, (M ^ j * indSet B_j z) ^ 2 := by
        refine Finset.expect_le_expect fun z _ ↦ ?_
        have h_nonneg := dualSlotAP_nonneg k B_int V₁ g h j hg_nonneg hh_nonneg z
        have h_le := dualSlotAP_le_mul_indSet_bohrSet Γ hM k hB_int hV₁ g h j
          hg_nonneg hg_le hh_nonneg hh_le z
        exact pow_le_pow_left₀ h_nonneg h_le 2
    _ = (M ^ j) ^ 2 * 𝔼 z : G, indSet B_j z := by
        have h_sq : ∀ z : G, (M ^ j * indSet B_j z) ^ 2 = (M ^ j) ^ 2 * indSet B_j z := by
          intro z
          unfold indSet
          split_ifs <;> ring
        simp_rw [h_sq, ← Finset.mul_expect]
    _ = (M ^ j) ^ 2 * (B_j.dens : ℝ) := by
        congr 1
        rw [coe_dens_eq]
        simp [indSet, Fintype.expect_eq_sum_div_card]

/-
## 4. Master `k`-AP Bohr Density Increment Dichotomy and Slot-`j` Local Bogolyubov Bound

Combining the smoothed `k`-AP positivity lower bound (`lambdaAP_bohrSet_nConv_muSet_indSet_ge`),
the telescoping dual-slot decomposition (`lambdaAP_slot0_indSet_sub_eq_sum_dualSlotAP`),
the diagonal bound for `k`-AP-free sets (`lambdaAP_slot0_indSet_le_of_not_hasGroupAP`), and the
general-`F` Local Bogolyubov smoothing theorem (`inner_product_indSet_general_local_bogolyubov_rel`),
we obtain the master Bohr density increment dichotomy (`bohr_density_increment_or_dualSlotAP_correlates`)
and the slot-`j` Local Bogolyubov bound (`dualSlotAP_local_bogolyubov_rel`).
-/

/-- If `¬ HasGroupAP S k`, `1 ≤ k`, and `0 ∈ V₁`, then the unsmoothed `k`-AP functional restricted to
`B_int` in slot `0` receives contributions only from the diagonal `d = 0` and is at most
`(1 / V₁.card) * S.dens`. -/
theorem lambdaAP_slot0_indSet_le_of_not_hasGroupAP
    {k : ℕ} (hk : 1 ≤ k) (B_int : Finset G) {S V₁ : Finset G}
    (h0V₁ : (0 : G) ∈ V₁) (hno : ¬ HasGroupAP S k) :
    lambdaAP k V₁ (fun r z ↦ if r = 0 then indSet B_int z * indSet S z else indSet S z) ≤
      (1 / (V₁.card : ℝ)) * (S.dens : ℝ) := by
  have : Nonempty G := ⟨0⟩
  have hV₁_ne : V₁.Nonempty := ⟨0, h0V₁⟩
  have hV₁_pos : (0 : ℝ) < (V₁.card : ℝ) := by exact_mod_cast hV₁_ne.card_pos
  let F_S : ℕ → G → ℝ := fun r z ↦ if r = 0 then indSet B_int z * indSet S z else indSet S z
  have h_prod_le : ∀ x d : G,
      (∏ r ∈ Finset.range k, F_S r (x + r • d)) ≤
        ∏ r ∈ Finset.range k, indSet S (x + r • d) := by
    intro x d
    refine Finset.prod_le_prod (fun r _ ↦ ?_) (fun r _ ↦ ?_)
    · dsimp [F_S]
      split_ifs
      · exact mul_nonneg (indSet_nonneg B_int _) (indSet_nonneg S _)
      · exact indSet_nonneg S _
    · dsimp [F_S]
      split_ifs
      · exact mul_le_of_le_one_left (indSet_nonneg S _) (indSet_le_one B_int _)
      · exact le_rfl
  have h_d_ne_zero : ∀ d ∈ V₁, d ≠ 0 →
      (𝔼 x : G, ∏ r ∈ Finset.range k, F_S r (x + r • d)) = 0 := by
    intro d _ hd
    refine Finset.expect_eq_zero fun x _ ↦ ?_
    have h_not_all : ¬ ∀ r < k, x + r • d ∈ S := fun hall ↦ hno ⟨x, d, hd, hall⟩
    push Not at h_not_all
    rcases h_not_all with ⟨r₀, hr₀, hnotMem⟩
    have h_zero : F_S r₀ (x + r₀ • d) = 0 := by
      dsimp [F_S]
      split_ifs <;> simp [indSet, if_neg hnotMem]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hr₀) h_zero
  have h_at_zero :
      (𝔼 x : G, ∏ r ∈ Finset.range k, F_S r (x + r • (0 : G))) ≤ (S.dens : ℝ) := by
    have h_pt : ∀ x : G,
        (∏ r ∈ Finset.range k, F_S r (x + r • (0 : G))) ≤ indSet S x := by
      intro x
      refine (h_prod_le x 0).trans ?_
      simp only [nsmul_zero, add_zero, Finset.prod_const, Finset.card_range]
      by_cases hx : x ∈ S
      · simp [indSet, if_pos hx]
      · simp [indSet, if_neg hx, zero_pow (by omega : k ≠ 0)]
    have h_dens : (𝔼 x : G, indSet S x) = (S.dens : ℝ) := by
      rw [coe_dens_eq]
      simp [indSet, Fintype.expect_eq_sum_div_card]
    rw [← h_dens]
    exact Finset.expect_le_expect fun x _ ↦ h_pt x
  change lambdaAP k V₁ F_S ≤ _
  unfold lambdaAP
  rw [Finset.expect_comm, Finset.expect_eq_sum_div_card,
    Finset.sum_eq_single (0 : G) (fun d hd hne ↦ h_d_ne_zero d hd hne)
      (fun hnot ↦ absurd h0V₁ hnot),
    one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right h_at_zero hV₁_pos.le

/-- **Master Smoothed vs. Unsmoothed `k`-AP Inequality (`sum_dualSlotAP_ge_of_not_hasGroupAP`):**
If `¬ HasGroupAP S k` and `nConv (muSet (bohrSet (Γ_slot r) (δ_slot r))) (indSet S) z ≤ M` for all
`r < k`, then the sum over `j ∈ Finset.range k` of the inner product of `indSet S` with
`nConv (muSet (bohrSet (Γ_slot j) (δ_slot j))) (dualSlotAP ...) - dualSlotAP ...` is at least
`M ^ (k - 1) * (k * S_deep.dens - (k - 1) * M * B_int.dens) - (1 / V₁.card) * S.dens`. -/
theorem sum_dualSlotAP_ge_of_not_hasGroupAP
    (Γ : Finset (AddChar G ℂ)) {k : ℕ} (hk : 1 ≤ k)
    {ρ_deep ρ_V ρ₁ ρ_int M : ℝ} (hρ₁ : 0 ≤ ρ₁) (hM : 0 < M)
    (h_rad : ρ_deep + (ρ_V + (k : ℝ) * ρ₁) ≤ ρ_int)
    {S_deep S : Finset G} (hS_sub : S_deep ⊆ S) (hS_bohr : S_deep ⊆ bohrSet Γ ρ_deep)
    (hno : ¬ HasGroupAP S k)
    (Γ_slot : ℕ → Finset (AddChar G ℂ)) (δ_slot : ℕ → ℝ)
    (hδ_nonneg : ∀ r < k, 0 ≤ δ_slot r)
    (hV_bohr : ∀ r < k, bohrSet (Γ_slot r) (δ_slot r) ⊆ bohrSet Γ ρ_V)
    (h_upper : ∀ r < k, ∀ z : G,
      nConv (muSet (bohrSet (Γ_slot r) (δ_slot r))) (indSet S) z ≤ M) :
    M ^ (k - 1) *
        ((k : ℝ) * (S_deep.dens : ℝ) -
          ((k - 1 : ℕ) : ℝ) * M * ((bohrSet Γ ρ_int).dens : ℝ)) -
      (1 / ((bohrSet Γ ρ₁).card : ℝ)) * (S.dens : ℝ) ≤
    ∑ j ∈ Finset.range k,
      𝔼 z : G, indSet S z *
        (nConv (muSet (bohrSet (Γ_slot j) (δ_slot j)))
          (dualSlotAP k (bohrSet Γ ρ_int) (bohrSet Γ ρ₁)
            (fun r ↦ nConv (muSet (bohrSet (Γ_slot r) (δ_slot r))) (indSet S))
            (fun _ ↦ indSet S) j) z -
          dualSlotAP k (bohrSet Γ ρ_int) (bohrSet Γ ρ₁)
            (fun r ↦ nConv (muSet (bohrSet (Γ_slot r) (δ_slot r))) (indSet S))
            (fun _ ↦ indSet S) j z) := by
  have : Nonempty G := ⟨0⟩
  let B_int := bohrSet Γ ρ_int
  let V₁ := bohrSet Γ ρ₁
  let V : ℕ → Finset G := fun r ↦ bohrSet (Γ_slot r) (δ_slot r)
  have hV_ne : ∀ r < k, (V r).Nonempty := fun r hr ↦ bohrSet_nonempty (Γ_slot r) (hδ_nonneg r hr)
  let g : ℕ → G → ℝ := fun r ↦ nConv (muSet (V r)) (indSet S)
  let h : ℕ → G → ℝ := fun _ ↦ indSet S
  have h_pos := lambdaAP_bohrSet_nConv_muSet_indSet_ge Γ hk hρ₁ hM h_rad hS_sub hS_bohr
    V hV_ne hV_bohr h_upper
  have h_unsmoothed := lambdaAP_slot0_indSet_le_of_not_hasGroupAP hk B_int
    (zero_mem_bohrSet Γ hρ₁) hno
  have h_tele := lambdaAP_slot0_indSet_sub_eq_sum_dualSlotAP hk B_int V₁ g h
  have h_adj :
      (∑ j ∈ Finset.range k, 𝔼 z : G, (g j z - h j z) * dualSlotAP k B_int V₁ g h j z) =
        ∑ j ∈ Finset.range k,
          𝔼 z : G, indSet S z *
            (nConv (muSet (V j)) (dualSlotAP k B_int V₁ g h j) z -
              dualSlotAP k B_int V₁ g h j z) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact expect_nConv_muSet_bohrSet_sub_mul_eq (Γ_slot j) (δ_slot j) (indSet S)
      (dualSlotAP k B_int V₁ g h j)
  linarith

/-- **Master `k`-AP Bohr Density Increment Dichotomy (`bohr_density_increment_or_dualSlotAP_correlates`):**
For any `k`-AP-free set `S : Finset G`, either `S` has density strictly exceeding `M` on a translate
of one of the smoothing Bohr sets `bohrSet (Γ_slot r) (δ_slot r)` (`r < k`), or there exists a slot
`j < k` whose dual progression function `dualSlotAP` has large correlation with `indSet S`. -/
theorem bohr_density_increment_or_dualSlotAP_correlates
    (Γ : Finset (AddChar G ℂ)) {k : ℕ} (hk : 1 ≤ k)
    {ρ_deep ρ_V ρ₁ ρ_int M : ℝ} (hρ₁ : 0 ≤ ρ₁) (hM : 0 < M)
    (h_rad : ρ_deep + (ρ_V + (k : ℝ) * ρ₁) ≤ ρ_int)
    {S_deep S : Finset G} (hS_sub : S_deep ⊆ S) (hS_bohr : S_deep ⊆ bohrSet Γ ρ_deep)
    (hno : ¬ HasGroupAP S k)
    (Γ_slot : ℕ → Finset (AddChar G ℂ)) (δ_slot : ℕ → ℝ)
    (hδ_nonneg : ∀ r < k, 0 ≤ δ_slot r)
    (hV_bohr : ∀ r < k, bohrSet (Γ_slot r) (δ_slot r) ⊆ bohrSet Γ ρ_V) :
    (∃ r < k, ∃ z : G, M < nConv (muSet (bohrSet (Γ_slot r) (δ_slot r))) (indSet S) z) ∨
      ∃ j < k,
        M ^ (k - 1) *
            ((k : ℝ) * (S_deep.dens : ℝ) -
              ((k - 1 : ℕ) : ℝ) * M * ((bohrSet Γ ρ_int).dens : ℝ)) -
          (1 / ((bohrSet Γ ρ₁).card : ℝ)) * (S.dens : ℝ) ≤
        (k : ℝ) *
          𝔼 z : G, indSet S z *
            (nConv (muSet (bohrSet (Γ_slot j) (δ_slot j)))
              (dualSlotAP k (bohrSet Γ ρ_int) (bohrSet Γ ρ₁)
                (fun r ↦ nConv (muSet (bohrSet (Γ_slot r) (δ_slot r))) (indSet S))
                (fun _ ↦ indSet S) j) z -
              dualSlotAP k (bohrSet Γ ρ_int) (bohrSet Γ ρ₁)
                (fun r ↦ nConv (muSet (bohrSet (Γ_slot r) (δ_slot r))) (indSet S))
                (fun _ ↦ indSet S) j z) := by
  by_cases h_inc : ∃ r < k, ∃ z : G, M < nConv (muSet (bohrSet (Γ_slot r) (δ_slot r))) (indSet S) z
  · exact Or.inl h_inc
  · right
    push Not at h_inc
    have h_sum := sum_dualSlotAP_ge_of_not_hasGroupAP Γ hk hρ₁ hM h_rad hS_sub hS_bohr hno
      Γ_slot δ_slot hδ_nonneg hV_bohr h_inc
    let Δ : ℝ :=
      M ^ (k - 1) *
        ((k : ℝ) * (S_deep.dens : ℝ) -
          ((k - 1 : ℕ) : ℝ) * M * ((bohrSet Γ ρ_int).dens : ℝ)) -
      (1 / ((bohrSet Γ ρ₁).card : ℝ)) * (S.dens : ℝ)
    let term : ℕ → ℝ := fun j ↦
      𝔼 z : G, indSet S z *
        (nConv (muSet (bohrSet (Γ_slot j) (δ_slot j)))
          (dualSlotAP k (bohrSet Γ ρ_int) (bohrSet Γ ρ₁)
            (fun r ↦ nConv (muSet (bohrSet (Γ_slot r) (δ_slot r))) (indSet S))
            (fun _ ↦ indSet S) j) z -
          dualSlotAP k (bohrSet Γ ρ_int) (bohrSet Γ ρ₁)
            (fun r ↦ nConv (muSet (bohrSet (Γ_slot r) (δ_slot r))) (indSet S))
            (fun _ ↦ indSet S) j z)
    have h_range_ne : (Finset.range k).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
    have h_sum_const :
        (∑ _j ∈ Finset.range k, Δ) ≤ ∑ j ∈ Finset.range k, (k : ℝ) * term j := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left h_sum (by positivity)
    obtain ⟨j, hj, hj_le⟩ := Finset.exists_le_of_sum_le h_range_ne h_sum_const
    exact ⟨j, Finset.mem_range.mp hj, hj_le⟩

/-- **Slot-`j` Local Bogolyubov Smoothing Bound (`dualSlotAP_local_bogolyubov_rel`):**
Applying `inner_product_indSet_general_local_bogolyubov_rel` and `expect_dualSlotAP_sq_le` to the
normalized slot-`j` dual progression function `(M ^ j)⁻¹ * dualSlotAP k B_int V₁ g h j` bounds the
`(2 * m)`-th power of the normalized slot-`j` correlation by the Croot-Sisask tail error plus the
Chang spectral error. -/
theorem dualSlotAP_local_bogolyubov_rel
    {X : Finset G} (hX : X.Nonempty) (Γ Λ : Finset (AddChar G ℂ))
    {ρ_W δ ε : ℝ} (hδ : 0 ≤ δ) (hδ_le : δ ≤ ρ_W) (hε : 0 ≤ ε)
    (h_reg : ((bohrSet Γ ρ_W).card : ℝ) ≤ (1 + ε / 4) * ((bohrSet Γ (ρ_W - δ)).card : ℝ))
    (hΛ : ∀ ψ ∈ largeSpectrum X (1 / 2),
      ∃ ψ₁ ∈ Finset.addSpan Λ, ∃ φ ∈ largeSpectrum (bohrSet Γ ρ_W) (1 / 2), ψ = ψ₁ + φ)
    {ρ_int ρ₁ M s B_err : ℝ} (hM : 0 < M) (hs_pos : 0 < s)
    (k : ℕ) {B_int V₁ S : Finset G}
    (hB_int : B_int ⊆ bohrSet Γ ρ_int) (hV₁ : V₁ ⊆ bohrSet Γ ρ₁)
    (hS_dens : (S.dens : ℝ) ≤ s)
    (g h : ℕ → G → ℝ) (j : ℕ)
    (hB_j_dens : ((bohrSet Γ (ρ_int + (j : ℝ) * ρ₁)).dens : ℝ) ≤ s)
    (hg_nonneg : ∀ r < j, ∀ z : G, 0 ≤ g r z)
    (hg_le : ∀ r < j, ∀ z : G, g r z ≤ M)
    (hh_nonneg : ∀ r ∈ Finset.Ico (j + 1) k, ∀ z : G, 0 ≤ h r z)
    (hh_le : ∀ r ∈ Finset.Ico (j + 1) k, ∀ z : G, h r z ≤ 1)
    {m : ℕ} (hm : 0 < m) (t : ℕ)
    (hΦ_shift : ∀ z ∈ X,
      (𝔼 y : G,
        (dualSlotAP k B_int V₁ g h j (y - z) -
          dualSlotAP k B_int V₁ g h j y) ^ (2 * m)) ≤
        (M ^ j) ^ (2 * m) * (s * B_err)) :
    let V := bohrSet (Γ ∪ Λ) δ
    let Φ := dualSlotAP k B_int V₁ g h j
    ((1 / (M ^ j * s)) *
        (𝔼 y : G, indSet S y * (nConv (muSet V) Φ y - Φ y))) ^ (2 * m) ≤
      (4 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * B_err) +
        (2 : ℝ) ^ (2 * m) * ((Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t) ^ (2 * m) := by
  intro V Φ
  let c : ℝ := (M ^ j)⁻¹
  have hMj_pos : 0 < M ^ j := pow_pos hM j
  let F : G → ℝ := fun y ↦ c * Φ y
  have hF_sq : (𝔼 x : G, (F x) ^ 2) ≤ s := by
    have h_sq := expect_dualSlotAP_sq_le Γ hM.le k hB_int hV₁ g h j
      hg_nonneg hg_le hh_nonneg hh_le
    have h_eq : ∀ x : G, (F x) ^ 2 = c ^ 2 * (Φ x) ^ 2 := fun x ↦ by
      dsimp [F]
      ring
    simp_rw [h_eq, ← Finset.mul_expect]
    calc
      c ^ 2 * (𝔼 x : G, (Φ x) ^ 2)
        ≤ c ^ 2 * ((M ^ j) ^ 2 * ((bohrSet Γ (ρ_int + (j : ℝ) * ρ₁)).dens : ℝ)) :=
          mul_le_mul_of_nonneg_left h_sq (sq_nonneg c)
      _ = ((bohrSet Γ (ρ_int + (j : ℝ) * ρ₁)).dens : ℝ) := by
          dsimp [c]
          field_simp [hMj_pos.ne']
      _ ≤ s := hB_j_dens
  have hF_shift : ∀ z ∈ X, (𝔼 y : G, (F (y - z) - F y) ^ (2 * m)) ≤ s * B_err := by
    intro z hz
    have h_eq : ∀ y : G, (F (y - z) - F y) ^ (2 * m) = c ^ (2 * m) * (Φ (y - z) - Φ y) ^ (2 * m) := by
      intro y
      dsimp [F]
      rw [← mul_sub, mul_pow]
    simp_rw [h_eq, ← Finset.mul_expect]
    calc
      c ^ (2 * m) * (𝔼 y : G, (Φ (y - z) - Φ y) ^ (2 * m))
        ≤ c ^ (2 * m) * ((M ^ j) ^ (2 * m) * (s * B_err)) :=
          mul_le_mul_of_nonneg_left (hΦ_shift z hz) (Even.pow_nonneg (even_two_mul m) c)
      _ = s * B_err := by
          dsimp [c]
          rw [inv_pow]
          field_simp [hMj_pos.ne']
  have h_lin :
      (1 / (M ^ j * s)) * (𝔼 y : G, indSet S y * (nConv (muSet V) Φ y - Φ y)) =
        (1 / s) * (𝔼 y : G, indSet S y * (nConv (muSet V) F y - F y)) := by
    have h_pt : ∀ y : G,
        indSet S y * (nConv (muSet V) F y - F y) =
          c * (indSet S y * (nConv (muSet V) Φ y - Φ y)) := by
      intro y
      have h_conv : nConv (muSet V) F y = c * nConv (muSet V) Φ y := by
        dsimp [nConv, F]
        rw [Finset.mul_expect]
        refine Finset.expect_congr rfl fun x _ ↦ by ring
      dsimp [F]
      rw [h_conv]
      ring
    simp_rw [h_pt, ← Finset.mul_expect]
    dsimp [c]
    field_simp [hMj_pos.ne', hs_pos.ne']
  rw [h_lin]
  exact inner_product_indSet_general_local_bogolyubov_rel hX Γ Λ hδ hδ_le hε h_reg hΛ
    S hs_pos hS_dens hF_sq hm t hF_shift

/-
## 5. Explicit Slot Evaluations and Pointwise/Croot-Sisask Reduction of `dualSlotAP`

We conclude by recording the explicit forms of `dualSlotAP` at the top slot `j = k - 1`, the
penultimate slot `j = k - 2`, and the bottom slot `j = 0` for `k = 3`, together with the pointwise
Lipschitz smoothing bound (`abs_expect_indSet_mul_nConv_muSet_sub_le`) and the exact reduction of
`dualSlotAP 3` at `j = 0` to a `muSet` convolution (`dualSlotAP_three_zero_eq_nConv_muSet_image`).
-/

/-- For any non-empty `V : Finset G` and `Φ : G → ℝ`, `nConv (muSet V) Φ y - Φ y` is the expectation
over `z ∈ V` of `Φ (y - z) - Φ y`. -/
lemma nConv_muSet_sub_eq_expect {V : Finset G} (hV : V.Nonempty) (Φ : G → ℝ) (y : G) :
    nConv (muSet V) Φ y - Φ y = 𝔼 z ∈ V, (Φ (y - z) - Φ y) := by
  rw [← expect_mem_sub_eq_nConv_muSet, Finset.expect_sub_distrib, Finset.expect_const hV]

/-- If `|Φ (y - z) - Φ y| ≤ ε` for all `y : G` and `z ∈ V`, then
`|𝔼 y : G, indSet S y * (nConv (muSet V) Φ y - Φ y)| ≤ ε * S.dens`. -/
theorem abs_expect_indSet_mul_nConv_muSet_sub_le
    [Nonempty G] {V : Finset G} (hV : V.Nonempty) (S : Finset G) (Φ : G → ℝ) {ε : ℝ}
    (h_lip : ∀ z ∈ V, ∀ y : G, |Φ (y - z) - Φ y| ≤ ε) :
    |𝔼 y : G, indSet S y * (nConv (muSet V) Φ y - Φ y)| ≤ ε * (S.dens : ℝ) := by
  have h_pt : ∀ y : G,
      |indSet S y * (nConv (muSet V) Φ y - Φ y)| ≤ indSet S y * ε := by
    intro y
    rw [abs_mul, abs_of_nonneg (indSet_nonneg S y)]
    refine mul_le_mul_of_nonneg_left ?_ (indSet_nonneg S y)
    rw [nConv_muSet_sub_eq_expect hV Φ y]
    calc
      |𝔼 z ∈ V, (Φ (y - z) - Φ y)|
        ≤ 𝔼 z ∈ V, |Φ (y - z) - Φ y| := Finset.abs_expect_le _ _
      _ ≤ 𝔼 _z ∈ V, ε := Finset.expect_le_expect fun z hz ↦ h_lip z hz y
      _ = ε := Finset.expect_const hV ε
  have h_dens : (𝔼 y : G, indSet S y) = (S.dens : ℝ) := by
    rw [coe_dens_eq]
    simp [indSet, Fintype.expect_eq_sum_div_card]
  calc
    |𝔼 y : G, indSet S y * (nConv (muSet V) Φ y - Φ y)|
      ≤ 𝔼 y : G, |indSet S y * (nConv (muSet V) Φ y - Φ y)| := Finset.abs_expect_le _ _
    _ ≤ 𝔼 y : G, indSet S y * ε := Finset.expect_le_expect fun y _ ↦ h_pt y
    _ = (𝔼 y : G, indSet S y) * ε := by rw [← Finset.expect_mul]
    _ = ε * (S.dens : ℝ) := by rw [h_dens, mul_comm]

omit [Fintype G] in
/-- At the top slot `j = k - 1` (for `1 ≤ k`), the unsmoothed product over `Finset.Ico k k` is empty,
so `dualSlotAP` depends only on the smoothed factors `g r` (`r < k - 1`). -/
lemma dualSlotAP_last_eq {k : ℕ} (hk : 1 ≤ k) (B_int V₁ : Finset G) (g h : ℕ → G → ℝ) (z : G) :
    dualSlotAP k B_int V₁ g h (k - 1) z =
      𝔼 d ∈ V₁,
        indSet B_int (z - (k - 1) • d) *
          ∏ r ∈ Finset.range (k - 1), g r (z - (k - 1 - r) • d) := by
  unfold dualSlotAP
  have h_sub : k - 1 + 1 = k := Nat.sub_add_cancel hk
  rw [h_sub, Finset.Ico_self]
  refine Finset.expect_congr rfl fun d _ ↦ ?_
  rw [Finset.prod_empty, mul_one]

omit [Fintype G] in
/-- At the penultimate slot `j = k - 2` (for `2 ≤ k`), the unsmoothed product over
`Finset.Ico (k - 1) k` reduces to the single factor `h (k - 1) (z + d)`. -/
lemma dualSlotAP_penultimate_eq {k : ℕ} (hk : 2 ≤ k) (B_int V₁ : Finset G)
    (g h : ℕ → G → ℝ) (z : G) :
    dualSlotAP k B_int V₁ g h (k - 2) z =
      𝔼 d ∈ V₁,
        indSet B_int (z - (k - 2) • d) *
          (∏ r ∈ Finset.range (k - 2), g r (z - (k - 2 - r) • d)) *
          h (k - 1) (z + d) := by
  unfold dualSlotAP
  have h_add : k - 2 + 1 = k - 1 := by omega
  have h_ico : Finset.Ico (k - 1) k = {k - 1} := by
    have h_succ : k = (k - 1) + 1 := by omega
    conv_rhs => rw [← Nat.Ico_succ_singleton (k - 1)]
    rw [← h_succ]
  have h_sub : k - 1 - (k - 2) = 1 := by omega
  rw [h_add, h_ico]
  refine Finset.expect_congr rfl fun d _ ↦ ?_
  rw [Finset.prod_singleton, h_sub, one_nsmul]

omit [Fintype G] in
/-- At the bottom slot `j = 0` for `k = 3`, `dualSlotAP 3 B_int V₁ g h 0 z` simplifies to
`indSet B_int z * 𝔼 d ∈ V₁, h 1 (z + d) * h 2 (z + (2 : ℕ) • d)`. -/
lemma dualSlotAP_three_zero_eq (B_int V₁ : Finset G) (g h : ℕ → G → ℝ) (z : G) :
    dualSlotAP 3 B_int V₁ g h 0 z =
      indSet B_int z * 𝔼 d ∈ V₁, (h 1 (z + d) * h 2 (z + (2 : ℕ) • d)) := by
  unfold dualSlotAP
  have h_ico : Finset.Ico 1 3 = {1, 2} := by
    ext r
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [Finset.range_zero, h_ico, Finset.mul_expect]
  refine Finset.expect_congr rfl fun d _ ↦ ?_
  rw [zero_nsmul, sub_zero, Finset.prod_empty, mul_one,
    Finset.prod_pair (by decide : (1 : ℕ) ≠ 2)]
  simp

/-- **Reduction of `dualSlotAP 3` at Slot `0` to `nConv (muSet (S₁.image (2 • ·)))`:**
When `z ∈ bohrSet Γ ρ_int`, `S₁ ⊆ bohrSet Γ (ρ₁ - ρ_int)` is non-empty, `V₁ = bohrSet Γ ρ₁`, and
`x ↦ (2 : ℕ) • x` is injective on `G`, every `u ∈ S₁` has `u - z ∈ V₁`, so the step average
`𝔼 d ∈ V₁, indSet S₁ (z + d) * ψ (z + (2 : ℕ) • d)` equals
`(S₁.card / V₁.card) * nConv (muSet (S₁.image (fun u ↦ (2 : ℕ) • u))) (fun w ↦ ψ (-w)) z`. -/
theorem expect_step_three_zero_eq_nConv_muSet_image
    (Γ : Finset (AddChar G ℂ)) {ρ_int ρ₁ : ℝ} (hρ₁ : 0 ≤ ρ₁)
    (h_inj : Function.Injective (fun x : G ↦ (2 : ℕ) • x))
    {S₁ : Finset G} (hS₁_ne : S₁.Nonempty) (hS₁_bohr : S₁ ⊆ bohrSet Γ (ρ₁ - ρ_int))
    (ψ : G → ℝ) {z : G} (hz : z ∈ bohrSet Γ ρ_int) :
    (𝔼 d ∈ bohrSet Γ ρ₁, indSet S₁ (z + d) * ψ (z + (2 : ℕ) • d)) =
      ((S₁.card : ℝ) / ((bohrSet Γ ρ₁).card : ℝ)) *
        nConv (muSet (S₁.image (fun u : G ↦ (2 : ℕ) • u))) (fun w : G ↦ ψ (-w)) z := by
  let V₁ := bohrSet Γ ρ₁
  have hV₁_ne : V₁.Nonempty := bohrSet_nonempty Γ hρ₁
  have : Nonempty G := ⟨hV₁_ne.choose⟩
  let B := S₁.image (fun u : G ↦ (2 : ℕ) • u)
  have hB_card : B.card = S₁.card := Finset.card_image_of_injective S₁ h_inj
  have hB_ne : B.Nonempty := hS₁_ne.image _
  have h_sum_V₁ :
      (∑ d ∈ V₁, indSet S₁ (z + d) * ψ (z + (2 : ℕ) • d)) =
        ∑ d : G, indSet S₁ (z + d) * ψ (z + (2 : ℕ) • d) := by
    refine Finset.sum_subset (Finset.subset_univ V₁) fun d _ hd_notMem ↦ ?_
    by_cases hzd : z + d ∈ S₁
    · exfalso
      have h_sub := sub_mem_bohrSet (hS₁_bohr hzd) hz
      have h_eq1 : (z + d) - z = d := by abel
      have h_eq2 : (ρ₁ - ρ_int) + ρ_int = ρ₁ := by ring
      rw [h_eq1, h_eq2] at h_sub
      exact hd_notMem h_sub
    · simp [indSet, if_neg hzd]
  have h_shift :
      (∑ d : G, indSet S₁ (z + d) * ψ (z + (2 : ℕ) • d)) =
        ∑ u ∈ S₁, ψ (-(z - (2 : ℕ) • u)) := by
    have h_equiv :
        (∑ d : G, indSet S₁ (z + d) * ψ (z + (2 : ℕ) • d)) =
          ∑ u : G, indSet S₁ u * ψ (-(z - (2 : ℕ) • u)) := by
      refine Fintype.sum_equiv (Equiv.addLeft z)
        (fun d ↦ indSet S₁ (z + d) * ψ (z + (2 : ℕ) • d))
        (fun u ↦ indSet S₁ u * ψ (-(z - (2 : ℕ) • u))) fun d ↦ ?_
      change indSet S₁ (z + d) * ψ (z + (2 : ℕ) • d) =
        indSet S₁ (z + d) * ψ (-(z - (2 : ℕ) • (z + d)))
      congr 2
      rw [two_nsmul, two_nsmul]
      abel
    rw [h_equiv]
    simp only [indSet, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const_zero,
      add_zero]
  have h_image_sum :
      (∑ u ∈ S₁, ψ (-(z - (2 : ℕ) • u))) = ∑ b ∈ B, ψ (-(z - b)) := by
    dsimp [B]
    rw [Finset.sum_image (fun x _ y _ hxy ↦ h_inj hxy)]
  have h_nConv :
      nConv (muSet B) (fun w : G ↦ ψ (-w)) z = (∑ b ∈ B, ψ (-(z - b))) / (B.card : ℝ) := by
    rw [← expect_mem_sub_eq_nConv_muSet, Finset.expect_eq_sum_div_card]
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB_ne.card_pos
  have hV₁_pos : (0 : ℝ) < (V₁.card : ℝ) := by exact_mod_cast hV₁_ne.card_pos
  change (𝔼 d ∈ V₁, indSet S₁ (z + d) * ψ (z + (2 : ℕ) • d)) =
    ((S₁.card : ℝ) / (V₁.card : ℝ)) * nConv (muSet B) (fun w : G ↦ ψ (-w)) z
  rw [Finset.expect_eq_sum_div_card, h_sum_V₁, h_shift, h_image_sum, h_nConv, ← hB_card]
  field_simp [hB_pos.ne', hV₁_pos.ne']

/-- **Bohr-Support Localization Lemma (`expect_indSet_mul_nConv_muSet_sub_congr`):**
If `S ⊆ bohrSet Γ ρ_S`, `V ⊆ bohrSet Γ ρ_V` with `0 ≤ ρ_V`, and `Φ` agrees with `Ψ` on
`bohrSet Γ (ρ_S + ρ_V)`, then `Φ` and `Ψ` have identical smoothing correlations against `indSet S`
at scale `V`. -/
theorem expect_indSet_mul_nConv_muSet_sub_congr
    (Γ : Finset (AddChar G ℂ)) {ρ_S ρ_V : ℝ} (hρ_V : 0 ≤ ρ_V)
    {S V : Finset G} (hS : S ⊆ bohrSet Γ ρ_S) (hV : V ⊆ bohrSet Γ ρ_V)
    {Φ Ψ : G → ℝ} (h_eq_on : ∀ w ∈ bohrSet Γ (ρ_S + ρ_V), Φ w = Ψ w) :
    (𝔼 y : G, indSet S y * (nConv (muSet V) Φ y - Φ y)) =
      𝔼 y : G, indSet S y * (nConv (muSet V) Ψ y - Ψ y) := by
  refine Finset.expect_congr rfl fun y _ ↦ ?_
  by_cases hy : y ∈ S
  · have hy_bohr : y ∈ bohrSet Γ (ρ_S + ρ_V) :=
      bohrSet_mono Γ (by linarith) (hS hy)
    have hΦΨ_y : Φ y = Ψ y := h_eq_on y hy_bohr
    have h_conv : nConv (muSet V) Φ y = nConv (muSet V) Ψ y := by
      rw [← expect_mem_sub_eq_nConv_muSet, ← expect_mem_sub_eq_nConv_muSet]
      refine Finset.expect_congr rfl fun v hv ↦ ?_
      exact h_eq_on (y - v) (sub_mem_bohrSet (hS hy) (hV hv))
    rw [hΦΨ_y, h_conv]
  · simp [indSet, if_neg hy]

/-- **Exact Slot-`0` Cutoff Elimination for `3`-APs (`expect_indSet_mul_dualSlotAP_three_zero_sub_eq`):**
When `S ⊆ bohrSet Γ ρ_S`, `V₀ ⊆ bohrSet Γ ρ_V` (`0 ≤ ρ_V`), `ρ_S + ρ_V ≤ ρ_int`, and
`S₁ ⊆ bohrSet Γ (ρ₁ - (ρ_S + ρ_V))` is non-empty, both `indSet (bohrSet Γ ρ_int)` and the step
restriction `d ∈ bohrSet Γ ρ₁` in `dualSlotAP 3` at slot `0` drop out with zero boundary error,
reducing the slot-`0` correlation to `((S₁.card : ℝ) / (V₁.card : ℝ))` times the standard two-scale
convolution inner product bounded by `inner_product_indSet_muSet_local_bogolyubov_rel`. -/
theorem expect_indSet_mul_dualSlotAP_three_zero_sub_eq
    (Γ : Finset (AddChar G ℂ)) {ρ_S ρ_V ρ_int ρ₁ : ℝ} (hρ_V : 0 ≤ ρ_V) (hρ₁ : 0 ≤ ρ₁)
    (h_rad : ρ_S + ρ_V ≤ ρ_int)
    (h_inj : Function.Injective (fun x : G ↦ (2 : ℕ) • x))
    {S V₀ S₁ : Finset G} (hS : S ⊆ bohrSet Γ ρ_S) (hV₀ : V₀ ⊆ bohrSet Γ ρ_V)
    (hS₁_ne : S₁.Nonempty) (hS₁_bohr : S₁ ⊆ bohrSet Γ (ρ₁ - (ρ_S + ρ_V)))
    (g h : ℕ → G → ℝ) (hh1 : h 1 = indSet S₁) :
    let B_int := bohrSet Γ ρ_int
    let V₁ := bohrSet Γ ρ₁
    let B := S₁.image (fun u : G ↦ (2 : ℕ) • u)
    (𝔼 y : G, indSet S y *
        (nConv (muSet V₀) (dualSlotAP 3 B_int V₁ g h 0) y -
          dualSlotAP 3 B_int V₁ g h 0 y)) =
      ((S₁.card : ℝ) / (V₁.card : ℝ)) *
        𝔼 y : G, indSet S y *
          (nConv (muSet V₀) (nConv (muSet B) (fun w : G ↦ h 2 (-w))) y -
            nConv (muSet B) (fun w : G ↦ h 2 (-w)) y) := by
  intro B_int V₁ B
  let c : ℝ := (S₁.card : ℝ) / (V₁.card : ℝ)
  let F_conv : G → ℝ := nConv (muSet B) (fun w : G ↦ h 2 (-w))
  let Ψ : G → ℝ := fun z ↦ c * F_conv z
  have h_eq_on : ∀ w ∈ bohrSet Γ (ρ_S + ρ_V), dualSlotAP 3 B_int V₁ g h 0 w = Ψ w := by
    intro w hw
    have hw_int : w ∈ B_int := bohrSet_mono Γ h_rad hw
    rw [dualSlotAP_three_zero_eq, hh1]
    have h_ind : indSet B_int w = 1 := by simp [indSet, if_pos hw_int]
    rw [h_ind, one_mul]
    exact expect_step_three_zero_eq_nConv_muSet_image Γ hρ₁ h_inj hS₁_ne hS₁_bohr (h 2) hw
  rw [expect_indSet_mul_nConv_muSet_sub_congr Γ hρ_V hS hV₀ h_eq_on]
  have h_lin : ∀ y : G,
      indSet S y * (nConv (muSet V₀) Ψ y - Ψ y) =
        c * (indSet S y * (nConv (muSet V₀) F_conv y - F_conv y)) := by
    intro y
    have h_conv : nConv (muSet V₀) Ψ y = c * nConv (muSet V₀) F_conv y := by
      dsimp [nConv, Ψ]
      rw [Finset.mul_expect]
      refine Finset.expect_congr rfl fun x _ ↦ by ring
    dsimp [Ψ]
    rw [h_conv]
    ring
  simp_rw [h_lin, ← Finset.mul_expect]
  rfl

/-- The uncutoff dual progression function at slot `j`, obtained from `dualSlotAP` by omitting the
interior Bohr indicator `indSet B_int (z - j • d)`. -/
noncomputable def uncutDualSlotAP (k : ℕ) (V₁ : Finset G) (g h : ℕ → G → ℝ) (j : ℕ) (z : G) : ℝ :=
  𝔼 d ∈ V₁,
    (∏ r ∈ Finset.range j, g r (z - (j - r) • d)) *
    (∏ r ∈ Finset.Ico (j + 1) k, h r (z + (r - j) • d))

/-- **General Slot-`j` Cutoff Elimination (`expect_indSet_mul_dualSlotAP_sub_eq_uncutDualSlotAP`):**
When `S ⊆ bohrSet Γ ρ_S`, `V_j ⊆ bohrSet Γ ρ_V` (`0 ≤ ρ_V`), `V₁ ⊆ bohrSet Γ ρ₁`, and
`ρ_S + ρ_V + j * ρ₁ ≤ ρ_int`, every `w ∈ bohrSet Γ (ρ_S + ρ_V)` and `d ∈ V₁` satisfies
`w - j • d ∈ bohrSet Γ ρ_int`, so `dualSlotAP` and `uncutDualSlotAP` have identical smoothing
correlations against `indSet S` at scale `V_j` with zero boundary error. -/
theorem expect_indSet_mul_dualSlotAP_sub_eq_uncutDualSlotAP
    (Γ : Finset (AddChar G ℂ)) {ρ_S ρ_V ρ₁ ρ_int : ℝ} (hρ_V : 0 ≤ ρ_V)
    (k j : ℕ) (h_rad : ρ_S + ρ_V + (j : ℝ) * ρ₁ ≤ ρ_int)
    {S V_j V₁ : Finset G} (hS : S ⊆ bohrSet Γ ρ_S) (hV_j : V_j ⊆ bohrSet Γ ρ_V)
    (hV₁ : V₁ ⊆ bohrSet Γ ρ₁) (g h : ℕ → G → ℝ) :
    let B_int := bohrSet Γ ρ_int
    (𝔼 y : G, indSet S y *
        (nConv (muSet V_j) (dualSlotAP k B_int V₁ g h j) y -
          dualSlotAP k B_int V₁ g h j y)) =
      𝔼 y : G, indSet S y *
        (nConv (muSet V_j) (uncutDualSlotAP k V₁ g h j) y -
          uncutDualSlotAP k V₁ g h j y) := by
  intro B_int
  refine expect_indSet_mul_nConv_muSet_sub_congr Γ hρ_V hS hV_j fun w hw ↦ ?_
  unfold dualSlotAP uncutDualSlotAP
  refine Finset.expect_congr rfl fun d hd ↦ ?_
  have h_jd : j • d ∈ bohrSet Γ ((j : ℝ) * ρ₁) := nsmul_mem_bohrSet Γ (hV₁ hd) j
  have hw_int : w - j • d ∈ B_int :=
    bohrSet_mono Γ h_rad (sub_mem_bohrSet hw h_jd)
  simp [indSet, if_pos hw_int]

omit [Fintype G] [DecidableEq G] in
/-- At `k = 3, j = 2`, `uncutDualSlotAP 3 V₁ g h 2 y = 𝔼 d ∈ V₁, g 0 (y - (2 : ℕ) • d) * g 1 (y - d)`. -/
lemma uncutDualSlotAP_three_two_eq (V₁ : Finset G) (g h : ℕ → G → ℝ) (y : G) :
    uncutDualSlotAP 3 V₁ g h 2 y =
      𝔼 d ∈ V₁, (g 0 (y - (2 : ℕ) • d) * g 1 (y - d)) := by
  unfold uncutDualSlotAP
  rw [Finset.Ico_self]
  refine Finset.expect_congr rfl fun d _ ↦ ?_
  rw [Finset.prod_empty, mul_one, Finset.prod_range_succ, Finset.prod_range_one]
  have h1 : (2 - 1 : ℕ) = 1 := rfl
  have h0 : (2 - 0 : ℕ) = 2 := rfl
  rw [h1, h0, one_nsmul]

omit [Fintype G] [DecidableEq G] in
/-- Pointwise Lipschitz bound for `uncutDualSlotAP 3 V₁ g h 2`: if `0 ≤ g 0, g 1 ≤ M`,
`|g 0 (x - z) - g 0 x| ≤ ε₀`, and `|g 1 (x - z) - g 1 x| ≤ ε₁` for all `x : G`, then
`|uncutDualSlotAP 3 V₁ g h 2 (y - z) - uncutDualSlotAP 3 V₁ g h 2 y| ≤ M * (ε₀ + ε₁)`. -/
lemma abs_uncutDualSlotAP_three_two_sub_le
    {V₁ : Finset G} (hV₁ : V₁.Nonempty) (g h : ℕ → G → ℝ) {M ε₀ ε₁ : ℝ}
    (hg0_nonneg : ∀ x : G, 0 ≤ g 0 x) (hg0_le : ∀ x : G, g 0 x ≤ M)
    (hg1_nonneg : ∀ x : G, 0 ≤ g 1 x) (hg1_le : ∀ x : G, g 1 x ≤ M)
    {z : G} (h_lip0 : ∀ x : G, |g 0 (x - z) - g 0 x| ≤ ε₀)
    (h_lip1 : ∀ x : G, |g 1 (x - z) - g 1 x| ≤ ε₁) (y : G) :
    |uncutDualSlotAP 3 V₁ g h 2 (y - z) - uncutDualSlotAP 3 V₁ g h 2 y| ≤
      M * (ε₀ + ε₁) := by
  have hM_nonneg : 0 ≤ M := (hg0_nonneg y).trans (hg0_le y)
  rw [uncutDualSlotAP_three_two_eq, uncutDualSlotAP_three_two_eq, ← Finset.expect_sub_distrib]
  calc
    |𝔼 d ∈ V₁,
        (g 0 (y - z - (2 : ℕ) • d) * g 1 (y - z - d) -
          g 0 (y - (2 : ℕ) • d) * g 1 (y - d))|
      ≤ 𝔼 d ∈ V₁,
          |g 0 (y - z - (2 : ℕ) • d) * g 1 (y - z - d) -
            g 0 (y - (2 : ℕ) • d) * g 1 (y - d)| :=
        Finset.abs_expect_le _ _
    _ ≤ 𝔼 _d ∈ V₁, (M * (ε₀ + ε₁)) := by
        refine Finset.expect_le_expect fun d _ ↦ ?_
        let x₀ := y - (2 : ℕ) • d
        let x₁ := y - d
        have hx₀ : y - z - (2 : ℕ) • d = x₀ - z := sub_right_comm y z ((2 : ℕ) • d)
        have hx₁ : y - z - d = x₁ - z := sub_right_comm y z d
        rw [hx₀, hx₁]
        have h_decomp :
            g 0 (x₀ - z) * g 1 (x₁ - z) - g 0 x₀ * g 1 x₁ =
              (g 0 (x₀ - z) - g 0 x₀) * g 1 (x₁ - z) +
                g 0 x₀ * (g 1 (x₁ - z) - g 1 x₁) := by ring
        rw [h_decomp]
        have h_abs1 : |(g 0 (x₀ - z) - g 0 x₀) * g 1 (x₁ - z)| ≤ ε₀ * M := by
          rw [abs_mul, abs_of_nonneg (hg1_nonneg (x₁ - z))]
          exact mul_le_mul (h_lip0 x₀) (hg1_le (x₁ - z)) (hg1_nonneg (x₁ - z))
            ((abs_nonneg _).trans (h_lip0 x₀))
        have h_abs2 : |g 0 x₀ * (g 1 (x₁ - z) - g 1 x₁)| ≤ M * ε₁ := by
          rw [abs_mul, abs_of_nonneg (hg0_nonneg x₀)]
          exact mul_le_mul (hg0_le x₀) (h_lip1 x₁) (abs_nonneg _) hM_nonneg
        calc
          |(g 0 (x₀ - z) - g 0 x₀) * g 1 (x₁ - z) + g 0 x₀ * (g 1 (x₁ - z) - g 1 x₁)|
            ≤ |(g 0 (x₀ - z) - g 0 x₀) * g 1 (x₁ - z)| +
                |g 0 x₀ * (g 1 (x₁ - z) - g 1 x₁)| := abs_add_le _ _
          _ ≤ ε₀ * M + M * ε₁ := add_le_add h_abs1 h_abs2
          _ = M * (ε₀ + ε₁) := by ring
    _ = M * (ε₀ + ε₁) := Finset.expect_const hV₁ _

omit [Fintype G] [DecidableEq G] in
/-- At `k = 3, j = 1`, `uncutDualSlotAP 3 V₁ g h 1 y = 𝔼 d ∈ V₁, g 0 (y - d) * h 2 (y + d)`. -/
lemma uncutDualSlotAP_three_one_eq (V₁ : Finset G) (g h : ℕ → G → ℝ) (y : G) :
    uncutDualSlotAP 3 V₁ g h 1 y =
      𝔼 d ∈ V₁, (g 0 (y - d) * h 2 (y + d)) := by
  unfold uncutDualSlotAP
  have h_ico : Finset.Ico 2 3 = {2} := by
    ext r
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  rw [Finset.range_one, h_ico]
  refine Finset.expect_congr rfl fun d _ ↦ ?_
  rw [Finset.prod_singleton, Finset.prod_singleton, one_nsmul]

omit [Fintype G] [DecidableEq G] in
/-- Pointwise shift bound for `uncutDualSlotAP 3 V₁ g h 1` via the step-shift cancellation
`(y - z) + (d + z) = y + d` and `(y - z) - (d + z) = (y - d) - (2 : ℕ) • z`. -/
lemma abs_uncutDualSlotAP_three_one_sub_le
    {V₁ : Finset G} (hV₁ : V₁.Nonempty) (g h : ℕ → G → ℝ) {ε_V₁ ε₀ : ℝ}
    (hh2_nonneg : ∀ x : G, 0 ≤ h 2 x) (hh2_le : ∀ x : G, h 2 x ≤ 1)
    {z : G}
    (h_shift_V₁ : ∀ y : G,
      |(𝔼 d ∈ V₁, g 0 (y - z - (d + z)) * h 2 (y - z + (d + z))) -
        (𝔼 d ∈ V₁, g 0 (y - z - d) * h 2 (y - z + d))| ≤ ε_V₁)
    (h_lip0 : ∀ x : G, |g 0 (x - (2 : ℕ) • z) - g 0 x| ≤ ε₀) (y : G) :
    |uncutDualSlotAP 3 V₁ g h 1 (y - z) - uncutDualSlotAP 3 V₁ g h 1 y| ≤
      ε_V₁ + ε₀ := by
  rw [uncutDualSlotAP_three_one_eq, uncutDualSlotAP_three_one_eq]
  let A := 𝔼 d ∈ V₁, g 0 (y - z - d) * h 2 (y - z + d)
  let B := 𝔼 d ∈ V₁, g 0 (y - z - (d + z)) * h 2 (y - z + (d + z))
  let C := 𝔼 d ∈ V₁, g 0 (y - d) * h 2 (y + d)
  have h_decomp : A - C = (A - B) + (B - C) := by ring
  have h_AB : |A - B| ≤ ε_V₁ := by
    rw [abs_sub_comm]
    exact h_shift_V₁ y
  have h_BC : |B - C| ≤ ε₀ := by
    dsimp [B, C]
    rw [← Finset.expect_sub_distrib]
    calc
      |𝔼 d ∈ V₁,
          (g 0 (y - z - (d + z)) * h 2 (y - z + (d + z)) -
            g 0 (y - d) * h 2 (y + d))|
        ≤ 𝔼 d ∈ V₁,
            |g 0 (y - z - (d + z)) * h 2 (y - z + (d + z)) -
              g 0 (y - d) * h 2 (y + d)| := Finset.abs_expect_le _ _
      _ ≤ 𝔼 _d ∈ V₁, ε₀ := by
          refine Finset.expect_le_expect fun d _ ↦ ?_
          have h_add : y - z + (d + z) = y + d := by abel
          have h_sub : y - z - (d + z) = (y - d) - (2 : ℕ) • z := by
            rw [two_nsmul]
            abel
          rw [h_add, h_sub, ← sub_mul, abs_mul, abs_of_nonneg (hh2_nonneg (y + d))]
          calc
            |g 0 ((y - d) - (2 : ℕ) • z) - g 0 (y - d)| * h 2 (y + d)
              ≤ ε₀ * 1 := mul_le_mul (h_lip0 (y - d)) (hh2_le (y + d))
                  (hh2_nonneg (y + d)) ((abs_nonneg _).trans (h_lip0 (y - d)))
            _ = ε₀ := mul_one ε₀
      _ = ε₀ := Finset.expect_const hV₁ ε₀
  change |A - C| ≤ ε_V₁ + ε₀
  rw [h_decomp]
  exact (abs_add_le _ _).trans (add_le_add h_AB h_BC)

/-- **Regular Bohr-Set Convolution Lipschitz Bound (`abs_nConv_muSet_bohrSet_sub_le`):**
If `W = bohrSet Γ_W ρ_W` satisfies `(W.card : ℝ) ≤ (1 + ε / 4) * ((bohrSet Γ_W (ρ_W - δ)).card : ℝ)`
with `0 ≤ δ ≤ ρ_W`, then for every `f : G → ℝ` bounded by `M_f` and every shift `z ∈ bohrSet Γ_W δ`,
`|nConv (muSet W) f (x - z) - nConv (muSet W) f x| ≤ (ε / 2) * M_f`. -/
theorem abs_nConv_muSet_bohrSet_sub_le
    (Γ_W : Finset (AddChar G ℂ)) {ρ_W δ ε M_f : ℝ}
    (hδ : 0 ≤ δ) (hδ_le : δ ≤ ρ_W) (hM_f : 0 ≤ M_f)
    (h_reg : ((bohrSet Γ_W ρ_W).card : ℝ) ≤ (1 + ε / 4) * ((bohrSet Γ_W (ρ_W - δ)).card : ℝ))
    (f : G → ℝ) (hf : ∀ u : G, |f u| ≤ M_f)
    {z : G} (hz : z ∈ bohrSet Γ_W δ) (x : G) :
    |nConv (muSet (bohrSet Γ_W ρ_W)) f (x - z) - nConv (muSet (bohrSet Γ_W ρ_W)) f x| ≤
      (ε / 2) * M_f := by
  rw [← expect_mem_sub_eq_nConv_muSet, ← expect_mem_sub_eq_nConv_muSet]
  have h_shift :
      (𝔼 w ∈ bohrSet Γ_W ρ_W, f (x - z - w)) =
        𝔼 w ∈ bohrSet Γ_W ρ_W, f (x - (w + z)) := by
    refine Finset.expect_congr rfl fun w _ ↦ ?_
    congr 1
    abel
  rw [h_shift]
  exact abs_expect_bohrSet_add_sub_le Γ_W hδ hδ_le hM_f h_reg
    (fun w ↦ f (x - w)) (fun w ↦ hf (x - w)) hz

/-- **Complete Regularity Bound for Slot `2` of `3`-APs (`abs_expect_indSet_mul_dualSlotAP_three_two_sub_le`):**
When `g 0 = nConv (muSet (bohrSet Γ₀ δ₀)) (indSet S)` and `g 1 = nConv (muSet (bohrSet Γ₁ δ₁)) (indSet S)`
are regular at scale `δ₂`, the slot-`2` correlation of `dualSlotAP 3` is at most
`M * (ε₀ / 2 + ε₁ / 2) * S.dens`. -/
theorem abs_expect_indSet_mul_dualSlotAP_three_two_sub_le
    (Γ Γ₀ Γ₁ Γ₂ : Finset (AddChar G ℂ))
    {ρ_S ρ_V ρ₁ ρ_int δ₀ δ₁ δ₂ ε₀ ε₁ M : ℝ}
    (hρ_V : 0 ≤ ρ_V) (hρ₁ : 0 ≤ ρ₁) (hδ₂ : 0 ≤ δ₂)
    (hδ₂_le0 : δ₂ ≤ δ₀) (hδ₂_le1 : δ₂ ≤ δ₁)
    (h_rad : ρ_S + ρ_V + (2 : ℕ) * ρ₁ ≤ ρ_int)
    (hΓ₀ : Γ₀ ⊆ Γ₂) (hΓ₁ : Γ₁ ⊆ Γ₂)
    (h_reg0 : ((bohrSet Γ₀ δ₀).card : ℝ) ≤ (1 + ε₀ / 4) * ((bohrSet Γ₀ (δ₀ - δ₂)).card : ℝ))
    (h_reg1 : ((bohrSet Γ₁ δ₁).card : ℝ) ≤ (1 + ε₁ / 4) * ((bohrSet Γ₁ (δ₁ - δ₂)).card : ℝ))
    {S : Finset G} (hS : S ⊆ bohrSet Γ ρ_S)
    (hV₂_bohr : bohrSet Γ₂ δ₂ ⊆ bohrSet Γ ρ_V)
    (g h : ℕ → G → ℝ)
    (hg0_eq : g 0 = nConv (muSet (bohrSet Γ₀ δ₀)) (indSet S))
    (hg1_eq : g 1 = nConv (muSet (bohrSet Γ₁ δ₁)) (indSet S))
    (hg0_nonneg : ∀ x : G, 0 ≤ g 0 x) (hg0_le : ∀ x : G, g 0 x ≤ M)
    (hg1_nonneg : ∀ x : G, 0 ≤ g 1 x) (hg1_le : ∀ x : G, g 1 x ≤ M) :
    let B_int := bohrSet Γ ρ_int
    let V₁ := bohrSet Γ ρ₁
    let V₂ := bohrSet Γ₂ δ₂
    |𝔼 y : G, indSet S y *
        (nConv (muSet V₂) (dualSlotAP 3 B_int V₁ g h 2) y -
          dualSlotAP 3 B_int V₁ g h 2 y)| ≤
      (M * (ε₀ / 2 + ε₁ / 2)) * (S.dens : ℝ) := by
  intro B_int V₁ V₂
  have hV₁_ne : V₁.Nonempty := bohrSet_nonempty Γ hρ₁
  have hV₂_ne : V₂.Nonempty := bohrSet_nonempty Γ₂ hδ₂
  have : Nonempty G := ⟨hV₁_ne.choose⟩
  rw [expect_indSet_mul_dualSlotAP_sub_eq_uncutDualSlotAP Γ hρ_V 3 2 h_rad hS hV₂_bohr
    (Finset.Subset.refl V₁) g h]
  have hf_abs : ∀ u : G, |indSet S u| ≤ 1 := fun u ↦ by
    rw [abs_of_nonneg (indSet_nonneg S u)]
    exact indSet_le_one S u
  refine abs_expect_indSet_mul_nConv_muSet_sub_le hV₂_ne S
    (uncutDualSlotAP 3 V₁ g h 2) fun z hz y ↦ ?_
  have hz0 : z ∈ bohrSet Γ₀ δ₂ := bohrSet_anti_left hΓ₀ δ₂ hz
  have hz1 : z ∈ bohrSet Γ₁ δ₂ := bohrSet_anti_left hΓ₁ δ₂ hz
  have h_lip0 : ∀ x : G, |g 0 (x - z) - g 0 x| ≤ ε₀ / 2 := by
    intro x
    rw [hg0_eq]
    simpa using abs_nConv_muSet_bohrSet_sub_le Γ₀ hδ₂ hδ₂_le0 zero_le_one h_reg0
      (indSet S) hf_abs hz0 x
  have h_lip1 : ∀ x : G, |g 1 (x - z) - g 1 x| ≤ ε₁ / 2 := by
    intro x
    rw [hg1_eq]
    simpa using abs_nConv_muSet_bohrSet_sub_le Γ₁ hδ₂ hδ₂_le1 zero_le_one h_reg1
      (indSet S) hf_abs hz1 x
  exact abs_uncutDualSlotAP_three_two_sub_le hV₁_ne g h hg0_nonneg hg0_le
    hg1_nonneg hg1_le h_lip0 h_lip1 y

/-- **Complete Regularity Bound for Slot `1` of `3`-APs (`abs_expect_indSet_mul_dualSlotAP_three_one_sub_le`):**
When `V₁ = bohrSet Γ ρ₁` is regular at scale `δ₁` and `g 0 = nConv (muSet (bohrSet Γ₀ δ₀)) (indSet S)`
is regular at scale `2 * δ₁`, the slot-`1` correlation of `dualSlotAP 3` is at most
`((ε_V₁ / 2) * M + ε₀ / 2) * S.dens`. -/
theorem abs_expect_indSet_mul_dualSlotAP_three_one_sub_le
    (Γ Γ₀ Γ₁ : Finset (AddChar G ℂ))
    {ρ_S ρ_V ρ₁ ρ_int δ₀ δ₁ ε_V₁ ε₀ M : ℝ}
    (hρ_V : 0 ≤ ρ_V) (hδ₁ : 0 ≤ δ₁)
    (hδ₁_le_ρ₁ : δ₁ ≤ ρ₁) (h2δ₁_le_δ₀ : 2 * δ₁ ≤ δ₀)
    (h_rad : ρ_S + ρ_V + (1 : ℕ) * ρ₁ ≤ ρ_int)
    (hΓ_sub : Γ ⊆ Γ₁) (hΓ₀_sub : Γ₀ ⊆ Γ₁)
    (h_reg_V₁ : ((bohrSet Γ ρ₁).card : ℝ) ≤ (1 + ε_V₁ / 4) * ((bohrSet Γ (ρ₁ - δ₁)).card : ℝ))
    (h_reg0 : ((bohrSet Γ₀ δ₀).card : ℝ) ≤
      (1 + ε₀ / 4) * ((bohrSet Γ₀ (δ₀ - (2 : ℕ) * δ₁)).card : ℝ))
    {S : Finset G} (hS : S ⊆ bohrSet Γ ρ_S)
    (hV₁'_bohr : bohrSet Γ₁ δ₁ ⊆ bohrSet Γ ρ_V)
    (g h : ℕ → G → ℝ)
    (hg0_eq : g 0 = nConv (muSet (bohrSet Γ₀ δ₀)) (indSet S))
    (hg0_nonneg : ∀ x : G, 0 ≤ g 0 x) (hg0_le : ∀ x : G, g 0 x ≤ M)
    (hh2_nonneg : ∀ x : G, 0 ≤ h 2 x) (hh2_le : ∀ x : G, h 2 x ≤ 1) :
    let B_int := bohrSet Γ ρ_int
    let V₁ := bohrSet Γ ρ₁
    let V₁' := bohrSet Γ₁ δ₁
    |𝔼 y : G, indSet S y *
        (nConv (muSet V₁') (dualSlotAP 3 B_int V₁ g h 1) y -
          dualSlotAP 3 B_int V₁ g h 1 y)| ≤
      ((ε_V₁ / 2) * M + ε₀ / 2) * (S.dens : ℝ) := by
  intro B_int V₁ V₁'
  have hV₁_ne : V₁.Nonempty := bohrSet_nonempty Γ (hδ₁.trans hδ₁_le_ρ₁)
  have hV₁'_ne : V₁'.Nonempty := bohrSet_nonempty Γ₁ hδ₁
  have : Nonempty G := ⟨hV₁_ne.choose⟩
  have hM_nonneg : 0 ≤ M := (hg0_nonneg 0).trans (hg0_le 0)
  rw [expect_indSet_mul_dualSlotAP_sub_eq_uncutDualSlotAP Γ hρ_V 3 1 h_rad hS hV₁'_bohr
    (Finset.Subset.refl V₁) g h]
  have hf_abs : ∀ u : G, |indSet S u| ≤ 1 := fun u ↦ by
    rw [abs_of_nonneg (indSet_nonneg S u)]
    exact indSet_le_one S u
  refine abs_expect_indSet_mul_nConv_muSet_sub_le hV₁'_ne S
    (uncutDualSlotAP 3 V₁ g h 1) fun z hz y ↦ ?_
  have hz_Γ : z ∈ bohrSet Γ δ₁ := bohrSet_anti_left hΓ_sub δ₁ hz
  have hz_Γ₀ : z ∈ bohrSet Γ₀ δ₁ := bohrSet_anti_left hΓ₀_sub δ₁ hz
  have h2z_Γ₀ : (2 : ℕ) • z ∈ bohrSet Γ₀ ((2 : ℕ) * δ₁) := nsmul_mem_bohrSet Γ₀ hz_Γ₀ 2
  have h_shift_V₁ : ∀ y' : G,
      |(𝔼 d ∈ V₁, g 0 (y' - z - (d + z)) * h 2 (y' - z + (d + z))) -
        (𝔼 d ∈ V₁, g 0 (y' - z - d) * h 2 (y' - z + d))| ≤ (ε_V₁ / 2) * M := by
    intro y'
    refine abs_expect_bohrSet_add_sub_le Γ hδ₁ hδ₁_le_ρ₁ hM_nonneg h_reg_V₁
      (fun d ↦ g 0 (y' - z - d) * h 2 (y' - z + d)) (fun d ↦ ?_) hz_Γ
    rw [abs_mul, abs_of_nonneg (hg0_nonneg _), abs_of_nonneg (hh2_nonneg _)]
    calc
      g 0 (y' - z - d) * h 2 (y' - z + d)
        ≤ M * 1 := mul_le_mul (hg0_le _) (hh2_le _) (hh2_nonneg _) hM_nonneg
      _ = M := mul_one M
  have h_lip0 : ∀ x : G, |g 0 (x - (2 : ℕ) • z) - g 0 x| ≤ ε₀ / 2 := by
    intro x
    rw [hg0_eq]
    have h2δ₁_nonneg : 0 ≤ ((2 : ℕ) : ℝ) * δ₁ := by positivity
    have h2δ₁_le : ((2 : ℕ) : ℝ) * δ₁ ≤ δ₀ := by
      push_cast
      exact h2δ₁_le_δ₀
    simpa using abs_nConv_muSet_bohrSet_sub_le Γ₀ h2δ₁_nonneg h2δ₁_le zero_le_one h_reg0
      (indSet S) hf_abs h2z_Γ₀ x
  exact abs_uncutDualSlotAP_three_one_sub_le hV₁_ne g h hh2_nonneg hh2_le h_shift_V₁ h_lip0 y

/-- **Complete Single-Slot Reduction for `3`-APs (`dualSlotAP_three_zero_ge_of_not_hasGroupAP`):**
For `k = 3`, combining `sum_dualSlotAP_ge_of_not_hasGroupAP` with the regularity bounds
`abs_expect_indSet_mul_dualSlotAP_three_one_sub_le` (for slot `1`) and
`abs_expect_indSet_mul_dualSlotAP_three_two_sub_le` (for slot `2`) eliminates slots `1` and `2`
and concentrates the entire smoothed-vs-unsmoothed discrepancy into slot `0` (where `dualSlotAP 3`
is independent of the smoothing sets `V₀, V₁', V₂`). -/
theorem dualSlotAP_three_zero_ge_of_not_hasGroupAP
    (Γ Γ₀ : Finset (AddChar G ℂ))
    {ρ_S ρ_V ρ₁ ρ_int δ₀ δ₁ δ₂ ε_V₁ ε₀ ε₀' ε₁ M : ℝ}
    (hρ_V : 0 ≤ ρ_V) (hρ₁ : 0 ≤ ρ₁)
    (hδ₀ : 0 ≤ δ₀) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hδ₁_le_ρ₁ : δ₁ ≤ ρ₁) (h2δ₁_le_δ₀ : 2 * δ₁ ≤ δ₀)
    (hδ₂_le_δ₀ : δ₂ ≤ δ₀) (hδ₂_le_δ₁ : δ₂ ≤ δ₁)
    (hM : 0 < M)
    (h_rad : ρ_S + (ρ_V + (3 : ℕ) * ρ₁) ≤ ρ_int)
    (hΓ_sub : Γ ⊆ Γ₀)
    (h_reg_V₁ : ((bohrSet Γ ρ₁).card : ℝ) ≤ (1 + ε_V₁ / 4) * ((bohrSet Γ (ρ₁ - δ₁)).card : ℝ))
    (h_reg0_1 : ((bohrSet Γ₀ δ₀).card : ℝ) ≤
      (1 + ε₀ / 4) * ((bohrSet Γ₀ (δ₀ - (2 : ℕ) * δ₁)).card : ℝ))
    (h_reg0_2 : ((bohrSet Γ₀ δ₀).card : ℝ) ≤
      (1 + ε₀' / 4) * ((bohrSet Γ₀ (δ₀ - δ₂)).card : ℝ))
    (h_reg1_2 : ((bohrSet Γ₀ δ₁).card : ℝ) ≤
      (1 + ε₁ / 4) * ((bohrSet Γ₀ (δ₁ - δ₂)).card : ℝ))
    {S : Finset G} (hS : S ⊆ bohrSet Γ ρ_S) (hno : ¬ HasGroupAP S 3)
    (hV₀_bohr : bohrSet Γ₀ δ₀ ⊆ bohrSet Γ ρ_V)
    (hV₁_bohr : bohrSet Γ₀ δ₁ ⊆ bohrSet Γ ρ_V)
    (hV₂_bohr : bohrSet Γ₀ δ₂ ⊆ bohrSet Γ ρ_V)
    (h_upper0 : ∀ z : G, nConv (muSet (bohrSet Γ₀ δ₀)) (indSet S) z ≤ M)
    (h_upper1 : ∀ z : G, nConv (muSet (bohrSet Γ₀ δ₁)) (indSet S) z ≤ M)
    (h_upper2 : ∀ z : G, nConv (muSet (bohrSet Γ₀ δ₂)) (indSet S) z ≤ M) :
    let B_int := bohrSet Γ ρ_int
    let V₁ := bohrSet Γ ρ₁
    let g : ℕ → G → ℝ := fun r ↦
      nConv (muSet (bohrSet Γ₀ (if r = 0 then δ₀ else if r = 1 then δ₁ else δ₂))) (indSet S)
    let h : ℕ → G → ℝ := fun _ ↦ indSet S
    M ^ 2 *
        (3 * (S.dens : ℝ) - 2 * M * (B_int.dens : ℝ)) -
      (1 / (V₁.card : ℝ)) * (S.dens : ℝ) -
      (((ε_V₁ / 2) * M + ε₀ / 2) + M * (ε₀' / 2 + ε₁ / 2)) * (S.dens : ℝ) ≤
    𝔼 y : G, indSet S y *
      (nConv (muSet (bohrSet Γ₀ δ₀)) (dualSlotAP 3 B_int V₁ g h 0) y -
        dualSlotAP 3 B_int V₁ g h 0 y) := by
  intro B_int V₁ g h
  let δ_slot : ℕ → ℝ := fun r ↦ if r = 0 then δ₀ else if r = 1 then δ₁ else δ₂
  have hδ_nonneg : ∀ r < 3, 0 ≤ δ_slot r := by
    intro r _
    dsimp [δ_slot]
    split_ifs <;> assumption
  have hV_bohr : ∀ r < 3, bohrSet Γ₀ (δ_slot r) ⊆ bohrSet Γ ρ_V := by
    intro r _
    dsimp [δ_slot]
    split_ifs
    · exact hV₀_bohr
    · exact hV₁_bohr
    · exact hV₂_bohr
  have h_upper : ∀ r < 3, ∀ z : G,
      nConv (muSet (bohrSet Γ₀ (δ_slot r))) (indSet S) z ≤ M := by
    intro r _ z
    dsimp [δ_slot]
    split_ifs
    · exact h_upper0 z
    · exact h_upper1 z
    · exact h_upper2 z
  have h_sum := sum_dualSlotAP_ge_of_not_hasGroupAP Γ (by decide : 1 ≤ 3) hρ₁ hM
    (by simpa using h_rad) (Finset.Subset.refl S) hS hno
    (fun _ ↦ Γ₀) δ_slot hδ_nonneg hV_bohr h_upper
  have h_sum_expand :
      (∑ j ∈ Finset.range 3,
        𝔼 z : G, indSet S z *
          (nConv (muSet (bohrSet Γ₀ (δ_slot j))) (dualSlotAP 3 B_int V₁ g h j) z -
            dualSlotAP 3 B_int V₁ g h j z)) =
        (𝔼 z : G, indSet S z *
          (nConv (muSet (bohrSet Γ₀ δ₀)) (dualSlotAP 3 B_int V₁ g h 0) z -
            dualSlotAP 3 B_int V₁ g h 0 z)) +
        (𝔼 z : G, indSet S z *
          (nConv (muSet (bohrSet Γ₀ δ₁)) (dualSlotAP 3 B_int V₁ g h 1) z -
            dualSlotAP 3 B_int V₁ g h 1 z)) +
        (𝔼 z : G, indSet S z *
          (nConv (muSet (bohrSet Γ₀ δ₂)) (dualSlotAP 3 B_int V₁ g h 2) z -
            dualSlotAP 3 B_int V₁ g h 2 z)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    dsimp [δ_slot]
  have hg0_nonneg : ∀ x : G, 0 ≤ g 0 x := fun x ↦
    Finset.expect_nonneg fun y _ ↦ mul_nonneg (muSet_nonneg _ y) (indSet_nonneg S (x - y))
  have hg1_nonneg : ∀ x : G, 0 ≤ g 1 x := fun x ↦
    Finset.expect_nonneg fun y _ ↦ mul_nonneg (muSet_nonneg _ y) (indSet_nonneg S (x - y))
  have hh2_nonneg : ∀ x : G, 0 ≤ h 2 x := fun x ↦ indSet_nonneg S x
  have hh2_le : ∀ x : G, h 2 x ≤ 1 := fun x ↦ indSet_le_one S x
  have h_rad1 : ρ_S + ρ_V + (1 : ℕ) * ρ₁ ≤ ρ_int := by
    push_cast at h_rad ⊢
    linarith
  have h_rad2 : ρ_S + ρ_V + (2 : ℕ) * ρ₁ ≤ ρ_int := by
    push_cast at h_rad ⊢
    linarith
  have h_slot1 := abs_expect_indSet_mul_dualSlotAP_three_one_sub_le Γ Γ₀ Γ₀
    hρ_V hδ₁ hδ₁_le_ρ₁ h2δ₁_le_δ₀ h_rad1 hΓ_sub (Finset.Subset.refl Γ₀)
    h_reg_V₁ h_reg0_1 hS hV₁_bohr g h rfl hg0_nonneg h_upper0 hh2_nonneg hh2_le
  have h_slot2 := abs_expect_indSet_mul_dualSlotAP_three_two_sub_le Γ Γ₀ Γ₀ Γ₀
    hρ_V hρ₁ hδ₂ hδ₂_le_δ₀ hδ₂_le_δ₁ h_rad2 (Finset.Subset.refl Γ₀) (Finset.Subset.refl Γ₀)
    h_reg0_2 h_reg1_2 hS hV₂_bohr g h rfl rfl hg0_nonneg h_upper0 hg1_nonneg h_upper1
  have h_le1 :
      (𝔼 y : G, indSet S y *
        (nConv (muSet (bohrSet Γ₀ δ₁)) (dualSlotAP 3 B_int V₁ g h 1) y -
          dualSlotAP 3 B_int V₁ g h 1 y)) ≤
        ((ε_V₁ / 2) * M + ε₀ / 2) * (S.dens : ℝ) :=
    (le_abs_self _).trans h_slot1
  have h_le2 :
      (𝔼 y : G, indSet S y *
        (nConv (muSet (bohrSet Γ₀ δ₂)) (dualSlotAP 3 B_int V₁ g h 2) y -
          dualSlotAP 3 B_int V₁ g h 2 y)) ≤
        (M * (ε₀' / 2 + ε₁ / 2)) * (S.dens : ℝ) :=
    (le_abs_self _).trans h_slot2
  change _ ≤ _ at h_sum
  rw [h_sum_expand] at h_sum
  have h_cast : ((3 : ℕ) : ℝ) = 3 ∧ ((3 - 1 : ℕ) : ℝ) = 2 := by norm_num
  linarith

/-- **Complete Single-Step `3`-AP Bohr Density Increment Theorem (`bohr_density_increment_three_ap_step`):**
Combines the single-slot reduction `dualSlotAP_three_zero_ge_of_not_hasGroupAP` with the slot-`0`
Local Bogolyubov smoothing bound `dualSlotAP_local_bogolyubov_rel`: for any `3`-AP-free subset
`S ⊆ bohrSet Γ ρ_S`, whenever the Croot-Sisask + Chang error is strictly smaller than the
`(2 * m)`-th power of the normalized main term `Δ_3AP / s`, `S` must achieve a density increment
`> M` on a translate of `bohrSet (Γ ∪ Λ) δ₀`, `bohrSet (Γ ∪ Λ) δ₁`, or `bohrSet (Γ ∪ Λ) δ₂`. -/
theorem bohr_density_increment_three_ap_step
    {X : Finset G} (hX : X.Nonempty) (Γ Λ : Finset (AddChar G ℂ))
    {ρ_W ρ_S ρ_V ρ₁ ρ_int δ₀ δ₁ δ₂ ε ε_V₁ ε₀ ε₀' ε₁ M s B_err : ℝ}
    (hρ_V : 0 ≤ ρ_V) (hρ₁ : 0 ≤ ρ₁)
    (hδ₀ : 0 ≤ δ₀) (hδ₀_le_W : δ₀ ≤ ρ_W) (hε : 0 ≤ ε)
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hδ₁_le_ρ₁ : δ₁ ≤ ρ₁) (h2δ₁_le_δ₀ : 2 * δ₁ ≤ δ₀)
    (hδ₂_le_δ₀ : δ₂ ≤ δ₀) (hδ₂_le_δ₁ : δ₂ ≤ δ₁)
    (hM : 0 < M) (hs_pos : 0 < s)
    (h_rad : ρ_S + (ρ_V + (3 : ℕ) * ρ₁) ≤ ρ_int)
    (h_reg_W : ((bohrSet Γ ρ_W).card : ℝ) ≤ (1 + ε / 4) * ((bohrSet Γ (ρ_W - δ₀)).card : ℝ))
    (hΛ : ∀ ψ ∈ largeSpectrum X (1 / 2),
      ∃ ψ₁ ∈ Finset.addSpan Λ, ∃ φ ∈ largeSpectrum (bohrSet Γ ρ_W) (1 / 2), ψ = ψ₁ + φ)
    (h_reg_V₁ : ((bohrSet Γ ρ₁).card : ℝ) ≤ (1 + ε_V₁ / 4) * ((bohrSet Γ (ρ₁ - δ₁)).card : ℝ))
    (h_reg0_1 : ((bohrSet (Γ ∪ Λ) δ₀).card : ℝ) ≤
      (1 + ε₀ / 4) * ((bohrSet (Γ ∪ Λ) (δ₀ - (2 : ℕ) * δ₁)).card : ℝ))
    (h_reg0_2 : ((bohrSet (Γ ∪ Λ) δ₀).card : ℝ) ≤
      (1 + ε₀' / 4) * ((bohrSet (Γ ∪ Λ) (δ₀ - δ₂)).card : ℝ))
    (h_reg1_2 : ((bohrSet (Γ ∪ Λ) δ₁).card : ℝ) ≤
      (1 + ε₁ / 4) * ((bohrSet (Γ ∪ Λ) (δ₁ - δ₂)).card : ℝ))
    {S : Finset G} (hS : S ⊆ bohrSet Γ ρ_S) (hno : ¬ HasGroupAP S 3)
    (hS_dens : (S.dens : ℝ) ≤ s)
    (hB_int_dens : ((bohrSet Γ ρ_int).dens : ℝ) ≤ s)
    (hV₀_bohr : bohrSet (Γ ∪ Λ) δ₀ ⊆ bohrSet Γ ρ_V)
    (hV₁_bohr : bohrSet (Γ ∪ Λ) δ₁ ⊆ bohrSet Γ ρ_V)
    (hV₂_bohr : bohrSet (Γ ∪ Λ) δ₂ ⊆ bohrSet Γ ρ_V)
    {m : ℕ} (hm : 0 < m) (t : ℕ)
    (hΦ₀_shift : ∀ z ∈ X,
      (𝔼 y : G,
        (dualSlotAP 3 (bohrSet Γ ρ_int) (bohrSet Γ ρ₁) (fun _ _ ↦ 0) (fun _ ↦ indSet S) 0 (y - z) -
          dualSlotAP 3 (bohrSet Γ ρ_int) (bohrSet Γ ρ₁) (fun _ _ ↦ 0) (fun _ ↦ indSet S) 0 y) ^ (2 * m)) ≤
        s * B_err)
    (h_err_lt :
      let Δ_3AP :=
        M ^ 2 * (3 * (S.dens : ℝ) - 2 * M * ((bohrSet Γ ρ_int).dens : ℝ)) -
          (1 / ((bohrSet Γ ρ₁).card : ℝ)) * (S.dens : ℝ) -
          (((ε_V₁ / 2) * M + ε₀ / 2) + M * (ε₀' / 2 + ε₁ / 2)) * (S.dens : ℝ)
      0 ≤ Δ_3AP ∧
        (4 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * B_err) +
          (2 : ℝ) ^ (2 * m) * ((Λ.card : ℝ) * δ₀ + ε + 2 / (2 : ℝ) ^ t) ^ (2 * m) <
        ((1 / s) * Δ_3AP) ^ (2 * m)) :
    (∃ z : G, M < nConv (muSet (bohrSet (Γ ∪ Λ) δ₀)) (indSet S) z) ∨
      (∃ z : G, M < nConv (muSet (bohrSet (Γ ∪ Λ) δ₁)) (indSet S) z) ∨
      (∃ z : G, M < nConv (muSet (bohrSet (Γ ∪ Λ) δ₂)) (indSet S) z) := by
  by_contra! h_no_inc
  rcases h_no_inc with ⟨h_upper0, h_upper1, h_upper2⟩
  let Γ₀ := Γ ∪ Λ
  let B_int := bohrSet Γ ρ_int
  let V₁ := bohrSet Γ ρ₁
  let g : ℕ → G → ℝ := fun r ↦
    nConv (muSet (bohrSet Γ₀ (if r = 0 then δ₀ else if r = 1 then δ₁ else δ₂))) (indSet S)
  let h : ℕ → G → ℝ := fun _ ↦ indSet S
  have h_lower := dualSlotAP_three_zero_ge_of_not_hasGroupAP Γ Γ₀
    hρ_V hρ₁ hδ₀ hδ₁ hδ₂ hδ₁_le_ρ₁ h2δ₁_le_δ₀ hδ₂_le_δ₀ hδ₂_le_δ₁ hM h_rad
    Finset.subset_union_left h_reg_V₁ h_reg0_1 h_reg0_2 h_reg1_2 hS hno
    hV₀_bohr hV₁_bohr hV₂_bohr h_upper0 h_upper1 h_upper2
  have hΦ₀_eq : dualSlotAP 3 B_int V₁ g h 0 = dualSlotAP 3 B_int V₁ (fun _ _ ↦ 0) h 0 := by
    ext z
    rw [dualSlotAP_three_zero_eq, dualSlotAP_three_zero_eq]
  have hB_0_dens : ((bohrSet Γ (ρ_int + (0 : ℕ) * ρ₁)).dens : ℝ) ≤ s := by
    simpa using hB_int_dens
  have hg_nonneg : ∀ r < 0, ∀ z : G, 0 ≤ g r z := fun r hr ↦ False.elim (Nat.not_lt_zero r hr)
  have hg_le : ∀ r < 0, ∀ z : G, g r z ≤ M := fun r hr ↦ False.elim (Nat.not_lt_zero r hr)
  have hh_nonneg : ∀ r ∈ Finset.Ico (0 + 1) 3, ∀ z : G, 0 ≤ h r z := fun _ _ z ↦ indSet_nonneg S z
  have hh_le : ∀ r ∈ Finset.Ico (0 + 1) 3, ∀ z : G, h r z ≤ 1 := fun _ _ z ↦ indSet_le_one S z
  have hΦ₀_shift' : ∀ z ∈ X,
      (𝔼 y : G,
        (dualSlotAP 3 B_int V₁ g h 0 (y - z) -
          dualSlotAP 3 B_int V₁ g h 0 y) ^ (2 * m)) ≤
        (M ^ 0) ^ (2 * m) * (s * B_err) := by
    intro z hz
    rw [hΦ₀_eq]
    simpa using hΦ₀_shift z hz
  have h_bog := dualSlotAP_local_bogolyubov_rel hX Γ Λ hδ₀ hδ₀_le_W hε h_reg_W hΛ
    hM hs_pos 3 (Finset.Subset.refl B_int) (Finset.Subset.refl V₁) hS_dens g h 0
    hB_0_dens hg_nonneg hg_le hh_nonneg hh_le hm t hΦ₀_shift'
  dsimp at h_bog h_lower h_err_lt
  rw [pow_zero, one_mul] at h_bog
  rcases h_err_lt with ⟨hΔ_nonneg, h_lt⟩
  have h_div_le :
      (1 / s) *
        (M ^ 2 * (3 * (S.dens : ℝ) - 2 * M * (B_int.dens : ℝ)) -
          (1 / (V₁.card : ℝ)) * (S.dens : ℝ) -
          (((ε_V₁ / 2) * M + ε₀ / 2) + M * (ε₀' / 2 + ε₁ / 2)) * (S.dens : ℝ)) ≤
      (1 / s) *
        (𝔼 y : G, indSet S y *
          (nConv (muSet (bohrSet Γ₀ δ₀)) (dualSlotAP 3 B_int V₁ g h 0) y -
            dualSlotAP 3 B_int V₁ g h 0 y)) :=
    mul_le_mul_of_nonneg_left h_lower (by positivity)
  have h_pow_le := pow_le_pow_left₀ (mul_nonneg (by positivity) hΔ_nonneg) h_div_le (2 * m)
  linarith

/-
## 6. Translation-to-Origin Density Increment Realization inside a Bohr Set

When a density increment `M < nConv (muSet V) (indSet S) z` is achieved at a translate `z : G`,
filtering `V` by `v ↦ z - v ∈ S` produces a subset `S' ⊆ V` centered at the origin with
`¬ HasGroupAP S' k` and `M * V.dens < S'.dens`.
-/

/-- For any `V, S : Finset G` and `z : G`, `nConv (muSet V) (indSet S) z` equals the relative density
`((V.filter (fun v ↦ z - v ∈ S)).card : ℝ) / (V.card : ℝ)` of `z - S` inside `V`. -/
lemma nConv_muSet_indSet_eq_card_filter_div (V S : Finset G) (z : G) :
    nConv (muSet V) (indSet S) z =
      ((V.filter (fun v : G ↦ z - v ∈ S)).card : ℝ) / (V.card : ℝ) := by
  rw [← expect_mem_sub_eq_nConv_muSet, Finset.expect_eq_sum_div_card]
  congr 1
  simp [indSet]

omit [Fintype G] in
/-- Filtering `V` by `v ↦ z - v ∈ S` preserves `k`-AP-freeness (`¬ HasGroupAP`). -/
lemma not_hasGroupAP_filter_sub_of_not_hasGroupAP
    (V : Finset G) {S : Finset G} {k : ℕ} (hno : ¬ HasGroupAP S k) (z : G) :
    ¬ HasGroupAP (V.filter (fun v : G ↦ z - v ∈ S)) k := by
  rintro ⟨a, d, hd, hap⟩
  refine hno ⟨z - a, -d, neg_ne_zero.mpr hd, fun n hn ↦ ?_⟩
  have h_mem := (Finset.mem_filter.mp (hap n hn)).2
  have h_eq : z - (a + n • d) = (z - a) + n • (-d) := by
    rw [smul_neg]
    abel
  rwa [← h_eq]

/-- **Bohr-Set Density Increment Realization (`exists_bohrSet_subset_of_lt_nConv_muSet_indSet`):**
If `¬ HasGroupAP S k`, `V.Nonempty`, and `M < nConv (muSet V) (indSet S) z`, then the centered
subset `S' := V.filter (fun v ↦ z - v ∈ S)` satisfies `S' ⊆ V`, `¬ HasGroupAP S' k`,
`M * (V.card : ℝ) < (S'.card : ℝ)`, and `M * (V.dens : ℝ) < (S'.dens : ℝ)`. -/
theorem exists_bohrSet_subset_of_lt_nConv_muSet_indSet
    {V S : Finset G} (hV : V.Nonempty) {k : ℕ} (hno : ¬ HasGroupAP S k)
    {M : ℝ} {z : G} (h_lt : M < nConv (muSet V) (indSet S) z) :
    ∃ S' : Finset G,
      S' ⊆ V ∧
      ¬ HasGroupAP S' k ∧
      M * (V.card : ℝ) < (S'.card : ℝ) ∧
      M * (V.dens : ℝ) < (S'.dens : ℝ) := by
  have : Nonempty G := ⟨hV.choose⟩
  have hV_pos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hV.card_pos
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by positivity
  let S' := V.filter (fun v : G ↦ z - v ∈ S)
  have h_card : M * (V.card : ℝ) < (S'.card : ℝ) := by
    rw [nConv_muSet_indSet_eq_card_filter_div, lt_div_iff₀ hV_pos] at h_lt
    exact h_lt
  have h_dens : M * (V.dens : ℝ) < (S'.dens : ℝ) := by
    rw [coe_dens_eq V, coe_dens_eq S', mul_div_assoc', div_lt_div_iff_of_pos_right hG_pos]
    exact h_card
  exact ⟨S', Finset.filter_subset _ V,
    not_hasGroupAP_filter_sub_of_not_hasGroupAP V hno z, h_card, h_dens⟩

/-- Pointwise upper bound `nConv (muSet V) (indSet S) z ≤ 1`, which forces the Bohr density
increment iteration to terminate as soon as the relative density threshold reaches `M ≥ 1`. -/
lemma nConv_muSet_indSet_le_one (V S : Finset G) (z : G) :
    nConv (muSet V) (indSet S) z ≤ 1 := by
  rw [nConv_muSet_indSet_eq_card_filter_div]
  by_cases hV : V.Nonempty
  · have hV_pos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hV.card_pos
    rw [div_le_one hV_pos]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ V)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hV]
    simp

/-- No set `S : Finset G` can achieve `M < nConv (muSet V) (indSet S) z` when `1 ≤ M`. -/
lemma not_lt_nConv_muSet_indSet_of_one_le (V S : Finset G) {M : ℝ} (hM : 1 ≤ M) (z : G) :
    ¬ (M < nConv (muSet V) (indSet S) z) :=
  not_lt.mpr ((nConv_muSet_indSet_le_one V S z).trans hM)

/-- **Centered Bohr-Subset Density Increment Step for `3`-APs (`exists_bohr_subset_three_ap_step`):**
Combines `bohr_density_increment_three_ap_step` with `exists_bohrSet_subset_of_lt_nConv_muSet_indSet`
to produce a `3`-AP-free subset `S' ⊆ bohrSet (Γ ∪ Λ) δ'` (`δ' ∈ {δ₀, δ₁, δ₂}`) centered at the
origin with relative density strictly exceeding `M`. -/
theorem exists_bohr_subset_three_ap_step
    {X : Finset G} (hX : X.Nonempty) (Γ Λ : Finset (AddChar G ℂ))
    {ρ_W ρ_S ρ_V ρ₁ ρ_int δ₀ δ₁ δ₂ ε ε_V₁ ε₀ ε₀' ε₁ M s B_err : ℝ}
    (hρ_V : 0 ≤ ρ_V) (hρ₁ : 0 ≤ ρ₁)
    (hδ₀ : 0 ≤ δ₀) (hδ₀_le_W : δ₀ ≤ ρ_W) (hε : 0 ≤ ε)
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hδ₁_le_ρ₁ : δ₁ ≤ ρ₁) (h2δ₁_le_δ₀ : 2 * δ₁ ≤ δ₀)
    (hδ₂_le_δ₀ : δ₂ ≤ δ₀) (hδ₂_le_δ₁ : δ₂ ≤ δ₁)
    (hM : 0 < M) (hs_pos : 0 < s)
    (h_rad : ρ_S + (ρ_V + (3 : ℕ) * ρ₁) ≤ ρ_int)
    (h_reg_W : ((bohrSet Γ ρ_W).card : ℝ) ≤ (1 + ε / 4) * ((bohrSet Γ (ρ_W - δ₀)).card : ℝ))
    (hΛ : ∀ ψ ∈ largeSpectrum X (1 / 2),
      ∃ ψ₁ ∈ Finset.addSpan Λ, ∃ φ ∈ largeSpectrum (bohrSet Γ ρ_W) (1 / 2), ψ = ψ₁ + φ)
    (h_reg_V₁ : ((bohrSet Γ ρ₁).card : ℝ) ≤ (1 + ε_V₁ / 4) * ((bohrSet Γ (ρ₁ - δ₁)).card : ℝ))
    (h_reg0_1 : ((bohrSet (Γ ∪ Λ) δ₀).card : ℝ) ≤
      (1 + ε₀ / 4) * ((bohrSet (Γ ∪ Λ) (δ₀ - (2 : ℕ) * δ₁)).card : ℝ))
    (h_reg0_2 : ((bohrSet (Γ ∪ Λ) δ₀).card : ℝ) ≤
      (1 + ε₀' / 4) * ((bohrSet (Γ ∪ Λ) (δ₀ - δ₂)).card : ℝ))
    (h_reg1_2 : ((bohrSet (Γ ∪ Λ) δ₁).card : ℝ) ≤
      (1 + ε₁ / 4) * ((bohrSet (Γ ∪ Λ) (δ₁ - δ₂)).card : ℝ))
    {S : Finset G} (hS : S ⊆ bohrSet Γ ρ_S) (hno : ¬ HasGroupAP S 3)
    (hS_dens : (S.dens : ℝ) ≤ s)
    (hB_int_dens : ((bohrSet Γ ρ_int).dens : ℝ) ≤ s)
    (hV₀_bohr : bohrSet (Γ ∪ Λ) δ₀ ⊆ bohrSet Γ ρ_V)
    (hV₁_bohr : bohrSet (Γ ∪ Λ) δ₁ ⊆ bohrSet Γ ρ_V)
    (hV₂_bohr : bohrSet (Γ ∪ Λ) δ₂ ⊆ bohrSet Γ ρ_V)
    {m : ℕ} (hm : 0 < m) (t : ℕ)
    (hΦ₀_shift : ∀ z ∈ X,
      (𝔼 y : G,
        (dualSlotAP 3 (bohrSet Γ ρ_int) (bohrSet Γ ρ₁) (fun _ _ ↦ 0) (fun _ ↦ indSet S) 0 (y - z) -
          dualSlotAP 3 (bohrSet Γ ρ_int) (bohrSet Γ ρ₁) (fun _ _ ↦ 0) (fun _ ↦ indSet S) 0 y) ^ (2 * m)) ≤
        s * B_err)
    (h_err_lt :
      let Δ_3AP :=
        M ^ 2 * (3 * (S.dens : ℝ) - 2 * M * ((bohrSet Γ ρ_int).dens : ℝ)) -
          (1 / ((bohrSet Γ ρ₁).card : ℝ)) * (S.dens : ℝ) -
          (((ε_V₁ / 2) * M + ε₀ / 2) + M * (ε₀' / 2 + ε₁ / 2)) * (S.dens : ℝ)
      0 ≤ Δ_3AP ∧
        (4 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * B_err) +
          (2 : ℝ) ^ (2 * m) * ((Λ.card : ℝ) * δ₀ + ε + 2 / (2 : ℝ) ^ t) ^ (2 * m) <
        ((1 / s) * Δ_3AP) ^ (2 * m)) :
    ∃ δ' ∈ ({δ₀, δ₁, δ₂} : Finset ℝ),
      ∃ S' : Finset G,
        S' ⊆ bohrSet (Γ ∪ Λ) δ' ∧
        ¬ HasGroupAP S' 3 ∧
        M * ((bohrSet (Γ ∪ Λ) δ').card : ℝ) < (S'.card : ℝ) ∧
        M * ((bohrSet (Γ ∪ Λ) δ').dens : ℝ) < (S'.dens : ℝ) := by
  have h_step := bohr_density_increment_three_ap_step hX Γ Λ
    hρ_V hρ₁ hδ₀ hδ₀_le_W hε hδ₁ hδ₂ hδ₁_le_ρ₁ h2δ₁_le_δ₀ hδ₂_le_δ₀ hδ₂_le_δ₁
    hM hs_pos h_rad h_reg_W hΛ h_reg_V₁ h_reg0_1 h_reg0_2 h_reg1_2
    hS hno hS_dens hB_int_dens hV₀_bohr hV₁_bohr hV₂_bohr hm t hΦ₀_shift h_err_lt
  rcases h_step with ⟨z, hz⟩ | ⟨z, hz⟩ | ⟨z, hz⟩
  · refine ⟨δ₀, by simp, ?_⟩
    exact exists_bohrSet_subset_of_lt_nConv_muSet_indSet (bohrSet_nonempty (Γ ∪ Λ) hδ₀) hno hz
  · refine ⟨δ₁, by simp, ?_⟩
    exact exists_bohrSet_subset_of_lt_nConv_muSet_indSet (bohrSet_nonempty (Γ ∪ Λ) hδ₁) hno hz
  · refine ⟨δ₂, by simp, ?_⟩
    exact exists_bohrSet_subset_of_lt_nConv_muSet_indSet (bohrSet_nonempty (Γ ∪ Λ) hδ₂) hno hz

/-
## 7. Asymmetric Two-Scale Local Bogolyubov Theorem (`asymmetric_local_bogolyubov_L2m`)

We combine the asymmetric two-scale Croot-Sisask shift-set theorem (`croot_sisask_shift_set_bohrSet_asymm`),
the local Chang-Sanders spanning theorem (`exists_relAddSpan_largeSpectrum`), and the scale-free
`muSet B₁ / indSet B₂` Local Bogolyubov theorem (`inner_product_indSet_muSet_local_bogolyubov_rel`)
into a single self-contained theorem that produces the shift set `X`, the spectral span `Λ`, and the
uniform smoothing bound for all regular radii `δ ≤ ρ_W`.
-/

/-- **Asymmetric Two-Scale Local Bogolyubov Theorem (`asymmetric_local_bogolyubov_L2m`):**
For any non-empty `B₁ ⊆ bohrSet Γ (ρ₂ - ρ / 4)` (at a large scale `ρ₂`) and any small scale `ρ` and
`ρ_W`, there exist a shift set `X ⊆ bohrSet Γ (ρ / 2)` (`0 ∈ X`) and a spectral set
`Λ ⊆ largeSpectrum X (1 / 2)` satisfying the Croot-Sisask cardinality bound, the Chang exponential
dimension bound, and the Local Bogolyubov smoothing bound at every regular radius `δ ∈ [0, ρ_W]`. -/
theorem asymmetric_local_bogolyubov_L2m
    (Γ : Finset (AddChar G ℂ)) {ρ ρ₂ ρ_W s : ℝ}
    (hρ : 0 ≤ ρ) (hρ₂ : 0 ≤ ρ₂) (hρ_W : 0 ≤ ρ_W) (hs_pos : 0 < s)
    {B₁ B₂ : Finset G} (hB₁ : B₁.Nonempty) (hB₁_sub : B₁ ⊆ bohrSet Γ (ρ₂ - ρ / 4))
    (hs₂ : (B₂.dens : ℝ) ≤ s)
    {f : G → ℝ} (hf_sq : (𝔼 x : G, (f x) ^ 2) ≤ s)
    {m ℓ : ℕ} (hm : 0 < m) (hℓ : 0 < ℓ)
    (hf_2m : (𝔼 x : G, (f x) ^ (2 * m)) ≤ s)
    (h_rad_W :
      ((⌊(4 / (1 / 2 : ℝ) ^ 2) * Real.log (2 * ((bohrSet Γ ρ).card : ℝ))⌋₊ + 1 : ℕ) : ℝ) *
        ρ_W ≤ ρ / 2) :
    ∃ X ⊆ bohrSet Γ (ρ / 2), 0 ∈ X ∧
      (bohrSet Γ (ρ / 4)).card * B₁.card ^ ℓ ≤ 2 * (bohrSet Γ ρ₂).card ^ ℓ * X.card ∧
      ∃ Λ ⊆ largeSpectrum X (1 / 2),
        (X.card : ℝ) * Real.exp (((1 / 2 : ℝ) ^ 2 / 4) * (Λ.card : ℝ)) ≤
          2 * ((bohrSet Γ ρ).card : ℝ) ∧
        ∀ {δ ε : ℝ}, 0 ≤ δ → δ ≤ ρ_W → 0 ≤ ε →
          ((bohrSet Γ ρ_W).card : ℝ) ≤ (1 + ε / 4) * ((bohrSet Γ (ρ_W - δ)).card : ℝ) →
          ∀ t : ℕ,
            ((1 / s) *
              (𝔼 y : G, indSet B₂ y *
                (nConv (muSet (bohrSet (Γ ∪ Λ) δ)) (nConv (muSet B₁) f) y -
                  nConv (muSet B₁) f y))) ^ (2 * m) ≤
              (4 : ℝ) ^ (2 * m) *
                  (2 * (t : ℝ) ^ (2 * m) * (8 * ((4 * m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m)) +
                (2 : ℝ) ^ (2 * m) * ((Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t) ^ (2 * m) := by
  have hρ4 : 0 ≤ ρ / 4 := by linarith
  obtain ⟨X, hX_sub4, h0X, hX_card, hX_cs⟩ :=
    croot_sisask_shift_set_bohrSet_asymm Γ hρ4 hρ₂ hB₁ hB₁_sub f hm hℓ
  have hX_ne : X.Nonempty := ⟨0, h0X⟩
  have hX_sub : X ⊆ bohrSet Γ (ρ / 2) := by
    have h_eq : 2 * (ρ / 4) = ρ / 2 := by ring
    rwa [h_eq] at hX_sub4
  let W := bohrSet Γ ρ_W
  have hW_ne : W.Nonempty := bohrSet_nonempty Γ hρ_W
  have h_rad_X :
      ((⌊(4 / (1 / 2 : ℝ) ^ 2) * Real.log (2 * ((bohrSet Γ ρ).card : ℝ) / (X.card : ℝ))⌋₊ + 1 : ℕ) : ℝ) *
        ρ_W ≤ ρ / 2 := by
    have hX_ge_one : (1 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hX_ne.card_pos
    have hV_pos : (0 : ℝ) < 2 * ((bohrSet Γ ρ).card : ℝ) := by
      have h_ne := bohrSet_nonempty Γ hρ
      have : (0 : ℝ) < ((bohrSet Γ ρ).card : ℝ) := by exact_mod_cast h_ne.card_pos
      linarith
    have h_div_le :
        2 * ((bohrSet Γ ρ).card : ℝ) / (X.card : ℝ) ≤ 2 * ((bohrSet Γ ρ).card : ℝ) :=
      div_le_self hV_pos.le hX_ge_one
    have h_div_pos : 0 < 2 * ((bohrSet Γ ρ).card : ℝ) / (X.card : ℝ) :=
      div_pos hV_pos (by linarith)
    have h_log_le :
        Real.log (2 * ((bohrSet Γ ρ).card : ℝ) / (X.card : ℝ)) ≤
          Real.log (2 * ((bohrSet Γ ρ).card : ℝ)) :=
      Real.log_le_log h_div_pos h_div_le
    have h_floor_le :
        ⌊(4 / (1 / 2 : ℝ) ^ 2) * Real.log (2 * ((bohrSet Γ ρ).card : ℝ) / (X.card : ℝ))⌋₊ ≤
          ⌊(4 / (1 / 2 : ℝ) ^ 2) * Real.log (2 * ((bohrSet Γ ρ).card : ℝ))⌋₊ :=
      Nat.floor_le_floor (mul_le_mul_of_nonneg_left h_log_le (by positivity))
    have h_cast_le :
        ((⌊(4 / (1 / 2 : ℝ) ^ 2) * Real.log (2 * ((bohrSet Γ ρ).card : ℝ) / (X.card : ℝ))⌋₊ + 1 : ℕ) : ℝ) ≤
          ((⌊(4 / (1 / 2 : ℝ) ^ 2) * Real.log (2 * ((bohrSet Γ ρ).card : ℝ))⌋₊ + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right h_floor_le 1
    exact (mul_le_mul_of_nonneg_right h_cast_le hρ_W).trans h_rad_W
  obtain ⟨Λ, hΛ_sub, _, hΛ_chang, hΛ_span⟩ :=
    exists_relAddSpan_largeSpectrum Γ hρ hρ_W hX_ne hX_sub hW_ne (Finset.Subset.refl W)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) h_rad_X
  let B_err : ℝ := 8 * ((4 * m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m
  have hF_shift : ∀ z ∈ X,
      (𝔼 y : G, (nConv (muSet B₁) f (y - z) - nConv (muSet B₁) f y) ^ (2 * m)) ≤ s * B_err := by
    intro z hz
    calc
      (𝔼 y : G, (nConv (muSet B₁) f (y - z) - nConv (muSet B₁) f y) ^ (2 * m))
        ≤ B_err * (𝔼 x : G, (f x) ^ (2 * m)) := hX_cs z hz
      _ ≤ B_err * s := mul_le_mul_of_nonneg_left hf_2m (by dsimp [B_err]; positivity)
      _ = s * B_err := mul_comm B_err s
  refine ⟨X, hX_sub, h0X, hX_card, Λ, hΛ_sub, hΛ_chang, ?_⟩
  intro δ ε hδ hδ_le hε h_reg t
  exact inner_product_indSet_muSet_local_bogolyubov_rel hX_ne Γ Λ hδ hδ_le hε h_reg hΛ_span
    B₁ B₂ hs_pos hs₂ hf_sq hm t hF_shift

/-- **Slot-`0` Asymmetric Two-Scale Local Bogolyubov Theorem for `3`-APs
(`dualSlotAP_three_zero_asymmetric_local_bogolyubov_L2m`):**
Specializing `asymmetric_local_bogolyubov_L2m` to `B₁ = S.image (2 • ·)`, `B₂ = S`, and
`f w = indSet S (-w)` via `expect_indSet_mul_dualSlotAP_three_zero_sub_eq` yields the shift set `X`
and spectral span `Λ` controlling the slot-`0` correlation of `dualSlotAP 3` directly in terms of
`S.card` and `(bohrSet Γ (2 * ρ_S + ρ / 4)).card`. -/
theorem dualSlotAP_three_zero_asymmetric_local_bogolyubov_L2m
    (Γ : Finset (AddChar G ℂ)) {ρ ρ_S ρ_W ρ_int ρ₁ s : ℝ}
    (hρ : 0 ≤ ρ) (hρ_S : 0 ≤ ρ_S) (hρ_W : 0 ≤ ρ_W) (hρ₁ : 0 ≤ ρ₁) (hs_pos : 0 < s)
    (h_rad_int : ρ_S + ρ_W ≤ ρ_int) (h_rad_S₁ : (2 : ℕ) * ρ_S + ρ_W ≤ ρ₁)
    (h_inj : Function.Injective (fun x : G ↦ (2 : ℕ) • x))
    {S : Finset G} (hS_ne : S.Nonempty) (hS_bohr : S ⊆ bohrSet Γ ρ_S)
    (hS_dens : (S.dens : ℝ) ≤ s)
    {m ℓ : ℕ} (hm : 0 < m) (hℓ : 0 < ℓ)
    (h_rad_W :
      ((⌊(4 / (1 / 2 : ℝ) ^ 2) * Real.log (2 * ((bohrSet Γ ρ).card : ℝ))⌋₊ + 1 : ℕ) : ℝ) *
        ρ_W ≤ ρ / 2) :
    ∃ X ⊆ bohrSet Γ (ρ / 2), 0 ∈ X ∧
      (bohrSet Γ (ρ / 4)).card * S.card ^ ℓ ≤
        2 * (bohrSet Γ ((2 : ℕ) * ρ_S + ρ / 4)).card ^ ℓ * X.card ∧
      ∃ Λ ⊆ largeSpectrum X (1 / 2),
        (X.card : ℝ) * Real.exp (((1 / 2 : ℝ) ^ 2 / 4) * (Λ.card : ℝ)) ≤
          2 * ((bohrSet Γ ρ).card : ℝ) ∧
        ∀ {δ₀ ε : ℝ}, 0 ≤ δ₀ → δ₀ ≤ ρ_W → 0 ≤ ε →
          ((bohrSet Γ ρ_W).card : ℝ) ≤ (1 + ε / 4) * ((bohrSet Γ (ρ_W - δ₀)).card : ℝ) →
          ∀ (g : ℕ → G → ℝ) (t : ℕ),
            let B_int := bohrSet Γ ρ_int
            let V₁ := bohrSet Γ ρ₁
            let V₀ := bohrSet (Γ ∪ Λ) δ₀
            let h : ℕ → G → ℝ := fun _ ↦ indSet S
            (((V₁.card : ℝ) / ((S.card : ℝ) * s)) *
              (𝔼 y : G, indSet S y *
                (nConv (muSet V₀) (dualSlotAP 3 B_int V₁ g h 0) y -
                  dualSlotAP 3 B_int V₁ g h 0 y))) ^ (2 * m) ≤
              (4 : ℝ) ^ (2 * m) *
                  (2 * (t : ℝ) ^ (2 * m) * (8 * ((4 * m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m)) +
                (2 : ℝ) ^ (2 * m) * ((Λ.card : ℝ) * δ₀ + ε + 2 / (2 : ℝ) ^ t) ^ (2 * m) := by
  let B₁ := S.image (fun u : G ↦ (2 : ℕ) • u)
  have hB₁_ne : B₁.Nonempty := hS_ne.image _
  have hB₁_card : B₁.card = S.card := Finset.card_image_of_injective S h_inj
  let ρ₂ : ℝ := (2 : ℕ) * ρ_S + ρ / 4
  have hρ₂ : 0 ≤ ρ₂ := by
    dsimp [ρ₂]
    positivity
  have hB₁_sub : B₁ ⊆ bohrSet Γ (ρ₂ - ρ / 4) := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨u, hu, rfl⟩
    have h_2u := nsmul_mem_bohrSet Γ (hS_bohr hu) 2
    have h_eq : ((2 : ℕ) : ℝ) * ρ_S = ρ₂ - ρ / 4 := by
      dsimp [ρ₂]
      ring
    rwa [h_eq] at h_2u
  let f : G → ℝ := fun w ↦ indSet S (-w)
  have hf_pow_eq : ∀ k_pow : ℕ, k_pow ≠ 0 → (𝔼 x : G, (f x) ^ k_pow) = (S.dens : ℝ) := by
    intro k_pow hk_pow
    have h_neg := expect_neg_univ (fun x : G ↦ (indSet S x) ^ k_pow)
    have h_pt : ∀ x : G, (indSet S x) ^ k_pow = indSet S x := by
      intro x
      by_cases hx : x ∈ S
      · simp [indSet, if_pos hx]
      · simp [indSet, if_neg hx, zero_pow hk_pow]
    have h_dens : (𝔼 x : G, indSet S x) = (S.dens : ℝ) := by
      rw [coe_dens_eq]
      simp [indSet, Fintype.expect_eq_sum_div_card]
    dsimp [f]
    rw [h_neg]
    simp_rw [h_pt]
    exact h_dens
  have hf_sq : (𝔼 x : G, (f x) ^ 2) ≤ s := by
    rw [hf_pow_eq 2 (by decide)]
    exact hS_dens
  have hf_2m : (𝔼 x : G, (f x) ^ (2 * m)) ≤ s := by
    rw [hf_pow_eq (2 * m) (by omega)]
    exact hS_dens
  obtain ⟨X, hX_sub, h0X, hX_card, Λ, hΛ_sub, hΛ_chang, h_bog⟩ :=
    asymmetric_local_bogolyubov_L2m Γ hρ hρ₂ hρ_W hs_pos hB₁_ne hB₁_sub hS_dens
      hf_sq hm hℓ hf_2m h_rad_W
  rw [hB₁_card] at hX_card
  refine ⟨X, hX_sub, h0X, hX_card, Λ, hΛ_sub, hΛ_chang, ?_⟩
  intro δ₀ ε hδ₀ hδ₀_le hε h_reg g t B_int V₁ V₀ h
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_ne.card_pos
  have hV₁_pos : (0 : ℝ) < (V₁.card : ℝ) := by
    exact_mod_cast (bohrSet_nonempty Γ hρ₁).card_pos
  have hV₀_bohr : V₀ ⊆ bohrSet Γ ρ_W :=
    (bohrSet_anti_left Finset.subset_union_left δ₀).trans (bohrSet_mono Γ hδ₀_le)
  have hS₁_bohr : S ⊆ bohrSet Γ (ρ₁ - (ρ_S + ρ_W)) := by
    refine hS_bohr.trans (bohrSet_mono Γ ?_)
    have : (2 : ℝ) * ρ_S + ρ_W ≤ ρ₁ := by exact_mod_cast h_rad_S₁
    linarith
  have h_slot0_eq := expect_indSet_mul_dualSlotAP_three_zero_sub_eq Γ hρ_W hρ₁ h_rad_int
    h_inj hS_bohr hV₀_bohr hS_ne hS₁_bohr g h rfl
  dsimp at h_slot0_eq
  have h_resc :
      ((V₁.card : ℝ) / ((S.card : ℝ) * s)) *
        (𝔼 y : G, indSet S y *
          (nConv (muSet V₀) (dualSlotAP 3 B_int V₁ g h 0) y -
            dualSlotAP 3 B_int V₁ g h 0 y)) =
      (1 / s) *
        (𝔼 y : G, indSet S y *
          (nConv (muSet V₀) (nConv (muSet B₁) f) y -
            nConv (muSet B₁) f y)) := by
    rw [h_slot0_eq]
    dsimp [B₁, f, V₁, h] at hV₁_pos ⊢
    field_simp [hS_pos.ne', hV₁_pos.ne', hs_pos.ne']
  rw [h_resc]
  exact h_bog hδ₀ hδ₀_le hε h_reg t

/-- **Self-Contained Asymmetric Two-Scale Bohr Density Increment Theorem for `3`-APs
(`exists_bohr_subset_three_ap_asymmetric_L2m`):**
Combines `dualSlotAP_three_zero_asymmetric_local_bogolyubov_L2m` (at `s = S.dens`),
`dualSlotAP_three_zero_ge_of_not_hasGroupAP` (at `ρ_V = ρ_W`), and
`exists_bohrSet_subset_of_lt_nConv_muSet_indSet` into a single theorem that constructs `X` and `Λ`
and produces a centered `3`-AP-free subset `S' ⊆ bohrSet (Γ ∪ Λ) δ'` (`δ' ∈ {δ₀, δ₁, δ₂}`) with
relative density strictly exceeding `M`. -/
theorem exists_bohr_subset_three_ap_asymmetric_L2m
    (Γ : Finset (AddChar G ℂ)) {ρ ρ_S ρ_W ρ_int ρ₁ : ℝ}
    (hρ : 0 ≤ ρ) (hρ_S : 0 ≤ ρ_S) (hρ_W : 0 ≤ ρ_W) (hρ₁ : 0 ≤ ρ₁)
    (h_rad : ρ_S + (ρ_W + (3 : ℕ) * ρ₁) ≤ ρ_int) (h_rad_S₁ : (2 : ℕ) * ρ_S + ρ_W ≤ ρ₁)
    (h_inj : Function.Injective (fun x : G ↦ (2 : ℕ) • x))
    {S : Finset G} (hS_ne : S.Nonempty) (hS_bohr : S ⊆ bohrSet Γ ρ_S) (hno : ¬ HasGroupAP S 3)
    {m ℓ : ℕ} (hm : 0 < m) (hℓ : 0 < ℓ)
    (h_rad_W :
      ((⌊(4 / (1 / 2 : ℝ) ^ 2) * Real.log (2 * ((bohrSet Γ ρ).card : ℝ))⌋₊ + 1 : ℕ) : ℝ) *
        ρ_W ≤ ρ / 2) :
    ∃ X ⊆ bohrSet Γ (ρ / 2), 0 ∈ X ∧
      (bohrSet Γ (ρ / 4)).card * S.card ^ ℓ ≤
        2 * (bohrSet Γ ((2 : ℕ) * ρ_S + ρ / 4)).card ^ ℓ * X.card ∧
      ∃ Λ ⊆ largeSpectrum X (1 / 2),
        (X.card : ℝ) * Real.exp (((1 / 2 : ℝ) ^ 2 / 4) * (Λ.card : ℝ)) ≤
          2 * ((bohrSet Γ ρ).card : ℝ) ∧
        ∀ {δ₀ δ₁ δ₂ ε ε_V₁ ε₀ ε₀' ε₁ M : ℝ} (t : ℕ),
          0 ≤ δ₀ → δ₀ ≤ ρ_W → 0 ≤ ε →
          0 ≤ δ₁ → 0 ≤ δ₂ →
          δ₁ ≤ ρ₁ → 2 * δ₁ ≤ δ₀ → δ₂ ≤ δ₀ → δ₂ ≤ δ₁ →
          0 < M →
          ((bohrSet Γ ρ_W).card : ℝ) ≤ (1 + ε / 4) * ((bohrSet Γ (ρ_W - δ₀)).card : ℝ) →
          ((bohrSet Γ ρ₁).card : ℝ) ≤ (1 + ε_V₁ / 4) * ((bohrSet Γ (ρ₁ - δ₁)).card : ℝ) →
          ((bohrSet (Γ ∪ Λ) δ₀).card : ℝ) ≤
            (1 + ε₀ / 4) * ((bohrSet (Γ ∪ Λ) (δ₀ - (2 : ℕ) * δ₁)).card : ℝ) →
          ((bohrSet (Γ ∪ Λ) δ₀).card : ℝ) ≤
            (1 + ε₀' / 4) * ((bohrSet (Γ ∪ Λ) (δ₀ - δ₂)).card : ℝ) →
          ((bohrSet (Γ ∪ Λ) δ₁).card : ℝ) ≤
            (1 + ε₁ / 4) * ((bohrSet (Γ ∪ Λ) (δ₁ - δ₂)).card : ℝ) →
          (let Δ_3AP :=
            M ^ 2 * (3 * (S.dens : ℝ) - 2 * M * ((bohrSet Γ ρ_int).dens : ℝ)) -
              (1 / ((bohrSet Γ ρ₁).card : ℝ)) * (S.dens : ℝ) -
              (((ε_V₁ / 2) * M + ε₀ / 2) + M * (ε₀' / 2 + ε₁ / 2)) * (S.dens : ℝ)
          0 ≤ Δ_3AP ∧
            (4 : ℝ) ^ (2 * m) *
                (2 * (t : ℝ) ^ (2 * m) * (8 * ((4 * m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m)) +
              (2 : ℝ) ^ (2 * m) * ((Λ.card : ℝ) * δ₀ + ε + 2 / (2 : ℝ) ^ t) ^ (2 * m) <
            ((((bohrSet Γ ρ₁).card : ℝ) / ((S.card : ℝ) * (S.dens : ℝ))) * Δ_3AP) ^ (2 * m)) →
          ∃ δ' ∈ ({δ₀, δ₁, δ₂} : Finset ℝ),
            ∃ S' : Finset G,
              S' ⊆ bohrSet (Γ ∪ Λ) δ' ∧
              ¬ HasGroupAP S' 3 ∧
              M * ((bohrSet (Γ ∪ Λ) δ').card : ℝ) < (S'.card : ℝ) ∧
              M * ((bohrSet (Γ ∪ Λ) δ').dens : ℝ) < (S'.dens : ℝ) := by
  have : Nonempty G := ⟨hS_ne.choose⟩
  have hs_pos : 0 < (S.dens : ℝ) := by exact_mod_cast hS_ne.dens_pos
  have h_rad_int : ρ_S + ρ_W ≤ ρ_int := by
    have : (0 : ℝ) ≤ (3 : ℕ) * ρ₁ := by positivity
    linarith
  obtain ⟨X, hX_sub, h0X, hX_card, Λ, hΛ_sub, hΛ_chang, h_bog⟩ :=
    dualSlotAP_three_zero_asymmetric_local_bogolyubov_L2m Γ hρ hρ_S hρ_W hρ₁ hs_pos
      h_rad_int h_rad_S₁ h_inj hS_ne hS_bohr (le_refl _) hm hℓ h_rad_W
  refine ⟨X, hX_sub, h0X, hX_card, Λ, hΛ_sub, hΛ_chang, ?_⟩
  intro δ₀ δ₁ δ₂ ε ε_V₁ ε₀ ε₀' ε₁ M t hδ₀ hδ₀_le_W hε hδ₁ hδ₂ hδ₁_le_ρ₁ h2δ₁_le_δ₀
    hδ₂_le_δ₀ hδ₂_le_δ₁ hM h_reg_W h_reg_V₁ h_reg0_1 h_reg0_2 h_reg1_2 h_err_lt
  let Γ₀ := Γ ∪ Λ
  have hV₀_bohr : bohrSet Γ₀ δ₀ ⊆ bohrSet Γ ρ_W :=
    (bohrSet_anti_left Finset.subset_union_left δ₀).trans (bohrSet_mono Γ hδ₀_le_W)
  have hδ₁_le_W : δ₁ ≤ ρ_W := by linarith
  have hV₁_bohr : bohrSet Γ₀ δ₁ ⊆ bohrSet Γ ρ_W :=
    (bohrSet_anti_left Finset.subset_union_left δ₁).trans (bohrSet_mono Γ hδ₁_le_W)
  have hδ₂_le_W : δ₂ ≤ ρ_W := hδ₂_le_δ₀.trans hδ₀_le_W
  have hV₂_bohr : bohrSet Γ₀ δ₂ ⊆ bohrSet Γ ρ_W :=
    (bohrSet_anti_left Finset.subset_union_left δ₂).trans (bohrSet_mono Γ hδ₂_le_W)
  have h_step :
      (∃ z : G, M < nConv (muSet (bohrSet Γ₀ δ₀)) (indSet S) z) ∨
        (∃ z : G, M < nConv (muSet (bohrSet Γ₀ δ₁)) (indSet S) z) ∨
        (∃ z : G, M < nConv (muSet (bohrSet Γ₀ δ₂)) (indSet S) z) := by
    by_contra! h_no_inc
    rcases h_no_inc with ⟨h_upper0, h_upper1, h_upper2⟩
    let B_int := bohrSet Γ ρ_int
    let V₁ := bohrSet Γ ρ₁
    let g : ℕ → G → ℝ := fun r ↦
      nConv (muSet (bohrSet Γ₀ (if r = 0 then δ₀ else if r = 1 then δ₁ else δ₂))) (indSet S)
    let h : ℕ → G → ℝ := fun _ ↦ indSet S
    have h_lower := dualSlotAP_three_zero_ge_of_not_hasGroupAP Γ Γ₀
      hρ_W hρ₁ hδ₀ hδ₁ hδ₂ hδ₁_le_ρ₁ h2δ₁_le_δ₀ hδ₂_le_δ₀ hδ₂_le_δ₁ hM h_rad
      Finset.subset_union_left h_reg_V₁ h_reg0_1 h_reg0_2 h_reg1_2 hS_bohr hno
      hV₀_bohr hV₁_bohr hV₂_bohr h_upper0 h_upper1 h_upper2
    have h_upper_bog := h_bog hδ₀ hδ₀_le_W hε h_reg_W g t
    dsimp [Γ₀, B_int, V₁, h] at h_lower h_upper_bog h_err_lt
    rcases h_err_lt with ⟨hΔ_nonneg, h_lt⟩
    have hS_card_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_ne.card_pos
    have hV₁_card_pos : (0 : ℝ) < (V₁.card : ℝ) := by
      exact_mod_cast (bohrSet_nonempty Γ hρ₁).card_pos
    have h_scale_nonneg : 0 ≤ (V₁.card : ℝ) / ((S.card : ℝ) * (S.dens : ℝ)) := by positivity
    have h_mul_le := mul_le_mul_of_nonneg_left h_lower h_scale_nonneg
    have h_pow_le := pow_le_pow_left₀ (mul_nonneg h_scale_nonneg hΔ_nonneg) h_mul_le (2 * m)
    linarith
  rcases h_step with ⟨z, hz⟩ | ⟨z, hz⟩ | ⟨z, hz⟩
  · refine ⟨δ₀, by simp, ?_⟩
    exact exists_bohrSet_subset_of_lt_nConv_muSet_indSet (bohrSet_nonempty Γ₀ hδ₀) hno hz
  · refine ⟨δ₁, by simp, ?_⟩
    exact exists_bohrSet_subset_of_lt_nConv_muSet_indSet (bohrSet_nonempty Γ₀ hδ₁) hno hz
  · refine ⟨δ₂, by simp, ?_⟩
    exact exists_bohrSet_subset_of_lt_nConv_muSet_indSet (bohrSet_nonempty Γ₀ hδ₂) hno hz

/-
## 8. Two-Stage Regular Bohr-Set Triple Selection

By `bohrSet_regular_of_le`, if `|bohrSet Γ R| ≤ (1 + ε / 4) * |bohrSet Γ (R - Δ)|`, then the same
regularity bound holds for every smaller shift `δ ≤ Δ`. Applying `exists_regular_bohrSet_radius`
twice on `Γ ∪ Λ` constructs a regular triple `(δ₀, δ₁, δ₂)` inside `[0, Δ_W]` with explicit lower
bounds on `δ₀, δ₁, δ₂`.
-/

/-- **Two-Stage Regular Bohr-Set Triple Existence (`exists_regular_bohrSet_triple`):**
Given `Γ₀ : Finset (AddChar G ℂ)` and a base scale `Δ_W > 0`, applying `exists_regular_bohrSet_radius`
first on `[Δ_W / 2, Δ_W]` (with step `Δ₀ = Δ_W / (2 * N₀)`) and then on `[Δ₀ / 4, Δ₀ / 2]` (with step
`δ₂ = Δ₀ / (4 * N₀)`) produces a triple `(δ₀, δ₁, δ₂)` satisfying all scale and regularity hypotheses
of `exists_bohr_subset_three_ap_asymmetric_L2m`. -/
theorem exists_regular_bohrSet_triple
    (Γ₀ : Finset (AddChar G ℂ)) {Δ_W ε₀ : ℝ} (hΔ_W : 0 < Δ_W) (hε₀ : 0 < ε₀)
    {M₀ M₁ L m₁ : ℕ} (hM₀ : 0 < M₀) (hM₁ : 0 < M₁)
    (hML₀ : M₀ ≤ 2 ^ L) (hML₁ : M₁ ≤ 2 ^ L) (hm₁ : 4 ≤ (m₁ : ℝ) * ε₀)
    (hΔM₀ : 8 / (M₀ : ℝ) ≤ Δ_W)
    (hΔM₁ :
      let N₀ : ℕ := m₁ * (L * (2 * Γ₀.card)) + 1
      8 / (M₁ : ℝ) ≤ Δ_W / (4 * (N₀ : ℝ))) :
    let N₀ : ℕ := m₁ * (L * (2 * Γ₀.card)) + 1
    let Δ₀ : ℝ := Δ_W / (2 * (N₀ : ℝ))
    let δ₂ : ℝ := Δ₀ / (4 * (N₀ : ℝ))
    ∃ δ₀ δ₁ : ℝ,
      Δ_W / 2 ≤ δ₀ ∧ δ₀ ≤ Δ_W ∧
      Δ₀ / 4 ≤ δ₁ ∧ δ₁ ≤ Δ₀ / 2 ∧
      2 * δ₁ ≤ δ₀ ∧ δ₂ ≤ δ₀ ∧ δ₂ ≤ δ₁ ∧
      ((bohrSet Γ₀ δ₀).card : ℝ) ≤
        (1 + ε₀ / 4) * ((bohrSet Γ₀ (δ₀ - (2 : ℕ) * δ₁)).card : ℝ) ∧
      ((bohrSet Γ₀ δ₀).card : ℝ) ≤
        (1 + ε₀ / 4) * ((bohrSet Γ₀ (δ₀ - δ₂)).card : ℝ) ∧
      ((bohrSet Γ₀ δ₁).card : ℝ) ≤
        (1 + ε₀ / 4) * ((bohrSet Γ₀ (δ₁ - δ₂)).card : ℝ) := by
  intro N₀ Δ₀ δ₂
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by positivity
  have hΔ₀_pos : 0 < Δ₀ := by dsimp [Δ₀]; positivity
  obtain ⟨j₀, hj₀, hδ₀_low, hδ₀_high, hδ₀_reg⟩ :=
    exists_regular_bohrSet_radius Γ₀ hΔ_W hε₀ hM₀ hΔM₀ hML₀ hm₁
  let δ₀ : ℝ := Δ_W / 2 + ((j₀ + 1 : ℕ) : ℝ) * Δ₀
  have hΔ₀_half_pos : 0 < Δ₀ / 2 := by positivity
  have hΔM₁' : 8 / (M₁ : ℝ) ≤ Δ₀ / 2 := by
    have h_eq : Δ₀ / 2 = Δ_W / (4 * (N₀ : ℝ)) := by
      dsimp [Δ₀]
      ring
    rw [h_eq]
    exact hΔM₁
  obtain ⟨j₁, hj₁, hδ₁_low, hδ₁_high, hδ₁_reg⟩ :=
    exists_regular_bohrSet_radius Γ₀ hΔ₀_half_pos hε₀ hM₁ hΔM₁' hML₁ hm₁
  have hδ₂_eq : Δ₀ / 2 / (2 * ((m₁ * (L * (2 * Γ₀.card)) + 1 : ℕ) : ℝ)) = δ₂ := by
    dsimp [δ₂, N₀]
    ring
  let δ₁ : ℝ := (Δ₀ / 2) / 2 + ((j₁ + 1 : ℕ) : ℝ) * δ₂
  have hδ₂_pos : 0 < δ₂ := by dsimp [δ₂]; positivity
  have hδ₀_ge_half : Δ_W / 2 ≤ δ₀ := by
    dsimp [δ₀]
    have : 0 ≤ ((j₀ + 1 : ℕ) : ℝ) * Δ₀ := by positivity
    linarith
  have hδ₁_ge_quarter : Δ₀ / 4 ≤ δ₁ := by
    dsimp [δ₁]
    have : 0 ≤ ((j₁ + 1 : ℕ) : ℝ) * δ₂ := by positivity
    linarith
  have hδ₁_le_half : δ₁ ≤ Δ₀ / 2 := by
    dsimp [δ₁]
    rwa [← hδ₂_eq]
  have h2δ₁_le_Δ₀ : (2 : ℕ) * δ₁ ≤ Δ₀ := by
    push_cast
    linarith
  have hΔ₀_le_half_W : Δ₀ ≤ Δ_W / 2 := by
    have h1 : (1 : ℝ) ≤ (N₀ : ℝ) := by
      dsimp [N₀]
      exact_mod_cast Nat.succ_pos _
    dsimp [Δ₀]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2δ₁_le_δ₀ : 2 * δ₁ ≤ δ₀ := by
    have : (2 : ℝ) * δ₁ ≤ Δ₀ := by exact_mod_cast h2δ₁_le_Δ₀
    linarith
  have hδ₂_le_δ₁ : δ₂ ≤ δ₁ := by
    dsimp [δ₁]
    have h1 : (1 : ℝ) ≤ ((j₁ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j₁
    have : δ₂ ≤ ((j₁ + 1 : ℕ) : ℝ) * δ₂ := le_mul_of_one_le_left hδ₂_pos.le h1
    linarith
  have hδ₂_le_δ₀ : δ₂ ≤ δ₀ := by linarith
  have h_reg0_1 :
      ((bohrSet Γ₀ δ₀).card : ℝ) ≤
        (1 + ε₀ / 4) * ((bohrSet Γ₀ (δ₀ - (2 : ℕ) * δ₁)).card : ℝ) :=
    bohrSet_regular_of_le Γ₀ h2δ₁_le_Δ₀ hε₀.le hδ₀_reg
  have h_reg0_2 :
      ((bohrSet Γ₀ δ₀).card : ℝ) ≤
        (1 + ε₀ / 4) * ((bohrSet Γ₀ (δ₀ - δ₂)).card : ℝ) :=
    bohrSet_regular_of_le Γ₀ (by linarith : δ₂ ≤ Δ₀) hε₀.le hδ₀_reg
  have h_reg1_2 :
      ((bohrSet Γ₀ δ₁).card : ℝ) ≤
        (1 + ε₀ / 4) * ((bohrSet Γ₀ (δ₁ - δ₂)).card : ℝ) := by
    dsimp [δ₁]
    rw [← hδ₂_eq]
    exact hδ₁_reg
  exact ⟨δ₀, δ₁, hδ₀_ge_half, hδ₀_high, hδ₁_ge_quarter, hδ₁_le_half,
    h2δ₁_le_δ₀, hδ₂_le_δ₀, hδ₂_le_δ₁, h_reg0_1, h_reg0_2, h_reg1_2⟩

/-- **Complete Single-Step Bohr Density Increment Theorem with Automatic Regular Triple Selection
(`exists_bohr_subset_three_ap_regular_triple_L2m`):**
Combines `exists_bohr_subset_three_ap_asymmetric_L2m`, `bohrSet_regular_of_le`, and
`exists_regular_bohrSet_triple` to eliminate `(δ₀, δ₁, δ₂)` from the hypotheses: given regularity of
`bohrSet Γ ρ_W` and `bohrSet Γ ρ₁` at shift scale `Δ_W`, there exist `X`, `Λ`, and a radius
`δ' ∈ [δ₂, Δ_W]` together with a centered `3`-AP-free subset `S' ⊆ bohrSet (Γ ∪ Λ) δ'` of relative
density strictly exceeding `M`. -/
theorem exists_bohr_subset_three_ap_regular_triple_L2m
    (Γ : Finset (AddChar G ℂ)) {ρ ρ_S ρ_W ρ_int ρ₁ Δ_W ε ε_V₁ ε₀ M : ℝ}
    (hρ : 0 ≤ ρ) (hρ_S : 0 ≤ ρ_S) (hρ_W : 0 ≤ ρ_W) (hρ₁ : 0 ≤ ρ₁)
    (hΔ_W : 0 < Δ_W) (hΔ_W_le_W : Δ_W ≤ ρ_W) (hΔ_W_le_ρ₁ : Δ_W ≤ ρ₁)
    (hε : 0 ≤ ε) (hε_V₁ : 0 ≤ ε_V₁) (hε₀ : 0 < ε₀) (hM : 0 < M)
    (h_rad : ρ_S + (ρ_W + (3 : ℕ) * ρ₁) ≤ ρ_int) (h_rad_S₁ : (2 : ℕ) * ρ_S + ρ_W ≤ ρ₁)
    (h_reg_W : ((bohrSet Γ ρ_W).card : ℝ) ≤ (1 + ε / 4) * ((bohrSet Γ (ρ_W - Δ_W)).card : ℝ))
    (h_reg_V₁ : ((bohrSet Γ ρ₁).card : ℝ) ≤ (1 + ε_V₁ / 4) * ((bohrSet Γ (ρ₁ - Δ_W)).card : ℝ))
    (h_inj : Function.Injective (fun x : G ↦ (2 : ℕ) • x))
    {S : Finset G} (hS_ne : S.Nonempty) (hS_bohr : S ⊆ bohrSet Γ ρ_S) (hno : ¬ HasGroupAP S 3)
    {m ℓ : ℕ} (hm : 0 < m) (hℓ : 0 < ℓ)
    (h_rad_W :
      ((⌊(4 / (1 / 2 : ℝ) ^ 2) * Real.log (2 * ((bohrSet Γ ρ).card : ℝ))⌋₊ + 1 : ℕ) : ℝ) *
        ρ_W ≤ ρ / 2) :
    ∃ X ⊆ bohrSet Γ (ρ / 2), 0 ∈ X ∧
      (bohrSet Γ (ρ / 4)).card * S.card ^ ℓ ≤
        2 * (bohrSet Γ ((2 : ℕ) * ρ_S + ρ / 4)).card ^ ℓ * X.card ∧
      ∃ Λ ⊆ largeSpectrum X (1 / 2),
        (X.card : ℝ) * Real.exp (((1 / 2 : ℝ) ^ 2 / 4) * (Λ.card : ℝ)) ≤
          2 * ((bohrSet Γ ρ).card : ℝ) ∧
        ∀ {M₀ M₁ L m₁ : ℕ} (t : ℕ),
          0 < M₀ → 0 < M₁ → M₀ ≤ 2 ^ L → M₁ ≤ 2 ^ L → 4 ≤ (m₁ : ℝ) * ε₀ →
          8 / (M₀ : ℝ) ≤ Δ_W →
          (let N₀ : ℕ := m₁ * (L * (2 * (Γ ∪ Λ).card)) + 1
           8 / (M₁ : ℝ) ≤ Δ_W / (4 * (N₀ : ℝ))) →
          (let Δ_3AP :=
            M ^ 2 * (3 * (S.dens : ℝ) - 2 * M * ((bohrSet Γ ρ_int).dens : ℝ)) -
              (1 / ((bohrSet Γ ρ₁).card : ℝ)) * (S.dens : ℝ) -
              (((ε_V₁ / 2) * M + ε₀ / 2) + M * (ε₀ / 2 + ε₀ / 2)) * (S.dens : ℝ)
          0 ≤ Δ_3AP ∧
            (4 : ℝ) ^ (2 * m) *
                (2 * (t : ℝ) ^ (2 * m) * (8 * ((4 * m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m)) +
              (2 : ℝ) ^ (2 * m) * ((Λ.card : ℝ) * Δ_W + ε + 2 / (2 : ℝ) ^ t) ^ (2 * m) <
            ((((bohrSet Γ ρ₁).card : ℝ) / ((S.card : ℝ) * (S.dens : ℝ))) * Δ_3AP) ^ (2 * m)) →
          let N₀ : ℕ := m₁ * (L * (2 * (Γ ∪ Λ).card)) + 1
          let Δ₀ : ℝ := Δ_W / (2 * (N₀ : ℝ))
          let δ₂ : ℝ := Δ₀ / (4 * (N₀ : ℝ))
          ∃ δ' : ℝ, δ₂ ≤ δ' ∧ δ' ≤ Δ_W ∧
            ∃ S' : Finset G,
              S' ⊆ bohrSet (Γ ∪ Λ) δ' ∧
              ¬ HasGroupAP S' 3 ∧
              M * ((bohrSet (Γ ∪ Λ) δ').card : ℝ) < (S'.card : ℝ) ∧
              M * ((bohrSet (Γ ∪ Λ) δ').dens : ℝ) < (S'.dens : ℝ) := by
  obtain ⟨X, hX_sub, h0X, hX_card, Λ, hΛ_sub, hΛ_chang, h_step⟩ :=
    exists_bohr_subset_three_ap_asymmetric_L2m Γ hρ hρ_S hρ_W hρ₁ h_rad h_rad_S₁
      h_inj hS_ne hS_bohr hno hm hℓ h_rad_W
  refine ⟨X, hX_sub, h0X, hX_card, Λ, hΛ_sub, hΛ_chang, ?_⟩
  intro M₀ M₁ L m₁ t hM₀ hM₁ hML₀ hML₁ hm₁ hΔM₀ hΔM₁ h_err N₀ Δ₀ δ₂
  obtain ⟨δ₀, δ₁, hδ₀_low, hδ₀_high, hδ₁_low, hδ₁_high,
      h2δ₁_le_δ₀, hδ₂_le_δ₀, hδ₂_le_δ₁, h_reg0_1, h_reg0_2, h_reg1_2⟩ :=
    exists_regular_bohrSet_triple (Γ ∪ Λ) hΔ_W hε₀ hM₀ hM₁ hML₀ hML₁ hm₁ hΔM₀ hΔM₁
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by positivity
  have hΔ₀_pos : 0 < Δ₀ := by dsimp [Δ₀]; positivity
  have hδ₂_pos : 0 < δ₂ := by dsimp [δ₂]; positivity
  have hδ₀ : 0 ≤ δ₀ := by linarith
  have hδ₁ : 0 ≤ δ₁ := by linarith
  have hδ₂ : 0 ≤ δ₂ := hδ₂_pos.le
  have hδ₀_le_W : δ₀ ≤ ρ_W := hδ₀_high.trans hΔ_W_le_W
  have hδ₁_le_Δ_W : δ₁ ≤ Δ_W := by linarith
  have hδ₁_le_ρ₁ : δ₁ ≤ ρ₁ := hδ₁_le_Δ_W.trans hΔ_W_le_ρ₁
  have h_reg_W' : ((bohrSet Γ ρ_W).card : ℝ) ≤ (1 + ε / 4) * ((bohrSet Γ (ρ_W - δ₀)).card : ℝ) :=
    bohrSet_regular_of_le Γ hδ₀_high hε h_reg_W
  have h_reg_V₁' :
      ((bohrSet Γ ρ₁).card : ℝ) ≤ (1 + ε_V₁ / 4) * ((bohrSet Γ (ρ₁ - δ₁)).card : ℝ) :=
    bohrSet_regular_of_le Γ hδ₁_le_Δ_W hε_V₁ h_reg_V₁
  rcases h_err with ⟨hΔ_nonneg, h_err_lt⟩
  have h_δ₀_err_le :
      (Λ.card : ℝ) * δ₀ + ε + 2 / (2 : ℝ) ^ t ≤ (Λ.card : ℝ) * Δ_W + ε + 2 / (2 : ℝ) ^ t := by
    have : (Λ.card : ℝ) * δ₀ ≤ (Λ.card : ℝ) * Δ_W :=
      mul_le_mul_of_nonneg_left hδ₀_high (Nat.cast_nonneg _)
    linarith
  have h_pow_err_le :
      ((Λ.card : ℝ) * δ₀ + ε + 2 / (2 : ℝ) ^ t) ^ (2 * m) ≤
        ((Λ.card : ℝ) * Δ_W + ε + 2 / (2 : ℝ) ^ t) ^ (2 * m) :=
    pow_le_pow_left₀ (by positivity) h_δ₀_err_le (2 * m)
  have h_err_δ₀ :
      let Δ_3AP :=
        M ^ 2 * (3 * (S.dens : ℝ) - 2 * M * ((bohrSet Γ ρ_int).dens : ℝ)) -
          (1 / ((bohrSet Γ ρ₁).card : ℝ)) * (S.dens : ℝ) -
          (((ε_V₁ / 2) * M + ε₀ / 2) + M * (ε₀ / 2 + ε₀ / 2)) * (S.dens : ℝ)
      0 ≤ Δ_3AP ∧
        (4 : ℝ) ^ (2 * m) *
            (2 * (t : ℝ) ^ (2 * m) * (8 * ((4 * m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m)) +
          (2 : ℝ) ^ (2 * m) * ((Λ.card : ℝ) * δ₀ + ε + 2 / (2 : ℝ) ^ t) ^ (2 * m) <
        ((((bohrSet Γ ρ₁).card : ℝ) / ((S.card : ℝ) * (S.dens : ℝ))) * Δ_3AP) ^ (2 * m) := by
    refine ⟨hΔ_nonneg, ?_⟩
    have h2_pow : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by positivity
    have h_mul := mul_le_mul_of_nonneg_left h_pow_err_le h2_pow
    linarith
  obtain ⟨δ', hδ'_mem, S', hS'_sub, hS'_no, hS'_card, hS'_dens⟩ :=
    h_step t hδ₀ hδ₀_le_W hε hδ₁ hδ₂ hδ₁_le_ρ₁ h2δ₁_le_δ₀ hδ₂_le_δ₀ hδ₂_le_δ₁ hM
      h_reg_W' h_reg_V₁' h_reg0_1 h_reg0_2 h_reg1_2 h_err_δ₀
  have hδ'_bounds : δ₂ ≤ δ' ∧ δ' ≤ Δ_W := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hδ'_mem
    rcases hδ'_mem with rfl | rfl | rfl
    · exact ⟨hδ₂_le_δ₀, hδ₀_high⟩
    · exact ⟨hδ₂_le_δ₁, hδ₁_le_Δ_W⟩
    · exact ⟨le_refl _, hδ₂_le_δ₀.trans hδ₀_high⟩
  exact ⟨δ', hδ'_bounds.1, hδ'_bounds.2, S', hS'_sub, hS'_no, hS'_card, hS'_dens⟩

/-
## 9. Global-to-Bohr `3`-AP Density Increment (`exists_bohr_subset_three_ap_global_L2m`)

When `Γ = ∅`, `bohrSet ∅ r = Finset.univ` for every `r : ℝ`, so all ambient Bohr sets have
cardinality `Fintype.card G` and density `1`, and regularity on `Γ = ∅` holds with zero error
(`ε = 0`, `ε_V₁ = 0`). Specializing `exists_bohr_subset_three_ap_regular_triple_L2m` to `Γ = ∅`
yields the complete global-to-Bohr `3`-AP density increment theorem.
-/

omit [DecidableEq G] in
/-- The Bohr set with empty frequency set `∅` is the entire group `Finset.univ` for every radius `r`. -/
@[simp]
lemma bohrSet_empty (r : ℝ) : bohrSet (∅ : Finset (AddChar G ℂ)) r = Finset.univ := by
  ext x
  simp [bohrSet]

omit [DecidableEq G] in
/-- The cardinality of `bohrSet ∅ r` is `Fintype.card G`. -/
@[simp]
lemma card_bohrSet_empty (r : ℝ) :
    (bohrSet (∅ : Finset (AddChar G ℂ)) r).card = Fintype.card G := by
  rw [bohrSet_empty, Finset.card_univ]

omit [DecidableEq G] in
/-- In a non-empty finite abelian group `G`, the density of `bohrSet ∅ r` is `1`. -/
@[simp]
lemma dens_bohrSet_empty [Nonempty G] (r : ℝ) :
    ((bohrSet (∅ : Finset (AddChar G ℂ)) r).dens : ℝ) = 1 := by
  rw [coe_dens_eq, card_bohrSet_empty, div_self (by positivity)]

/-- **Global-to-Bohr `3`-AP Density Increment Theorem (`exists_bohr_subset_three_ap_global_L2m`):**
Specializing `exists_bohr_subset_three_ap_regular_triple_L2m` to `Γ = ∅` eliminates all outer
regularity errors (`ε = 0`, `ε_V₁ = 0`, `B_int.dens = 1`): for any non-empty `3`-AP-free subset
`S ⊆ G`, there exist a shift set `X` (`0 ∈ X`) with `|G| * |S| ^ ℓ ≤ 2 * |G| ^ ℓ * |X|`, a spectral
set `Λ ⊆ largeSpectrum X (1 / 2)` with `|X| * exp(|Λ| / 16) ≤ 2 * |G|`, a regular radius
`δ' ∈ [δ₂, Δ_W]`, and a centered `3`-AP-free subset `S' ⊆ bohrSet Λ δ'` of relative density strictly
exceeding `M`. -/
theorem exists_bohr_subset_three_ap_global_L2m
    {Δ_W ε₀ M : ℝ} (hΔ_W : 0 < Δ_W) (hε₀ : 0 < ε₀) (hM : 0 < M)
    (h_inj : Function.Injective (fun x : G ↦ (2 : ℕ) • x))
    {S : Finset G} (hS_ne : S.Nonempty) (hno : ¬ HasGroupAP S 3)
    {m ℓ : ℕ} (hm : 0 < m) (hℓ : 0 < ℓ) :
    ∃ X : Finset G, 0 ∈ X ∧
      Fintype.card G * S.card ^ ℓ ≤ 2 * (Fintype.card G) ^ ℓ * X.card ∧
      ∃ Λ ⊆ largeSpectrum X (1 / 2),
        (X.card : ℝ) * Real.exp (((1 / 2 : ℝ) ^ 2 / 4) * (Λ.card : ℝ)) ≤
          2 * (Fintype.card G : ℝ) ∧
        ∀ {M₀ M₁ L m₁ : ℕ} (t : ℕ),
          0 < M₀ → 0 < M₁ → M₀ ≤ 2 ^ L → M₁ ≤ 2 ^ L → 4 ≤ (m₁ : ℝ) * ε₀ →
          8 / (M₀ : ℝ) ≤ Δ_W →
          (let N₀ : ℕ := m₁ * (L * (2 * Λ.card)) + 1
           8 / (M₁ : ℝ) ≤ Δ_W / (4 * (N₀ : ℝ))) →
          (let Δ_3AP :=
            M ^ 2 * (3 * (S.dens : ℝ) - 2 * M) -
              (1 / (Fintype.card G : ℝ)) * (S.dens : ℝ) -
              (ε₀ / 2 + M * ε₀) * (S.dens : ℝ)
          0 ≤ Δ_3AP ∧
            (4 : ℝ) ^ (2 * m) *
                (2 * (t : ℝ) ^ (2 * m) * (8 * ((4 * m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m)) +
              (2 : ℝ) ^ (2 * m) * ((Λ.card : ℝ) * Δ_W + 2 / (2 : ℝ) ^ t) ^ (2 * m) <
            (((Fintype.card G : ℝ) / ((S.card : ℝ) * (S.dens : ℝ))) * Δ_3AP) ^ (2 * m)) →
          let N₀ : ℕ := m₁ * (L * (2 * Λ.card)) + 1
          let Δ₀ : ℝ := Δ_W / (2 * (N₀ : ℝ))
          let δ₂ : ℝ := Δ₀ / (4 * (N₀ : ℝ))
          ∃ δ' : ℝ, δ₂ ≤ δ' ∧ δ' ≤ Δ_W ∧
            ∃ S' : Finset G,
              S' ⊆ bohrSet Λ δ' ∧
              ¬ HasGroupAP S' 3 ∧
              M * ((bohrSet Λ δ').card : ℝ) < (S'.card : ℝ) ∧
              M * ((bohrSet Λ δ').dens : ℝ) < (S'.dens : ℝ) := by
  have : Nonempty G := ⟨hS_ne.choose⟩
  let K_log : ℝ := ((⌊(4 / (1 / 2 : ℝ) ^ 2) * Real.log (2 * (Fintype.card G : ℝ))⌋₊ + 1 : ℕ) : ℝ)
  have hK_pos : 0 < K_log := by dsimp [K_log]; positivity
  let ρ_W : ℝ := Δ_W
  let ρ : ℝ := 2 * K_log * ρ_W
  let ρ_S : ℝ := 0
  let ρ₁ : ℝ := ρ_W
  let ρ_int : ℝ := (4 : ℕ) * ρ_W
  have hρ_W : 0 ≤ ρ_W := hΔ_W.le
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ_S : 0 ≤ ρ_S := le_refl 0
  have hρ₁ : 0 ≤ ρ₁ := hρ_W
  have h_rad : ρ_S + (ρ_W + (3 : ℕ) * ρ₁) ≤ ρ_int := by
    dsimp [ρ_S, ρ₁, ρ_int]
    linarith
  have h_rad_S₁ : (2 : ℕ) * ρ_S + ρ_W ≤ ρ₁ := by
    dsimp [ρ_S, ρ₁]
    linarith
  have h_reg_W :
      ((bohrSet (∅ : Finset (AddChar G ℂ)) ρ_W).card : ℝ) ≤
        (1 + (0 : ℝ) / 4) * ((bohrSet (∅ : Finset (AddChar G ℂ)) (ρ_W - Δ_W)).card : ℝ) := by
    simp
  have h_reg_V₁ :
      ((bohrSet (∅ : Finset (AddChar G ℂ)) ρ₁).card : ℝ) ≤
        (1 + (0 : ℝ) / 4) * ((bohrSet (∅ : Finset (AddChar G ℂ)) (ρ₁ - Δ_W)).card : ℝ) := by
    simp
  have hS_bohr : S ⊆ bohrSet (∅ : Finset (AddChar G ℂ)) ρ_S := by
    rw [bohrSet_empty]
    exact Finset.subset_univ S
  have h_rad_W :
      ((⌊(4 / (1 / 2 : ℝ) ^ 2) *
        Real.log (2 * ((bohrSet (∅ : Finset (AddChar G ℂ)) ρ).card : ℝ))⌋₊ + 1 : ℕ) : ℝ) *
        ρ_W ≤ ρ / 2 := by
    rw [card_bohrSet_empty]
    change K_log * ρ_W ≤ (2 * K_log * ρ_W) / 2
    linarith
  obtain ⟨X, _, h0X, hX_card, Λ, hΛ_sub, hΛ_chang, h_step⟩ :=
    exists_bohr_subset_three_ap_regular_triple_L2m (∅ : Finset (AddChar G ℂ))
      hρ hρ_S hρ_W hρ₁ hΔ_W (le_refl _) (le_refl _) (le_refl 0) (le_refl 0) hε₀ hM
      h_rad h_rad_S₁ h_reg_W h_reg_V₁ h_inj hS_ne hS_bohr hno hm hℓ h_rad_W
  simp only [card_bohrSet_empty, dens_bohrSet_empty, Finset.empty_union] at hX_card hΛ_chang h_step
  refine ⟨X, h0X, hX_card, Λ, hΛ_sub, hΛ_chang, ?_⟩
  intro M₀ M₁ L m₁ t hM₀ hM₁ hML₀ hML₁ hm₁ hΔM₀ hΔM₁ h_err
  refine h_step t hM₀ hM₁ hML₀ hML₁ hm₁ hΔM₀ hΔM₁ ?_
  rcases h_err with ⟨hΔ_nonneg, h_lt⟩
  have hΔ_eq :
      M ^ 2 * (3 * (S.dens : ℝ) - 2 * M * 1) -
          (1 / (Fintype.card G : ℝ)) * (S.dens : ℝ) -
          (((0 / 2) * M + ε₀ / 2) + M * (ε₀ / 2 + ε₀ / 2)) * (S.dens : ℝ) =
        M ^ 2 * (3 * (S.dens : ℝ) - 2 * M) -
          (1 / (Fintype.card G : ℝ)) * (S.dens : ℝ) -
          (ε₀ / 2 + M * ε₀) * (S.dens : ℝ) := by ring
  have h_err_eq : (Λ.card : ℝ) * Δ_W + 0 + 2 / (2 : ℝ) ^ t = (Λ.card : ℝ) * Δ_W + 2 / (2 : ℝ) ^ t := by
    ring
  rw [hΔ_eq, h_err_eq]
  exact ⟨hΔ_nonneg, h_lt⟩

/-
## 10. Quantitative Dimension, Bohr-Set Cardinality, and Iteration Termination Bounds

We record the quantitative bounds governing the Bohr-set density increment iteration:
1. `card_largeSpectrum_le_of_chang_bound`: explicit logarithmic upper bound on `Λ.card` from the
   Chang exponential inequality and the Croot-Sisask shift-set lower bound.
2. `card_bohrSet_union_ge`: lower bound on `(bohrSet (Γ ∪ Λ) δ).card` via `card_bohrSet_ge` and
   `Finset.card_union_le`.
3. `density_increment_step_bound`: any sequence of relative densities `α_i ≤ 1` satisfying
   `(1 + c) * α_i ≤ α_{i+1}` (`c > 0`, `α_0 > 0`) satisfies `(1 + (i : ℝ) * c) * α_0 ≤ 1`,
   bounding the number of density increment steps by `(i : ℝ) ≤ (1 / α_0 - 1) / c`.
-/

omit [Fintype G] [DecidableEq G] in
/-- **Quantitative Chang Dimension Bound (`card_largeSpectrum_le_of_chang_bound`):**
If `0 < X_card`, `(X_card : ℝ) * exp (((1 / 2) ^ 2 / 4) * Λ.card) ≤ 2 * V_card`, then
`(Λ.card : ℝ) ≤ 16 * Real.log (2 * V_card / X_card)`. -/
lemma card_largeSpectrum_le_of_chang_bound
    {Λ : Finset (AddChar G ℂ)} {X_card V_card : ℕ} (hX_pos : 0 < X_card)
    (h_chang :
      (X_card : ℝ) * Real.exp (((1 / 2 : ℝ) ^ 2 / 4) * (Λ.card : ℝ)) ≤ 2 * (V_card : ℝ)) :
    (Λ.card : ℝ) ≤ 16 * Real.log (2 * (V_card : ℝ) / (X_card : ℝ)) := by
  have hX_real : (0 : ℝ) < (X_card : ℝ) := by exact_mod_cast hX_pos
  have h_exp_le :
      Real.exp (((1 / 2 : ℝ) ^ 2 / 4) * (Λ.card : ℝ)) ≤ 2 * (V_card : ℝ) / (X_card : ℝ) := by
    rw [le_div_iff₀ hX_real]
    linarith
  have h_log := Real.log_le_log (Real.exp_pos _) h_exp_le
  rw [Real.log_exp] at h_log
  linarith

/-- **Union Bohr-Set Cardinality Lower Bound (`card_bohrSet_union_ge`):**
For any frequency sets `Γ, Λ : Finset (AddChar G ℂ)`, `M ≥ 1`, and `4 / M ≤ δ`,
`Fintype.card G ≤ M ^ (2 * (Γ.card + Λ.card)) * (bohrSet (Γ ∪ Λ) δ).card`. -/
theorem card_bohrSet_union_ge
    (Γ Λ : Finset (AddChar G ℂ)) {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ : 4 / (M : ℝ) ≤ δ) :
    Fintype.card G ≤ M ^ (2 * (Γ.card + Λ.card)) * (bohrSet (Γ ∪ Λ) δ).card := by
  have h_base := card_bohrSet_ge (Γ ∪ Λ) hM hδ
  have h_union : 2 * (Γ ∪ Λ).card ≤ 2 * (Γ.card + Λ.card) :=
    Nat.mul_le_mul_left 2 (Finset.card_union_le Γ Λ)
  have h_pow : M ^ (2 * (Γ ∪ Λ).card) ≤ M ^ (2 * (Γ.card + Λ.card)) :=
    Nat.pow_le_pow_right hM h_union
  exact h_base.trans (Nat.mul_le_mul_right _ h_pow)

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
/-- **Density Increment Iteration Step Bound (`density_increment_step_bound`):**
If a sequence `α : ℕ → ℝ` satisfies `0 ≤ α 0`, `α K ≤ 1`, and `(1 + c) * α i ≤ α (i + 1)` for all
`i < K` with `0 ≤ c`, then `(1 + (K : ℝ) * c) * α 0 ≤ 1`. -/
theorem density_increment_step_bound
    (α : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c) (hα0 : 0 ≤ α 0)
    (h_step : ∀ i : ℕ, (1 + c) * α i ≤ α (i + 1)) (K : ℕ) (hαK : α K ≤ 1) :
    (1 + (K : ℝ) * c) * α 0 ≤ 1 := by
  have h_pow : ∀ i : ℕ, (1 + c) ^ i * α 0 ≤ α i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        (1 + c) ^ (i + 1) * α 0
          = (1 + c) * ((1 + c) ^ i * α 0) := by rw [pow_succ']; ring
        _ ≤ (1 + c) * α i := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ α (i + 1) := h_step i
  have h_bern : 1 + (K : ℝ) * c ≤ (1 + c) ^ K :=
    one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ c) K
  calc
    (1 + (K : ℝ) * c) * α 0
      ≤ (1 + c) ^ K * α 0 := mul_le_mul_of_nonneg_right h_bern hα0
    _ ≤ α K := h_pow K
    _ ≤ 1 := hαK

/-
## 11. Combined Croot-Sisask + Chang Dimension Bound and Inductive `k`-AP Peeling Step

1. `card_largeSpectrum_le_of_croot_sisask_and_chang`: combines the Croot-Sisask shift-set bound
   `V₄_card * S_card ^ ℓ ≤ 2 * V₂_card ^ ℓ * X_card` with the Chang exponential bound
   `X_card * exp(|Λ| / 16) ≤ 2 * V_card` to eliminate `X_card` and bound `|Λ|` directly in terms of
   `S_card`, `V_card`, `V₂_card`, and `V₄_card`.
2. `card_largeSpectrum_le_global`: specializes `card_largeSpectrum_le_of_croot_sisask_and_chang` to
   the global case `V_card = V₂_card = V₄_card = Fintype.card G`, yielding
   `(Λ.card : ℝ) ≤ 16 * Real.log (4 * (1 / (S.dens : ℝ)) ^ ℓ)`.
3. `lambdaAP_bohrSet_peeling_step`: combines `lambdaAP_succ_slot0_ge`,
   `lambdaAP_eq_expect_mul_dualAP`, and `expect_nConv_muSet_bohrSet_sub_mul_eq` to peel one smoothed
   slot `F 0 = nConv (muSet (bohrSet Γ₀ δ₀)) (indSet S)` into a pure set indicator `indSet S` plus
   a linear Local Bogolyubov inner product against `dualAP (j + 1) V₁ F`.
-/

omit [Fintype G] [DecidableEq G] in
/-- **Combined Croot-Sisask + Chang Dimension Increment Bound
(`card_largeSpectrum_le_of_croot_sisask_and_chang`):**
Eliminates the intermediate shift-set cardinality `X_card` between the Croot-Sisask lower bound
and the Chang exponential upper bound to bound `(Λ.card : ℝ)` directly. -/
theorem card_largeSpectrum_le_of_croot_sisask_and_chang
    {Λ : Finset (AddChar G ℂ)} {S_card V_card V₂_card V₄_card X_card ℓ : ℕ}
    (hS_pos : 0 < S_card) (hV₄_pos : 0 < V₄_card) (hX_pos : 0 < X_card)
    (h_cs : V₄_card * S_card ^ ℓ ≤ 2 * V₂_card ^ ℓ * X_card)
    (h_chang :
      (X_card : ℝ) * Real.exp (((1 / 2 : ℝ) ^ 2 / 4) * (Λ.card : ℝ)) ≤ 2 * (V_card : ℝ)) :
    (Λ.card : ℝ) ≤
      16 * Real.log (4 * (V_card : ℝ) * (V₂_card : ℝ) ^ ℓ / ((V₄_card : ℝ) * (S_card : ℝ) ^ ℓ)) := by
  have hS_real : (0 : ℝ) < (S_card : ℝ) := by exact_mod_cast hS_pos
  have hV₄_real : (0 : ℝ) < (V₄_card : ℝ) := by exact_mod_cast hV₄_pos
  have hX_real : (0 : ℝ) < (X_card : ℝ) := by exact_mod_cast hX_pos
  have h_denom_pos : 0 < (V₄_card : ℝ) * (S_card : ℝ) ^ ℓ := by positivity
  have h_cs_real :
      (V₄_card : ℝ) * (S_card : ℝ) ^ ℓ ≤ 2 * (V₂_card : ℝ) ^ ℓ * (X_card : ℝ) := by
    exact_mod_cast h_cs
  have h_prod :
      ((V₄_card : ℝ) * (S_card : ℝ) ^ ℓ) * Real.exp (((1 / 2 : ℝ) ^ 2 / 4) * (Λ.card : ℝ)) ≤
        4 * (V_card : ℝ) * (V₂_card : ℝ) ^ ℓ := by
    calc
      ((V₄_card : ℝ) * (S_card : ℝ) ^ ℓ) * Real.exp (((1 / 2 : ℝ) ^ 2 / 4) * (Λ.card : ℝ))
        ≤ (2 * (V₂_card : ℝ) ^ ℓ * (X_card : ℝ)) *
            Real.exp (((1 / 2 : ℝ) ^ 2 / 4) * (Λ.card : ℝ)) :=
          mul_le_mul_of_nonneg_right h_cs_real (Real.exp_pos _).le
      _ = 2 * (V₂_card : ℝ) ^ ℓ *
            ((X_card : ℝ) * Real.exp (((1 / 2 : ℝ) ^ 2 / 4) * (Λ.card : ℝ))) := by ring
      _ ≤ 2 * (V₂_card : ℝ) ^ ℓ * (2 * (V_card : ℝ)) :=
          mul_le_mul_of_nonneg_left h_chang (by positivity)
      _ = 4 * (V_card : ℝ) * (V₂_card : ℝ) ^ ℓ := by ring
  have h_exp_le :
      Real.exp (((1 / 2 : ℝ) ^ 2 / 4) * (Λ.card : ℝ)) ≤
        4 * (V_card : ℝ) * (V₂_card : ℝ) ^ ℓ / ((V₄_card : ℝ) * (S_card : ℝ) ^ ℓ) := by
    rw [le_div_iff₀ h_denom_pos]
    linarith
  have h_log := Real.log_le_log (Real.exp_pos _) h_exp_le
  rw [Real.log_exp] at h_log
  linarith

omit [DecidableEq G] in
/-- **Global Croot-Sisask + Chang Dimension Bound (`card_largeSpectrum_le_global`):**
In the global group `G`, the spectral set `Λ` produced by `exists_bohr_subset_three_ap_global_L2m`
satisfies `(Λ.card : ℝ) ≤ 16 * Real.log (4 * (1 / (S.dens : ℝ)) ^ ℓ)`. -/
theorem card_largeSpectrum_le_global
    {S X : Finset G} (hS_ne : S.Nonempty) (hX_ne : X.Nonempty)
    {Λ : Finset (AddChar G ℂ)} {ℓ : ℕ}
    (h_cs : Fintype.card G * S.card ^ ℓ ≤ 2 * (Fintype.card G) ^ ℓ * X.card)
    (h_chang :
      (X.card : ℝ) * Real.exp (((1 / 2 : ℝ) ^ 2 / 4) * (Λ.card : ℝ)) ≤
        2 * (Fintype.card G : ℝ)) :
    (Λ.card : ℝ) ≤ 16 * Real.log (4 * (1 / (S.dens : ℝ)) ^ ℓ) := by
  have : Nonempty G := ⟨hS_ne.choose⟩
  have hG_pos : 0 < Fintype.card G := Fintype.card_pos
  have hG_real : (0 : ℝ) < (Fintype.card G : ℝ) := by positivity
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_ne.card_pos
  have h_base := card_largeSpectrum_le_of_croot_sisask_and_chang
    hS_ne.card_pos hG_pos hX_ne.card_pos h_cs h_chang
  have h_eq :
      4 * (Fintype.card G : ℝ) * (Fintype.card G : ℝ) ^ ℓ /
          ((Fintype.card G : ℝ) * (S.card : ℝ) ^ ℓ) =
        4 * (1 / (S.dens : ℝ)) ^ ℓ := by
    rw [coe_dens_eq, one_div_div, div_pow]
    field_simp [hG_real.ne', hS_pos.ne']
  rwa [h_eq] at h_base

/-- **Inductive Pure-Indicator Peeling Step for `k`-APs (`lambdaAP_bohrSet_peeling_step`):**
Combines `lambdaAP_succ_slot0_ge`, `lambdaAP_eq_expect_mul_dualAP`, and
`expect_nConv_muSet_bohrSet_sub_mul_eq` to bound `M * lambdaAP j V₁ (fun r ↦ F (r + 1))` by
`lambdaAP (j + 1) V₁ (Function.update F 0 (indSet S))` (with a pure set indicator `indSet S` in slot `0`)
plus the linear Local Bogolyubov inner product of `indSet S` against `dualAP (j + 1) V₁ F`. -/
theorem lambdaAP_bohrSet_peeling_step
    {j : ℕ} (hj : 1 ≤ j) (Γ Γ₀ : Finset (AddChar G ℂ)) {ρ₀ ρ₁ δ₀ M : ℝ}
    {A₁ V₁ S : Finset G} (hA₁ : A₁ ⊆ bohrSet Γ (ρ₀ - ρ₁)) (hV₁ : V₁ ⊆ bohrSet Γ ρ₁)
    (F : ℕ → G → ℝ) (hF0 : F 0 = nConv (muSet (bohrSet Γ₀ δ₀)) (indSet S))
    (hF1 : F 1 = indSet A₁)
    (hF_nonneg : ∀ r ∈ Finset.Ico 1 (j + 1), ∀ z : G, 0 ≤ F r z)
    (hF_le_one : ∀ r ∈ Finset.Ico 1 (j + 1), ∀ z : G, F r z ≤ 1)
    (hF0_le : ∀ x : G, F 0 x ≤ M) :
    M * lambdaAP j V₁ (fun r ↦ F (r + 1)) -
        (M * (𝔼 x : G, indSet (bohrSet Γ ρ₀) x) -
          𝔼 x : G, F 0 x * indSet (bohrSet Γ ρ₀) x) ≤
      lambdaAP (j + 1) V₁ (Function.update F 0 (indSet S)) +
        𝔼 x : G, indSet S x *
          (nConv (muSet (bohrSet Γ₀ δ₀)) (dualAP (j + 1) V₁ F) x - dualAP (j + 1) V₁ F x) := by
  have h_pos := lambdaAP_succ_slot0_ge hj Γ hA₁ hV₁ F hF1 hF_nonneg hF_le_one hF0_le
  let F_S := Function.update F 0 (indSet S)
  have h_dual_eq : dualAP (j + 1) V₁ F_S = dualAP (j + 1) V₁ F := by
    ext x
    unfold dualAP
    refine Finset.expect_congr rfl fun d _ ↦ Finset.prod_congr rfl fun r hr ↦ ?_
    have hr_ne : r ≠ 0 := by
      have := (Finset.mem_Ico.mp hr).1
      omega
    simp [F_S, hr_ne]
  have h_lam_F := lambdaAP_eq_expect_mul_dualAP (by omega : 1 ≤ j + 1) V₁ F
  have h_lam_FS := lambdaAP_eq_expect_mul_dualAP (by omega : 1 ≤ j + 1) V₁ F_S
  have hF_S0 : F_S 0 = indSet S := Function.update_self 0 (indSet S) F
  rw [hF_S0, h_dual_eq] at h_lam_FS
  have h_sub :
      lambdaAP (j + 1) V₁ F - lambdaAP (j + 1) V₁ F_S =
        𝔼 x : G, (F 0 x - indSet S x) * dualAP (j + 1) V₁ F x := by
    rw [h_lam_F, h_lam_FS, ← Finset.expect_sub_distrib]
    refine Finset.expect_congr rfl fun x _ ↦ by ring
  have h_adj :
      (𝔼 x : G, (F 0 x - indSet S x) * dualAP (j + 1) V₁ F x) =
        𝔼 x : G, indSet S x *
          (nConv (muSet (bohrSet Γ₀ δ₀)) (dualAP (j + 1) V₁ F) x - dualAP (j + 1) V₁ F x) := by
    rw [hF0]
    exact expect_nConv_muSet_bohrSet_sub_mul_eq Γ₀ δ₀ (indSet S) (dualAP (j + 1) V₁ F)
  linarith

/-
## 12. Density-Normalized Peeling Step and Local Bogolyubov Smoothing of `dualAP`

We complete the inductive `k`-AP peeling machinery by:
1. `dens_le_expect_nConv_muSet_indSet_mul_bohrSet`: lower-bounding
   `𝔼 x : G, nConv (muSet V) (indSet S) x * indSet (bohrSet Γ ρ₀) x` by `(S_deep.dens : ℝ)` via
   `card_le_sum_bohrSet_nConv_muSet_indSet` at `u = 0`.
2. `lambdaAP_bohrSet_peeling_step_dens_ge`: combining `lambdaAP_bohrSet_peeling_step` with
   `dens_le_expect_nConv_muSet_indSet_mul_bohrSet` so the subtracted term is explicitly
   `M * ((bohrSet Γ ρ₀).dens : ℝ) - (S_deep.dens : ℝ)`.
3. `expect_dualAP_sq_le`: proving `(𝔼 x : G, (dualAP (j + 1) V₁ F x) ^ 2) ≤ ((bohrSet Γ ρ₀).dens : ℝ)`
   from `dualAP_nonneg` and `dualAP_le_indSet_bohrSet`.
4. `dualAP_local_bogolyubov_rel`: applying `inner_product_indSet_general_local_bogolyubov_rel` directly
   to `dualAP (j + 1) V₁ F`.
-/

/-- If `S_deep ⊆ S`, `S_deep ⊆ bohrSet Γ ρ_deep`, `V.Nonempty`, `V ⊆ bohrSet Γ ρ_V`, and
`ρ_deep + ρ_V ≤ ρ₀`, then `(S_deep.dens : ℝ) ≤ 𝔼 x : G, nConv (muSet V) (indSet S) x * indSet (bohrSet Γ ρ₀) x`. -/
lemma dens_le_expect_nConv_muSet_indSet_mul_bohrSet
    (Γ : Finset (AddChar G ℂ)) {ρ_deep ρ_V ρ₀ : ℝ} (h_rad : ρ_deep + ρ_V ≤ ρ₀)
    {S_deep S V : Finset G} (hV : V.Nonempty)
    (hS_sub : S_deep ⊆ S) (hS_bohr : S_deep ⊆ bohrSet Γ ρ_deep) (hV_bohr : V ⊆ bohrSet Γ ρ_V) :
    (S_deep.dens : ℝ) ≤ 𝔼 x : G, nConv (muSet V) (indSet S) x * indSet (bohrSet Γ ρ₀) x := by
  have : Nonempty G := ⟨hV.choose⟩
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by positivity
  have h_rad0 : ρ_deep + (ρ_V + 0) ≤ ρ₀ := by linarith
  have h_sum := card_le_sum_bohrSet_nConv_muSet_indSet Γ h_rad0 hV hS_sub hS_bohr hV_bohr
    (zero_mem_bohrSet Γ le_rfl)
  simp only [add_zero] at h_sum
  have h_sum_univ :
      (∑ x : G, nConv (muSet V) (indSet S) x * indSet (bohrSet Γ ρ₀) x) =
        ∑ x ∈ bohrSet Γ ρ₀, nConv (muSet V) (indSet S) x := by
    simp only [indSet, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const_zero,
      add_zero]
  rw [coe_dens_eq, Fintype.expect_eq_sum_div_card, h_sum_univ]
  exact div_le_div_of_nonneg_right h_sum hG_pos.le

/-- **Density-Normalized Inductive Peeling Step for `k`-APs (`lambdaAP_bohrSet_peeling_step_dens_ge`):**
Combines `lambdaAP_bohrSet_peeling_step` with `dens_le_expect_nConv_muSet_indSet_mul_bohrSet` so that
`M * lambdaAP j V₁ (fun r ↦ F (r + 1)) - (M * (bohrSet Γ ρ₀).dens - S_deep.dens)` is bounded above by
`lambdaAP (j + 1) V₁ (Function.update F 0 (indSet S))` plus the Local Bogolyubov inner product against
`dualAP (j + 1) V₁ F`. -/
theorem lambdaAP_bohrSet_peeling_step_dens_ge
    {j : ℕ} (hj : 1 ≤ j) (Γ Γ₀ : Finset (AddChar G ℂ)) {ρ_deep ρ_V ρ₀ ρ₁ δ₀ M : ℝ}
    (hδ₀ : 0 ≤ δ₀) (h_rad : ρ_deep + ρ_V ≤ ρ₀)
    {A₁ V₁ S_deep S : Finset G} (hA₁ : A₁ ⊆ bohrSet Γ (ρ₀ - ρ₁)) (hV₁ : V₁ ⊆ bohrSet Γ ρ₁)
    (hS_sub : S_deep ⊆ S) (hS_bohr : S_deep ⊆ bohrSet Γ ρ_deep)
    (hV₀_bohr : bohrSet Γ₀ δ₀ ⊆ bohrSet Γ ρ_V)
    (F : ℕ → G → ℝ) (hF0 : F 0 = nConv (muSet (bohrSet Γ₀ δ₀)) (indSet S))
    (hF1 : F 1 = indSet A₁)
    (hF_nonneg : ∀ r ∈ Finset.Ico 1 (j + 1), ∀ z : G, 0 ≤ F r z)
    (hF_le_one : ∀ r ∈ Finset.Ico 1 (j + 1), ∀ z : G, F r z ≤ 1)
    (hF0_le : ∀ x : G, F 0 x ≤ M) :
    M * lambdaAP j V₁ (fun r ↦ F (r + 1)) -
        (M * ((bohrSet Γ ρ₀).dens : ℝ) - (S_deep.dens : ℝ)) ≤
      lambdaAP (j + 1) V₁ (Function.update F 0 (indSet S)) +
        𝔼 x : G, indSet S x *
          (nConv (muSet (bohrSet Γ₀ δ₀)) (dualAP (j + 1) V₁ F) x - dualAP (j + 1) V₁ F x) := by
  have hV₀_ne : (bohrSet Γ₀ δ₀).Nonempty := bohrSet_nonempty Γ₀ hδ₀
  have : Nonempty G := ⟨hV₀_ne.choose⟩
  have h_peel := lambdaAP_bohrSet_peeling_step hj Γ Γ₀ hA₁ hV₁ F hF0 hF1 hF_nonneg hF_le_one hF0_le
  have h_dens_B : (𝔼 x : G, indSet (bohrSet Γ ρ₀) x) = ((bohrSet Γ ρ₀).dens : ℝ) := by
    rw [coe_dens_eq]
    simp [indSet, Fintype.expect_eq_sum_div_card]
  have h_deep := dens_le_expect_nConv_muSet_indSet_mul_bohrSet Γ h_rad hV₀_ne hS_sub hS_bohr hV₀_bohr
  rw [← hF0] at h_deep
  rw [h_dens_B] at h_peel
  linarith

/-- Second-moment (`L^2`) bound on `dualAP (j + 1) V₁ F`: under the support hypotheses of
`dualAP_le_indSet_bohrSet`, `(𝔼 x : G, (dualAP (j + 1) V₁ F x) ^ 2) ≤ ((bohrSet Γ ρ₀).dens : ℝ)`. -/
lemma expect_dualAP_sq_le
    {j : ℕ} (hj : 1 ≤ j) (Γ : Finset (AddChar G ℂ)) {ρ₀ ρ₁ : ℝ}
    {A₁ V₁ : Finset G} (hA₁ : A₁ ⊆ bohrSet Γ (ρ₀ - ρ₁)) (hV₁ : V₁ ⊆ bohrSet Γ ρ₁)
    (F : ℕ → G → ℝ) (hF1 : F 1 = indSet A₁)
    (hF_nonneg : ∀ r ∈ Finset.Ico 1 (j + 1), ∀ z : G, 0 ≤ F r z)
    (hF_le_one : ∀ r ∈ Finset.Ico 1 (j + 1), ∀ z : G, F r z ≤ 1) :
    (𝔼 x : G, (dualAP (j + 1) V₁ F x) ^ 2) ≤ ((bohrSet Γ ρ₀).dens : ℝ) := by
  calc
    (𝔼 x : G, (dualAP (j + 1) V₁ F x) ^ 2)
      ≤ 𝔼 x : G, (indSet (bohrSet Γ ρ₀) x) ^ 2 := by
        refine Finset.expect_le_expect fun x _ ↦ ?_
        exact pow_le_pow_left₀ (dualAP_nonneg j V₁ F hF_nonneg x)
          (dualAP_le_indSet_bohrSet hj Γ hA₁ hV₁ F hF1 hF_nonneg hF_le_one x) 2
    _ = 𝔼 x : G, indSet (bohrSet Γ ρ₀) x := by
        refine Finset.expect_congr rfl fun x _ ↦ ?_
        unfold indSet
        split_ifs <;> ring
    _ = ((bohrSet Γ ρ₀).dens : ℝ) := by
        rw [coe_dens_eq]
        simp [indSet, Fintype.expect_eq_sum_div_card]

/-- **Local Bogolyubov Smoothing Bound for `dualAP` (`dualAP_local_bogolyubov_rel`):**
Applies `inner_product_indSet_general_local_bogolyubov_rel` to `dualAP (j + 1) V₁ F` using
`expect_dualAP_sq_le`. -/
theorem dualAP_local_bogolyubov_rel
    {X : Finset G} (hX : X.Nonempty) (Γ Λ : Finset (AddChar G ℂ))
    {ρ_W ρ₀ ρ₁ δ ε s B_err : ℝ} (hδ : 0 ≤ δ) (hδ_le : δ ≤ ρ_W) (hε : 0 ≤ ε)
    (h_reg : ((bohrSet Γ ρ_W).card : ℝ) ≤ (1 + ε / 4) * ((bohrSet Γ (ρ_W - δ)).card : ℝ))
    (hΛ : ∀ ψ ∈ largeSpectrum X (1 / 2),
      ∃ ψ₁ ∈ Finset.addSpan Λ, ∃ φ ∈ largeSpectrum (bohrSet Γ ρ_W) (1 / 2), ψ = ψ₁ + φ)
    (hs_pos : 0 < s) {j : ℕ} (hj : 1 ≤ j)
    {A₁ V₁ S : Finset G} (hA₁ : A₁ ⊆ bohrSet Γ (ρ₀ - ρ₁)) (hV₁ : V₁ ⊆ bohrSet Γ ρ₁)
    (hS_dens : (S.dens : ℝ) ≤ s) (hB₀_dens : ((bohrSet Γ ρ₀).dens : ℝ) ≤ s)
    (F : ℕ → G → ℝ) (hF1 : F 1 = indSet A₁)
    (hF_nonneg : ∀ r ∈ Finset.Ico 1 (j + 1), ∀ z : G, 0 ≤ F r z)
    (hF_le_one : ∀ r ∈ Finset.Ico 1 (j + 1), ∀ z : G, F r z ≤ 1)
    {m : ℕ} (hm : 0 < m) (t : ℕ)
    (hF_shift : ∀ z ∈ X,
      (𝔼 y : G, (dualAP (j + 1) V₁ F (y - z) - dualAP (j + 1) V₁ F y) ^ (2 * m)) ≤ s * B_err) :
    ((1 / s) *
      (𝔼 y : G, indSet S y *
        (nConv (muSet (bohrSet (Γ ∪ Λ) δ)) (dualAP (j + 1) V₁ F) y -
          dualAP (j + 1) V₁ F y))) ^ (2 * m) ≤
      (4 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * B_err) +
        (2 : ℝ) ^ (2 * m) * ((Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t) ^ (2 * m) := by
  have hF_sq : (𝔼 y : G, (dualAP (j + 1) V₁ F y) ^ 2) ≤ s :=
    (expect_dualAP_sq_le hj Γ hA₁ hV₁ F hF1 hF_nonneg hF_le_one).trans hB₀_dens
  exact inner_product_indSet_general_local_bogolyubov_rel hX Γ Λ hδ hδ_le hε h_reg hΛ
    S hs_pos hS_dens hF_sq hm t hF_shift

/-
## 13. Inductive `k`-AP Peeling Dichotomy and Top-Level `k`-AP Diagonal Bound

We combine `lambdaAP_bohrSet_peeling_step_dens_ge`, `dualAP_local_bogolyubov_rel`, and
`exists_bohrSet_subset_of_lt_nConv_muSet_indSet` into:
1. `lambdaAP_indSet_le_of_not_hasGroupAP`: when `¬ HasGroupAP S k` (`1 ≤ k`) and `0 ∈ V₁`,
   `lambdaAP k V₁ (fun _ ↦ indSet S) ≤ (1 / V₁.card) * S.dens`.
2. `bohr_density_increment_or_lambdaAP_peeling_step`: at each peeling level `j`, either `S` achieves
   a density increment `M < (bohrSet (Γ ∪ Λ) δ)⁻¹ * |S'|` on `bohrSet (Γ ∪ Λ) δ`, or the peeling
   discrepancy `Δ_peel` between `M * lambdaAP j V₁` and `lambdaAP (j + 1) V₁` is bounded in `L^{2m}`
   by the Local Bogolyubov error.
-/

/-- If `¬ HasGroupAP S k`, `1 ≤ k`, and `0 ∈ V₁`, then `lambdaAP k V₁ (fun _ ↦ indSet S)` receives
contributions only from `d = 0` and is at most `(1 / V₁.card) * S.dens`. -/
theorem lambdaAP_indSet_le_of_not_hasGroupAP
    {k : ℕ} (hk : 1 ≤ k) {S V₁ : Finset G} (h0V₁ : (0 : G) ∈ V₁) (hno : ¬ HasGroupAP S k) :
    lambdaAP k V₁ (fun _ ↦ indSet S) ≤ (1 / (V₁.card : ℝ)) * (S.dens : ℝ) := by
  have h_slot0 := lambdaAP_slot0_indSet_le_of_not_hasGroupAP hk Finset.univ h0V₁ hno
  have h_eq :
      (fun r z ↦ if r = 0 then indSet (Finset.univ : Finset G) z * indSet S z else indSet S z) =
        fun _ : ℕ ↦ indSet S := by
    ext r z
    by_cases hr : r = 0 <;> simp [hr, indSet]
  rwa [h_eq] at h_slot0

/-- **Inductive `k`-AP Peeling Dichotomy (`bohr_density_increment_or_lambdaAP_peeling_step`):**
At level `j ≥ 1`, either `S` has a `k`-AP-free centered subset `S' ⊆ bohrSet (Γ ∪ Λ) δ` with relative
density strictly exceeding `M`, or the peeling gap `Δ_peel` between `M * lambdaAP j V₁ (fun r ↦ F (r + 1))`
and `lambdaAP (j + 1) V₁ (Function.update F 0 (indSet S))` satisfies the `L^{2m}` Local Bogolyubov
bound. -/
theorem bohr_density_increment_or_lambdaAP_peeling_step
    {X : Finset G} (hX : X.Nonempty) (Γ Λ : Finset (AddChar G ℂ))
    {ρ_deep ρ_W ρ₀ ρ₁ δ ε M s B_err : ℝ}
    (hδ : 0 ≤ δ) (hδ_le : δ ≤ ρ_W) (hε : 0 ≤ ε) (h_rad : ρ_deep + ρ_W ≤ ρ₀)
    (h_reg : ((bohrSet Γ ρ_W).card : ℝ) ≤ (1 + ε / 4) * ((bohrSet Γ (ρ_W - δ)).card : ℝ))
    (hΛ : ∀ ψ ∈ largeSpectrum X (1 / 2),
      ∃ ψ₁ ∈ Finset.addSpan Λ, ∃ φ ∈ largeSpectrum (bohrSet Γ ρ_W) (1 / 2), ψ = ψ₁ + φ)
    (hs_pos : 0 < s) {j k : ℕ} (hj : 1 ≤ j)
    {A₁ V₁ S_deep S : Finset G} (hA₁ : A₁ ⊆ bohrSet Γ (ρ₀ - ρ₁)) (hV₁ : V₁ ⊆ bohrSet Γ ρ₁)
    (hS_sub : S_deep ⊆ S) (hS_bohr : S_deep ⊆ bohrSet Γ ρ_deep) (hno : ¬ HasGroupAP S k)
    (hS_dens : (S.dens : ℝ) ≤ s) (hB₀_dens : ((bohrSet Γ ρ₀).dens : ℝ) ≤ s)
    (F : ℕ → G → ℝ) (hF0 : F 0 = nConv (muSet (bohrSet (Γ ∪ Λ) δ)) (indSet S))
    (hF1 : F 1 = indSet A₁)
    (hF_nonneg : ∀ r ∈ Finset.Ico 1 (j + 1), ∀ z : G, 0 ≤ F r z)
    (hF_le_one : ∀ r ∈ Finset.Ico 1 (j + 1), ∀ z : G, F r z ≤ 1)
    {m : ℕ} (hm : 0 < m) (t : ℕ)
    (hF_shift : ∀ z ∈ X,
      (𝔼 y : G, (dualAP (j + 1) V₁ F (y - z) - dualAP (j + 1) V₁ F y) ^ (2 * m)) ≤ s * B_err) :
    (∃ S' : Finset G,
      S' ⊆ bohrSet (Γ ∪ Λ) δ ∧
      ¬ HasGroupAP S' k ∧
      M * ((bohrSet (Γ ∪ Λ) δ).card : ℝ) < (S'.card : ℝ) ∧
      M * ((bohrSet (Γ ∪ Λ) δ).dens : ℝ) < (S'.dens : ℝ)) ∨
    (let Δ_peel :=
      M * lambdaAP j V₁ (fun r ↦ F (r + 1)) -
        (M * ((bohrSet Γ ρ₀).dens : ℝ) - (S_deep.dens : ℝ)) -
        lambdaAP (j + 1) V₁ (Function.update F 0 (indSet S))
    Δ_peel ≤ 0 ∨
      ((1 / s) * Δ_peel) ^ (2 * m) ≤
        (4 : ℝ) ^ (2 * m) * (2 * (t : ℝ) ^ (2 * m) * B_err) +
          (2 : ℝ) ^ (2 * m) * ((Λ.card : ℝ) * δ + ε + 2 / (2 : ℝ) ^ t) ^ (2 * m)) := by
  by_cases h_inc : ∃ x : G, M < nConv (muSet (bohrSet (Γ ∪ Λ) δ)) (indSet S) x
  · left
    rcases h_inc with ⟨z, hz⟩
    exact exists_bohrSet_subset_of_lt_nConv_muSet_indSet (bohrSet_nonempty (Γ ∪ Λ) hδ) hno hz
  · right
    push Not at h_inc
    have hF0_le : ∀ x : G, F 0 x ≤ M := by
      intro x
      rw [hF0]
      exact h_inc x
    have hV₀_bohr : bohrSet (Γ ∪ Λ) δ ⊆ bohrSet Γ ρ_W :=
      (bohrSet_anti_left Finset.subset_union_left δ).trans (bohrSet_mono Γ hδ_le)
    have h_peel := lambdaAP_bohrSet_peeling_step_dens_ge hj Γ (Γ ∪ Λ) hδ h_rad hA₁ hV₁
      hS_sub hS_bohr hV₀_bohr F hF0 hF1 hF_nonneg hF_le_one hF0_le
    let Δ_peel :=
      M * lambdaAP j V₁ (fun r ↦ F (r + 1)) -
        (M * ((bohrSet Γ ρ₀).dens : ℝ) - (S_deep.dens : ℝ)) -
        lambdaAP (j + 1) V₁ (Function.update F 0 (indSet S))
    by_cases hΔ_le : Δ_peel ≤ 0
    · exact Or.inl hΔ_le
    · right
      push Not at hΔ_le
      have h_le_inner :
          Δ_peel ≤
            𝔼 x : G, indSet S x *
              (nConv (muSet (bohrSet (Γ ∪ Λ) δ)) (dualAP (j + 1) V₁ F) x -
                dualAP (j + 1) V₁ F x) := by
        dsimp [Δ_peel]
        linarith
      have h_bog := dualAP_local_bogolyubov_rel hX Γ Λ hδ hδ_le hε h_reg hΛ hs_pos hj
        hA₁ hV₁ hS_dens hB₀_dens F hF1 hF_nonneg hF_le_one hm t hF_shift
      have h_mul := mul_le_mul_of_nonneg_left h_le_inner (by positivity : (0 : ℝ) ≤ 1 / s)
      have h_pow := pow_le_pow_left₀ (by positivity) h_mul (2 * m)
      exact h_pow.trans h_bog

/-
## 14. Base Case `j = 1` (`2`-APs) of Inductive Peeling

At the base level `j = 1` of the inductive peeling hierarchy:
1. `lambdaAP_one_eq_expect`: `lambdaAP 1 V₁ F = 𝔼 x : G, F 0 x` whenever `V₁.Nonempty`.
2. `lambdaAP_one_indSet_eq_dens`: when `F 1 = indSet A₁` and `V₁.Nonempty`,
   `lambdaAP 1 V₁ (fun r ↦ F (r + 1)) = (A₁.dens : ℝ)`.
3. `dualAP_two_eq`: `dualAP 2 V₁ F x = 𝔼 d ∈ V₁, F 1 (x + d)`.
4. `lambdaAP_two_bohrSet_peeling_step_dens_ge`: specializes `lambdaAP_bohrSet_peeling_step_dens_ge`
   to `j = 1`, giving the explicit `2`-AP lower bound
   `M * A₁.dens - (M * (bohrSet Γ ρ₀).dens - S_deep.dens)`.
-/

omit [DecidableEq G] in
/-- For any nonempty step set `V₁`, `lambdaAP 1 V₁ F = 𝔼 x : G, F 0 x`. -/
lemma lambdaAP_one_eq_expect {V₁ : Finset G} (hV₁ : V₁.Nonempty) (F : ℕ → G → ℝ) :
    lambdaAP 1 V₁ F = 𝔼 x : G, F 0 x := by
  unfold lambdaAP
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  simp [Finset.expect_const hV₁]

/-- When `F 1 = indSet A₁` and `V₁.Nonempty`, `lambdaAP 1 V₁ (fun r ↦ F (r + 1)) = (A₁.dens : ℝ)`. -/
lemma lambdaAP_one_indSet_eq_dens {V₁ A₁ : Finset G} (hV₁ : V₁.Nonempty)
    (F : ℕ → G → ℝ) (hF1 : F 1 = indSet A₁) :
    lambdaAP 1 V₁ (fun r ↦ F (r + 1)) = (A₁.dens : ℝ) := by
  have : Nonempty G := ⟨hV₁.choose⟩
  rw [lambdaAP_one_eq_expect hV₁, zero_add, hF1, coe_dens_eq]
  simp [indSet, Fintype.expect_eq_sum_div_card]

omit [Fintype G] [DecidableEq G] in
/-- At `j = 1`, `dualAP 2 V₁ F x = 𝔼 d ∈ V₁, F 1 (x + d)`. -/
lemma dualAP_two_eq (V₁ : Finset G) (F : ℕ → G → ℝ) (x : G) :
    dualAP 2 V₁ F x = 𝔼 d ∈ V₁, F 1 (x + d) := by
  unfold dualAP
  have h_ico : Finset.Ico 1 2 = {1} := by
    ext r
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  rw [h_ico]
  refine Finset.expect_congr rfl fun d _ ↦ ?_
  rw [Finset.prod_singleton, one_nsmul]

/-- **Base-Case `2`-AP Peeling Inequality (`lambdaAP_two_bohrSet_peeling_step_dens_ge`):**
Specializing `lambdaAP_bohrSet_peeling_step_dens_ge` to `j = 1` replaces `lambdaAP 1 V₁ (fun r ↦ F (r + 1))`
with `(A₁.dens : ℝ)` via `lambdaAP_one_indSet_eq_dens`. -/
theorem lambdaAP_two_bohrSet_peeling_step_dens_ge
    (Γ Γ₀ : Finset (AddChar G ℂ)) {ρ_deep ρ_V ρ₀ ρ₁ δ₀ M : ℝ}
    (hρ₁ : 0 ≤ ρ₁) (hδ₀ : 0 ≤ δ₀) (h_rad : ρ_deep + ρ_V ≤ ρ₀)
    {A₁ S_deep S : Finset G} (hA₁ : A₁ ⊆ bohrSet Γ (ρ₀ - ρ₁))
    (hS_sub : S_deep ⊆ S) (hS_bohr : S_deep ⊆ bohrSet Γ ρ_deep)
    (hV₀_bohr : bohrSet Γ₀ δ₀ ⊆ bohrSet Γ ρ_V)
    (F : ℕ → G → ℝ) (hF0 : F 0 = nConv (muSet (bohrSet Γ₀ δ₀)) (indSet S))
    (hF1 : F 1 = indSet A₁) (hF0_le : ∀ x : G, F 0 x ≤ M) :
    let V₁ := bohrSet Γ ρ₁
    M * (A₁.dens : ℝ) - (M * ((bohrSet Γ ρ₀).dens : ℝ) - (S_deep.dens : ℝ)) ≤
      lambdaAP 2 V₁ (Function.update F 0 (indSet S)) +
        𝔼 x : G, indSet S x *
          (nConv (muSet (bohrSet Γ₀ δ₀)) (dualAP 2 V₁ F) x - dualAP 2 V₁ F x) := by
  intro V₁
  have hV₁_ne : V₁.Nonempty := bohrSet_nonempty Γ hρ₁
  have hF_nonneg : ∀ r ∈ Finset.Ico 1 2, ∀ z : G, 0 ≤ F r z := by
    intro r hr z
    have hr1 : r = 1 := by
      have := Finset.mem_Ico.mp hr
      omega
    rw [hr1, hF1]
    exact indSet_nonneg A₁ z
  have hF_le_one : ∀ r ∈ Finset.Ico 1 2, ∀ z : G, F r z ≤ 1 := by
    intro r hr z
    have hr1 : r = 1 := by
      have := Finset.mem_Ico.mp hr
      omega
    rw [hr1, hF1]
    exact indSet_le_one A₁ z
  have h_step := lambdaAP_bohrSet_peeling_step_dens_ge (le_refl 1) Γ Γ₀ hδ₀ h_rad hA₁
    (Finset.Subset.refl V₁) hS_sub hS_bohr hV₀_bohr F hF0 hF1 hF_nonneg hF_le_one hF0_le
  rw [lambdaAP_one_indSet_eq_dens hV₁_ne F hF1] at h_step
  exact h_step

/-
## 15. Regularity-Only Control of `2`-AP Peeling (`lambdaAP_two_indSet_ge`)

Because `bohrSet Γ ρ₁` is symmetric (`neg_mem_bohrSet`), `dualAP 2 (bohrSet Γ ρ₁) F` equals the
convolution `nConv (muSet (bohrSet Γ ρ₁)) (F 1)`. Consequently, when `bohrSet Γ ρ₁` is regular at
shift scale `δ₀ ≤ ρ₁`, the `j = 1` peeling error is bounded by `(ε₁ / 2) * S.dens` directly from
`abs_nConv_muSet_bohrSet_sub_le` without requiring any spectral set `Λ`.
-/

/-- By symmetry of `bohrSet Γ ρ₁`, `dualAP 2 (bohrSet Γ ρ₁) F x = nConv (muSet (bohrSet Γ ρ₁)) (F 1) x`. -/
lemma dualAP_two_bohrSet_eq_nConv_muSet (Γ : Finset (AddChar G ℂ)) (ρ₁ : ℝ)
    (F : ℕ → G → ℝ) (x : G) :
    dualAP 2 (bohrSet Γ ρ₁) F x = nConv (muSet (bohrSet Γ ρ₁)) (F 1) x := by
  rw [dualAP_two_eq, ← expect_mem_sub_eq_nConv_muSet, Finset.expect_eq_sum_div_card,
    Finset.expect_eq_sum_div_card]
  congr 1
  refine Finset.sum_nbij (fun d : G ↦ -d) (fun _ hd ↦ neg_mem_bohrSet hd)
    (fun _ _ _ _ h ↦ neg_inj.mp h) (fun d hd ↦ ⟨-d, neg_mem_bohrSet hd, neg_neg d⟩)
    (fun d _ ↦ ?_)
  rw [sub_neg_eq_add]

/-- When `bohrSet Γ ρ₁` is regular at shift scale `δ₀ ≤ ρ₁` and `|F 1 u| ≤ 1`, the `j = 1` peeling
inner product is bounded in absolute value by `(ε₁ / 2) * S.dens`. -/
theorem abs_expect_indSet_mul_dualAP_two_sub_le
    (Γ Γ₀ : Finset (AddChar G ℂ)) {ρ₁ δ₀ ε₁ : ℝ}
    (hδ₀ : 0 ≤ δ₀) (hδ₀_le : δ₀ ≤ ρ₁) (hΓ_sub : Γ ⊆ Γ₀)
    (h_reg_V₁ : ((bohrSet Γ ρ₁).card : ℝ) ≤ (1 + ε₁ / 4) * ((bohrSet Γ (ρ₁ - δ₀)).card : ℝ))
    (S : Finset G) (F : ℕ → G → ℝ) (hF1_abs : ∀ u : G, |F 1 u| ≤ 1) :
    |𝔼 x : G, indSet S x *
        (nConv (muSet (bohrSet Γ₀ δ₀)) (dualAP 2 (bohrSet Γ ρ₁) F) x -
          dualAP 2 (bohrSet Γ ρ₁) F x)| ≤
      (ε₁ / 2) * (S.dens : ℝ) := by
  have hV₀_ne : (bohrSet Γ₀ δ₀).Nonempty := bohrSet_nonempty Γ₀ hδ₀
  have : Nonempty G := ⟨hV₀_ne.choose⟩
  have h_eq : dualAP 2 (bohrSet Γ ρ₁) F = nConv (muSet (bohrSet Γ ρ₁)) (F 1) := by
    ext x
    exact dualAP_two_bohrSet_eq_nConv_muSet Γ ρ₁ F x
  rw [h_eq]
  refine abs_expect_indSet_mul_nConv_muSet_sub_le hV₀_ne S _ fun z hz x ↦ ?_
  have hz_Γ : z ∈ bohrSet Γ δ₀ := bohrSet_anti_left hΓ_sub δ₀ hz
  have h_lip := abs_nConv_muSet_bohrSet_sub_le Γ hδ₀ hδ₀_le zero_le_one h_reg_V₁ (F 1) hF1_abs hz_Γ x
  simpa using h_lip

/-- **Explicit Pure-Indicator `2`-AP Lower Bound on Regular Bohr Sets (`lambdaAP_two_indSet_ge`):**
Combines `lambdaAP_two_bohrSet_peeling_step_dens_ge` and `abs_expect_indSet_mul_dualAP_two_sub_le`
to lower-bound the pure-indicator `2`-AP functional `lambdaAP 2 (bohrSet Γ ρ₁)` in terms of
`A₁.dens`, `S_deep.dens`, `(bohrSet Γ ρ₀).dens`, and the regularity error `(ε₁ / 2) * S.dens`. -/
theorem lambdaAP_two_indSet_ge
    (Γ Γ₀ : Finset (AddChar G ℂ)) {ρ_deep ρ_V ρ₀ ρ₁ δ₀ ε₁ M : ℝ}
    (hρ₁ : 0 ≤ ρ₁) (hδ₀ : 0 ≤ δ₀) (hδ₀_le : δ₀ ≤ ρ₁)
    (h_rad : ρ_deep + ρ_V ≤ ρ₀) (hΓ_sub : Γ ⊆ Γ₀)
    (h_reg_V₁ : ((bohrSet Γ ρ₁).card : ℝ) ≤ (1 + ε₁ / 4) * ((bohrSet Γ (ρ₁ - δ₀)).card : ℝ))
    {A₁ S_deep S : Finset G} (hA₁ : A₁ ⊆ bohrSet Γ (ρ₀ - ρ₁))
    (hS_sub : S_deep ⊆ S) (hS_bohr : S_deep ⊆ bohrSet Γ ρ_deep)
    (hV₀_bohr : bohrSet Γ₀ δ₀ ⊆ bohrSet Γ ρ_V)
    (F : ℕ → G → ℝ) (hF0 : F 0 = nConv (muSet (bohrSet Γ₀ δ₀)) (indSet S))
    (hF1 : F 1 = indSet A₁) (hF0_le : ∀ x : G, F 0 x ≤ M) :
    M * (A₁.dens : ℝ) - (M * ((bohrSet Γ ρ₀).dens : ℝ) - (S_deep.dens : ℝ)) -
        (ε₁ / 2) * (S.dens : ℝ) ≤
      lambdaAP 2 (bohrSet Γ ρ₁) (Function.update F 0 (indSet S)) := by
  have h_peel := lambdaAP_two_bohrSet_peeling_step_dens_ge Γ Γ₀ hρ₁ hδ₀ h_rad hA₁
    hS_sub hS_bohr hV₀_bohr F hF0 hF1 hF0_le
  have hF1_abs : ∀ u : G, |F 1 u| ≤ 1 := by
    intro u
    rw [hF1, abs_of_nonneg (indSet_nonneg A₁ u)]
    exact indSet_le_one A₁ u
  have h_err := (le_abs_self _).trans
    (abs_expect_indSet_mul_dualAP_two_sub_le Γ Γ₀ hδ₀ hδ₀_le hΓ_sub h_reg_V₁ S F hF1_abs)
  dsimp at h_peel
  linarith

/-- **Base-Case `2`-AP Bohr Density Increment or Pure-Indicator Positivity Dichotomy
(`bohr_density_increment_or_lambdaAP_two_indSet_ge`):**
Either `S` achieves a centered `k`-AP-free density increment `M < (bohrSet Γ₀ δ₀)⁻¹ * |S'|` on
`bohrSet Γ₀ δ₀`, or the pure-indicator `2`-AP functional `lambdaAP 2 (bohrSet Γ ρ₁)` is at least
`M * A₁.dens - (M * (bohrSet Γ ρ₀).dens - S_deep.dens) - (ε₁ / 2) * S.dens`. -/
theorem bohr_density_increment_or_lambdaAP_two_indSet_ge
    (Γ Γ₀ : Finset (AddChar G ℂ)) {ρ_deep ρ_V ρ₀ ρ₁ δ₀ ε₁ M : ℝ}
    (hρ₁ : 0 ≤ ρ₁) (hδ₀ : 0 ≤ δ₀) (hδ₀_le : δ₀ ≤ ρ₁)
    (h_rad : ρ_deep + ρ_V ≤ ρ₀) (hΓ_sub : Γ ⊆ Γ₀)
    (h_reg_V₁ : ((bohrSet Γ ρ₁).card : ℝ) ≤ (1 + ε₁ / 4) * ((bohrSet Γ (ρ₁ - δ₀)).card : ℝ))
    {k : ℕ} {A₁ S_deep S : Finset G} (hA₁ : A₁ ⊆ bohrSet Γ (ρ₀ - ρ₁))
    (hS_sub : S_deep ⊆ S) (hS_bohr : S_deep ⊆ bohrSet Γ ρ_deep) (hno : ¬ HasGroupAP S k)
    (hV₀_bohr : bohrSet Γ₀ δ₀ ⊆ bohrSet Γ ρ_V) :
    (∃ S' : Finset G,
      S' ⊆ bohrSet Γ₀ δ₀ ∧
      ¬ HasGroupAP S' k ∧
      M * ((bohrSet Γ₀ δ₀).card : ℝ) < (S'.card : ℝ) ∧
      M * ((bohrSet Γ₀ δ₀).dens : ℝ) < (S'.dens : ℝ)) ∨
    M * (A₁.dens : ℝ) - (M * ((bohrSet Γ ρ₀).dens : ℝ) - (S_deep.dens : ℝ)) -
        (ε₁ / 2) * (S.dens : ℝ) ≤
      lambdaAP 2 (bohrSet Γ ρ₁) (fun r ↦ if r = 0 then indSet S else indSet A₁) := by
  by_cases h_inc : ∃ x : G, M < nConv (muSet (bohrSet Γ₀ δ₀)) (indSet S) x
  · left
    rcases h_inc with ⟨z, hz⟩
    exact exists_bohrSet_subset_of_lt_nConv_muSet_indSet (bohrSet_nonempty Γ₀ hδ₀) hno hz
  · right
    push Not at h_inc
    let F : ℕ → G → ℝ := fun r ↦
      if r = 0 then nConv (muSet (bohrSet Γ₀ δ₀)) (indSet S) else indSet A₁
    have hF0 : F 0 = nConv (muSet (bohrSet Γ₀ δ₀)) (indSet S) := rfl
    have hF1 : F 1 = indSet A₁ := rfl
    have h_upd :
        Function.update F 0 (indSet S) = fun r ↦ if r = 0 then indSet S else indSet A₁ := by
      ext r x
      by_cases hr : r = 0 <;> simp [F, hr]
    have h_ge := lambdaAP_two_indSet_ge Γ Γ₀ hρ₁ hδ₀ hδ₀_le h_rad hΓ_sub h_reg_V₁
      hA₁ hS_sub hS_bohr hV₀_bohr F hF0 hF1 h_inc
    rwa [h_upd] at h_ge

end Erdos3
