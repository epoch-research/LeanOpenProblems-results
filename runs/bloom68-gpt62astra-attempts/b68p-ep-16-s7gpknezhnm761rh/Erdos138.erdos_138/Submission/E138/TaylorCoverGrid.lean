import Submission.E138.TaylorCoverApprox

/-! # A coefficient grid predicting all polynomial samples

When all sample times lie in `[0,1]`, each coefficient can be rounded at the
same pitch. The number of words is bounded by the size of the grid, not by
any count of possible rounding errors at individual slots.
-/

namespace E138.TaylorCover
noncomputable section

/-- Half the bin width, shared equally among the `L` coefficients. -/
def pitch (L : ℕ) (Δ : ℝ) : ℝ := Δ / (2 * L)

/-- The trace is a deterministic function of a single tuple of integer codes. -/
def polyWords {k : ℕ} (L R : ℕ) (τ : Fin k → ℝ) (Δ : ℝ) : Finset (Fin k → ℤ) :=
  (Fintype.piFinset (fun _ : Fin L => Finset.Icc (-(R:ℤ)) (R:ℤ))).image
    fun z i => ⌊eval (fun r => (z r : ℝ) * pitch L Δ) (τ i) / Δ⌋

theorem card_polyWords {k : ℕ} (L R : ℕ) (τ : Fin k → ℝ) (Δ : ℝ) :
    (polyWords L R τ Δ).card ≤ (2*R+1)^L := by
  apply Finset.card_image_le.trans
  rw [Fintype.card_piFinset]
  have h : ((R:ℤ)+1 - -(R:ℤ)).toNat = 2*R+1 := by omega
  simp only [Int.card_Icc, h, Finset.prod_const, Finset.card_univ, Fintype.card_fin, le_refl]

private theorem round_coeff {R : ℕ} {δ a : ℝ} (hδ : 0 < δ) (ha : |a| ≤ (R:ℝ)*δ) :
    ⌊a / δ⌋ ∈ Finset.Icc (-(R:ℤ)) (R:ℤ) ∧ |a - (⌊a / δ⌋ : ℝ)*δ| ≤ δ := by
  obtain ⟨hl, hu⟩ := abs_le.mp ha
  have hl' : -(R : ℝ) ≤ a/δ := (le_div_iff₀ hδ).2 (by simpa only [neg_mul] using hl)
  have hu' : (⌊a/δ⌋ : ℝ) ≤ R := (Int.floor_le _).trans ((div_le_iff₀ hδ).2 hu)
  refine ⟨Finset.mem_Icc.mpr ⟨Int.le_floor.mpr (by simpa using hl'), by exact_mod_cast hu'⟩, ?_⟩
  have h₁ := (le_div_iff₀ hδ).1 (Int.floor_le (a / δ))
  have h₂ := (div_lt_iff₀ hδ).1 (Int.lt_floor_add_one (a / δ))
  rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
  linarith only [h₂]

private theorem eval_close {L : ℕ} {a b : Fin L → ℝ} {t δ : ℝ} (ht : t ∈ Set.Icc 0 1)
    (h : ∀ r, |a r - b r| ≤ δ) : |eval a t - eval b t| ≤ (L:ℝ)*δ := by
  unfold eval
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ r : Fin L, |a r*t^r.val - b r*t^r.val| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin L, δ := by
      apply Finset.sum_le_sum; intro r _
      rw [← sub_mul, abs_mul, abs_of_nonneg (pow_nonneg ht.1 _)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht.1 ht.2)).trans (h r)
    _ = _ := by simp [nsmul_eq_mul]

/-- No wall convention besides `Int.floor` is required, even at equality. -/
theorem floor_close {Δ x y : ℝ} (hΔ : 0 < Δ) (h : |x-y| ≤ Δ) :
    |⌊x/Δ⌋ - ⌊y/Δ⌋| ≤ 1 := by
  have hd : |x/Δ-y/Δ| ≤ 1 := by rwa [← sub_div, abs_div, abs_of_pos hΔ, div_le_one hΔ]
  obtain ⟨hl, hu⟩ := abs_le.mp hd
  have h₁ := Int.floor_le_floor (show x/Δ ≤ y/Δ+1 by linarith only [hu])
  have h₂ := Int.floor_le_floor (show y/Δ ≤ x/Δ+1 by linarith only [hl])
  rw [Int.floor_add_one] at h₁ h₂
  exact abs_le.mpr ⟨by omega, by omega⟩

/-- A uniformly good polynomial with coefficients in the prescribed box
produces a single predictor, good on every slot, in the shared finite set. -/
theorem polyWords_predict {L R k : ℕ} (hL : 0 < L) {Δ : ℝ} (hΔ : 0 < Δ)
    {τ f : Fin k → ℝ} (hτ : ∀ i, τ i ∈ Set.Icc 0 1) {a : Fin L → ℝ}
    (ha : ∀ r, |a r| ≤ (R:ℝ) * pitch L Δ)
    (herr : ∀ i, |f i - eval a (τ i)| ≤ Δ/2) :
    ∃ p ∈ polyWords L R τ Δ, ∀ i, |⌊f i / Δ⌋ - p i| ≤ 1 := by
  have hLc : (0:ℝ) < L := by exact_mod_cast hL
  have hδ : 0 < pitch L Δ := by unfold pitch; positivity
  let z (r : Fin L) : ℤ := ⌊a r / pitch L Δ⌋
  let b (r : Fin L) : ℝ := (z r : ℝ) * pitch L Δ
  have H (r : Fin L) := round_coeff hδ (ha r)
  refine ⟨fun i => ⌊eval b (τ i) / Δ⌋, Finset.mem_image.mpr
    ⟨z, Fintype.mem_piFinset.mpr (fun r => (H r).1), rfl⟩, fun i => floor_close hΔ ?_⟩
  calc
    _ ≤ |f i - eval a (τ i)| + |eval a (τ i) - eval b (τ i)| := abs_sub_le ..
    _ ≤ Δ/2 + (L:ℝ)*pitch L Δ := add_le_add (herr i) (eval_close (hτ i) (fun r => (H r).2))
    _ = Δ := by unfold pitch; field_simp; ring

end
end E138.TaylorCover
