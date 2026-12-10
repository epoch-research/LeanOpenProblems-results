import Submission.FlatTableFourier

/-! Uniform summation of translated flat periodic products against any scalar exponential.
For the short-period application a quadratic (instead of harmonic) remainder in the
period is sufficient. All intervals below may start at a negative integer. -/
namespace Erdos773.FlatSampling
open Finset ComplexConjugate
noncomputable section

private theorem norm_geom_le {z : ℂ} (hz : ‖z‖ = 1) (m : ℕ) :
    ‖∑ i ∈ range m, z ^ i‖ ≤ m := by
  simpa only [norm_pow, hz, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    using norm_sum_le (range m) (fun i ↦ z ^ i)

private theorem norm_pow_sub_one_le {z : ℂ} (hz : ‖z‖ = 1) (j : ℕ) :
    ‖z ^ j - 1‖ ≤ j * ‖z - 1‖ := by
  rw [← geom_sum_mul z j, norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_geom_le hz j) (norm_nonneg _)

/-- Uniform lower bound for the separation of distinct `l`th roots, without a choice
of argument on the circle. -/
private theorem root_separation {l : ℕ} (hpos : 0 < l) {z : ℂ} (hz : ‖z‖ = 1)
    (hroot : z ^ l = 1) (hne : z ≠ 1) : (1 : ℝ)/l ≤ ‖z - 1‖ := by
  have h0 : ∑ i ∈ range l, z^i = 0 := by
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hne)
    rw [geom_sum_mul, hroot, sub_self]
  have hsum : ∑ i ∈ range l, (1-z^i) = (l:ℂ) := by simp [sum_sub_distrib, h0]
  have hl : (0:ℝ) < l := by exact_mod_cast hpos
  have hcalc : (l:ℝ) ≤ l * ((l:ℝ) * ‖z-1‖) := calc
    (l:ℝ) = ‖∑ i ∈ range l, (1-z^i)‖ := by rw [hsum]; simp
    _ ≤ ∑ i ∈ range l, ‖1-z^i‖ := norm_sum_le ..
    _ ≤ ∑ _i ∈ range l, (l:ℝ) * ‖z-1‖ := by
      refine sum_le_sum fun i hi ↦ ?_
      rw [norm_sub_rev]
      exact (norm_pow_sub_one_le hz i).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (le_of_lt (mem_range.mp hi))) (norm_nonneg _))
    _ = _ := by simp [nsmul_eq_mul]
  have h1 : 1 ≤ (l:ℝ)*‖z-1‖ := (le_of_mul_le_mul_left (by simpa using hcalc :
      (l:ℝ)*1 ≤ l*((l:ℝ)*‖z-1‖)) hl)
  exact (div_le_iff₀ hl).mpr (by simpa [mul_comm] using h1)

private theorem char_separation {l : ℕ} [NeZero l] {j k : ZMod l} (hjk : j≠k) :
    1/(l:ℝ) ≤ ‖ZMod.stdAddChar j - ZMod.stdAddChar k‖ := by
  let χ := (ZMod.stdAddChar : AddChar (ZMod l) ℂ)
  have hk : χ k ≠ 0 := by intro h; have H := χ.norm_apply k; simp [h] at H
  have hroot : χ (j-k) ^ l = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one]
  have hne : χ (j-k) ≠ 1 := by
    rw [← χ.map_zero_eq_one, Ne, ZMod.injective_stdAddChar.eq_iff]
    exact sub_ne_zero.mpr hjk
  have H := root_separation (NeZero.pos l) (χ.norm_apply _) hroot hne
  have hdiv : χ (j-k) - 1 = (χ j - χ k)/χ k := by rw [χ.map_sub_eq_div]; field_simp
  rwa [hdiv, norm_div, χ.norm_apply, div_one] at H

/-- Sum over a translated interval differs just by a unit scalar from its initial
nonnegative geometric progression. -/
theorem norm_sum_int {z : ℂ} (hz : ‖z‖ = 1) (a b : ℤ) :
    ‖∑ n ∈ Icc a b, z ^ n‖ = ‖∑ j ∈ range (b+1-a).toNat, z ^ j‖ := by
  have hne : z ≠ 0 := fun h ↦ by simp [h] at hz
  rw [Int.Icc_eq_finset_map, Finset.sum_map]
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply,
    zpow_add₀ hne, zpow_natCast, ← mul_sum, norm_mul, norm_zpow, hz, one_zpow, one_mul]

/-- An elementary shifted Fourier grid bound, uniform in the twist and in both endpoints. -/
theorem shifted_grid_Icc (l : ℕ) [NeZero l] (v : ℂ) (hv : ‖v‖ = 1) (a b : ℤ) :
    ∑ k : ZMod l, ‖∑ x ∈ Icc a b, (v * ZMod.stdAddChar k) ^ x‖ ≤
      ((Icc a b).card : ℝ) + 4 * (l:ℝ)^2 := by
  classical
  let z (k : ZMod l) := v * ZMod.stdAddChar k
  have hz (k) : ‖z k‖ = 1 := by simp only [z, norm_mul, hv, AddChar.norm_apply, mul_one]
  let F (k : ZMod l) := ‖∑ x ∈ Icc a b, (z k)^x‖
  change (∑ k, F k) ≤ _
  obtain ⟨j, _, hj⟩ := (univ : Finset (ZMod l)).exists_min_image
    (fun k ↦ ‖z k-1‖) univ_nonempty
  have hmin (k : ZMod l) : ‖z j-1‖ ≤ ‖z k-1‖ := hj k (mem_univ k)
  have hmax : F j ≤ ((Icc a b).card : ℝ) := by
    dsimp [F]; rw [norm_sum_int (hz j), Int.card_Icc]
    exact norm_geom_le (hz j) _
  have hl : (0:ℝ) < l := by exact_mod_cast NeZero.pos l
  have hrest {k : ZMod l} (hkj : k ≠ j) : F k ≤ 4 * l := by
    have hkj' : 1 / (l:ℝ) ≤ ‖z k - z j‖ := by
      simpa only [z, ← mul_sub, norm_mul, hv, one_mul] using char_separation hkj
    have hsep := hkj'.trans (norm_sub_le_norm_sub_add_norm_sub (z k) 1 (z j))
    rw [norm_sub_rev (1:ℂ)] at hsep
    have hm : 1 ≤ (2*l)*‖z k - 1‖ := by
      have H : (1:ℝ)/l ≤ 2*‖z k - 1‖ := by linarith [hmin k]
      nlinarith [(div_le_iff₀ hl).mp H]
    let m := (b+1-a).toNat
    have hbnd : F k * ‖z k-1‖ ≤ 2 := by
      dsimp [F]; rw [norm_sum_int (hz k), ← norm_mul, geom_sum_mul]
      have hx := norm_sub_le ((z k) ^ m) (1:ℂ)
      norm_num [m, norm_pow, hz] at hx
      exact hx
    have hpot : 0 ≤ F k := norm_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hbnd (show 0 ≤ (2:ℝ)*l by positivity),
      mul_le_mul_of_nonneg_left hm hpot]
  rw [← add_sum_erase (s := univ) F (mem_univ j)]
  apply add_le_add hmax
  calc
    (∑ k ∈ univ.erase j, F k) ≤ ((univ.erase j).card:ℝ) * (4*l) := by
      simpa only [nsmul_eq_mul] using (univ.erase j).sum_le_card_nsmul F (4*l)
        (fun k hk ↦ hrest (mem_erase.mp hk).1)
    _ ≤ (l:ℝ)*(4*l) := by
      gcongr
      exact_mod_cast ((card_le_card (erase_subset j univ)).trans_eq (by simp [ZMod.card]))
    _ = _ := by ring

/-- Interval sum of any periodic trigonometric polynomial with bounded coefficients. -/
theorem flat_sum_Icc {l : ℕ} [NeZero l] (F : ℤ → ℂ) (C : ZMod l → ℂ)
    (hF : ∀ x, F x = ∑ k, C k * (ZMod.stdAddChar k : ℂ)^x) {U : ℝ}
    (hC : ∀ k, ‖C k‖ ≤ U) (v : ℂ) (hv : ‖v‖ = 1) (a b : ℤ) :
    ‖∑ x ∈ Icc a b, v^x * F x‖ ≤ U * (((Icc a b).card:ℝ) + 4 * (l:ℝ)^2) := by
  have hU : 0 ≤ U := (norm_nonneg _).trans (hC 0)
  have hrewrite : (∑ x ∈ Icc a b, v^x * F x) =
      ∑ k, C k * ∑ x ∈ Icc a b, (v * ZMod.stdAddChar k) ^ x := by
    simp_rw [hF, mul_sum, mul_zpow]
    rw [sum_comm]; congr 1; ext k
    apply sum_congr rfl; intro x _; ring
  rw [hrewrite]
  calc
    _ ≤ ∑ k, ‖C k * ∑ x ∈ Icc a b, (v * ZMod.stdAddChar k) ^ x‖ := norm_sum_le ..
    _ ≤ ∑ k : ZMod l, U * ‖∑ x ∈ Icc a b, (v * ZMod.stdAddChar k) ^ x‖ := by
      apply sum_le_sum; intro k _; rw [norm_mul]; gcongr; exact hC k
    _ ≤ _ := by rw [← mul_sum]; gcongr; exact shifted_grid_Icc l v hv a b

open Erdos773.FlatTableFourier

/-- Shifted/conjugated four-table product with a real turn frequency, uniform in
all the shifts, the frequency, and the integer endpoints. -/
theorem fourTable_Icc (s : Fin 4 → ℕ) [(i : Fin 4) → NeZero (s i)]
    (c : (i : Fin 4) → ZMod (s i) → ℂ) (offset : Fin 4 → ℤ) (e : Fin 4 → Bool)
    {τ : ℝ} (hcap : ∀ i k, ‖coeff (c i) k‖ ≤ τ) (ν : ℝ) (a b : ℤ) :
    ‖∑ x ∈ Icc a b, (Real.fourierChar (ν * (x:ℝ)) : ℂ) *
      ∏ i, (if e i then conj (c i ((x + offset i : ℤ) : ZMod (s i)))
        else c i ((x + offset i : ℤ) : ZMod (s i)))‖ ≤
      (((∏ i, s i : ℕ) / (period s : ℝ)) * τ ^ 4) *
        (((Icc a b).card:ℝ) + 4 * (period s : ℝ)^2) := by
  obtain ⟨C,hF,hC⟩ := fourTable_expansion_conj s c offset e hcap
  have hphase (x : ℤ) : (Real.fourierChar (ν * (x:ℝ)) : ℂ) = (Real.fourierChar ν : ℂ)^x := by
    rw [mul_comm ν, ← zsmul_eq_mul, AddChar.map_zsmul_eq_zpow, Circle.coe_zpow]
  simpa only [hphase] using flat_sum_Icc _ C hF hC _ (Circle.norm_coe (Real.fourierChar ν)) a b

end
end Erdos773.FlatSampling
