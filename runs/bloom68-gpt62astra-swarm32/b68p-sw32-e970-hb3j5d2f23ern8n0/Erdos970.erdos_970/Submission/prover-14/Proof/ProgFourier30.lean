import FormalConjecturesUtil

/-! # Fourier coefficients of a progression modulo a prime

The coefficients use the negative Fourier phase and count terms with multiplicity.
In particular, there is no restriction on the length `N` relative to the modulus.
-/

namespace ProgFourier30

open Finset
open scoped BigOperators Real

variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p

/-- The unnormalized Fourier coefficient of `a, a+t, …, a+(N-1)t`. -/
noncomputable def coeff (N : ℕ) (a t h : F) : ℂ :=
  ∑ i ∈ range N, ZMod.stdAddChar (-(h * (a + (i : F) * t)))

@[simp] theorem coeff_zero (N : ℕ) (a t : F) : coeff N a t 0 = (N : ℂ) := by
  simp [coeff]

/-- Translation contributes only a phase; the remaining factor is a geometric sum. -/
theorem coeff_eq_geom_sum (N : ℕ) (a t h : F) :
    coeff N a t h = ZMod.stdAddChar (-(h * a)) *
      ∑ i ∈ range N, ZMod.stdAddChar (-(h * t)) ^ i := by
  rw [coeff, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul, nsmul_eq_mul]
  congr 1
  ring

private lemma coeff_mul_chord_le_two (N : ℕ) (a t h : F) :
    ‖coeff N a t h‖ * ‖ZMod.stdAddChar (-(h * t)) - 1‖ ≤ 2 := by
  rw [coeff_eq_geom_sum, norm_mul, ZMod.stdAddChar_apply (-(h * a)), Circle.norm_coe,
    one_mul, ← norm_mul, geom_sum_mul]
  calc
    _ ≤ ‖ZMod.stdAddChar (-(h * t)) ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, ZMod.stdAddChar_apply, Circle.norm_coe, one_pow, norm_one]; norm_num

/-- Jordan's sine inequality, applied to the least absolute residue of `k`. -/
private lemma chord_lower (k : F) :
    4 * (k.valMinAbs.natAbs : ℝ) / p ≤ ‖ZMod.stdAddChar k - 1‖ := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  let θ : ℝ := π * (k.valMinAbs / (p : ℝ))
  have hθ : |θ| = π * ((k.valMinAbs.natAbs : ℝ) / p) := by
    simp only [θ, abs_mul, abs_div, abs_of_pos Real.pi_pos, abs_of_pos hp,
      Nat.cast_natAbs, Int.cast_abs]
  have hsmall : (k.valMinAbs.natAbs : ℝ) / p ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hp (by norm_num : (0 : ℝ) < 2), one_mul]
    exact_mod_cast Nat.le_div_two_iff_mul_two_le.mp (ZMod.natAbs_valMinAbs_le k)
  have hangle : |θ| ≤ π / 2 := by
    rw [hθ, div_eq_mul_one_div π 2]; gcongr
  have hs := Real.mul_abs_le_abs_sin hangle
  rw [hθ, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at hs
  have he : ZMod.stdAddChar k = Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) := by
    calc
      ZMod.stdAddChar k = ZMod.stdAddChar (k.valMinAbs : F) := by rw [ZMod.coe_valMinAbs]
      _ = _ := by
        rw [ZMod.stdAddChar_coe]
        congr 1
        dsimp [θ]
        push_cast
        ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, show 2 * θ / 2 = θ by ring,
    Real.norm_eq_abs, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  rw [mul_div_assoc]
  linarith only [hs]

/-- The pointwise geometric-sum bound in terms of the least absolute residue of `h*t`. -/
theorem norm_coeff_le (N : ℕ) (a : F) {t h : F} (ht : t ≠ 0) (hh : h ≠ 0) :
    ‖coeff N a t h‖ ≤ (p : ℝ) / (2 * ((h * t).valMinAbs.natAbs : ℝ)) := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hd : 0 < ((h * t).valMinAbs.natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr (mt ((h * t).valMinAbs_eq_zero).mp (mul_ne_zero hh ht))
  have hc := chord_lower (-(h * t))
  rw [ZMod.natAbs_valMinAbs_neg] at hc
  have hb := (mul_le_mul_of_nonneg_left hc (norm_nonneg (coeff N a t h))).trans
    (coeff_mul_chord_le_two N a t h)
  rw [← mul_div_assoc, div_le_iff₀ hp] at hb
  apply (le_div_iff₀ (mul_pos zero_lt_two hd)).2
  linarith only [hb]

private lemma inv_le_two_residues (k : F) (hk : k ≠ 0) :
    (k.valMinAbs.natAbs : ℝ)⁻¹ ≤ (k.val : ℝ)⁻¹ + ((-k).val : ℝ)⁻¹ := by
  rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.neg_val, if_neg hk]
  rcases le_total k.val (p - k.val) with h | h
  · rw [min_eq_left h]; exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right h]; exact le_add_of_nonneg_left (by positivity)

/-- For a nonzero step the positive representatives `(h*t).val` are distinct. -/
private lemma sum_inv_val_le_harmonic (t : F) (ht : t ≠ 0) :
    ∑ h : {i : F // i ≠ 0}, ((h.1 * t).val : ℝ)⁻¹ ≤ (harmonic p : ℝ) := by
  classical
  let e : {i : F // i ≠ 0} ↪ ℕ :=
    ⟨fun h ↦ (h.1 * t).val, fun _ _ he ↦
      Subtype.ext (mul_right_cancel₀ ht (ZMod.val_injective p he))⟩
  have he : univ.map e ⊆ Icc 1 p := by
    intro n hn
    obtain ⟨h, _, rfl⟩ := mem_map.mp hn
    exact mem_Icc.mpr ⟨ZMod.val_pos.mpr (mul_ne_zero h.2 ht), (h.1 * t).val_lt.le⟩
  calc
    _ = ∑ k ∈ univ.map e, (k : ℝ)⁻¹ := (sum_map univ e fun k ↦ (k : ℝ)⁻¹).symm
    _ ≤ ∑ k ∈ Icc 1 p, (k : ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg he fun _ _ _ ↦ by positivity
    _ = _ := by simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

/-- The nonzero-frequency L¹ bound, uniform in the progression length and starting point. -/
theorem coeff_l1_le (N : ℕ) (a t : F) (ht : t ≠ 0) :
    ∑ h : {i : F // i ≠ 0}, ‖coeff N a t h.1‖ ≤ (p : ℝ) * (1 + Real.log p) := by
  calc
    _ ≤ (p : ℝ) / 2 * ∑ h : {i : F // i ≠ 0},
        (((h.1 * t).val : ℝ)⁻¹ + ((h.1 * (-t)).val : ℝ)⁻¹) := by
      rw [mul_sum]
      refine sum_le_sum fun h _ ↦ ?_
      calc
        _ ≤ _ := norm_coeff_le N a ht h.2
        _ = (p : ℝ) / 2 * ((h.1 * t).valMinAbs.natAbs : ℝ)⁻¹ := by
          rw [div_mul_eq_div_div]
          exact div_eq_mul_inv _ _
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          simpa only [mul_neg] using (inv_le_two_residues (h.1 * t) (mul_ne_zero h.2 ht))
    _ ≤ (p : ℝ) / 2 * ((harmonic p : ℝ) + harmonic p) := by
      rw [sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add (sum_inv_val_le_harmonic t ht)
        (sum_inv_val_le_harmonic (-t) (neg_ne_zero.mpr ht))) (by positivity)
    _ = (p : ℝ) * (harmonic p : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log p) (Nat.cast_nonneg p)

/-- The same estimate with the Fourier normalization `1/p`. -/
theorem coeff_l1_normalized_le (N : ℕ) (a t : F) (ht : t ≠ 0) :
    (∑ h : {i : F // i ≠ 0}, ‖coeff N a t h.1‖) / p ≤ 1 + Real.log p := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos p)), mul_comm (1 + Real.log p)]
  exact coeff_l1_le N a t ht

/-- A weaker version in the `2*p*(1+log p)` form. -/
theorem coeff_l1_bound (N : ℕ) (a t : F) (ht : t ≠ 0) :
    ∑ h : {i : F // i ≠ 0}, ‖coeff N a t h.1‖ ≤ 2 * (p : ℝ) * (1 + Real.log p) := by
  have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).one_le
  exact (coeff_l1_le N a t ht).trans (mul_le_mul_of_nonneg_right (by linarith only [hp])
    (by linarith only [Real.log_nonneg hp]))

end ProgFourier30
