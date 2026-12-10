import FormalConjecturesUtil

/-! # Uniform Siegel-Walfisz, assembled from the pinned SW modules. -/

-- Work12.CharPeriod
section
/-
# Real Dirichlet coefficients and period bounds

The zero sum of a nonprincipal character on a full block leaves fewer than
`q` terms, whatever the starting point. Products use both characters lifted
to the product modulus; no coprimality between the moduli is required.
-/

namespace Siegel12

open Finset
noncomputable section

variable {q r : ℕ}

/-- Real coefficients of a complex Dirichlet character on natural arguments. -/
def realCoeff (χ : DirichletCharacter ℂ q) (n : ℕ) : ℝ := (χ (n : ZMod q)).re

lemma char_im_zero_of_sq_one {χ : DirichletCharacter ℂ q} (hχ : χ ^ 2 = 1) (a : ZMod q) :
    (χ a).im = 0 := by
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ a with h | h | h <;> simp [h]

lemma ofReal_realCoeff {χ : DirichletCharacter ℂ q} (hχ : χ ^ 2 = 1) (n : ℕ) :
    (realCoeff χ n : ℂ) = χ n :=
  Complex.ext rfl (char_im_zero_of_sq_one hχ _).symm

lemma realCoeff_values {χ : DirichletCharacter ℂ q} (hχ : χ ^ 2 = 1) (n : ℕ) :
    realCoeff χ n = 0 ∨ realCoeff χ n = 1 ∨ realCoeff χ n = -1 := by
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ n with h | h | h <;> simp [realCoeff, h]

@[simp] lemma realCoeff_one (χ : DirichletCharacter ℂ q) : realCoeff χ 1 = 1 := by
  simp [realCoeff]

lemma realCoeff_mul {χ : DirichletCharacter ℂ q} (hχ : χ ^ 2 = 1) (a b : ℕ) :
    realCoeff χ (a * b) = realCoeff χ a * realCoeff χ b := by
  simp [realCoeff, Complex.mul_re, char_im_zero_of_sq_one hχ]

private lemma sum_block [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (a : ℕ) :
    ∑ k ∈ range q, χ ((a + k : ℕ) : ZMod q) = 0 := by
  rw [← Fin.sum_univ_eq_sum_range]
  have hcoe (i : Fin q) : (ZMod.finEquiv q) i = (i.val : ZMod q) := by
    cases q with
    | zero => exact (Fin.elim0 i)
    | succ q => exact (Fin.cast_val_eq_self i).symm
  simp only [Nat.cast_add, ← hcoe]
  exact ((ZMod.finEquiv q).toEquiv.sum_comp (fun i ↦ χ ((a : ZMod q) + i))).trans <|
    (Equiv.sum_comp (Equiv.addLeft (a : ZMod q)) χ).trans (χ.sum_eq_zero_of_ne_one hχ)

lemma realCoeff_periodic (χ : DirichletCharacter ℂ q) : Function.Periodic (realCoeff χ) q := by
  intro n
  simp [realCoeff]

/-- Every complete block, at every starting point, has sum zero. -/
theorem char_sum_period [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (A : ℕ) :
    ∑ n ∈ Ioc A (A + q), χ (n : ZMod q) = 0 := by
  rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range,
    show A + q + 1 - (A + 1) = q by omega]
  exact sum_block hχ (A + 1)

lemma realCoeff_sum_period [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (A : ℕ) :
    ∑ n ∈ Ioc A (A + q), realCoeff χ n = 0 := by
  simpa only [Complex.re_sum, realCoeff, Complex.zero_re] using congrArg Complex.re (char_sum_period hχ A)

/-- Uniform cancellation on any natural interval, including an empty interval. -/
theorem norm_char_sum_Ioc_le [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (A B : ℕ) :
    ‖∑ n ∈ Ioc A B, χ (n : ZMod q)‖ ≤ q := by
  rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range]
  let S := fun N : ℕ ↦ ∑ k ∈ range N, χ ((A + 1 + k : ℕ) : ZMod q)
  have hp : Function.Periodic S q := by
    intro N
    dsimp [S]
    rw [Nat.add_comm N q, sum_range_add, sum_block hχ, zero_add]
    simp [Nat.cast_add]
  change ‖S _‖ ≤ _
  rw [← hp.map_mod_nat]
  calc
    _ ≤ ∑ _k ∈ range ((B + 1 - (A + 1)) % q), (1 : ℝ) :=
      (norm_sum_le ..).trans (sum_le_sum fun _ _ ↦ χ.norm_le_one _)
    _ ≤ q := by simpa using (Nat.mod_lt (B + 1 - (A + 1)) (NeZero.pos q)).le

lemma abs_realCoeff_sum_Ioc_le [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (A B : ℕ) : |∑ n ∈ Ioc A B, realCoeff χ n| ≤ q := by
  simpa [realCoeff, Complex.re_sum] using
    (Complex.abs_re_le_norm _).trans (norm_char_sum_Ioc_le hχ A B)

/-- The product of the two lifts, at `q*r` rather than at the lcm. -/
def productChar (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) :
    DirichletCharacter ℂ (q * r) :=
  χ.changeLevel (q.dvd_mul_right r) * ψ.changeLevel (r.dvd_mul_left q)

lemma productChar_apply (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (n : ℕ) :
    productChar χ ψ n = χ n * ψ n := by
  by_cases hn : n.Coprime (q * r)
  · let u := ZMod.unitOfCoprime n hn
    change productChar χ ψ (u : ZMod (q * r)) = _
    rw [productChar, MulChar.mul_apply, χ.changeLevel_eq_cast_of_dvd, ψ.changeLevel_eq_cast_of_dvd]
    simp [u]
  · have h : ¬ IsUnit (n : ZMod (q * r)) := mt (ZMod.isUnit_iff_coprime ..).1 hn
    rw [(productChar χ ψ).map_nonunit h]
    rw [Nat.coprime_mul_iff_right, not_and_or] at hn
    rcases hn with hq | hr
    · rw [χ.map_nonunit (mt (ZMod.isUnit_iff_coprime ..).1 hq), zero_mul]
    · rw [ψ.map_nonunit (mt (ZMod.isUnit_iff_coprime ..).1 hr), mul_zero]

lemma realCoeff_productChar {χ : DirichletCharacter ℂ q} (hχ : χ ^ 2 = 1)
    (ψ : DirichletCharacter ℂ r) (n : ℕ) :
    realCoeff (productChar χ ψ) n = realCoeff χ n * realCoeff ψ n := by
  simp [realCoeff, productChar_apply, Complex.mul_re, char_im_zero_of_sq_one hχ]

lemma productChar_sq {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1) : productChar χ ψ ^ 2 = 1 := by
  simp [productChar, mul_pow, ← map_pow, hχ, hψ]

/-- Two primitive characters are distinct if there is no equality of levels
along which they are equal. This covers both possible kinds of distinctness. -/
theorem productChar_ne_one_of_distinct [NeZero q] [NeZero r] {χ : DirichletCharacter ℂ q}
    {ψ : DirichletCharacter ℂ r} (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive)
    (hψ₂ : ψ ^ 2 = 1) (hne : ∀ h : q = r, (h ▸ χ) ≠ ψ) : productChar χ ψ ≠ 1 := by
  intro he
  let G := ψ.changeLevel (r.dvd_mul_left q)
  have hG : G * G = 1 := by
    rw [← sq, show G = ψ.changeLevel (r.dvd_mul_left q) from rfl, ← map_pow, hψ₂, map_one]
  have h : χ.changeLevel (q.dvd_mul_right r) = G :=
    (mul_right_cancel (he.trans hG.symm) : _)
  have hqr : q = r := by
    rw [← (hχ : χ.conductor = q), ← (hψ : ψ.conductor = r)]
    simpa only [G, DirichletCharacter.conductor_changeLevel] using
      congrArg DirichletCharacter.conductor h
  subst r
  exact hne rfl (DirichletCharacter.changeLevel_injective _ h)

lemma productChar_ne_one_of_modulus_ne [NeZero q] [NeZero r] {χ : DirichletCharacter ℂ q}
    {ψ : DirichletCharacter ℂ r} (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive)
    (hψ₂ : ψ ^ 2 = 1) (hqr : q ≠ r) : productChar χ ψ ≠ 1 :=
  productChar_ne_one_of_distinct hχ hψ hψ₂ (fun h ↦ (hqr h).elim)

lemma productChar_ne_one [NeZero q] [NeZero r] {χ : DirichletCharacter ℂ q}
    {ψ : DirichletCharacter ℂ r} (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive)
    (hψ₂ : ψ ^ 2 = 1) (hne : ¬ HEq χ ψ) : productChar χ ψ ≠ 1 := by
  apply productChar_ne_one_of_distinct hχ hψ hψ₂
  rintro rfl he
  exact hne (heq_of_eq he)

/-- Cancellation for the pointwise product, valid without `q.Coprime r`. -/
theorem abs_product_sum_Ioc_le [NeZero q] [NeZero r] {χ : DirichletCharacter ℂ q}
    {ψ : DirichletCharacter ℂ r} (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive)
    (hχ₂ : χ ^ 2 = 1) (hψ₂ : ψ ^ 2 = 1) (hne : ¬ HEq χ ψ) (A B : ℕ) :
    |∑ n ∈ Ioc A B, realCoeff χ n * realCoeff ψ n| ≤ (q : ℝ) * r := by
  simpa only [realCoeff_productChar hχ₂, Nat.cast_mul] using
    abs_realCoeff_sum_Ioc_le (productChar_ne_one hχ hψ hψ₂ hne) A B

end
end Siegel12
end

-- Work12.ZeroPacket
section
/-
# Ordered Dirichlet sums at real zeros

A nonprincipal character has bounded partial sums. Their Mellin transform,
multiplied by `s`, is holomorphic on `0 < s.re` and equals the continued
L-function there by the identity theorem. Finite Abel summation then gives a
quantitative estimate, without claiming absolute convergence in the strip.
-/

namespace Siegel12

open Complex Filter Finset Asymptotics MeasureTheory
open scoped Topology

noncomputable section

variable {q : ℕ}

/-- Positive-index partial sums, extended to a step function of a real argument. -/
def charStep (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ k ∈ Icc 1 ⌊t⌋₊, χ (k : ZMod q)

private lemma norm_prefix [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ k ∈ Icc 1 N, χ (k : ZMod q)‖ ≤ q := by
  simpa only [← Icc_add_one_left_eq_Ioc, zero_add] using norm_char_sum_Ioc_le hχ 0 N

private lemma step_small (χ : DirichletCharacter ℂ q) {t : ℝ} (ht : t < 1) :
    charStep χ t = 0 := by simp [charStep, Nat.floor_eq_zero.mpr ht]

private lemma step_local (χ : DirichletCharacter ℂ q) :
    LocallyIntegrableOn (charStep χ) (Set.Ioi 0) := by
  apply LocallyIntegrableOn.mono_set (s := Set.Ici 0) _ Set.Ioi_subset_Ici_self
  unfold charStep
  simpa only [one_mul] using locallyIntegrableOn_mul_sum_Icc (fun n : ℕ ↦ χ n)
    (m := 1) (le_refl (0 : ℝ)) (locallyIntegrableOn_const 1)

private lemma step_top [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    charStep χ =O[atTop] (fun t : ℝ ↦ t ^ (-(0 : ℝ))) := by
  refine isBigO_iff.mpr ⟨q, .of_forall fun t ↦ ?_⟩
  simpa [charStep] using norm_prefix hχ ⌊t⌋₊

private lemma step_bot (χ : DirichletCharacter ℂ q) (b : ℝ) :
    charStep χ =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ (-b)) := by
  refine isBigO_iff.mpr ⟨0, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))]
    with t ht using by simp [step_small χ ht]

private def integrand (χ : DirichletCharacter ℂ q) (s : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (-s - 1) * charStep χ t

private lemma mellin_step (χ : DirichletCharacter ℂ q) (s : ℂ) :
    mellin (charStep χ) (-s) = ∫ t in Set.Ioi (1 : ℝ), integrand χ s t := by
  change (∫ t in Set.Ioi (0 : ℝ), integrand χ s t) = _
  rw [← integral_Ici_eq_integral_Ioi (x := (1 : ℝ))]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Set.Ici_subset_Ioi.mpr zero_lt_one)
  intro t ht
  simp [integrand, step_small χ (lt_of_not_ge ht.2)]

private lemma mellin_diff [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (mellin (charStep χ)) (-s) :=
  mellin_differentiableAt_of_isBigO_rpow (step_local χ) (step_top hχ) (by simpa)
    (step_bot χ ((-s).re - 1)) (sub_lt_self _ zero_lt_one)

private lemma integrand_int [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (integrand χ s) (Set.Ioi 1) := by
  have H : MellinConvergent (charStep χ) (-s) :=
    mellinConvergent_of_isBigO_rpow (step_local χ) (step_top hχ) (by simpa)
      (step_bot χ ((-s).re - 1)) (sub_lt_self _ zero_lt_one)
  exact H.mono_set (Set.Ioi_subset_Ioi zero_le_one)

/-- Abel's integral representation of the *continued* L-function in the full open
right half-plane. -/
theorem LFunction_eq_charStep_integral [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    χ.LFunction s = s * ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * charStep χ t := by
  change χ.LFunction s = s * ∫ t in Set.Ioi (1 : ℝ), integrand χ s t
  rw [← mellin_step]
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (f := χ.LFunction) (g := fun z ↦ z * mellin (charStep χ) (-z)) ?_ ?_
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 2) (by norm_num) ?_ hs
  · exact (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd
      (isOpen_re_gt 0)
  · refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) (isOpen_re_gt 0)
    exact (differentiableAt_id.mul ((mellin_diff hχ hz).comp z (differentiable_neg z))).differentiableWithinAt
  · filter_upwards [(isOpen_re_gt 1).mem_nhds (show 1 < (2 : ℂ).re by norm_num)] with z hz
    rw [mellin_step, χ.LFunction_eq_LSeries hz]
    have hO : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, χ (k : ZMod q)) =O[atTop]
        (fun n ↦ (n : ℝ) ^ (0 : ℝ)) := by
      refine isBigO_iff.mpr ⟨q, .of_forall fun n ↦ ?_⟩
      simpa using norm_prefix hχ n
    simpa only [integrand, charStep, neg_add', mul_comm (∑ _k ∈ _, _)] using
      (LSeries_eq_mul_integral (fun n : ℕ ↦ χ n) le_rfl (zero_lt_one.trans hz)
        (χ.LSeriesSummable_of_one_lt_re hz) hO)

private lemma prefix_zero (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    χ (0 : ZMod q) = 0 := χ.map_zero' (fun h ↦ hχ (χ.level_one' h))

private lemma sum_from_zero {α : Type*} [AddCommMonoid α] {f : ℕ → α} (hf : f 0 = 0) (N : ℕ) :
    ∑ k ∈ Icc 0 N, f k = ∑ k ∈ Icc 1 N, f k := by
  rw [Icc_eq_cons_Ioc (Nat.zero_le _), sum_cons, hf, zero_add, ← Icc_add_one_left_eq_Ioc, zero_add]

private lemma finite_abel [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re)
    (Z : ℕ) :
    ∑ n ∈ Icc 1 Z, χ n / (n : ℂ) ^ s =
      (Z : ℂ) ^ (-s) * charStep χ Z + s * ∫ t in Set.Ioc (1 : ℝ) Z, integrand χ s t := by
  let f : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (-s)
  have hn : -s ≠ 0 := neg_ne_zero.mpr (ne_zero_of_re_pos hs)
  have hc : (fun n : ℕ ↦ χ (n : ZMod q)) 0 = 0 := by simpa using prefix_zero χ hχ
  have hD : ∀ t ∈ Set.Icc (1 : ℝ) Z, DifferentiableAt ℝ f t := fun t ht ↦
    differentiableAt_id.ofReal_cpow_const (zero_lt_one.trans_le ht.1).ne' hn
  have hI : IntegrableOn (deriv f) (Set.Ici 1) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi <| integrableOn_Ioi_deriv_ofReal_cpow zero_lt_one
      (by simpa using hs : (-s).re < 0)
  have H := sum_mul_eq_sub_integral_mul₀' (fun n : ℕ ↦ χ n) hc Z hD
    (hI.mono_set Set.Icc_subset_Ici_self)
  have Hsum (N : ℕ) : ∑ n ∈ Icc 0 N, χ (n : ZMod q) = ∑ n ∈ Icc 1 N, χ (n : ZMod q) :=
    sum_from_zero hc N
  have hW : (fun n : ℕ ↦ f n * χ (n : ZMod q)) 0 = 0 := by simp [prefix_zero χ hχ]
  rw [sum_from_zero hW] at H
  simp_rw [Hsum] at H
  have H' : (∫ t in Set.Ioc (1 : ℝ) Z, deriv f t * ∑ k ∈ Icc 1 ⌊t⌋₊, χ (k : ZMod q)) =
      (-s) * ∫ t in Set.Ioc (1 : ℝ) Z, integrand χ s t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc (fun t ht ↦ ?_)
    rw [show deriv f t = (-s) * (t : ℂ) ^ (-s - 1) from
      deriv_ofReal_cpow_const (zero_lt_one.trans ht.1).ne' hn]
    simp only [integrand, charStep, mul_assoc]
  rw [H'] at H
  simpa only [f, ofReal_natCast, cpow_neg, div_eq_mul_inv, mul_comm ((_:ℂ)^s)⁻¹,
    charStep, Nat.floor_natCast, neg_mul, sub_neg_eq_add] using H

private lemma norm_step_sub [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (Z : ℕ) {t : ℝ} (ht : (Z : ℝ) ≤ t) : ‖charStep χ t - charStep χ Z‖ ≤ q := by
  have hz : Z ≤ ⌊t⌋₊ := (Nat.le_floor_iff ((Nat.cast_nonneg _).trans ht)).mpr ht
  have H : charStep χ Z + ∑ n ∈ Ioc Z ⌊t⌋₊, χ (n : ZMod q) = charStep χ t := by
    simpa only [charStep, Nat.floor_natCast, ← Icc_add_one_left_eq_Ioc, zero_add] using
      sum_Ioc_consecutive (fun n : ℕ ↦ χ (n : ZMod q)) (Nat.zero_le Z) hz
  rw [← H, add_sub_cancel_left]
  exact norm_char_sum_Ioc_le hχ Z ⌊t⌋₊

/-- Exact remainder at a finite cutoff. The summatory function in the integrand
starts at `Z`, not at zero. -/
theorem LFunction_sub_sum_eq [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) {Z : ℕ} (hZ : 1 ≤ Z) :
    χ.LFunction s - ∑ n ∈ Icc 1 Z, χ n / (n : ℂ) ^ s =
      s * ∫ t in Set.Ioi (Z : ℝ), (t : ℂ) ^ (-s - 1) * (charStep χ t - charStep χ Z) := by
  have hz : (1 : ℝ) ≤ Z := Nat.one_le_cast.mpr hZ
  have hz' := zero_lt_one.trans_le hz
  have hp : (-s - 1).re < -1 := by simp only [sub_re, neg_re, one_re]; linarith
  have hconst : (∫ t in Set.Ioi (Z : ℝ), (t : ℂ) ^ (-s - 1) * charStep χ Z) =
      (Z : ℂ) ^ (-s) / s * charStep χ Z := by
    rw [integral_mul_const, integral_Ioi_cpow_of_lt hp hz', sub_add_cancel, neg_div_neg_eq,
      ofReal_natCast]
  have hpart : (∫ t in Set.Ioi (Z : ℝ), integrand χ s t) =
      (∫ t in Set.Ioi (1 : ℝ), integrand χ s t) - ∫ t in Set.Ioc (1 : ℝ) Z, integrand χ s t := by
    simpa only [Set.Ioi_sdiff_Ioc, max_eq_right hz] using
      setIntegral_sdiff (t := Set.Ioc (1 : ℝ) Z) measurableSet_Ioc (integrand_int hχ hs)
        Set.Ioc_subset_Ioi_self
  have hsc : s * ((Z : ℂ) ^ (-s) / s * charStep χ Z) = (Z : ℂ) ^ (-s) * charStep χ Z := by
    field_simp [ne_zero_of_re_pos hs]
  rw [LFunction_eq_charStep_integral hχ hs, finite_abel hχ hs, show
    (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) * (charStep χ t - charStep χ Z)) =
    (fun t : ℝ ↦ integrand χ s t - (t : ℂ) ^ (-s - 1) * charStep χ Z) from
      funext fun t ↦ mul_sub ..]
  rw [integral_sub ((integrand_int hχ hs).mono_set (Set.Ioi_subset_Ioi hz))
    ((integrableOn_Ioi_cpow_of_lt hp hz').mul_const _), hconst, mul_sub s, hsc, hpart]
  change s * (∫ t in Set.Ioi (1 : ℝ), integrand χ s t) - _ = _
  ring

/-- Explicit truncation error for an arbitrary nonprincipal complex character
throughout `0 < re s`. For positive real `s` the factor `‖s‖ / s.re` is one. -/
theorem norm_LFunction_sub_sum_le [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) {Z : ℕ} (hZ : 1 ≤ Z) :
    ‖χ.LFunction s - ∑ n ∈ Icc 1 Z, χ n / (n : ℂ) ^ s‖ ≤
      (‖s‖ / s.re * q) * (Z : ℝ) ^ (-s.re) := by
  have hzp : (0 : ℝ) < Z := zero_lt_one.trans_le (Nat.one_le_cast.mpr hZ)
  have hp : -s.re - 1 < -1 := by linarith
  rw [LFunction_sub_sum_eq hχ hs hZ, norm_mul]
  calc
    _ ≤ ‖s‖ * (∫ t in Set.Ioi (Z : ℝ), t ^ (-s.re - 1) * (q : ℝ)) := by
      refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le
        ((integrableOn_Ioi_rpow_of_lt hp hzp).mul_const _) ?_) (norm_nonneg _)
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (Z : ℝ)))] with t ht
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (hzp.trans ht), sub_re, neg_re, one_re]
      exact mul_le_mul_of_nonneg_left (norm_step_sub hχ Z ht.le) (Real.rpow_nonneg (hzp.trans ht).le _)
    _ = _ := by
      rw [integral_mul_const, integral_Ioi_rpow_of_lt hp hzp, sub_add_cancel, neg_div_neg_eq]
      ring

/-- Convergence in natural order, which unlike `LSeriesSummable` does not claim
absolute convergence below the line `re s = 1`. -/
theorem tendsto_char_sum_div [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun Z : ℕ ↦ ∑ n ∈ Icc 1 Z, χ n / (n : ℂ) ^ s) atTop (𝓝 (χ.LFunction s)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun Z : ℕ ↦ (‖s‖ / s.re * q) * (Z : ℝ) ^ (-s.re))
    (.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with Z hZ
    rw [norm_sub_rev]
    exact norm_LFunction_sub_sum_le hχ hs hZ
  · simpa using (((tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop).const_mul
      (‖s‖ / s.re * q))

private lemma re_char_sum_div (χ : DirichletCharacter ℂ q) (β : ℝ) (Z : ℕ) :
    (∑ n ∈ Icc 1 Z, χ n / (n : ℂ) ^ (β : ℂ)).re =
      ∑ n ∈ Icc 1 Z, realCoeff χ n / (n : ℝ) ^ β := by
  rw [re_sum]
  refine sum_congr rfl (fun n _ ↦ ?_)
  have hc : (n : ℂ) ^ (β : ℂ) = (((n : ℝ) ^ β : ℝ) : ℂ) := by
    simpa using (ofReal_cpow (Nat.cast_nonneg n : (0 : ℝ) ≤ n) β).symm
  simp [hc, realCoeff]

/-- Positive real specialization, taking real parts of the continued L-function. -/
theorem tendsto_realCoeff_sum_div [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun Z : ℕ ↦ ∑ n ∈ Icc 1 Z, realCoeff χ n / (n : ℝ) ^ β) atTop
      (𝓝 (χ.LFunction (β : ℂ)).re) := by
  simpa only [Function.comp_def, re_char_sum_div] using
    (continuous_re.tendsto _).comp (tendsto_char_sum_div hχ (s := (β : ℂ)) hβ)

/-- At a positive real zero the entire initial sum is bounded by `q / Z^β`.
No primitivity or quadratic hypothesis is needed for this real-part estimate. -/
theorem realCoeff_sum_div_le_of_zero [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {β : ℝ} (hβ : 0 < β) (hL : χ.LFunction (β : ℂ) = 0) {Z : ℕ} (hZ : 1 ≤ Z) :
    |∑ n ∈ Icc 1 Z, realCoeff χ n / (n : ℝ) ^ β| ≤ (q : ℝ) / (Z : ℝ) ^ β := by
  have H := norm_LFunction_sub_sum_le hχ (s := (β : ℂ)) hβ hZ
  rw [hL, zero_sub, norm_neg, Complex.norm_of_nonneg hβ.le, ofReal_re, div_self hβ.ne', one_mul,
    Real.rpow_neg (Nat.cast_nonneg Z), ← div_eq_mul_inv] at H
  rw [← re_char_sum_div]
  exact (abs_re_le_norm _).trans H

/-- Siegel-repulsion interval specialization (the constant is `1`). -/
theorem zero_packet_bound [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) 1) (hL : χ.LFunction (β : ℂ) = 0)
    {Z : ℕ} (hZ : 1 ≤ Z) :
    |∑ n ∈ Icc 1 Z, realCoeff χ n / (n : ℝ) ^ β| ≤ (q : ℝ) / (Z : ℝ) ^ β :=
  realCoeff_sum_div_le_of_zero hχ (lt_of_lt_of_le (by norm_num) hβ.1) hL hZ

end
end Siegel12
end

-- Work12.ZetaGrowth
section
/-
# Growth of the pole-removed Riemann zeta function

The error `⌊t⌋ - t` in the summatory function of the constant sequence `1` has
norm at most one. Its Mellin integral from `1` to infinity is holomorphic for
`0 < s.re`. We continue the identity for `LFunctionTrivChar₁ 1` itself, so the
growth estimate also applies at `s = 1`, with the residue as the value there.
-/

namespace Siegel12

open Complex Filter Finset Asymptotics MeasureTheory DirichletCharacter
open scoped Topology

noncomputable section

/-- The floor-error term in Abel's integral formula for the zeta function. -/
def zetaFloorIntegral (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * ((⌊t⌋ : ℂ) - t)

private lemma norm_floor_error_le (t : ℝ) : ‖(⌊t⌋ : ℂ) - (t : ℂ)‖ ≤ 1 := by
  rw [norm_sub_rev, ← ofReal_intCast, ← ofReal_sub,
    Complex.norm_of_nonneg (sub_nonneg.mpr (Int.floor_le t))]
  exact (Int.fract_lt_one t).le

-- Cutting off below 1 removes any lower-end restriction on the Mellin strip.
private def cutFloorError : ℝ → ℂ :=
  (Set.Ioi 1).indicator fun t : ℝ ↦ (⌊t⌋ : ℂ) - t

private lemma norm_cutFloorError_le (t : ℝ) : ‖cutFloorError t‖ ≤ 1 :=
  (norm_indicator_le_norm_self _ _).trans (norm_floor_error_le t)

private lemma cutFloorError_local : LocallyIntegrableOn cutFloorError (Set.Ioi 0) := by
  have hm : Measurable cutFloorError :=
    (((measurable_of_countable (fun n : ℤ ↦ (n : ℂ))).comp Int.measurable_floor).sub
      continuous_ofReal.measurable).indicator measurableSet_Ioi
  exact (locallyIntegrableOn_const (1 : ℝ)).mono hm.aestronglyMeasurable
    (.of_forall fun t ↦ by simpa only [norm_one] using norm_cutFloorError_le t)

private lemma cutFloorError_top : cutFloorError =O[atTop] (fun t : ℝ ↦ t ^ (-(0 : ℝ))) := by
  refine isBigO_iff.mpr ⟨1, .of_forall fun t ↦ ?_⟩
  simpa using norm_cutFloorError_le t

private lemma cutFloorError_bot (b : ℝ) : cutFloorError =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ (-b)) := by
  refine isBigO_iff.mpr ⟨0, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))]
    with t ht
  have ht' : t ∉ Set.Ioi (1 : ℝ) := (Set.mem_Iio.mp ht).not_gt
  simp [cutFloorError, Set.indicator_of_notMem ht']

private lemma mellin_cutFloorError (s : ℂ) : mellin cutFloorError (-s) = zetaFloorIntegral s := by
  simp only [mellin, cutFloorError, zetaFloorIntegral, smul_eq_mul,
    ← Set.indicator_mul_right _ (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1)),
    setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (zero_le_one : (0 : ℝ) ≤ 1))]

/-- The floor-error integral is absolutely convergent for every `0 < s.re`. -/
theorem integrableOn_zetaFloorIntegrand {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) * ((⌊t⌋ : ℂ) - t)) (Set.Ioi 1) := by
  have H : MellinConvergent cutFloorError (-s) :=
    mellinConvergent_of_isBigO_rpow cutFloorError_local cutFloorError_top (by simpa)
      (cutFloorError_bot ((-s).re - 1)) (sub_lt_self _ zero_lt_one)
  refine (H.mono_set (Set.Ioi_subset_Ioi zero_le_one)).congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (1 : ℝ)))] with t ht
  simp [cutFloorError, Set.indicator_of_mem ht]

/-- Holomorphy of the floor integral on the entire positive real-part half-plane. -/
theorem differentiableAt_zetaFloorIntegral {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ zetaFloorIntegral s := by
  rw [← funext mellin_cutFloorError]
  exact (mellin_differentiableAt_of_isBigO_rpow cutFloorError_local cutFloorError_top
    (by simpa : (-s).re < 0) (cutFloorError_bot ((-s).re - 1)) (sub_lt_self _ zero_lt_one)).comp s
      (differentiable_neg s)

/-- The absolute majorant of the floor integral is the integral of `t ^ (-s.re - 1)`. -/
theorem norm_zetaFloorIntegral_le {s : ℂ} (hs : 0 < s.re) : ‖zetaFloorIntegral s‖ ≤ 1 / s.re := by
  have hp : -s.re - 1 < -1 := by linarith
  calc
    ‖zetaFloorIntegral s‖ ≤ ∫ t in Set.Ioi (1 : ℝ), t ^ (-s.re - 1) := by
      refine norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt hp zero_lt_one) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (1 : ℝ)))] with t ht
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht), sub_re, neg_re, one_re]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
        (norm_floor_error_le t)
    _ = 1 / s.re := by
      rw [integral_Ioi_rpow_of_lt hp zero_lt_one, Real.one_rpow, sub_add_cancel, neg_div_neg_eq]

private lemma zeta_eq_floorIntegral_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s / (s - 1) + s * zetaFloorIntegral s := by
  have hsum (n : ℕ) : (∑ k ∈ Icc 1 n, (1 : ℕ → ℂ) k) = (n : ℂ) := by simp
  have hO : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, (1 : ℕ → ℂ) k) =O[atTop]
      fun n ↦ (n : ℝ) ^ (1 : ℝ) := by
    refine isBigO_iff.mpr ⟨1, .of_forall fun n ↦ ?_⟩
    simp
  have hp : (-s).re < -1 := by simpa using hs
  calc
    riemannZeta s = s * ∫ t in Set.Ioi (1 : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-s - 1) := by
      rw [← LSeries_one_eq_riemannZeta hs]
      simpa only [hsum, neg_add'] using
        LSeries_eq_mul_integral 1 zero_le_one hs (LSeriesSummable_one_iff.mpr hs) hO
    _ = s * ∫ t in Set.Ioi (1 : ℝ), ((t : ℂ) ^ (-s) + (t : ℂ) ^ (-s - 1) * ((⌊t⌋ : ℂ) - t)) := by
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht₀ : 0 < t := zero_lt_one.trans ht
      have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht₀.ne'
      have hpow : (t : ℂ) ^ (-s - 1) * t = (t : ℂ) ^ (-s) := by
        rw [cpow_sub _ _ ht', cpow_one, div_mul_cancel₀ _ ht']
      rw [← Int.natCast_floor_eq_floor ht₀.le, Int.cast_natCast, ← hpow]
      ring
    _ = s / (s - 1) + s * zetaFloorIntegral s := by
      rw [integral_add (integrableOn_Ioi_cpow_of_lt hp zero_lt_one)
        (integrableOn_zetaFloorIntegrand (zero_lt_one.trans hs)), integral_Ioi_cpow_of_lt hp zero_lt_one,
        ofReal_one, one_cpow, show -s + 1 = -(s - 1) by ring, neg_div_neg_eq, mul_add,
        ← mul_div_assoc, mul_one, zetaFloorIntegral]

/-- Abel's formula after removal of the pole. Unlike `(s - 1) * riemannZeta s`,
mathlib's `LFunctionTrivChar₁ 1` has the analytically continued value at `1`. -/
theorem LFunctionTrivChar₁_eq_floorIntegral {s : ℂ} (hs : 0 < s.re) :
    LFunctionTrivChar₁ 1 s = s + s * (s - 1) * zetaFloorIntegral s := by
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (f := LFunctionTrivChar₁ 1) (g := fun z ↦ z + z * (z - 1) * zetaFloorIntegral z) ?_ ?_
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 2) (by norm_num) ?_ hs
  · exact (differentiable_LFunctionTrivChar₁ 1).differentiableOn.analyticOnNhd (isOpen_re_gt 0)
  · refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) (isOpen_re_gt 0)
    exact (differentiableAt_id.add ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul
      (differentiableAt_zetaFloorIntegral hz))).differentiableWithinAt
  · filter_upwards [(isOpen_re_gt 1).mem_nhds (show 1 < (2 : ℂ).re by norm_num)] with z hz
    have hz₁ : z ≠ 1 := by rintro rfl; simp at hz
    rw [LFunctionTrivChar₁, Function.update_of_ne hz₁, LFunctionTrivChar, LFunction_modOne_eq,
      zeta_eq_floorIntegral_of_one_lt_re hz]
    field_simp [sub_ne_zero.mpr hz₁]

/-- Away from the pole, division recovers Abel's integral formula for `riemannZeta`. -/
theorem riemannZeta_eq_floorIntegral {s : ℂ} (hs : 0 < s.re) (h₁ : s ≠ 1) :
    riemannZeta s = s / (s - 1) + s * zetaFloorIntegral s := by
  have H := LFunctionTrivChar₁_eq_floorIntegral hs
  rw [LFunctionTrivChar₁, Function.update_of_ne h₁, LFunctionTrivChar, LFunction_modOne_eq] at H
  apply mul_left_cancel₀ (sub_ne_zero.mpr h₁)
  rw [H]
  field_simp [sub_ne_zero.mpr h₁]

/-- The value of the entire regularization at the pole is the residue, not zero. -/
theorem LFunctionTrivChar₁_one : LFunctionTrivChar₁ 1 1 = 1 := by
  simp [LFunctionTrivChar₁]

/-- Growth of pole-removed zeta on the full open right half-plane, including `s = 1`. -/
theorem norm_LFunctionTrivChar₁_le {s : ℂ} (hs : 0 < s.re) :
    ‖LFunctionTrivChar₁ 1 s‖ ≤ ‖s‖ + (‖s‖ * ‖s - 1‖) / s.re := by
  rw [LFunctionTrivChar₁_eq_floorIntegral hs]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul, norm_mul, ← mul_one_div]
  exact mul_le_mul_of_nonneg_left (norm_zetaFloorIntegral_le hs)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

end
end Siegel12
end

-- Work12.CenterLower
section
/- # A uniform lower bound for Dirichlet L-functions on `re s = 2` -/

namespace SW12

open scoped LSeries.notation ArithmeticFunction.Moebius

private lemma norm_LSeries_le_zeta_two (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    {s : ℂ} (hs : s.re = 2) : ‖LSeries f s‖ ≤ Real.pi ^ 2 / 6 := by
  refine tsum_of_norm_bounded hasSum_zeta_two fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.norm_term_eq, if_neg hn, hs, Real.rpow_two]
    exact div_le_div_of_nonneg_right (hf n) (sq_nonneg _)

/-- On `re s = 2`, every Dirichlet L-function has norm at least `1 / 2`,
including principal characters and the character modulo one. -/
theorem half_le_norm_LFunction_of_re_eq_two {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s.re = 2) :
    1 / 2 ≤ ‖χ.LFunction s‖ := by
  have hs' : 1 < s.re := by rw [hs]; norm_num
  have hμ (n : ℕ) : ‖(μ n : ℂ)‖ ≤ 1 := by
    norm_cast
    exact ArithmeticFunction.abs_moebius_le_one
  have htwist : ‖L (↗χ * ↗μ) s‖ ≤ 2 := calc
    ‖L (↗χ * ↗μ) s‖ ≤ Real.pi ^ 2 / 6 := by
      apply norm_LSeries_le_zeta_two _ _ hs
      intro n
      rw [Pi.mul_apply, norm_mul]
      exact mul_le_one₀ (χ.norm_le_one _) (norm_nonneg _) (hμ n)
    _ ≤ (3.15 : ℝ) ^ 2 / 6 := by gcongr; exact Real.pi_lt_d2.le
    _ ≤ 2 := by norm_num
  rw [χ.LFunction_eq_LSeries hs', div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc
    1 = ‖L ↗χ s‖ * ‖L (↗χ * ↗μ) s‖ := by
      rw [← norm_mul, DirichletCharacter.LSeries.mul_mu_eq_one χ hs', norm_one]
    _ ≤ ‖L ↗χ s‖ * 2 := mul_le_mul_of_nonneg_left htwist (norm_nonneg _)

end SW12
end

-- Work12.Trig
section
/-
# Trigonometric inequalities for logarithmic derivatives

In the half-plane of absolute convergence, the common weight of the three
von Mangoldt series is `Λ n * n ^ (-σ)`. After factoring it out, the terms
are `1`, `re z` and `re (z ^ 2)`, with `z = χ n * n ^ (-it)`. Working on the
closed unit disk includes the case `χ n = 0` without changing the zeta term.
-/

namespace SW12

open ArithmeticFunction Complex
open scoped LSeries.notation

variable {q : ℕ}

private noncomputable def weight (σ : ℝ) (n : ℕ) : ℝ := Λ n * (n : ℝ) ^ (-σ)

private noncomputable def phase (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) : ℂ :=
  χ n * (n : ℂ) ^ (-(t * I))

private lemma weight_nonneg (σ : ℝ) (n : ℕ) : 0 ≤ weight σ n :=
  mul_nonneg vonMangoldt_nonneg (Real.rpow_nonneg n.cast_nonneg _)

private lemma norm_phase_le_one (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :
    ‖phase χ t n‖ ≤ 1 := by
  have h : ‖(n : ℂ) ^ (-(t * I))‖ ≤ 1 := by
    rcases eq_or_ne n 0 with rfl | hn
    · rcases eq_or_ne (-(t * I)) 0 with he | he <;> simp [he]
    · simp [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  rw [phase, norm_mul]
  exact mul_le_one₀ (χ.norm_le_one _) (norm_nonneg _) h

private lemma phase_double (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :
    phase (χ ^ 2) (2 * t) n = (phase χ t n) ^ 2 := by
  simp only [phase, χ.pow_apply' two_ne_zero, ofReal_mul, ofReal_ofNat, mul_pow]
  rw [show -(2 * (t : ℂ) * I) = 2 * -(t * I) by ring, cpow_ofNat_mul]

private lemma trig_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
  calc
    0 ≤ 2 * (1 + z.re) ^ 2 + (1 - ‖z‖ ^ 2) :=
      add_nonneg (by positivity) (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg z) hz))
    _ = 3 + 4 * z.re + (z ^ 2).re := by rw [pow_two z, mul_re, Complex.sq_norm, normSq_apply]; ring

private lemma one_add_re_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ 1 + z.re := by
  linarith only [(abs_le.mp ((abs_re_le_norm z).trans hz)).1]

private lemma natCast_cpow_neg_real (n : ℕ) (σ : ℝ) :
    (n : ℂ) ^ (-(σ : ℂ)) = ((n : ℝ) ^ (-σ) : ℝ) := by
  rw [ofReal_cpow n.cast_nonneg, ofReal_natCast, ofReal_neg]

private lemma term_zeta_re (σ : ℝ) (n : ℕ) :
    (LSeries.term ↗Λ σ n).re = weight σ n := by
  rw [LSeries.term_def₀ (f := ↗Λ) (by simp), natCast_cpow_neg_real, ← ofReal_mul, ofReal_re]
  rfl

private lemma term_twist_re (χ : DirichletCharacter ℂ q) (σ t : ℝ) (n : ℕ) :
    (LSeries.term (↗χ * ↗Λ) (σ + t * I) n).re = weight σ n * (phase χ t n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [weight]
  · have h : LSeries.term (↗χ * ↗Λ) (σ + t * I) n = (weight σ n : ℂ) * phase χ t n := by
      rw [LSeries.term_def₀ (f := ↗χ * ↗Λ) (by simp), Pi.mul_apply, neg_add,
        cpow_add _ _ (Nat.cast_ne_zero.mpr hn), natCast_cpow_neg_real, weight, ofReal_mul, phase]
      ring
    rw [h, re_ofReal_mul]

private lemma hasSum_weight {σ : ℝ} (hσ : 1 < σ) :
    HasSum (weight σ) (-deriv riemannZeta σ / riemannZeta σ).re := by
  have hs : 1 < (σ : ℂ).re := hσ
  rw [← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  exact (hasSum_re (LSeriesSummable_vonMangoldt hs).LSeriesHasSum).congr_fun
    fun n ↦ (term_zeta_re σ n).symm

variable [NeZero q]

private lemma hasSum_twist (χ : DirichletCharacter ℂ q) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    HasSum (fun n ↦ weight σ n * (phase χ t n).re)
      (-deriv χ.LFunction (σ + t * I) / χ.LFunction (σ + t * I)).re := by
  have hs : 1 < ((σ : ℂ) + t * I).re := by simpa using hσ
  rw [χ.deriv_LFunction_eq_deriv_LSeries hs, χ.LFunction_eq_LSeries hs,
    ← χ.LSeries_twist_vonMangoldt_eq hs]
  exact (hasSum_re (χ.LSeriesSummable_twist_vonMangoldt hs).LSeriesHasSum).congr_fun
    fun n ↦ (term_twist_re χ σ t n).symm

/-- The `3,4,1` logarithmic derivative inequality, with the Riemann zeta function
in the first term. No primitivity, nonprincipality or reality hypothesis is needed. -/
theorem neg_logDeriv_trig_nonneg (χ : DirichletCharacter ℂ q) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-deriv riemannZeta σ / riemannZeta σ).re +
      4 * (-deriv χ.LFunction (σ + t * I) / χ.LFunction (σ + t * I)).re +
      (-deriv (χ ^ 2).LFunction (σ + 2 * t * I) / (χ ^ 2).LFunction (σ + 2 * t * I)).re := by
  have h₂ := hasSum_twist (χ ^ 2) hσ (2 * t)
  simp only [phase_double, ofReal_mul, ofReal_ofNat] at h₂
  refine ((((hasSum_weight hσ).mul_left 3).add ((hasSum_twist χ hσ t).mul_left 4)).add h₂).nonneg
    fun n ↦ ?_
  calc
    0 ≤ weight σ n * (3 + 4 * (phase χ t n).re + ((phase χ t n) ^ 2).re) :=
      mul_nonneg (weight_nonneg σ n) (trig_nonneg (norm_phase_le_one χ t n))
    _ = _ := by ring

/-- The two-term inequality also holds with an arbitrary vertical shift in the L-term. -/
theorem neg_logDeriv_zeta_add_LFunction_shift_nonneg (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ (-deriv riemannZeta σ / riemannZeta σ).re +
      (-deriv χ.LFunction (σ + t * I) / χ.LFunction (σ + t * I)).re := by
  refine ((hasSum_weight hσ).add (hasSum_twist χ hσ t)).nonneg fun n ↦ ?_
  simpa only [mul_add, mul_one] using
    mul_nonneg (weight_nonneg σ n) (one_add_re_nonneg (norm_phase_le_one χ t n))

/-- At real `σ > 1` the sum of the real parts of `-ζ'/ζ` and `-L'/L` is nonnegative,
even if the character is not real. -/
theorem neg_logDeriv_zeta_add_LFunction_nonneg (χ : DirichletCharacter ℂ q) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (-deriv riemannZeta σ / riemannZeta σ).re + (-deriv χ.LFunction σ / χ.LFunction σ).re := by
  simpa only [ofReal_zero, zero_mul, add_zero] using
    neg_logDeriv_zeta_add_LFunction_shift_nonneg χ hσ 0

end SW12
end

-- Work12.DiskGrowth
section
/- # Uniform disk bounds for the pole-canceled L-function

The level, primitive or imprimitive, may vary. In particular all bounds
apply to the closure of the `7/4`-disk about `2+it`, uniformly in `t`.
-/
namespace SW12
open Complex DirichletCharacter Finset Metric
noncomputable section

variable {q : ℕ} [NeZero q]

/-- Remove the one possible simple pole, with its actual value filled in. -/
def reg (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  if χ = 1 then LFunctionTrivChar₁ q else χ.LFunction

lemma differentiable_reg (χ : DirichletCharacter ℂ q) : Differentiable ℂ (reg χ) := by
  by_cases h : χ = 1
  · simpa [reg,h] using differentiable_LFunctionTrivChar₁ q
  · simpa [reg,h] using differentiable_LFunction h

lemma reg_ne_zero_of_one_le_re (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 ≤ s.re) :
    reg χ s ≠ 0 := by
  classical
  by_cases h : χ = 1
  · subst χ; rw [reg, if_pos rfl]
    obtain rfl | hn := eq_or_ne s 1
    · exact LFunctionTrivChar₁_apply_one_ne_zero _
    · rw [LFunctionTrivChar₁, Function.update_of_ne hn]
      exact mul_ne_zero (sub_ne_zero.mpr hn) ((1 : DirichletCharacter ℂ q).LFunction_ne_zero_of_one_le_re (.inr hn) hs)
  · simpa [reg, h] using χ.LFunction_ne_zero_of_one_le_re (.inl h) hs

lemma logDeriv_reg (χ : DirichletCharacter ℂ q) {s : ℂ} (h₁ : s ≠ 1) (hL : χ.LFunction s ≠ 0) :
    -deriv χ.LFunction s / χ.LFunction s = -deriv (reg χ) s / reg χ s + (if χ = 1 then 1/(s-1) else 0) := by
  by_cases h : χ = 1
  · subst χ; rw [reg, if_pos rfl, if_pos rfl, deriv_LFunctionTrivChar₁_apply_of_ne_one q h₁,
      LFunctionTrivChar₁, Function.update_of_ne h₁]
    field_simp [sub_ne_zero.mpr h₁, hL]; ring
  · simp [reg, h]

lemma norm_nonprincipal_le {χ : DirichletCharacter ℂ q} (h : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    ‖χ.LFunction s‖ ≤ 1 + (‖s‖ / s.re) * q := by
  have hh := Siegel12.norm_LFunction_sub_sum_le h hs (Z:=1) le_rfl
  simp only [Icc_self, sum_singleton, Nat.cast_one, map_one,one_cpow,div_one, Real.one_rpow, mul_one] at hh
  calc
    ‖χ.LFunction s‖ = ‖(χ.LFunction s - 1) + 1‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le ..).trans (by rw [norm_one]; linarith only [hh])

private lemma euler_factors_le {s : ℂ} (hs : 0 < s.re) :
    ‖∏ p ∈ q.primeFactors, (1 - (p:ℂ)^(-s))‖ ≤ (q : ℝ) := by
  rw [norm_prod]
  calc
    _ ≤ ∏ p ∈ q.primeFactors, (p : ℝ) := by
      apply prod_le_prod (fun _ _ ↦ norm_nonneg _)
      intro p hp
      have hp₂ := Nat.Prime.two_le (Nat.prime_of_mem_primeFactors hp)
      calc
        _ ≤ ‖(1:ℂ)‖ + ‖(p:ℂ)^(-s)‖ := norm_sub_le ..
        _ ≤ 1 + 1 := by
          rw [norm_one, norm_natCast_cpow_of_pos (Nat.pos_of_mem_primeFactors hp), neg_re]
          exact add_le_add_right (Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr (Nat.pos_of_mem_primeFactors hp)) (neg_nonpos.mpr hs.le)) 1
        _ ≤ _ := by exact_mod_cast hp₂
    _ ≤ _ := by rw [← Nat.cast_prod]; exact_mod_cast Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q)

private lemma reg_one_eq_mul (q : ℕ) [NeZero q] (s : ℂ) :
    LFunctionTrivChar₁ q s = (∏ p ∈ q.primeFactors, (1-(p:ℂ)^(-s))) * LFunctionTrivChar₁ 1 s := by
  obtain rfl | hn := eq_or_ne s 1
  · simp only [LFunctionTrivChar₁, Function.update_self, cpow_neg_one, Nat.primeFactors_one,
      prod_empty,mul_one]
  · rw [LFunctionTrivChar₁, LFunctionTrivChar₁, Function.update_of_ne hn, Function.update_of_ne hn,
      LFunctionTrivChar_eq_mul_riemannZeta hn]
    simp [LFunctionTrivChar, LFunction_modOne_eq]; ring

/-- Absolute polynomial growth for all characters, uniformly in the modulus. -/
theorem norm_reg_le (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1/4 ≤ s.re) :
    ‖reg χ s‖ ≤ 5 * (q : ℝ) * (1 + ‖s‖)^2 := by
  have hsp : 0 < s.re := by linarith
  have hq : (1:ℝ) ≤ q := Nat.one_le_cast.mpr (NeZero.pos q)
  have hinv : 1 / s.re ≤ 4 := (div_le_iff₀ hsp).mpr (by linarith)
  by_cases h : χ = 1
  · subst χ; rw [reg, if_pos rfl, reg_one_eq_mul q, norm_mul]
    have H := Siegel12.norm_LFunctionTrivChar₁_le hsp
    calc
      _ ≤ (q:ℝ) * (‖s‖ + ‖s‖ * (‖s‖+1) * 4) := by
        apply mul_le_mul (euler_factors_le hsp) _ (norm_nonneg _) (Nat.cast_nonneg _)
        apply H.trans; gcongr; rw [div_eq_mul_inv]; gcongr
        · simpa using norm_sub_le s 1
        · simpa using hinv
      _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg q) (norm_nonneg s), mul_nonneg (Nat.cast_nonneg q) (sq_nonneg ‖s‖)]
  · rw [reg, if_neg h]; apply (norm_nonprincipal_le h hsp).trans
    calc
      _ ≤ 1 + ‖s‖ * 4 * q := by gcongr; rw [div_eq_mul_inv]; gcongr; simpa using hinv
      _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg q) (norm_nonneg s), mul_nonneg (Nat.cast_nonneg q) (sq_nonneg ‖s‖)]

/-- The uniform center lower bound, also after regularization. -/
theorem half_le_norm_reg (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s.re = 2) :
    1/2 ≤ ‖reg χ s‖ := by
  have H := half_le_norm_LFunction_of_re_eq_two χ hs
  by_cases h : χ = 1
  · subst χ; have hn : s ≠ 1 := by intro h; simp [h] at hs
    rw [reg, if_pos rfl,LFunctionTrivChar₁, Function.update_of_ne hn, norm_mul]
    refine H.trans (le_mul_of_one_le_left (norm_nonneg _) ?_)
    have : 2 ≤ ‖s - 1‖ + 1 := by simpa [hs] using re_le_norm (s-1)
    linarith only [this]
  · simpa [reg,h] using H

/-- A convenient uniform Jensen/Landau disk bound including the closed boundary. -/
theorem disk_ratio (χ : DirichletCharacter ℂ q) (t : ℝ) {s : ℂ}
    (hs : s ∈ closedBall (2+t*I) (7/4)) :
    ‖reg χ s‖ ≤ Real.exp (12 * Real.log ((q : ℝ)*(2+|t|))) * ‖reg χ (2+t*I)‖ := by
  have hdist : ‖s - (2+t*I)‖ ≤ 7/4 := by simpa only [mem_closedBall, dist_eq_norm] using hs
  have hr := neg_le_of_abs_le ((abs_re_le_norm (s-(2+t*I))).trans hdist)
  simp at hr
  have hz : ‖s‖ ≤ 5 + |t| := by
    calc
      ‖s‖ = ‖(s-(2+t*I))+(2+t*I)‖ := by rw [sub_add_cancel]
      _ ≤ ‖s-(2+t*I)‖ + (‖(2:ℂ)‖ + ‖(t:ℂ)*I‖) := (norm_add_le ..).trans (by gcongr; apply norm_add_le)
      _ ≤ _ := by simp only [Complex.norm_ofNat, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one]; linarith only [hdist]
  have hu := norm_reg_le χ (s:=s) (by linarith only [hr])
  have hl := half_le_norm_reg χ (s:=2+t*I) (by simp)
  let v := 2+|t|
  have hv : 2 ≤ v := by dsimp [v]; linarith only [abs_nonneg t]
  have hq : 1 ≤ (q:ℝ) := Nat.one_le_cast.mpr (NeZero.pos q)
  have ht : 2 ≤ (q:ℝ)*v := hv.trans (le_mul_of_one_le_left (by positivity) hq)
  have ht1 : 1 ≤ (q:ℝ)*v := by linarith
  have hscl : 1+‖s‖ ≤ 3*v := by dsimp [v]; linarith only [hz, abs_nonneg t]
  have hw : 90 ≤ ((q:ℝ)*v)^10 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) ht 10
    norm_num at this; linarith only [this]
  have he : Real.exp (12 * Real.log ((q:ℝ)*v)) = ((q:ℝ)*v)^12 := by
    rw [show 12 * Real.log ((q:ℝ)*v) = (12:ℕ) * Real.log ((q:ℝ)*v) by norm_num,
      Real.exp_nat_mul, Real.exp_log (by positivity)]
  rw [show 2+|t|=v by rfl, he, show ((q:ℝ)*v)^12 = ((q:ℝ)*v)^10 * ((q:ℝ)*v)^2 by ring]
  calc
    _ ≤ 5*(q:ℝ)*(3*v)^2 := hu.trans (by gcongr)
    _ ≤ 90*((q:ℝ)*v)^2*(1/2) := by nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hq) (Nat.cast_nonneg q)) (sq_nonneg v)]
    _ ≤ _ := by gcongr

end
end SW12
end

-- Work12.LandauAPI
section
/- # Interface for a one-sided local logarithmic derivative bound
The selected zero set can be any subset near `1+it`. For a one-sided bound the
remaining zeros with `re < 1` can be freely omitted. Distinct selected zeros
suffice; no multiplicity is requested. `a` below always denotes `σ-1`.
-/
namespace SW12
open Complex Finset
open scoped Classical
noncomputable section

def atPoint (σ t : ℝ) : ℂ := σ + t * I
@[simp] lemma atPoint_re (σ t : ℝ) : (atPoint σ t).re = σ := by simp [atPoint]
@[simp] lemma atPoint_im (σ t : ℝ) : (atPoint σ t).im = t := by simp [atPoint]
@[simp] lemma atPoint_zero (σ : ℝ) : atPoint σ 0 = σ := by simp [atPoint]
lemma atPoint_sub (σ t σ' t' : ℝ) : atPoint σ t - atPoint σ' t' = atPoint (σ-σ') (t-t') := by
  apply Complex.ext <;> simp

def ht (q : ℕ) (t : ℝ) : ℝ := 1 + Real.log ((q : ℝ)*(2+|t|))
lemma one_le_ht (q : ℕ) [NeZero q] (t : ℝ) : 1 ≤ ht q t := by
  have hq : 1 ≤ (q : ℝ) := Nat.one_le_cast.mpr (NeZero.pos q)
  have ha := abs_nonneg t
  exact le_add_of_nonneg_right (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq (by linarith)))
lemma ht_zero_le (q : ℕ) [NeZero q] (t : ℝ) : ht q 0 ≤ ht q t := by
  simp only [ht,abs_zero,add_zero,add_le_add_iff_left]
  apply Real.log_le_log (mul_pos (Nat.cast_pos.mpr (NeZero.pos q)) (by norm_num)); gcongr; simp
lemma ht_one_zero_le (q : ℕ) [NeZero q] (t : ℝ) : ht 1 0 ≤ ht q t := by
  apply le_trans _ (ht_zero_le q t)
  simp only [ht,abs_zero,add_zero,Nat.cast_one,one_mul,add_le_add_iff_left]
  exact Real.log_le_log (by norm_num) (le_mul_of_one_le_left (by norm_num) (Nat.one_le_cast.mpr (NeZero.pos q)))
lemma ht_double_le (q : ℕ) [NeZero q] (t : ℝ) : ht q (2*t) ≤ 2 * ht q t := by
  have hq : 1 ≤ (q : ℝ) := Nat.one_le_cast.mpr (NeZero.pos q)
  have hx := abs_nonneg t
  have hy : 0 < (q : ℝ) * (2 + |t|) := by positivity
  have H : (q : ℝ)*(2+|2*t|) ≤ ((q : ℝ)*(2+|t|))^2 := by
    rw [abs_mul, abs_of_pos (show (0:ℝ)<2 by norm_num), mul_pow]
    have hsq : (q : ℝ) ≤ (q:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hq) (Nat.cast_nonneg q)]
    gcongr
    nlinarith [sq_nonneg |t|]
  have H' := Real.log_le_log (by positivity) H
  rw [Real.log_pow] at H'; unfold ht; push_cast at H'; linarith only [H']

def shift (C : ℝ) (q : ℕ) (t : ℝ) : ℝ := 1 / (100000 * C * ht q t)
lemma shift_pos {C : ℝ} (h : 1 ≤ C) (q : ℕ) [NeZero q] (t : ℝ) : 0 < shift C q t :=
  one_div_pos.mpr <| mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le h))
    (zero_lt_one.trans_le (one_le_ht q t))
lemma shift_small {C : ℝ} (h : 1 ≤ C) (q : ℕ) [NeZero q] (t : ℝ) : shift C q t ≤ 1 / 100000 := by
  apply one_div_le_one_div_of_le (by norm_num); have H := one_le_ht q t
  calc (100000 : ℝ) = 100000 * 1 * 1 := by ring
       _ ≤ _ := by gcongr
lemma shift_mul_C_ht {C : ℝ} (h : 1 ≤ C) (q : ℕ) [NeZero q] (t : ℝ) :
    shift C q t * (C * ht q t) = 1/100000 := by
  unfold shift; field_simp [(zero_lt_one.trans_le h).ne', (zero_lt_one.trans_le (one_le_ht q t)).ne']

def ld {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a t : ℝ) : ℝ :=
  (-deriv χ.LFunction (atPoint (1+a) t) / χ.LFunction (atPoint (1+a) t)).re

def pole {q : ℕ} (χ : DirichletCharacter ℂ q) (a t : ℝ) : ℝ :=
  if χ = 1 then a/(a^2+t^2) else 0

def hit (a t : ℝ) (ρ : ℂ) : ℝ := ((atPoint (1+a) t - ρ)⁻¹).re

/-- Desired upper from the actual local Landau lemma. -/
def LandauUpper (C : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (a t : ℝ), 0 < a → a ≤ 1/16 →
    ∀ S : Finset ℂ, (∀ ρ∈S, reg χ ρ = 0 ∧ ‖ρ - atPoint 1 t‖ ≤ 1/16) →
      ld χ a t ≤ C * ht q t + pole χ a t - ∑ ρ ∈ S, hit a t ρ

lemma ld_trig (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    0 ≤ 3*ld (1 : DirichletCharacter ℂ 1) a 0 + 4*ld χ a t + ld (χ^2) a (2*t) := by
  simpa [ld, atPoint, add_mul] using neg_logDeriv_trig_nonneg χ (σ:=1+a) (by linarith only [ha]) t

lemma ld_pair (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {a : ℝ} (ha : 0 < a) :
    0 ≤ ld (1 : DirichletCharacter ℂ 1) a 0 + ld χ a 0 := by
  simpa [ld, atPoint] using neg_logDeriv_zeta_add_LFunction_nonneg χ (σ:=1+a) (by linarith only [ha])

end
end SW12
end

-- Work12.LowPairConj
section
/- # Reflection of zeros for a nonprincipal real character

Use natural-order partial sums, so the reflection argument applies throughout
`0 < re s`, not just in the half-plane of absolute convergence.
-/

namespace SW12

open Complex Filter Finset
open scoped ComplexConjugate

private lemma conj_char_sum_div {q : ℕ} {χ : DirichletCharacter ℂ q} (h₂ : χ ^ 2 = 1)
    (s : ℂ) (Z : ℕ) :
    conj (∑ n ∈ Icc 1 Z, χ n / (n : ℂ) ^ s) = ∑ n ∈ Icc 1 Z, χ n / (n : ℂ) ^ conj s := by
  rw [map_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  have hc : conj (χ n) = χ n := conj_eq_iff_im.mpr (Siegel12.char_im_zero_of_sq_one h₂ n)
  rw [map_div₀, hc, cpow_conj (n : ℂ) s (by simp [Real.pi_ne_zero.symm]), conj_natCast]

/-- Conjugation commutes with the regularized L-function in the positive
half-plane for a nonprincipal character whose square is principal. -/
theorem reg_conj_of_sq_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (h₂ : χ ^ 2 = 1) {s : ℂ} (hs : 0 < s.re) :
    reg χ (conj s) = conj (reg χ s) := by
  simp only [reg, if_neg hχ]
  refine tendsto_nhds_unique (Siegel12.tendsto_char_sum_div hχ (s := conj s) hs) ?_
  simpa only [Function.comp_def, conj_char_sum_div h₂] using
    (continuous_conj.tendsto _).comp (Siegel12.tendsto_char_sum_div hχ hs)

/-- In particular a zero with positive real part reflects to ordinate `-t`. -/
theorem reg_atPoint_neg_eq_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (h₂ : χ ^ 2 = 1) {β t : ℝ} (hβ : 0 < β)
    (hz : reg χ (atPoint β t) = 0) : reg χ (atPoint β (-t)) = 0 := by
  have hpt : atPoint β (-t) = conj (atPoint β t) := by apply Complex.ext <;> simp
  rw [hpt, reg_conj_of_sq_one hχ h₂ (by simpa using hβ), hz, map_zero]

end SW12
end

-- Work12.LowPair
section
/- # Low nonreal zeros of a real character

At ordinate zero the logarithmic derivative sees both conjugate zeros. At
shift `16a` their combined scaled contribution is at least `512/305`, whereas
the zeta pole contributes exactly `1`.
-/

namespace SW12

/-- The bound `hit ≥ (16 / 305) / a`, scaled by the positive `16a`.
The denominator is bounded by `((17a)^2 + (4a)^2) = 305a²`. -/
private lemma low_pair_scaled_hit {a β u : ℝ} (ha : 0 < a) (hβ : β ≤ 1)
    (hd : 1 - β ≤ a) (hu : |u| ≤ 4 * a) :
    256 / 305 ≤ (16 * a) * hit (16 * a) 0 (atPoint β u) := by
  let d := 1 + 16 * a - β
  have hdl : 16 * a ≤ d := by dsimp [d]; linarith only [hβ]
  have hdu : d ≤ 17 * a := by dsimp [d]; linarith only [hd]
  have hdp : 0 < d := (by positivity : 0 < 16 * a).trans_le hdl
  have hd₂ := pow_le_pow_left₀ hdp.le hdu 2
  have hu₂ := pow_le_pow_left₀ (abs_nonneg u) hu 2
  rw [sq_abs] at hu₂
  have hhit : hit (16 * a) 0 (atPoint β u) = d / (d ^ 2 + u ^ 2) := by
    rw [hit, atPoint_sub, Complex.inv_re, Complex.normSq_apply]
    simp [d, pow_two]
  rw [hhit, ← mul_div_assoc, le_div_iff₀ (by positivity : 0 < d ^ 2 + u ^ 2)]
  linarith only [hd₂, hu₂, mul_le_mul_of_nonneg_left hdl ha.le]

/-- A nonreal zero of a nonprincipal real character at low height cannot lie
within `shift C q t / 20` of the line `re s = 1`. -/
theorem low_pair_exclusion {C : ℝ} (hC : 1 ≤ C) (hU : LandauUpper C) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (h₂ : χ ^ 2 = 1) (β t : ℝ)
    (ht : t ≠ 0) (hs : |t| ≤ 4 * shift C q t) (hz : reg χ (atPoint β t) = 0) :
    β ≤ 1 - shift C q t / 20 := by
  classical
  let a := shift C q t
  change |t| ≤ 4 * a at hs
  change β ≤ 1 - a / 20
  by_contra! hnear
  have ha : 0 < a := shift_pos hC q t
  have hsmall : a ≤ 1 / 100000 := shift_small hC q t
  have hA : 0 < 16 * a := by positivity
  have hA₁₆ : 16 * a ≤ 1 / 16 := by linarith only [hsmall]
  have hβ : β < 1 := by
    by_contra! hg
    exact reg_ne_zero_of_one_le_re χ (s := atPoint β t) (by simpa using hg) hz
  have hz' := reg_atPoint_neg_eq_zero hχ h₂ (by linarith only [hnear, hsmall] : 0 < β) hz
  have hne : atPoint β t ≠ atPoint β (-t) := by
    intro he
    have hi := congrArg Complex.im he
    simp only [atPoint_im] at hi
    exact ht (by linarith only [hi])
  have hdist (u : ℝ) (hu : |u| ≤ 4 * a) : ‖atPoint β u - atPoint 1 0‖ ≤ 1 / 16 := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [Complex.sub_re, Complex.sub_im, atPoint_re, atPoint_im, sub_zero,
      abs_of_neg (sub_neg.mpr hβ)]
    linarith only [hu, hnear, hsmall]
  have hs' : |-t| ≤ 4 * a := by simpa only [abs_neg] using hs
  have Hζ := hU 1 1 (16 * a) 0 hA hA₁₆ ∅ (by simp)
  have Hχ := hU q χ (16 * a) 0 hA hA₁₆ {atPoint β t, atPoint β (-t)} (by
    intro ρ hρ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hρ
    rcases hρ with rfl | rfl
    · exact ⟨hz, hdist t hs⟩
    · exact ⟨hz', hdist (-t) hs'⟩)
  simp only [Finset.sum_empty, sub_zero] at Hζ
  rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using hne), Finset.sum_singleton,
    show pole χ (16 * a) 0 = 0 by simp [pole, hχ], add_zero] at Hχ
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hsum : hit (16 * a) 0 (atPoint β t) + hit (16 * a) 0 (atPoint β (-t)) ≤
      2 * (C * SW12.ht q t) + pole (1 : DirichletCharacter ℂ 1) (16 * a) 0 := by
    linarith only [ld_pair q χ hA, Hζ, Hχ, mul_le_mul_of_nonneg_left (ht_one_zero_le q t) hC₀,
      mul_le_mul_of_nonneg_left (ht_zero_le q t) hC₀]
  have hpζ : (16 * a) * pole (1 : DirichletCharacter ℂ 1) (16 * a) 0 = 1 := by
    rw [pole, if_pos rfl, ← mul_div_assoc]
    simp [pow_two, hA.ne']
  have hsize : a * (C * SW12.ht q t) = 1 / 100000 := shift_mul_C_ht hC q t
  have hd : 1 - β ≤ a := by linarith only [hnear, ha]
  linarith only [mul_le_mul_of_nonneg_left hsum hA.le, hpζ, hsize,
    low_pair_scaled_hit ha hβ.le hd hs, low_pair_scaled_hit ha hβ.le hd hs']

end SW12
end

-- Work12.TrigExclusion
section
/- # Zero exclusion from the trigonometric log-derivative inequality

A zero close to `1 + it` forces a negative contribution in `ld_trig` that the
pole terms cannot offset if `|t|` is large enough or `χ ^ 2` is nonprincipal.
-/

namespace SW12

/-- Away from height zero even a principal character contributes only a small pole term. -/
private lemma scaled_pole_le {q : ℕ} (χ : DirichletCharacter ℂ q) {a u : ℝ}
    (ha : 0 < a) (h : 4 * a ≤ |u| ∨ χ ≠ 1) : a * pole χ a u ≤ 1 / 16 := by
  classical
  by_cases hχ : χ = 1
  · have hhigh := h.resolve_right (fun hn ↦ hn hχ)
    have hs := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 4 * a) hhigh 2
    rw [sq_abs] at hs
    rw [pole, if_pos hχ, ← mul_div_assoc, div_le_iff₀ (by positivity : 0 < a ^ 2 + u ^ 2)]
    linarith only [hs, sq_nonneg a]
  · norm_num [pole, hχ]

/-- The trigonometric inequality excludes zeros close to one at high ordinate,
    or at any ordinate if the square of the character is nonprincipal. -/
theorem trig_exclusion {C : ℝ} (hC : 1 ≤ C) (hU : LandauUpper C) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (β t : ℝ) (hρ : reg χ (atPoint β t) = 0)
    (hcase : 4 * shift C q t ≤ |t| ∨ χ ^ 2 ≠ 1) : β ≤ 1 - shift C q t / 20 := by
  classical
  let a := shift C q t
  change 4 * a ≤ |t| ∨ χ ^ 2 ≠ 1 at hcase
  change β ≤ 1 - a / 20
  by_contra! hnear
  have ha : 0 < a := shift_pos hC q t
  have ha16 : a ≤ 1 / 16 := (shift_small hC q t).trans (by norm_num)
  have hβ : β < 1 := by
    by_contra! hg
    exact reg_ne_zero_of_one_le_re χ (s := atPoint β t) (by simpa using hg) hρ
  have hdist : ‖atPoint β t - atPoint 1 t‖ ≤ 1 / 16 := by
    rw [atPoint_sub, sub_self, atPoint_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (sub_neg.mpr hβ)]
    linarith only [hnear, ha16]
  have hhit : 20 / 21 ≤ a * hit a t (atPoint β t) := by
    rw [hit, atPoint_sub, sub_self, atPoint_zero, ← Complex.ofReal_inv, Complex.ofReal_re,
      ← div_eq_mul_inv]
    apply (le_div_iff₀ (by linarith only [ha, hβ] : 0 < 1 + a - β)).2
    linarith only [hnear]

  have Hζ := hU 1 1 a 0 ha ha16 ∅ (by simp)
  have Hχ := hU q χ a t ha ha16 {atPoint β t} (by simpa using And.intro hρ hdist)
  have Hχ₂ := hU q (χ ^ 2) a (2 * t) ha ha16 ∅ (by simp)
  simp only [Finset.sum_empty, sub_zero] at Hζ Hχ₂
  simp only [Finset.sum_singleton] at Hχ
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hub : 0 ≤ 9 * (C * ht q t) + 3 * pole (1 : DirichletCharacter ℂ 1) a 0 +
      4 * pole χ a t + pole (χ ^ 2) a (2 * t) - 4 * hit a t (atPoint β t) := by
    linarith only [ld_trig q χ ha t, Hζ, Hχ, Hχ₂,
      mul_le_mul_of_nonneg_left (ht_one_zero_le q t) hC₀,
      mul_le_mul_of_nonneg_left (ht_double_le q t) hC₀]

  have hpζ : a * pole (1 : DirichletCharacter ℂ 1) a 0 = 1 := by
    rw [pole, if_pos rfl, ← mul_div_assoc]
    simp [pow_two, ha.ne']
  have hpχ : a * pole χ a t ≤ 1 / 16 := by
    apply scaled_pole_le χ ha
    exact hcase.imp id fun hn hχ ↦ hn (by simp [hχ])
  have hp₂ : a * pole (χ ^ 2) a (2 * t) ≤ 1 / 16 := by
    apply scaled_pole_le _ ha
    refine hcase.imp (fun h ↦ ?_) id
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [h, abs_nonneg t]
  have hsize : a * (C * ht q t) = 1 / 100000 := shift_mul_C_ht hC q t
  linarith only [mul_nonneg ha.le hub, hsize, hpζ, hpχ, hp₂, hhit]

end SW12
end

-- Work12.Positive
section
/-
# Positivity of a four-factor Dirichlet convolution

At each prime, group the four factors as `(ζ ∗ f) ∗ (g ∗ (f · g))`,
interchanging `f` and `g` if necessary. The second pair is the pointwise
`g`-twist of the first. Their coefficients at prime powers are nonnegative
in the chosen order, even when one or both characters vanish at the prime.
-/

namespace Siegel12

open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta

noncomputable section

/-- The hypotheses on the underlying functions; there is no prescribed value at zero. -/
structure IsSignCharacter (f : ℕ → ℝ) : Prop where
  map_one : f 1 = 1
  map_mul : ∀ a b, f (a * b) = f a * f b
  values : ∀ n, f n = 0 ∨ f n = 1 ∨ f n = -1

variable {f g : ℕ → ℝ}

private lemma IsSignCharacter.map_pow (hf : IsSignCharacter f) (n k : ℕ) :
    f (n ^ k) = f n ^ k :=
  (⟨⟨f, hf.map_one⟩, hf.map_mul⟩ : ℕ →* ℝ).map_pow n k

private lemma IsSignCharacter.isMultiplicative (hf : IsSignCharacter f) :
    (toArithmeticFunction f).IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨?_, ?_⟩
  · simp [toArithmeticFunction, hf.map_one]
  · intro m n hm hn _
    simp [toArithmeticFunction, hm, hn, hf.map_mul]

/-- The coefficient at `n` of `ζ ∗ f ∗ g ∗ (f · g)`. Here `∗` denotes Dirichlet
convolution and `·` is pointwise multiplication. -/
def fourCoeff (f g : ℕ → ℝ) : ArithmeticFunction ℝ :=
  let F := toArithmeticFunction f
  let G := toArithmeticFunction g
  ((ζ : ArithmeticFunction ℝ) * F) * (G * (F.pmul G))

lemma fourCoeff_comm (f g : ℕ → ℝ) : fourCoeff f g = fourCoeff g f := by
  simp only [fourCoeff, pmul_comm (toArithmeticFunction g) (toArithmeticFunction f)]
  ac_rfl

lemma fourCoeff_isMultiplicative (hf : IsSignCharacter f) (hg : IsSignCharacter g) :
    (fourCoeff f g).IsMultiplicative :=
  (isMultiplicative_zeta.natCast.mul hf.isMultiplicative).mul
    (hg.isMultiplicative.mul (hf.isMultiplicative.pmul hg.isMultiplicative))

/-- Pull the complete multiplicative twist out of the divisor sum. -/
private lemma twisted_pair (hg : IsSignCharacter g) (n : ℕ) :
    (toArithmeticFunction g * (toArithmeticFunction f).pmul (toArithmeticFunction g)) n =
      g n * ((ζ : ArithmeticFunction ℝ) * toArithmeticFunction f) n := by
  simp only [mul_apply, mul_sum]
  refine sum_congr rfl fun d hd ↦ ?_
  have hd₁ := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hd
  have hd₂ := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hd
  rw [← (Nat.mem_divisorsAntidiagonal.mp hd).1, hg.map_mul]
  rw [pmul_apply]
  simp [toArithmeticFunction, hd₁, hd₂]
  ring

private lemma first_pair_pow (hf : IsSignCharacter f) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((ζ : ArithmeticFunction ℝ) * toArithmeticFunction f) (p ^ k) =
      ∑ i ∈ range (k + 1), f p ^ i := by
  rw [coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
  simp [toArithmeticFunction, hp.ne_zero, hf.map_pow]

/-- When `x = -1`, the geometric sum vanishes for odd `k`, so even a negative
`y` causes no sign problem. The other two cases have `0 ≤ x ≤ y`. -/
private lemma twisted_geom_nonneg {x y : ℝ} (hx : x = 0 ∨ x = 1 ∨ x = -1)
    (hxy : x ≤ y) (k : ℕ) : 0 ≤ y ^ k * ∑ i ∈ range (k + 1), x ^ i := by
  rcases hx with rfl | rfl | rfl
  · exact mul_nonneg (pow_nonneg hxy k) (sum_nonneg fun i _ ↦ pow_nonneg le_rfl i)
  · exact mul_nonneg (pow_nonneg (zero_le_one.trans hxy) k)
      (sum_nonneg fun i _ ↦ pow_nonneg zero_le_one i)
  · rw [neg_one_geom_sum]
    by_cases hk : Even k
    · simpa [Nat.even_add_one, hk] using hk.pow_nonneg y
    · simp [Nat.even_add_one, hk]

private lemma fourCoeff_prime_pow_of_le (hf : IsSignCharacter f) (hg : IsSignCharacter g)
    {p : ℕ} (hp : p.Prime) (hfg : f p ≤ g p) (k : ℕ) : 0 ≤ fourCoeff f g (p ^ k) := by
  rw [fourCoeff, mul_apply]
  refine sum_nonneg fun d hd ↦ ?_
  obtain ⟨a, _, ha⟩ := (Nat.mem_divisors_prime_pow hp k).mp
    (Nat.fst_mem_divisors_of_mem_antidiagonal hd)
  obtain ⟨b, _, hb⟩ := (Nat.mem_divisors_prime_pow hp k).mp
    (Nat.snd_mem_divisors_of_mem_antidiagonal hd)
  rw [ha, hb, twisted_pair hg, hg.map_pow, first_pair_pow hf hp, first_pair_pow hf hp]
  have hf₁ : f p ≤ 1 := by rcases hf.values p with h | h | h <;> simp [h]
  exact mul_nonneg (by simpa using twisted_geom_nonneg (hf.values p) hf₁ a)
    (twisted_geom_nonneg (hf.values p) hfg b)

/-- Coefficientwise positivity; the order of grouping the factors can depend on `p`. -/
theorem fourCoeff_nonneg (hf : IsSignCharacter f) (hg : IsSignCharacter g) (n : ℕ) :
    0 ≤ fourCoeff f g n := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    rcases le_total (f p) (g p) with h | h
    · exact fourCoeff_prime_pow_of_le hf hg hp h k
    · rw [fourCoeff_comm]
      exact fourCoeff_prime_pow_of_le hg hf hp h k
  | coprime a b _ _ hab ha hb =>
    rw [(fourCoeff_isMultiplicative hf hg).map_mul_of_coprime hab]
    exact mul_nonneg ha hb

/-- The four-variable hyperbolic sum, written as a box sum with a product cutoff. -/
def hyper (N : ℕ) (a : ℕ → ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, ∑ k ∈ Icc 1 N, ∑ l ∈ Icc 1 N,
    if i * j * k * l ≤ N then a i j k l else 0

/-- Expand one weighted convolution by summing over the fibers of multiplication. -/
private lemma sum_mul_weight (N : ℕ) (A B : ArithmeticFunction ℝ) (V : ℕ → ℝ) :
    ∑ n ∈ Icc 1 N, (A * B) n * V n =
      ∑ d ∈ Icc 1 N ×ˢ Icc 1 N, if d.1 * d.2 ∈ Icc 1 N then
        A d.1 * B d.2 * V (d.1 * d.2) else 0 := by
  have hS : Ioc 0 N = Icc 1 N := (Icc_add_one_left_eq_Ioc 0 N).symm
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ d ∈ Icc 1 N ×ˢ Icc 1 N,
        if d.1 * d.2 = n then A d.1 * B d.2 * V n else 0 := by
      refine sum_congr rfl fun n hn ↦ ?_
      obtain ⟨hn₁, hnN⟩ := mem_Icc.mp hn
      rw [mul_apply, sum_mul, Nat.divisorsAntidiagonal_eq_prod_filter_of_le
        (Nat.one_le_iff_ne_zero.mp hn₁) hnN, hS, sum_filter]
    _ = _ := by rw [sum_comm]; simp only [sum_ite_eq]

/-- The part of the product already accounted for is `r`. Including the lower
bound in the test makes this definition work also for the unused prefix `r = 0`. -/
private def prefixSum (N : ℕ) (W : ℕ → ℝ) (r : ℕ) (A : ArithmeticFunction ℝ) : ℝ :=
  ∑ n ∈ Icc 1 N, A n * (if r * n ∈ Icc 1 N then W (r * n) else 0)

private lemma mem_box_of_mul_mem {r n N : ℕ} (h : r * n ∈ Icc 1 N) : n ∈ Icc 1 N := by
  obtain ⟨h₁, hN⟩ := mem_Icc.mp h
  exact mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left h₁,
    (Nat.le_mul_of_pos_left n (Nat.pos_of_mul_pos_right h₁)).trans hN⟩

private lemma prefixSum_mul (N : ℕ) (W : ℕ → ℝ) (r : ℕ) (A B : ArithmeticFunction ℝ) :
    prefixSum N W r (A * B) = ∑ i ∈ Icc 1 N, A i * prefixSum N W (r * i) B := by
  unfold prefixSum
  rw [sum_mul_weight, sum_product]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i * j ∈ Icc 1 N
  · simp [hij, mul_assoc]
  · have hrij : r * (i * j) ∉ Icc 1 N := fun h ↦ hij (mem_box_of_mul_mem h)
    simp [hij, hrij, mul_assoc]

/-- Collect an arbitrary separable summand by the product of its four indices.
No multiplicativity or positivity is needed for this identity. -/
theorem hyper_eq_sum_convolution (N : ℕ) (a b c d W : ℕ → ℝ) :
    hyper N (fun i j k l ↦ a i * b j * c k * d l * W (i * j * k * l)) =
      ∑ n ∈ Icc 1 N, ((toArithmeticFunction a * toArithmeticFunction b) *
        (toArithmeticFunction c * toArithmeticFunction d)) n * W n := by
  symm
  calc
    _ = prefixSum N W 1 ((toArithmeticFunction a * toArithmeticFunction b) *
          (toArithmeticFunction c * toArithmeticFunction d)) := by
      unfold prefixSum
      exact sum_congr rfl fun n hn ↦ by simp [hn]
    _ = _ := by
      rw [mul_assoc (toArithmeticFunction a) (toArithmeticFunction b)]
      simp only [prefixSum_mul]
      simp only [prefixSum, hyper, one_mul, mul_sum]
      refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦
        sum_congr rfl fun k hk ↦ sum_congr rfl fun l hl ↦ ?_
      have hpos : 1 ≤ i * j * k * l := Nat.mul_pos
        (Nat.mul_pos (Nat.mul_pos (mem_Icc.mp hi).1 (mem_Icc.mp hj).1) (mem_Icc.mp hk).1)
        (mem_Icc.mp hl).1
      have hne {n : ℕ} (h : n ∈ Icc 1 N) : n ≠ 0 := Nat.one_le_iff_ne_zero.mp (mem_Icc.mp h).1
      simp only [toArithmeticFunction, coe_mk, if_neg (hne hi), if_neg (hne hj),
        if_neg (hne hk), if_neg (hne hl), mem_Icc, hpos, true_and, mul_ite, mul_zero]
      simp only [mul_assoc]

/-- The precise link between the requested tuple sum and the arithmetic coefficients. -/
theorem hyper_eq_sum_fourCoeff (N : ℕ) (f g W : ℕ → ℝ) :
    hyper N (fun i j k l ↦ f j * g k * (f l * g l) * W (i * j * k * l)) =
      ∑ n ∈ Icc 1 N, fourCoeff f g n * W n := by
  have hζ : toArithmeticFunction (fun _ ↦ (1 : ℝ)) = (ζ : ArithmeticFunction ℝ) := by
    ext n
    by_cases hn : n = 0 <;> simp [toArithmeticFunction, hn]
  have hfg : toArithmeticFunction (fun n ↦ f n * g n) =
      (toArithmeticFunction f).pmul (toArithmeticFunction g) := by
    ext n
    rw [pmul_apply]
    by_cases hn : n = 0 <;> simp [toArithmeticFunction, hn]
  simpa only [one_mul, hζ, hfg, fourCoeff] using
    hyper_eq_sum_convolution N (fun _ ↦ 1) f g (fun n ↦ f n * g n) W

/-- Weighted positivity for any two completely multiplicative sign characters. -/
theorem hyper_ge_one (hf : IsSignCharacter f) (hg : IsSignCharacter g) {W : ℕ → ℝ}
    (hW : ∀ n, 0 ≤ W n) (hW₁ : W 1 = 1) {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ hyper N (fun i j k l ↦ f j * g k * (f l * g l) * W (i * j * k * l)) := by
  rw [hyper_eq_sum_fourCoeff]
  have h := single_le_sum (f := fun n ↦ fourCoeff f g n * W n)
    (fun n _ ↦ mul_nonneg (fourCoeff_nonneg hf hg n) (hW n)) (mem_Icc.mpr ⟨le_rfl, hN⟩)
  simpa only [(fourCoeff_isMultiplicative hf hg).map_one, hW₁, mul_one] using h

/-- Specialization to `(i*j*k*l)^(-β)`; `β` may be any real number. -/
theorem hyper_rpow_ge_one (hf : IsSignCharacter f) (hg : IsSignCharacter g) (β : ℝ)
    {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ hyper N (fun i j k l ↦ f j * g k * (f l * g l) * ((i * j * k * l : ℕ) : ℝ) ^ (-β)) :=
  hyper_ge_one hf hg (fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) (-β)) (by simp) hN

/-- A real Dirichlet character, pulled back to `ℕ`, satisfies the abstract hypotheses. -/
theorem isSignCharacter_dirichletCharacter {q : ℕ} (χ : DirichletCharacter ℝ q) :
    IsSignCharacter (fun n : ℕ ↦ χ n) := by
  refine ⟨by simp, fun a b ↦ by simp, ?_⟩
  intro n
  by_cases hu : IsUnit (n : ZMod q)
  · right
    apply (abs_eq (zero_le_one : (0 : ℝ) ≤ 1)).mp
    simpa [Real.norm_eq_abs] using χ.unit_norm_eq_one hu.unit
  · exact Or.inl (χ.map_nonunit hu)

/-- The real-part adapter when a real-valued character is represented with codomain `ℂ`.
Only its values on natural arguments are used. -/
theorem isSignCharacter_re_of_im_zero {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : ∀ n : ℕ, (χ n).im = 0) : IsSignCharacter (fun n : ℕ ↦ (χ n).re) := by
  refine ⟨by simp, fun a b ↦ by simp [Complex.mul_re, hχ], ?_⟩
  intro n
  by_cases hu : IsUnit (n : ZMod q)
  · right
    apply (abs_eq (zero_le_one : (0 : ℝ) ≤ 1)).mp
    have he : ((χ n).re : ℂ) = χ n := Complex.ext rfl (hχ n).symm
    calc
      |(χ n).re| = ‖((χ n).re : ℂ)‖ := by simp [Real.norm_eq_abs]
      _ = 1 := by rw [he]; exact χ.unit_norm_eq_one hu.unit
  · simp [χ.map_nonunit hu]

/-- The two moduli need not agree. The third character value is the pointwise
product on natural arguments, so no change of modulus is required. -/
theorem dirichletCharacter_hyper_rpow_ge_one {q₁ q₂ : ℕ} (χ₁ : DirichletCharacter ℝ q₁)
    (χ₂ : DirichletCharacter ℝ q₂) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ hyper N (fun i j k l ↦ χ₁ j * χ₂ k * (χ₁ l * χ₂ l) * ((i * j * k * l : ℕ) : ℝ) ^ (-β)) :=
  hyper_rpow_ge_one (isSignCharacter_dirichletCharacter χ₁) (isSignCharacter_dirichletCharacter χ₂)
    β hN

end

end Siegel12
end

-- Work12.Harmonic
section
/-
# Real power sums at real cutoffs

For `0 ≤ β < 1`, subtracting the primitive `x^(1-β)/(1-β)` from the power
sum gives a remainder. At positive integers these remainders are nonincreasing;
subtracting the last summand gives nondecreasing lower bounds. These brackets
also control the error on the last partial unit interval at a real cutoff.

* `abs_powerSumRemainder_sub_constant_le` gives a uniform `y ^ (-β)` error;
  `exists_powerSum_approx` states the result on `[9/10, 1)` using the raw sum.
* `abs_powerSumRemainder_sub_le` and `abs_powerSumRemainder_le` give the
  two-cut estimate and a bound on its explicit finite coefficient.
* `powerSum_le_mul_one_add_log` and `sum_Icc_rpow_neg_le_mul_one_add_log`
  give the elementary logarithmic bound at real and natural cutoffs.
-/

namespace Siegel12

open Finset Filter MeasureTheory
open scoped Topology

noncomputable section

/-- The sum of `n ^ (-β)` over the positive integers up to a real cutoff `y`. -/
def powerSum (β y : ℝ) : ℝ := ∑ n ∈ Icc 1 ⌊y⌋₊, (n : ℝ) ^ (-β)

/-- The primitive used as the main term of `powerSum` for `β < 1`. -/
def powerSumMain (β y : ℝ) : ℝ := y ^ (1 - β) / (1 - β)

/-- The coefficient obtained by centering the sum at a finite real cutoff. -/
def powerSumRemainder (β y : ℝ) : ℝ := powerSum β y - powerSumMain β y

/-- The infimum of the remainders at the positive integers. For `0 < β < 1`
this is their limit, and it does not depend on a choice of outer cutoff. -/
def powerSumConstant (β : ℝ) : ℝ := ⨅ n : ℕ, powerSumRemainder β (n + 1 : ℕ)

@[simp] theorem powerSum_natCast (β : ℝ) (n : ℕ) :
    powerSum β n = ∑ k ∈ Icc 1 n, (k : ℝ) ^ (-β) := by
  simp only [powerSum, Nat.floor_natCast]

private lemma powerSum_succ (β : ℝ) (n : ℕ) :
    powerSum β (n + 1 : ℕ) = powerSum β n + ((n + 1 : ℕ) : ℝ) ^ (-β) := by
  rw [powerSum_natCast, powerSum_natCast, sum_Icc_succ_top (Nat.le_add_left 1 n)]

/-- The integral of the decreasing function `x ^ (-β)` lies between its
right- and left-endpoint rectangles. -/
private lemma main_increment {β a b : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1)
    (ha : 0 < a) (hab : a ≤ b) :
    (b - a) * b ^ (-β) ≤ powerSumMain β b - powerSumMain β a ∧
      powerSumMain β b - powerSumMain β a ≤ (b - a) * a ^ (-β) := by
  have hr : -1 < -β := by linarith
  have hi : IntervalIntegrable (fun x : ℝ ↦ x ^ (-β)) volume a b :=
    intervalIntegral.intervalIntegrable_rpow' hr
  have he : (∫ x in a..b, x ^ (-β)) = powerSumMain β b - powerSumMain β a := by
    rw [integral_rpow (Or.inl hr), show -β + 1 = 1 - β by ring, sub_div]
    rfl
  rw [← he]
  constructor
  · simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := b ^ (-β))) hi
        (fun x hx ↦ Real.rpow_le_rpow_of_nonpos (ha.trans_le hx.1) hx.2 (neg_nonpos.mpr hβ))
  · simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hab hi (intervalIntegrable_const (c := a ^ (-β)))
        (fun x hx ↦ Real.rpow_le_rpow_of_nonpos ha hx.1 (neg_nonpos.mpr hβ))

-- Endpoints of the bracket with right endpoint at the integer `n + 1`.
private def lower (β : ℝ) (n : ℕ) : ℝ := powerSum β n - powerSumMain β (n + 1 : ℕ)
private def upper (β : ℝ) (n : ℕ) : ℝ := powerSumRemainder β (n + 1 : ℕ)

private lemma upper_eq (β : ℝ) (n : ℕ) :
    upper β n = lower β n + ((n + 1 : ℕ) : ℝ) ^ (-β) := by
  rw [upper, powerSumRemainder, lower, powerSum_succ]
  ring

private lemma bracket_step {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (n : ℕ) :
    lower β n ≤ lower β (n + 1) ∧ upper β (n + 1) ≤ upper β n := by
  have hab : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (n + 1)
  have hi := main_increment hβ hβ' (by positivity) hab
  have hlen : ((n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
  rw [hlen, one_mul, one_mul] at hi
  constructor
  · unfold lower
    rw [powerSum_succ β n]
    linarith only [hi.2]
  · unfold upper powerSumRemainder
    rw [powerSum_succ β (n + 1)]
    linarith only [hi.1]

private lemma lower_le_upper {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (m n : ℕ) :
    lower β m ≤ upper β n := by
  have hL := monotone_nat_of_le_succ fun k ↦ (bracket_step hβ hβ' k).1
  have hU := antitone_nat_of_succ_le fun k ↦ (bracket_step hβ hβ' k).2
  refine (hL (le_max_left m n)).trans (le_trans ?_ (hU (le_max_right m n)))
  rw [upper_eq]
  exact le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private lemma constant_bracket {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (n : ℕ) :
    lower β n ≤ powerSumConstant β ∧ powerSumConstant β ≤ upper β n := by
  change lower β n ≤ ⨅ k, upper β k ∧ (⨅ k, upper β k) ≤ upper β n
  exact ⟨le_ciInf (lower_le_upper hβ hβ' n),
    ciInf_le ⟨lower β 0, fun _ ⟨k, hk⟩ ↦ hk ▸ lower_le_upper hβ hβ' 0 k⟩ n⟩

-- At a real cutoff, the unused part of the last unit interval contributes
-- between zero and one rectangle of height `y ^ (-β)`.
private lemma remainder_sub_lower {β y : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (hy : 1 ≤ y) :
    0 ≤ powerSumRemainder β y - lower β ⌊y⌋₊ ∧
      powerSumRemainder β y - lower β ⌊y⌋₊ ≤ y ^ (-β) := by
  let b : ℝ := ((⌊y⌋₊ + 1 : ℕ) : ℝ)
  have hy₀ : 0 < y := zero_lt_one.trans_le hy
  have hyb : y ≤ b := (Nat.lt_succ_floor y).le
  have hlen : b - y ≤ 1 := by
    dsimp [b]
    push_cast
    linarith only [Nat.floor_le hy₀.le]
  have he : powerSumRemainder β y - lower β ⌊y⌋₊ = powerSumMain β b - powerSumMain β y := by
    simp only [powerSumRemainder, lower, powerSum, Nat.floor_natCast, b]
    ring
  rw [he]
  obtain ⟨hl, hu⟩ := main_increment hβ hβ' hy₀ hyb
  refine ⟨(mul_nonneg (sub_nonneg.mpr hyb) (Real.rpow_nonneg (hy₀.le.trans hyb) _)).trans hl,
    hu.trans ?_⟩
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hlen (Real.rpow_nonneg hy₀.le (-β))

/-- Uniform approximation with absolute error constant **one**, at every real cutoff. -/
theorem abs_powerSumRemainder_sub_constant_le {β y : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1)
    (hy : 1 ≤ y) : |powerSumRemainder β y - powerSumConstant β| ≤ y ^ (-β) := by
  obtain ⟨hl, hu⟩ := constant_bracket hβ hβ' ⌊y⌋₊
  rw [upper_eq] at hu
  obtain ⟨h₀, h₁⟩ := remainder_sub_lower hβ hβ' hy
  have hpow := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hy) (Nat.lt_succ_floor y).le
    (neg_nonpos.mpr hβ)
  exact abs_le.mpr ⟨by linarith only [h₀, hu, hpow], by linarith only [h₁, hl]⟩

/-- Explicit bounds on the limiting coefficient, from the first integer bracket. -/
theorem powerSumConstant_mem_Icc {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) :
    powerSumConstant β ∈ Set.Icc (-(1 / (1 - β))) (1 - 1 / (1 - β)) := by
  simpa [Set.mem_Icc, lower, upper, powerSumRemainder, powerSum, powerSumMain] using
    constant_bracket hβ hβ' 0

/-- The coefficient is bounded independently of the cutoff. -/
theorem abs_powerSumConstant_le {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) :
    |powerSumConstant β| ≤ 1 / (1 - β) := by
  obtain ⟨hl, hu⟩ := powerSumConstant_mem_Icc hβ hβ'
  have hrec : 1 ≤ 1 / (1 - β) := (le_div_iff₀ (sub_pos.mpr hβ')).mpr (by linarith)
  exact abs_le.mpr ⟨hl, by linarith⟩

/-- Two-cut estimate: one may use the explicit finite coefficient at any outer
real cutoff `X ≥ y`, with absolute error constant two. -/
theorem abs_powerSumRemainder_sub_le {β y X : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1)
    (hy : 1 ≤ y) (hyX : y ≤ X) :
    |powerSumRemainder β y - powerSumRemainder β X| ≤ 2 * y ^ (-β) := by
  have hy' := abs_powerSumRemainder_sub_constant_le hβ hβ' hy
  have hX := abs_powerSumRemainder_sub_constant_le hβ hβ' (hy.trans hyX)
  have hpow := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hy) hyX (neg_nonpos.mpr hβ)
  calc
    _ ≤ |powerSumRemainder β y - powerSumConstant β| +
        |powerSumConstant β - powerSumRemainder β X| := abs_sub_le _ _ _
    _ ≤ 2 * y ^ (-β) := by rw [abs_sub_comm (powerSumConstant β)]; linarith

/-- An outer finite coefficient costs at most one more than the bound on the
limiting coefficient (in particular, at most `1/(1-β) + 2`). -/
theorem abs_powerSumRemainder_le {β X : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (hX : 1 ≤ X) :
    |powerSumRemainder β X| ≤ 1 / (1 - β) + 1 := by
  have hpow : X ^ (-β) ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow_of_nonpos zero_lt_one hX (neg_nonpos.mpr hβ)
  calc
    _ = |powerSumRemainder β X - powerSumConstant β + powerSumConstant β| := by rw [sub_add_cancel]
    _ ≤ |powerSumRemainder β X - powerSumConstant β| + |powerSumConstant β| := abs_add_le _ _
    _ ≤ 1 / (1 - β) + 1 := by
      linarith only [abs_powerSumRemainder_sub_constant_le hβ hβ' hX, abs_powerSumConstant_le hβ hβ', hpow]

/-- For `0 < β < 1`, the centered sums approach the coefficient even along real cutoffs. -/
theorem tendsto_powerSumRemainder {β : ℝ} (hβ : 0 < β) (hβ' : β < 1) :
    Tendsto (powerSumRemainder β) atTop (𝓝 (powerSumConstant β)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) _ (tendsto_rpow_neg_atTop hβ)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
  simpa only [Real.dist_eq] using abs_powerSumRemainder_sub_constant_le hβ.le hβ' hy

/-- The uniform approximation on `[9/10, 1)`, stated without auxiliary definitions. -/
theorem exists_powerSum_approx (β : ℝ) (hβ : β ∈ Set.Ico (9 / 10 : ℝ) 1) :
    ∃ c : ℝ, |c| ≤ 1 / (1 - β) ∧ ∀ y : ℝ, 1 ≤ y →
      |(∑ n ∈ Icc 1 ⌊y⌋₊, (n : ℝ) ^ (-β)) - y ^ (1 - β) / (1 - β) - c| ≤ y ^ (-β) := by
  have h₀ : 0 ≤ β := (by norm_num : (0 : ℝ) ≤ 9 / 10).trans hβ.1
  exact ⟨powerSumConstant β, abs_powerSumConstant_le h₀ hβ.2,
    fun _ hy ↦ abs_powerSumRemainder_sub_constant_le h₀ hβ.2 hy⟩

/-- Elementary harmonic upper bound. Only `β ≤ 1` is needed here. -/
theorem powerSum_le_mul_one_add_log {β y : ℝ} (hβ : β ≤ 1) (hy : 1 ≤ y) :
    powerSum β y ≤ y ^ (1 - β) * (1 + Real.log y) := by
  have hy₀ := zero_le_one.trans hy
  calc
    powerSum β y ≤ ∑ n ∈ Icc 1 ⌊y⌋₊, y ^ (1 - β) * (n : ℝ)⁻¹ := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
      have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans_le hn₁)
      have hny : (n : ℝ) ≤ y := (Nat.cast_le.mpr hn₂).trans (Nat.floor_le hy₀)
      calc
        (n : ℝ) ^ (-β) = (n : ℝ) ^ (1 - β) * (n : ℝ)⁻¹ := by
          rw [show -β = (1 - β) - 1 by ring, Real.rpow_sub_one hn₀.ne', div_eq_mul_inv]
        _ ≤ y ^ (1 - β) * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hn₀.le hny (sub_nonneg.mpr hβ)) (inv_nonneg.mpr hn₀.le)
    _ = y ^ (1 - β) * (harmonic ⌊y⌋₊ : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_floor_le_one_add_log y hy) (Real.rpow_nonneg hy₀ _)

/-- The logarithmic upper bound for an integer cutoff, also valid for the empty sum at `N = 0`. -/
theorem sum_Icc_rpow_neg_le_mul_one_add_log {β : ℝ} (hβ : β ≤ 1) (N : ℕ) :
    (∑ n ∈ Icc 1 N, (n : ℝ) ^ (-β)) ≤ (N : ℝ) ^ (1 - β) * (1 + Real.log N) := by
  cases N with
  | zero => simpa using Real.rpow_nonneg (le_refl (0 : ℝ)) (1 - β)
  | succ n =>
    simpa only [powerSum_natCast] using
      powerSum_le_mul_one_add_log (y := ((n + 1 : ℕ) : ℝ)) hβ (by exact_mod_cast Nat.le_add_left 1 n)

end

end Siegel12
end

-- Work12.Tail
section
/-
# A box truncation of the four-variable hyperbolic sum

The complement of the box in the three coefficient variables is split according
to the first coordinate exceeding `Z`. On each such slab the product cutoff
leaves a single interval on the large axis. Finite summation by parts on that
interval saves `Z ^ (-β)` without taking absolute values of its coefficients.
-/

namespace Siegel12

open Finset

noncomputable section

/-- Restrict the three coefficient variables to `[1,Z]`, summing the remaining
variable over its full range under the product cutoff. -/
def boxHyper (N Z : ℕ) (f g h : ℕ → ℝ) (β : ℝ) : ℝ :=
  ∑ j ∈ Icc 1 Z, ∑ k ∈ Icc 1 Z, ∑ l ∈ Icc 1 Z,
    ((f j * g k * h l) * ((j * k * l : ℕ) : ℝ) ^ (-β)) *
      ∑ i ∈ Icc 1 (N / (j * k * l)), (i : ℝ) ^ (-β)

private def wt (β : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-β)

private lemma wt_nonneg (β : ℝ) (n : ℕ) : 0 ≤ wt β n :=
  Real.rpow_nonneg (Nat.cast_nonneg n) _

private lemma wt_mul (β : ℝ) (a b : ℕ) : wt β (a * b) = wt β a * wt β b := by
  simp only [wt, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

/-- Finite Abel bound. In the induction, subtract the boundary term `A m * w m`;
its increment then involves only the *old* partial sum and the drop in weight. -/
private lemma abel_Ioc {c w : ℕ → ℝ} {Q : ℝ} {Z : ℕ}
    (hc : ∀ b, |∑ n ∈ Ioc Z b, c n| ≤ Q) (hw : ∀ n, 0 ≤ w n)
    (hdec : ∀ n, Z ≤ n → w (n + 1) ≤ w n) (M : ℕ) :
    |∑ n ∈ Ioc Z M, c n * w n| ≤ Q * w Z := by
  let A (m : ℕ) := ∑ n ∈ Ioc Z m, c n
  let B (m : ℕ) := ∑ n ∈ Ioc Z m, c n * w n
  have hQ := (abs_nonneg _).trans (hc Z)
  by_cases hM : Z ≤ M
  · have H : |B M - A M * w M| ≤ Q * (w Z - w M) := by
      induction M, hM using Nat.le_induction with
      | base => simp [A, B]
      | succ m hm ih =>
        have hd := sub_nonneg.mpr (hdec m hm)
        have he : B (m + 1) - A (m + 1) * w (m + 1) =
            (B m - A m * w m) + A m * (w m - w (m + 1)) := by
          simp only [A, B, sum_Ioc_succ_top hm]
          ring
        rw [he]
        calc
          _ ≤ |B m - A m * w m| + |A m * (w m - w (m + 1))| := abs_add_le ..
          _ ≤ Q * (w Z - w m) + Q * (w m - w (m + 1)) := by
            rw [abs_mul, abs_of_nonneg hd]
            exact add_le_add ih (mul_le_mul_of_nonneg_right (hc m) hd)
          _ = _ := by ring
    calc
      |B M| = |(B M - A M * w M) + A M * w M| := by rw [sub_add_cancel]
      _ ≤ |B M - A M * w M| + |A M * w M| := abs_add_le ..
      _ ≤ Q * (w Z - w M) + Q * w M := by
        rw [abs_mul, abs_of_nonneg (hw M)]
        exact add_le_add H (mul_le_mul_of_nonneg_right (hc M) (hw M))
      _ = _ := by ring
  · simpa only [Ioc_eq_empty_of_le (le_of_not_ge hM), sum_empty, abs_zero] using
      (mul_nonneg hQ (hw Z))

/-- The common hyperbolic cutoff with arbitrary domains for the three
coefficient variables. Keeping `i` innermost makes the small cube `boxHyper`. -/
private def region (N : ℕ) (β : ℝ) (s t u : Finset ℕ) (f g h : ℕ → ℝ) : ℝ :=
  ∑ j ∈ s, ∑ k ∈ t, ∑ l ∈ u, ∑ i ∈ Icc 1 N,
    if i * j * k * l ≤ N then f j * g k * h l * wt β (i * j * k * l) else 0

private lemma hyper_eq_region (N : ℕ) (β : ℝ) (f g h : ℕ → ℝ) :
    hyper N (fun i j k l ↦ f j * g k * h l * ((i * j * k * l : ℕ) : ℝ) ^ (-β)) =
      region N β (Icc 1 N) (Icc 1 N) (Icc 1 N) f g h := by
  unfold hyper region wt
  rw [sum_comm]
  refine sum_congr rfl (fun j _ ↦ ?_)
  rw [sum_comm]
  exact sum_congr rfl (fun k _ ↦ sum_comm)

private lemma region_rotate (N : ℕ) (β : ℝ) (s t u : Finset ℕ) (f g h : ℕ → ℝ) :
    region N β s t u f g h = region N β t u s g h f := by
  unfold region
  rw [sum_comm]
  refine sum_congr rfl (fun k _ ↦ ?_)
  rw [sum_comm]
  exact sum_congr rfl fun l _ ↦ sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ by
    simp only [mul_assoc, mul_comm, mul_left_comm]

-- In either a small box or a tail slab the free fiber is a truncated interval.
private lemma cutoff_Ioc {N d : ℕ} (hd : 0 < d) (a : ℕ) (F : ℕ → ℝ) :
    (∑ n ∈ Ioc a N, if n * d ≤ N then F n else 0) = ∑ n ∈ Ioc a (N / d), F n := by
  rw [← sum_filter]
  refine sum_congr ?_ (fun _ _ ↦ rfl)
  ext n
  simp only [mem_filter, mem_Ioc, ← Nat.le_div_iff_mul_le hd]
  have := Nat.div_le_self N d
  omega

private lemma region_cube (N Z : ℕ) (f g h : ℕ → ℝ) (β : ℝ) :
    region N β (Icc 1 Z) (Icc 1 Z) (Icc 1 Z) f g h = boxHyper N Z f g h β := by
  unfold region boxHyper
  refine sum_congr rfl fun j hj ↦ sum_congr rfl fun k hk ↦ sum_congr rfl fun l hl ↦ ?_
  have hd : 0 < j * k * l := Nat.mul_pos (Nat.mul_pos (mem_Icc.mp hj).1 (mem_Icc.mp hk).1)
    (mem_Icc.mp hl).1
  rw [mul_sum]
  rw [show Icc 1 N = Ioc 0 N from Icc_add_one_left_eq_Ioc 0 N,
    show Icc 1 (N / (j * k * l)) = Ioc 0 (N / (j * k * l)) from Icc_add_one_left_eq_Ioc 0 _]
  simp only [Nat.mul_assoc] at hd ⊢
  rw [cutoff_Ioc hd]
  refine sum_congr rfl (fun i _ ↦ ?_)
  change _ = (f j * g k * h l * wt β (j * (k * l))) * wt β i
  rw [wt_mul β i]
  ring

/-- Disjoint first-exit slabs: the second slab keeps `j ≤ Z`, and the third
keeps both `j ≤ Z` and `k ≤ Z`. -/
private lemma region_diff {N Z : ℕ} (hZN : Z ≤ N) (f g h : ℕ → ℝ) (β : ℝ) :
    let D := Icc 1 N
    let S := Icc 1 Z
    let T := Ioc Z N
    let R := fun s t u ↦ region N β s t u f g h
    R D D D - R S S S = R T D D + R S T D + R S S T := by
  intro D S T R
  have split (F : ℕ → ℝ) : ∑ n ∈ D, F n = (∑ n ∈ S, F n) + ∑ n ∈ T, F n := by
    simpa only [D, S, T, ← Icc_add_one_left_eq_Ioc, zero_add] using
      (sum_Ioc_consecutive F (Nat.zero_le Z) hZN).symm
  have h₁ : R D D D = R S D D + R T D D := split _
  have h₂ : R S D D = R S S D + R S T D := by
    dsimp only [R, region]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ split _
  have h₃ : R S S D = R S S S + R S S T := by
    dsimp only [R, region]
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ split _
  rw [h₁, h₂, h₃]
  ring

/-- For fixed product `d` of the other indices, apply the interval bound *before*
taking the absolute sum over those indices. -/
private lemma axis_bound {c : ℕ → ℝ} {Q β p : ℝ} {N Z d : ℕ}
    (hZ : 1 ≤ Z) (hd : 0 < d) (hβ : 0 < β) (hp : |p| ≤ 1)
    (hc : ∀ a b, |∑ n ∈ Ioc a b, c n| ≤ Q) :
    |∑ l ∈ Ioc Z N, if d * l ≤ N then p * c l * wt β (d * l) else 0| ≤
      wt β d * (Q * wt β Z) := by
  have hw : |∑ l ∈ Ioc Z (N / d), c l * wt β l| ≤ Q * wt β Z := by
    refine abel_Ioc (hc Z) (wt_nonneg β) (fun n hn ↦ ?_) _
    exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (hZ.trans hn))
      (Nat.cast_le.mpr (Nat.le_succ n)) (neg_nonpos.mpr hβ.le)
  have he : (∑ l ∈ Ioc Z (N / d), p * c l * wt β (l * d)) =
      (p * wt β d) * ∑ l ∈ Ioc Z (N / d), c l * wt β l := by
    rw [mul_sum]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [wt_mul]
    ring
  simp only [Nat.mul_comm d]
  rw [cutoff_Ioc hd, he, abs_mul, abs_mul, abs_of_nonneg (wt_nonneg β d)]
  exact mul_le_mul (by simpa using mul_le_mul_of_nonneg_right hp (wt_nonneg β d))
    hw (abs_nonneg _) (wt_nonneg β d)

private lemma abs_sum_le_majorant {s : Finset ℕ} {F G : ℕ → ℝ}
    (H : ∀ n ∈ s, |F n| ≤ G n) : |∑ n ∈ s, F n| ≤ ∑ n ∈ s, G n :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum H)

/-- Estimate a slab with the last axis large. The first two domains can be any
subsets of the full interval, so rotations of this bound cover all first exits. -/
private lemma region_tail {N Z : ℕ} {β Q : ℝ} {s t : Finset ℕ} {f g h : ℕ → ℝ}
    (hZ : 1 ≤ Z) (hβ : 0 < β) (hs : s ⊆ Icc 1 N) (ht : t ⊆ Icc 1 N)
    (hf : ∀ n, |f n| ≤ 1) (hg : ∀ n, |g n| ≤ 1) (hh : ∀ a b, |∑ n ∈ Ioc a b, h n| ≤ Q) :
    |region N β s t (Ioc Z N) f g h| ≤ Q * wt β Z * (∑ n ∈ Icc 1 N, wt β n) ^ 3 := by
  let D := Icc 1 N
  let W (v : Finset ℕ) := ∑ n ∈ v, wt β n
  let C := Q * wt β Z
  have hC : 0 ≤ C := mul_nonneg ((abs_nonneg _).trans (hh 0 0)) (wt_nonneg β Z)
  have hW (v : Finset ℕ) : 0 ≤ W v := sum_nonneg fun n _ ↦ wt_nonneg β n
  have hWD {v : Finset ℕ} (hv : v ⊆ D) : W v ≤ W D :=
    sum_le_sum_of_subset_of_nonneg hv fun n _ _ ↦ wt_nonneg β n
  calc
    _ ≤ ∑ j ∈ s, ∑ k ∈ t, ∑ i ∈ D, wt β j * (wt β k * (wt β i * C)) := by
      unfold region
      refine abs_sum_le_majorant fun j hj ↦ abs_sum_le_majorant fun k hk ↦ ?_
      rw [sum_comm]
      refine abs_sum_le_majorant fun i hi ↦ ?_
      have hd : 0 < i * j * k := Nat.mul_pos (Nat.mul_pos (mem_Icc.mp hi).1
        (mem_Icc.mp (hs hj)).1) (mem_Icc.mp (ht hk)).1
      have hp : |f j * g k| ≤ 1 := by
        rw [abs_mul]
        simpa using mul_le_mul (hf j) (hg k) (abs_nonneg _) zero_le_one
      refine (axis_bound (N := N) hZ hd hβ hp hh).trans_eq ?_
      simp only [wt_mul, C]
      ring
    _ = W s * (W t * (W D * C)) := by simp only [W, ← mul_sum, ← sum_mul]
    _ ≤ W D * (W D * (W D * C)) :=
      mul_le_mul (hWD hs) (mul_le_mul_of_nonneg_right (hWD ht) (mul_nonneg (hW D) hC))
        (mul_nonneg (hW t) (mul_nonneg (hW D) hC)) (hW D)
    _ = C * W D ^ 3 := by ring

/-- Truncating the three coefficient variables costs one tail bound per axis.
The hypotheses are just pointwise bounds and interval cancellation: in particular
`h` can be the pointwise product `fun n ↦ f n * g n` if it too has cancellation. -/
theorem abs_hyper_sub_boxHyper_le {N Z : ℕ} {f g h : ℕ → ℝ} {β Q : ℝ}
    (hZ : 1 ≤ Z) (hZN : Z ≤ N) (hβ : 0 < β) (hβ' : β ≤ 1)
    (hf : ∀ n, |f n| ≤ 1) (hg : ∀ n, |g n| ≤ 1) (hh : ∀ n, |h n| ≤ 1)
    (hF : ∀ a b, |∑ n ∈ Ioc a b, f n| ≤ Q) (hG : ∀ a b, |∑ n ∈ Ioc a b, g n| ≤ Q)
    (hH : ∀ a b, |∑ n ∈ Ioc a b, h n| ≤ Q) :
    |hyper N (fun i j k l ↦ f j * g k * h l * ((i * j * k * l : ℕ) : ℝ) ^ (-β)) -
      boxHyper N Z f g h β| ≤ 3 * Q * (Z : ℝ) ^ (-β) *
        ((N : ℝ) ^ (1 - β) * (1 + Real.log N)) ^ 3 := by
  let D := Icc 1 N
  let S := Icc 1 Z
  let T := Ioc Z N
  let E := Q * wt β Z * (∑ n ∈ D, wt β n) ^ 3
  have hS : S ⊆ D := Icc_subset_Icc_right hZN
  have b₁ : |region N β T D D f g h| ≤ E := by
    rw [region_rotate]
    exact region_tail hZ hβ Subset.rfl Subset.rfl hg hh hF
  have b₂ : |region N β S T D f g h| ≤ E := by
    rw [← region_rotate N β D S T h f g]
    exact region_tail hZ hβ Subset.rfl hS hh hf hG
  have b₃ : |region N β S S T f g h| ≤ E := region_tail hZ hβ hS hS hf hg hH
  have hW : 0 ≤ ∑ n ∈ D, wt β n := sum_nonneg fun n _ ↦ wt_nonneg β n
  have hQ : 0 ≤ Q := (abs_nonneg _).trans (hF 0 0)
  rw [hyper_eq_region, ← region_cube, region_diff hZN]
  calc
    _ ≤ |region N β T D D f g h| + |region N β S T D f g h| + |region N β S S T f g h| :=
      (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
    _ ≤ E + E + E := add_le_add (add_le_add b₁ b₂) b₃
    _ = 3 * Q * wt β Z * (∑ n ∈ D, wt β n) ^ 3 := by dsimp only [E]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hW (sum_Icc_rpow_neg_le_mul_one_add_log hβ' N) 3)
      (mul_nonneg (mul_nonneg (by norm_num) hQ) (wt_nonneg β Z))

end
end Siegel12
end

-- Work12.BoxApprox
section
/-
# Harmonic approximation on a box

On a fiber with product `d = j*k*l`, the real cutoff is `t = N/d`.
The harmonic error `t ^ (-β)` becomes exactly `N ^ (-β)` after weighting
by `d ^ (-β)`, while the main term acquires the weight `d ^ (-1 : ℝ)`.
Summing the latter and the constant term gives two products of packets.
-/

namespace Siegel12

open Finset

noncomputable section

/-- The three coefficient variables range over `[1,Z]`; the fourth variable
ranges over its whole fiber under the hyperbolic cutoff. -/
def boxSum (N Z : ℕ) (f g h : ℕ → ℝ) (β : ℝ) : ℝ :=
  ∑ j ∈ Icc 1 Z, ∑ k ∈ Icc 1 Z, ∑ l ∈ Icc 1 Z,
    ((f j * g k * h l) * ((j * k * l : ℕ) : ℝ) ^ (-β)) *
      ∑ i ∈ Icc 1 (N / (j * k * l)), (i : ℝ) ^ (-β)

/-- The one-variable coefficient packet with exponent `b`. -/
def packet (Z : ℕ) (f : ℕ → ℝ) (b : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 Z, f n * (n : ℝ) ^ (-b)

/-- Dropping a coefficient of absolute value at most one costs nothing. -/
theorem abs_packet_le_powerSum (Z : ℕ) {f : ℕ → ℝ} (b : ℝ) (hf : ∀ n, |f n| ≤ 1) :
    |packet Z f b| ≤ powerSum b Z := by
  rw [packet, powerSum_natCast]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ ↦ ?_)
  have hw : 0 ≤ (n : ℝ) ^ (-b) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  rw [abs_mul, abs_of_nonneg hw]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (hf n) hw

/-- Spread a scaled product of packets over the box, combining the powers
into the same product weight that occurs in `boxSum`. -/
private lemma scaled_packets (Z : ℕ) (f g h : ℕ → ℝ) (b c : ℝ) :
    c * (packet Z f b * packet Z g b * packet Z h b) =
      ∑ j ∈ Icc 1 Z, ∑ k ∈ Icc 1 Z, ∑ l ∈ Icc 1 Z,
        c * ((f j * g k * h l) * ((j * k * l : ℕ) : ℝ) ^ (-b)) := by
  symm
  calc
    _ = ∑ j ∈ Icc 1 Z, ∑ k ∈ Icc 1 Z, ∑ l ∈ Icc 1 Z,
        (f j * (j : ℝ) ^ (-b)) * ((g k * (k : ℝ) ^ (-b)) * ((h l * (l : ℝ) ^ (-b)) * c)) := by
      refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ ?_
      rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg (j * k)) (Nat.cast_nonneg l),
        Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg j) (Nat.cast_nonneg k)]
      ring
    _ = _ := by simp only [packet, ← mul_sum, ← sum_mul]; ring

/-- The weighted harmonic expansion on a single fiber. -/
private lemma abs_fiber_sub_le {N d : ℕ} {β p : ℝ} (hd : 0 < d) (hdN : d ≤ N)
    (hβ : 0 ≤ β) (hβ' : β < 1) (hp : |p| ≤ 1) :
    |(p * (d : ℝ) ^ (-β)) * (∑ i ∈ Icc 1 (N / d), (i : ℝ) ^ (-β)) -
      powerSumMain β N * (p * (d : ℝ) ^ (-(1 : ℝ))) -
      powerSumConstant β * (p * (d : ℝ) ^ (-β))| ≤ (N : ℝ) ^ (-β) := by
  let t : ℝ := (N : ℝ) / d
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have ht : 1 ≤ t := (le_div_iff₀ hd').mpr (by simpa only [one_mul] using Nat.cast_le.mpr hdN)
  have hs : (∑ i ∈ Icc 1 (N / d), (i : ℝ) ^ (-β)) = powerSum β t := by
    simp only [powerSum, t, Nat.floor_div_natCast, Nat.floor_natCast]
  have hprod (x : ℝ) : (d : ℝ) ^ x * t ^ x = (N : ℝ) ^ x := by
    rw [← Real.mul_rpow hd'.le (zero_le_one.trans ht), show (d : ℝ) * t = N from mul_div_cancel₀ _ hd'.ne']
  have hmain : (d : ℝ) ^ (-β) * powerSumMain β t = powerSumMain β N * (d : ℝ) ^ (-(1 : ℝ)) := by
    calc
      _ = ((d : ℝ) ^ (1 - β) * t ^ (1 - β)) / (1 - β) * (d : ℝ) ^ (-(1 : ℝ)) := by
        rw [powerSumMain, show -β = (1 - β) + -(1 : ℝ) by ring, Real.rpow_add hd']
        ring
      _ = _ := by simp only [hprod, powerSumMain]
  have hw := Real.rpow_nonneg hd'.le (-β)
  calc
    _ = |p * ((d : ℝ) ^ (-β) * (powerSumRemainder β t - powerSumConstant β))| := by
      rw [hs]
      congr 1
      simp only [powerSumRemainder, mul_sub, hmain]
      ring
    _ ≤ 1 * ((d : ℝ) ^ (-β) * t ^ (-β)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hw]
      exact mul_le_mul hp
        (mul_le_mul_of_nonneg_left (abs_powerSumRemainder_sub_constant_le hβ hβ' ht) hw)
        (mul_nonneg hw (abs_nonneg _)) zero_le_one
    _ = _ := by rw [one_mul, hprod]

private lemma abs_sum_Icc_le {Z : ℕ} {F : ℕ → ℝ} {E : ℝ} (h : ∀ n ∈ Icc 1 Z, |F n| ≤ E) :
    |∑ n ∈ Icc 1 Z, F n| ≤ (Z : ℝ) * E := by
  calc
    _ ≤ ∑ n ∈ Icc 1 Z, |F n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Icc 1 Z, E := sum_le_sum h
    _ = _ := by simp [nsmul_eq_mul]

/-- The main term and the harmonic constant each factor into three packets.
The error is at most `N ^ (-β)` per triple. This holds for the full range
`0 ≤ β < 1`, and includes the empty box `Z = 0`. -/
theorem abs_boxSum_sub_main_le {N Z : ℕ} {f g h : ℕ → ℝ} {β : ℝ}
    (hZN : Z ^ 3 ≤ N) (hβ : 0 ≤ β) (hβ' : β < 1)
    (hf : ∀ n, |f n| ≤ 1) (hg : ∀ n, |g n| ≤ 1) (hh : ∀ n, |h n| ≤ 1) :
    |boxSum N Z f g h β - (N : ℝ) ^ (1 - β) / (1 - β) *
        (packet Z f 1 * packet Z g 1 * packet Z h 1) -
      powerSumConstant β * (packet Z f β * packet Z g β * packet Z h β)| ≤
      (Z : ℝ) ^ 3 * (N : ℝ) ^ (-β) := by
  simp only [boxSum, scaled_packets, ← sum_sub_distrib]
  rw [show (Z : ℝ) ^ 3 * (N : ℝ) ^ (-β) = Z * (Z * (Z * (N : ℝ) ^ (-β))) by ring]
  refine abs_sum_Icc_le fun j hj ↦ abs_sum_Icc_le fun k hk ↦ abs_sum_Icc_le fun l hl ↦ ?_
  obtain ⟨hj₁, hjZ⟩ := mem_Icc.mp hj
  obtain ⟨hk₁, hkZ⟩ := mem_Icc.mp hk
  obtain ⟨hl₁, hlZ⟩ := mem_Icc.mp hl
  have hd : 0 < j * k * l := Nat.mul_pos (Nat.mul_pos hj₁ hk₁) hl₁
  have hdN : j * k * l ≤ N := calc
    j * k * l ≤ Z * Z * Z := Nat.mul_le_mul (Nat.mul_le_mul hjZ hkZ) hlZ
    _ = Z ^ 3 := by ring
    _ ≤ N := hZN
  apply abs_fiber_sub_le hd hdN hβ hβ'
  rw [abs_mul, abs_mul]
  exact mul_le_one₀ (mul_le_one₀ (hf j) (abs_nonneg _) (hg k)) (abs_nonneg _) (hh l)

end

end Siegel12
end

-- Work12.RepulsionRoom
section
/- # Room in the finite repulsion inequality

At the maximal allowed values of `q`, `r` and `u`, splitting `u + r / Z`
leaves five terms. Each is a negative power of `T` times a polynomial in
`log T`, with coefficients independent of `T`.
-/

namespace Siegel12

open Filter Asymptotics
open scoped Topology

private lemma rpow_log_decay (a c : ℝ) (n : ℕ) (ha : a < 0) :
    Tendsto (fun t : ℝ ↦ t ^ a * (1 + c * Real.log t) ^ n) atTop (𝓝 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using tendsto_rpow_neg_atTop (neg_pos.mpr ha)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let b := -a / n
  have hb : 0 < b := div_pos (neg_pos.mpr ha) hn'
  have h₁ : (fun _ : ℝ ↦ (1 : ℝ)) =o[atTop] (fun t : ℝ ↦ t ^ b) :=
    (isLittleO_const_id_atTop (1 : ℝ)).comp_tendsto (tendsto_rpow_atTop hb)
  have h := (h₁.add ((isLittleO_log_rpow_atTop hb).const_mul_left c)).pow hn
  refine h.tendsto_div_nhds_zero.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  change (1 + c * Real.log t) ^ n / (t ^ b) ^ n = t ^ a * (1 + c * Real.log t) ^ n
  rw [← Real.rpow_mul_natCast ht, show b * n = -a from div_mul_cancel₀ _ hn'.ne',
    Real.rpow_neg ht, div_inv_eq_mul, mul_comm]

/-- A single integer threshold, depending only on `ε` and `β`, makes the
four-term finite repulsion bound strictly less than one. -/
theorem repulsion_room {ε β : ℝ} (hε : 0 < ε) (hβ : 99 / 100 ≤ β) (hβ' : β < 1)
    (hgap : 100 * (1 - β) ≤ ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (T q r u : ℝ), (K : ℝ) ≤ T → 1 ≤ q → q ≤ T → 1 ≤ r → r ≤ T →
      0 ≤ u → u ≤ T ^ (-ε) →
      let Z := T ^ 8
      let N := T ^ 48
      (3 * (q * r) * Z ^ (-β) * (N ^ (1 - β) * (1 + Real.log N)) ^ 3 +
        Z ^ 3 * N ^ (-β) + (N ^ (1 - β) / (1 - β)) * (1 + Real.log Z) ^ 2 * (u + r / Z) +
        (q / (1 - β)) * Z ^ (-β) * (Z ^ (1 - β) * (1 + Real.log Z)) ^ 2) < 1 := by
  have h₁ := (rpow_log_decay (2 + 8 * (-β) + 48 * (1 - β) * 3) 48 3
    (by linarith only [hβ])).const_mul 3
  have h₂ := rpow_log_decay (8 * 3 + 48 * (-β)) 0 0 (by linarith only [hβ])
  have h₃u := rpow_log_decay (48 * (1 - β) + (-ε)) 8 2 (by linarith only [hε, hgap])
  have h₃r := rpow_log_decay (48 * (1 - β) + (1 - 8)) 8 2 (by linarith only [hβ])
  have h₄ := rpow_log_decay (1 + 8 * (-β) + 8 * (1 - β) * 2) 8 2 (by linarith only [hβ])
  have hsum := ((h₁.add h₂).add ((h₃u.add h₃r).const_mul (1 - β)⁻¹)).add (h₄.const_mul (1 - β)⁻¹)
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hsum.eventually_lt_const (show _ < (1 : ℝ) by simp))
  obtain ⟨K, hK⟩ := exists_nat_ge (max B 1)
  refine ⟨K, Nat.one_le_cast.mp ((le_max_right B 1).trans hK), ?_⟩
  intro T q r u hKT hq hqT hr hrT _hu hu
  have hT := hq.trans hqT
  have hT' : 0 < T := zero_lt_one.trans_le hT
  let Z := T ^ 8
  let N := T ^ 48
  have hN : 0 ≤ Real.log N := Real.log_nonneg (one_le_pow₀ hT)
  have hδ := sub_pos.mpr hβ'
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  refine lt_of_le_of_lt ?_ (hB T (((le_max_left B 1).trans hK).trans hKT))
  calc
    _ ≤ 3 * (T * T) * Z ^ (-β) * (N ^ (1 - β) * (1 + Real.log N)) ^ 3 +
          Z ^ 3 * N ^ (-β) + (N ^ (1 - β) / (1 - β)) * (1 + Real.log Z) ^ 2 *
            (T ^ (-ε) + T / Z) +
          (T / (1 - β)) * Z ^ (-β) * (Z ^ (1 - β) * (1 + Real.log Z)) ^ 2 := by gcongr
    _ = _ := by
      dsimp only [N, Z]
      simp only [Real.log_pow, Nat.cast_ofNat, Real.rpow_add hT', Real.rpow_sub hT',
        Real.rpow_mul hT'.le, Real.rpow_ofNat, Real.rpow_one, pow_zero, mul_one]
      ring

end Siegel12
end

-- Work12.OneCharacter
section
/-
# The one-character real-zero alternative

The positive coefficients of `ζ * χ` give a lower bound of one for a finite
weighted hyperbola. Truncating its character variable and expanding the inner
power sum leaves packets at `1` and at `b`. The latter has a nonpositive
coefficient, so a nonnegative `L(b,χ)` is sufficient for a lower bound at one.

* `lowerBound_of_noZero` uses the open interval `(b,1)` and exponent `8*(1-b)`
  for `7/8 ≤ b < 1`. `lowerBound_of_noZero_Icc` gives the closed-interval
  specialization with exponent `100*(1-b)` for `99/100 ≤ b < 1`.
* `alternative_of_width` gives the primitive-character alternative for any
  caller-supplied width `0 < δ ≤ min (1/8) (ε/8)`. `alternative_below` and
  `alternative` give existential forms.
-/

namespace Siegel12.OneCharacter

open Finset Filter
open scoped Topology

noncomputable section

variable {q : ℕ}

private def weight (b : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-b)

private lemma weight_nonneg (b : ℝ) (n : ℕ) : 0 ≤ weight b n :=
  Real.rpow_nonneg n.cast_nonneg _

private def charPacket (χ : DirichletCharacter ℂ q) (b : ℝ) (Z : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 Z, realCoeff χ n * weight b n

private lemma charPacket_cast {χ : DirichletCharacter ℂ q} (h₂ : χ ^ 2 = 1) (b : ℝ) (Z : ℕ) :
    (charPacket χ b Z : ℂ) = ∑ n ∈ Icc 1 Z, χ n / (n : ℂ) ^ (b : ℂ) := by
  simp only [charPacket, weight, Complex.ofReal_sum, Complex.ofReal_mul, ofReal_realCoeff h₂,
    Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast, Complex.ofReal_neg,
    Complex.cpow_neg, div_eq_mul_inv]

private lemma charPacket_error [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (h₂ : χ ^ 2 = 1) {b : ℝ} (hb : 0 < b) {Z : ℕ} (hZ : 1 ≤ Z) :
    |charPacket χ b Z - (χ.LFunction (b : ℂ)).re| ≤ (q : ℝ) * weight b Z := by
  rw [abs_sub_comm]
  calc
    _ = |(χ.LFunction (b : ℂ) - (charPacket χ b Z : ℂ)).re| := rfl
    _ ≤ ‖χ.LFunction (b : ℂ) - (charPacket χ b Z : ℂ)‖ := Complex.abs_re_le_norm _
    _ ≤ _ := by
      rw [charPacket_cast h₂]
      simpa only [Complex.norm_of_nonneg hb.le, Complex.ofReal_re, div_self hb.ne', one_mul,
        weight] using norm_LFunction_sub_sum_le hχ (s := (b : ℂ)) hb hZ

private lemma interval_error [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (h₂ : χ ^ 2 = 1) {b : ℝ} (hb : 0 < b) {Z : ℕ} (hZ : 1 ≤ Z) (M : ℕ) :
    |∑ n ∈ Ioc Z M, realCoeff χ n * weight b n| ≤ 2 * ((q : ℝ) * weight b Z) := by
  by_cases h : Z ≤ M
  · have he : charPacket χ b Z + (∑ n ∈ Ioc Z M, realCoeff χ n * weight b n) = charPacket χ b M := by
      simpa only [charPacket, ← Icc_add_one_left_eq_Ioc, zero_add] using
        sum_Ioc_consecutive (fun n ↦ realCoeff χ n * weight b n) (Nat.zero_le Z) h
    have hw : weight b M ≤ weight b Z :=
      Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hZ) (Nat.cast_le.mpr h) (neg_nonpos.mpr hb.le)
    rw [← sub_eq_of_eq_add' he.symm]
    calc
      _ ≤ |charPacket χ b M - (χ.LFunction (b : ℂ)).re| + |(χ.LFunction (b : ℂ)).re - charPacket χ b Z| :=
        abs_sub_le ..
      _ ≤ _ := by
        rw [abs_sub_comm (χ.LFunction (b : ℂ)).re]
        linarith only [charPacket_error hχ h₂ hb (hZ.trans h), charPacket_error hχ h₂ hb hZ,
          mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg q)]
  · simp only [Ioc_eq_empty_of_le (le_of_not_ge h), sum_empty, abs_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (weight_nonneg b Z))

-- Specializing the two other coefficient axes of `hyper` to the convolution unit
-- leaves precisely the positive two-variable hyperbola.
private def unitCoeff (n : ℕ) : ℝ := if n = 1 then 1 else 0

private lemma unitCoeff_sign : IsSignCharacter unitCoeff := by
  refine ⟨by simp [unitCoeff], fun a b ↦ ?_, fun n ↦ ?_⟩
  · by_cases ha : a = 1 <;> by_cases hb : b = 1 <;> simp [unitCoeff, ha, hb]
  · by_cases hn : n = 1 <;> simp [unitCoeff, hn]

/-- A slab in the character variable, still subject to the product cutoff. -/
private def slab (N : ℕ) (s : Finset ℕ) (f : ℕ → ℝ) (b : ℝ) : ℝ :=
  ∑ j ∈ s, ∑ i ∈ Icc 1 N, if i * j ≤ N then (f j * weight b j) * weight b i else 0

private lemma slab_ge_one {N : ℕ} (hN : 1 ≤ N) {f : ℕ → ℝ} (hf : IsSignCharacter f) (b : ℝ) :
    1 ≤ slab N (Icc 1 N) f b := by
  have h := hyper_rpow_ge_one hf unitCoeff_sign b hN
  refine h.trans_eq ?_
  rw [hyper, slab, sum_comm]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
  have h1 : 1 ∈ Icc 1 N := mem_Icc.mpr ⟨le_rfl, hN⟩
  rw [sum_eq_single_of_mem 1 h1]
  · rw [sum_eq_single_of_mem 1 h1]
    · simp only [unitCoeff, mul_one, hf.map_one, one_mul, weight, Nat.cast_mul,
        Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      split_ifs <;> ring
    · intro l _ hl
      simp [unitCoeff, hl]
  · intro k _ hk
    simp [unitCoeff, hk]

private lemma cutoff {N d : ℕ} (hd : 0 < d) (a : ℕ) (F : ℕ → ℝ) :
    (∑ n ∈ Ioc a N, if n * d ≤ N then F n else 0) = ∑ n ∈ Ioc a (N / d), F n := by
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext n
  simp only [mem_filter, mem_Ioc, ← Nat.le_div_iff_mul_le hd]
  have := Nat.div_le_self N d
  omega

private lemma slab_split {N Z : ℕ} (hZN : Z ≤ N) (f : ℕ → ℝ) (b : ℝ) :
    slab N (Icc 1 Z) f b + slab N (Ioc Z N) f b = slab N (Icc 1 N) f b := by
  unfold slab
  simpa only [← Icc_add_one_left_eq_Ioc, zero_add] using sum_Ioc_consecutive
    (fun j ↦ ∑ i ∈ Icc 1 N, if i * j ≤ N then (f j * weight b j) * weight b i else 0)
    (Nat.zero_le Z) hZN

private lemma slab_tail [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (h₂ : χ ^ 2 = 1)
    {b : ℝ} (hb : 0 < b) {N Z : ℕ} (hZ : 1 ≤ Z) :
    slab N (Ioc Z N) (realCoeff χ) b ≤ powerSum b N * (2 * ((q : ℝ) * weight b Z)) := by
  rw [slab, sum_comm, powerSum_natCast, sum_mul]
  refine sum_le_sum fun i hi ↦ ?_
  simp_rw [Nat.mul_comm i]
  rw [cutoff (mem_Icc.mp hi).1, ← sum_mul, mul_comm _ (weight b i)]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (interval_error hχ h₂ hb hZ _))
    (weight_nonneg b i)

-- Multiplication by the outer weight makes the harmonic approximation error
-- independent of the outer index: j^(-b) * (N/j)^(-b) = N^(-b).
private lemma fiber_error {N j : ℕ} {p b : ℝ} (hj : 0 < j) (hjN : j ≤ N)
    (hp : |p| ≤ 1) (hb : 0 ≤ b) (hb' : b < 1) :
    |(p * weight b j) * powerSum b (N / (j : ℝ)) - powerSumMain b N * (p * weight 1 j) -
      powerSumConstant b * (p * weight b j)| ≤ weight b N := by
  let t : ℝ := N / (j : ℝ)
  have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have ht : 1 ≤ t := (le_div_iff₀ hj').mpr (by simpa using (show (j : ℝ) ≤ (N : ℝ) by exact_mod_cast hjN))
  have hprod (x : ℝ) : (j : ℝ) ^ x * t ^ x = (N : ℝ) ^ x := by
    rw [← Real.mul_rpow hj'.le (zero_le_one.trans ht), show (j : ℝ) * t = N from mul_div_cancel₀ _ hj'.ne']
  have hmain : weight b j * powerSumMain b t = powerSumMain b N * weight 1 j := by
    unfold weight powerSumMain
    rw [← hprod (1 - b), show -b = (1 - b) + -(1 : ℝ) by ring, Real.rpow_add hj']
    ring
  calc
    _ = |p * (weight b j * (powerSumRemainder b t - powerSumConstant b))| := by
      change |(p * weight b j) * powerSum b t - _ - _| = _
      congr 1
      simp only [powerSumRemainder, mul_sub, hmain]
      ring
    _ ≤ 1 * (weight b j * t ^ (-b)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (weight_nonneg b j)]
      exact mul_le_mul hp (mul_le_mul_of_nonneg_left (abs_powerSumRemainder_sub_constant_le hb hb' ht)
        (weight_nonneg b j)) (mul_nonneg (weight_nonneg b j) (abs_nonneg _)) zero_le_one
    _ = _ := by simpa only [one_mul, weight] using hprod (-b)

private lemma slab_small {N Z : ℕ} (hZN : Z ≤ N) {χ : DirichletCharacter ℂ q}
    {b : ℝ} (hb : 0 ≤ b) (hb' : b < 1) :
    slab N (Icc 1 Z) (realCoeff χ) b ≤
      powerSumMain b N * charPacket χ 1 Z + powerSumConstant b * charPacket χ b Z + Z * weight b N := by
  have hc : (Z : ℝ) * weight b N = ∑ _j ∈ Icc 1 Z, weight b N := by simp [nsmul_eq_mul]
  rw [slab, hc, charPacket, charPacket, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun j hj ↦ ?_
  have hj' := (mem_Icc.mp hj).1
  rw [show Icc 1 N = Ioc 0 N from Icc_add_one_left_eq_Ioc 0 N, cutoff hj', ← mul_sum]
  have he : (∑ i ∈ Ioc 0 (N / j), weight b i) = powerSum b (N / (j : ℝ)) := by
    simp only [weight, powerSum, Nat.floor_div_natCast, Nat.floor_natCast, ← Icc_add_one_left_eq_Ioc, zero_add]
  rw [he]
  have hjc : |realCoeff χ j| ≤ 1 := (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
  linarith only [(abs_le.mp (fiber_error hj' ((mem_Icc.mp hj).2.trans hZN) hjc hb hb')).2]

private lemma harmonic_controls {b : ℝ} (hb : 1 / 2 ≤ b) (hb' : b < 1) {N : ℕ} (hN : 1 ≤ N) :
    powerSumConstant b ≤ 0 ∧ |powerSumConstant b| ≤ powerSumMain b N ∧
    powerSum b N ≤ powerSumMain b N := by
  have hd := sub_pos.mpr hb'
  have hb₀ : 0 ≤ b := by linarith
  have hN' : 1 ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have h₁ : 2 ≤ 1 / (1 - b) := (le_div_iff₀ hd).mpr (by linarith)
  have hc := (powerSumConstant_mem_Icc hb₀ hb').2
  refine ⟨by linarith, (abs_powerSumConstant_le hb₀ hb').trans ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (Real.one_le_rpow hN' hd.le) hd.le
  · have hr := (abs_le.mp (abs_powerSumRemainder_sub_constant_le hb₀ hb' hN')).2
    unfold powerSumRemainder at hr
    linarith only [hr, hc, h₁, Real.rpow_le_one_of_one_le_of_nonpos hN' (neg_nonpos.mpr hb₀)]

/-- The finite one-character inequality. The four units of truncation error
come from the packet at one, the constant times the packet at `b`, and the two
endpoints of a large-axis interval. No primitivity is required. -/
theorem finite_bound [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (h₂ : χ ^ 2 = 1)
    {b : ℝ} (hb : 1 / 2 ≤ b) (hb' : b < 1) (hL : 0 ≤ (χ.LFunction (b : ℂ)).re)
    {N Z : ℕ} (hZ : 1 ≤ Z) (hZN : Z ≤ N) :
    1 ≤ powerSumMain b N * ‖χ.LFunction 1‖ +
      4 * powerSumMain b N * ((q : ℝ) * (Z : ℝ) ^ (-b)) + (Z : ℝ) * (N : ℝ) ^ (-b) := by
  have hb₀ : 0 < b := by linarith
  let A := powerSumMain b N
  let E := (q : ℝ) * weight b Z
  have hA : 0 ≤ A := div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sub_pos.mpr hb').le
  have hE : 0 ≤ E := mul_nonneg (Nat.cast_nonneg _) (weight_nonneg _ _)
  obtain ⟨hc, hcA, hS⟩ := harmonic_controls hb hb' (hZ.trans hZN)
  have hP₁ : charPacket χ 1 Z ≤ ‖χ.LFunction 1‖ + E := by
    have hw : weight 1 Z ≤ weight b Z :=
      Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hZ) (by linarith)
    have h := (abs_le.mp (charPacket_error hχ h₂ zero_lt_one hZ)).2
    rw [Complex.ofReal_one] at h
    linarith only [h, Complex.re_le_norm (χ.LFunction 1),
      mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg q)]
  have hP : -E ≤ charPacket χ b Z := by
    linarith only [hL, (abs_le.mp (charPacket_error hχ h₂ hb₀ hZ)).1]
  have hCP : powerSumConstant b * charPacket χ b Z ≤ A * E := calc
    _ ≤ powerSumConstant b * -E := mul_le_mul_of_nonpos_left hP hc
    _ = |powerSumConstant b| * E := by rw [abs_of_nonpos hc]; ring
    _ ≤ A * E := mul_le_mul_of_nonneg_right hcA hE
  have hF : IsSignCharacter (realCoeff χ) :=
    isSignCharacter_re_of_im_zero χ (fun n ↦ char_im_zero_of_sq_one h₂ n)
  have hsmall := slab_small (χ := χ) hZN hb₀.le hb'
  have hlarge := (slab_tail (N := N) hχ h₂ hb₀ hZ).trans
    (mul_le_mul_of_nonneg_right hS (mul_nonneg (by norm_num) hE))
  have hpos := slab_ge_one (hZ.trans hZN) hF b
  rw [← slab_split hZN] at hpos
  change 1 ≤ A * ‖χ.LFunction 1‖ + 4 * A * E + Z * weight b N
  change _ ≤ A * charPacket χ 1 Z + _ + _ at hsmall
  change _ ≤ A * (2 * E) at hlarge
  linarith only [hpos, hsmall, hlarge, hCP, mul_le_mul_of_nonneg_left hP₁ hA]

-- With Z = t^4 and N = t^8, both errors in `finite_bound` are O_b(t⁻¹).
private lemma absorb_errors {b t x : ℝ} (hb : 7 / 8 ≤ b) (hb' : b < 1) (ht : 1 ≤ t)
    (hx : x ≤ t) (hbig : 10 / (1 - b) ≤ t) :
    4 * ((t ^ 8) ^ (1 - b) / (1 - b)) * (x * (t ^ 4) ^ (-b)) + t ^ 4 * (t ^ 8) ^ (-b) ≤ 1 / 2 := by
  have hd := sub_pos.mpr hb'
  have ht' := zero_lt_one.trans_le ht
  have pow_change (n : ℕ) (s : ℝ) : (t ^ n) ^ s = t ^ (n * s) :=
    (Real.rpow_natCast_mul ht'.le n s).symm
  have h₁ : 4 * ((t ^ 8) ^ (1 - b) / (1 - b)) * (x * (t ^ 4) ^ (-b)) ≤
      4 / (1 - b) * t ^ (-(1 : ℝ)) := calc
    _ ≤ 4 * ((t ^ 8) ^ (1 - b) / (1 - b)) * (t * (t ^ 4) ^ (-b)) := by gcongr
    _ = 4 / (1 - b) * t ^ (8 * (1 - b) + 1 + 4 * (-b)) := by
      simp only [pow_change, Nat.cast_ofNat, Real.rpow_add ht', Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht (by linarith))
      (div_nonneg (by norm_num) hd.le)
  have h₂ : t ^ 4 * (t ^ 8) ^ (-b) ≤ t ^ (-(1 : ℝ)) := calc
    _ = t ^ (4 + 8 * (-b)) := by simp only [pow_change, Nat.cast_ofNat, Real.rpow_add ht', Real.rpow_ofNat]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  have hu : 1 ≤ 1 / (1 - b) := (le_div_iff₀ hd).mpr (by linarith)
  calc
    _ ≤ 4 / (1 - b) * t ^ (-(1 : ℝ)) + t ^ (-(1 : ℝ)) := add_le_add h₁ h₂
    _ = (4 / (1 - b) + 1) * t⁻¹ := by rw [Real.rpow_neg_one]; ring
    _ ≤ (5 / (1 - b)) * t⁻¹ := by
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr ht'.le)
      simp only [div_eq_mul_inv] at hu ⊢
      linarith only [hu]
    _ ≤ _ := by
      rw [← div_eq_mul_inv, div_le_iff₀ ht']
      simp only [div_eq_mul_inv] at hbig ⊢
      linarith only [hbig]

/-- For fixed `b`, a nonnegative real part at `b` gives a power lower bound
at one for *all* positive moduli. The constant is chosen before the character
and modulus. The cutoffs are `Z = (K q)^4`, `N = (K q)^8`, with `K` depending
only on `b`; hence no separate treatment of small conductors is necessary. -/
theorem lowerBound_of_nonneg {b : ℝ} (hb : 7 / 8 ≤ b) (hb' : b < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → χ ^ 2 = 1 → 0 ≤ (χ.LFunction (b : ℂ)).re →
      c * (q : ℝ) ^ (-(8 * (1 - b))) ≤ ‖χ.LFunction 1‖ := by
  have hd := sub_pos.mpr hb'
  obtain ⟨K, hK⟩ := exists_nat_ge (10 / (1 - b))
  have hK' : (0 : ℝ) < K := (div_pos (by norm_num) hd).trans_le hK
  have hK₀ := Nat.cast_pos.mp hK'
  refine ⟨(1 - b) / 2 * (K : ℝ) ^ (-(8 * (1 - b))), by positivity, ?_⟩
  intro q inst χ hχ h₂ hL
  let t : ℕ := K * q
  have ht : 0 < t := Nat.mul_pos hK₀ (NeZero.pos q)
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have hKt : K ≤ t := Nat.le_mul_of_pos_right K (NeZero.pos q)
  have hqt : q ≤ t := Nat.le_mul_of_pos_left q hK₀
  have hf := finite_bound hχ h₂ (by linarith : 1 / 2 ≤ b) hb' hL
    (Z := t ^ 4) (N := t ^ 8) (Nat.one_le_iff_ne_zero.mpr <| pow_ne_zero _ ht.ne')
    (Nat.pow_le_pow_right ht (by decide : 4 ≤ 8))
  simp only [powerSumMain, Nat.cast_pow] at hf
  have he := absorb_errors hb hb' (Nat.one_le_cast.mpr ht) (Nat.cast_le.mpr hqt)
    (hK.trans (Nat.cast_le.mpr hKt))
  have hmain : 1 / 2 ≤ (((t : ℝ) ^ 8) ^ (1 - b) / (1 - b)) * ‖χ.LFunction 1‖ := by
    linarith only [hf, he]
  rw [← Real.rpow_natCast_mul ht'.le 8, div_mul_eq_mul_div] at hmain
  calc
    _ = ((1 - b) / 2) / (t : ℝ) ^ (8 * (1 - b)) := by
      rw [mul_assoc, ← Real.mul_rpow (Nat.cast_nonneg K) (Nat.cast_nonneg q), ← Nat.cast_mul,
        Real.rpow_neg (Nat.cast_nonneg t)]
      simp only [div_eq_mul_inv]
    _ ≤ _ := by
      apply (div_le_iff₀ (Real.rpow_pos_of_pos ht' _)).mpr
      linarith only [(le_div_iff₀ hd).mp hmain]

/-- At a positive real argument the continued `L`-function of a real
nonprincipal character is real, including to the left of one. -/
theorem LFunction_im_eq_zero [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (h₂ : χ ^ 2 = 1) {s : ℝ} (hs : 0 < s) : (χ.LFunction (s : ℂ)).im = 0 := by
  have H := (Complex.continuous_im.tendsto _).comp (tendsto_char_sum_div hχ (s := (s : ℂ)) hs)
  have H' : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (χ.LFunction (s : ℂ)).im) := by
    simpa only [Function.comp_def, ← charPacket_cast h₂, Complex.ofReal_im] using H
  exact tendsto_nhds_unique H' tendsto_const_nhds

private lemma continuous_re_LFunction [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    Continuous (fun s : ℝ ↦ (χ.LFunction (s : ℂ)).re) :=
  Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
    Complex.continuous_ofReal)

private lemma eventually_re_pos [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∀ᶠ s : ℝ in atTop, 0 < (χ.LFunction (s : ℂ)).re := by
  have hT : Tendsto (fun s : ℝ ↦ LSeries (fun n : ℕ ↦ χ n) (s : ℂ)) atTop (𝓝 1) := by
    simpa using LSeries.tendsto_atTop
      ((χ.LSeriesSummable_of_one_lt_re (s := 2) (by norm_num)).abscissaOfAbsConv_le.trans_lt
        (EReal.coe_lt_top _))
  have hp := ((Complex.continuous_re.tendsto _).comp hT).eventually_const_lt
    (show 0 < (1 : ℂ).re by norm_num)
  filter_upwards [hp, eventually_gt_atTop (1 : ℝ)] with s hs hs'
  rwa [χ.LFunction_eq_LSeries (s := (s : ℂ)) hs']

/-- The sign to the right of one (and at one) is positive: start where the
series is close to `χ(1) = 1` and use real-valuedness and nonvanishing. -/
theorem re_LFunction_pos_of_one_le [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (h₂ : χ ^ 2 = 1) {s : ℝ} (hs : 1 ≤ s) : 0 < (χ.LFunction (s : ℂ)).re := by
  obtain ⟨t, hst, ht⟩ := ((eventually_gt_atTop s).and (eventually_re_pos χ)).exists
  by_contra! hn
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc hst.le (continuous_re_LFunction hχ).continuousOn
    (show 0 ∈ Set.Icc (χ.LFunction (s : ℂ)).re (χ.LFunction (t : ℂ)).re from ⟨hn, ht.le⟩)
  have hu' := hs.trans hu.1
  exact χ.LFunction_ne_zero_of_one_le_re (s := (u : ℂ)) (.inl hχ) hu'
    (Complex.ext he (LFunction_im_eq_zero hχ h₂ (zero_lt_one.trans_le hu')))

/-- Strict negativity at the left endpoint forces an actual complex `L`-zero
at a *real* point strictly between the endpoints. -/
theorem exists_realZero_of_re_neg [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (h₂ : χ ^ 2 = 1) {b : ℝ} (hb : 0 < b) (hb' : b < 1) (hL : (χ.LFunction (b : ℂ)).re < 0) :
    ∃ β ∈ Set.Ioo b 1, χ.LFunction (β : ℂ) = 0 := by
  obtain ⟨β, hβ, hz⟩ := intermediate_value_Ioo hb'.le (continuous_re_LFunction hχ).continuousOn
    (show 0 ∈ Set.Ioo (χ.LFunction (b : ℂ)).re (χ.LFunction ((1 : ℝ) : ℂ)).re from
      ⟨hL, re_LFunction_pos_of_one_le hχ h₂ le_rfl⟩)
  exact ⟨β, hβ, Complex.ext hz (LFunction_im_eq_zero hχ h₂ (hb.trans hβ.1))⟩

/-- No real zero in the open interval suffices for nonnegativity at its left endpoint. -/
theorem re_LFunction_nonneg_of_noZero [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (h₂ : χ ^ 2 = 1) {b : ℝ} (hb : 0 < b) (hb' : b < 1)
    (hno : ∀ β ∈ Set.Ioo b 1, χ.LFunction (β : ℂ) ≠ 0) : 0 ≤ (χ.LFunction (b : ℂ)).re := by
  by_contra! hn
  obtain ⟨β, hβ, hz⟩ := exists_realZero_of_re_neg hχ h₂ hb hb' hn
  exact hno β hβ hz

/-- The fixed-left-endpoint bound with a caller-controlled interval. Even a zero
at `b` itself is harmless; no primitivity assumption is needed. -/
theorem lowerBound_of_noZero {b : ℝ} (hb : 7 / 8 ≤ b) (hb' : b < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → χ ^ 2 = 1 → (∀ β ∈ Set.Ioo b 1, χ.LFunction (β : ℂ) ≠ 0) →
      c * (q : ℝ) ^ (-(8 * (1 - b))) ≤ ‖χ.LFunction 1‖ := by
  obtain ⟨c, hc, h⟩ := lowerBound_of_nonneg hb hb'
  refine ⟨c, hc, ?_⟩
  intro q inst χ hχ h₂ hno
  exact h q χ hχ h₂ (re_LFunction_nonneg_of_noZero hχ h₂ (by linarith) hb' hno)

/-- Closed-interval, exponent-`100` specialization. -/
theorem lowerBound_of_noZero_Icc {b : ℝ} (hb : b ∈ Set.Ico (99 / 100 : ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → χ ^ 2 = 1 → (∀ β ∈ Set.Icc b 1, χ.LFunction (β : ℂ) ≠ 0) →
      c * (q : ℝ) ^ (-(100 * (1 - b))) ≤ ‖χ.LFunction 1‖ := by
  obtain ⟨c, hc, h⟩ := lowerBound_of_noZero (b := b) (by linarith only [hb.1]) hb.2
  refine ⟨c, hc, ?_⟩
  intro q inst χ hχ h₂ hno
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (NeZero.pos q))
    (by linarith only [hb.2])) hc.le).trans (h q χ hχ h₂ fun β hβ ↦ hno β (Set.Ioo_subset_Icc_self hβ))

/-- A witness is a real number in an open interval and a zero of the continued
complex L-function of a real, primitive, nonprincipal character. -/
def HasPrimitiveRealZero (δ : ℝ) : Prop :=
  ∃ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q), χ.IsPrimitive ∧ χ ≠ 1 ∧ χ ^ 2 = 1 ∧
    ∃ β ∈ Set.Ioo (1 - δ) 1, χ.LFunction (β : ℂ) = 0

/-- One positive constant works simultaneously at every positive modulus. -/
def PrimitiveLowerBound (ε : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → χ ≠ 1 → χ ^ 2 = 1 → c * (q : ℝ) ^ (-ε) ≤ ‖χ.LFunction 1‖

/-- The caller may take *any* positive width at most `min (1/8) (ε/8)`. -/
theorem alternative_of_width {ε δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) (hδε : 8 * δ ≤ ε) :
    HasPrimitiveRealZero δ ∨ PrimitiveLowerBound ε := by
  classical
  by_cases hz : HasPrimitiveRealZero δ
  · exact Or.inl hz
  · right
    obtain ⟨c, hc, h⟩ := lowerBound_of_noZero (b := 1 - δ) (by linarith) (by linarith)
    refine ⟨c, hc, ?_⟩
    intro q inst χ hp hχ h₂
    have he : -ε ≤ -(8 * (1 - (1 - δ))) := by linarith only [hδε]
    apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (Nat.one_le_cast.mpr (NeZero.pos q)) he) hc.le).trans
    apply h q χ hχ h₂
    intro β hβ hzero
    exact hz ⟨q, inst, χ, hp, hχ, h₂, β, hβ, hzero⟩

/-- The existential alternative, with the width also bounded by an arbitrary
positive cap `η` supplied by the caller. -/
theorem alternative_below {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ ∈ Set.Ioc (0 : ℝ) η, HasPrimitiveRealZero δ ∨ PrimitiveLowerBound ε := by
  let δ := min η (min (1 / 8) (ε / 8))
  have hd : 0 < δ := lt_min hη (lt_min (by norm_num) (by positivity))
  have h₁ : δ ≤ 1 / 8 := (min_le_right ..).trans (min_le_left ..)
  have h₂ : δ ≤ ε / 8 := (min_le_right ..).trans (min_le_right ..)
  exact ⟨δ, ⟨hd, min_le_left ..⟩, alternative_of_width hd h₁ (by linarith only [h₂])⟩

/-- For each positive exponent, there is a positive strip width giving the
actual-real-zero versus uniform-power-bound alternative. -/
theorem alternative {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, HasPrimitiveRealZero δ ∨ PrimitiveLowerBound ε := by
  obtain ⟨δ, hd, h⟩ := alternative_below hε (show 0 < (1 : ℝ) / 100 by norm_num)
  exact ⟨δ, hd.1, h⟩

end
end Siegel12.OneCharacter
end

-- Work12.RealZeroGap
section
/-
# Real-zero gaps from lower bounds at one

`realZeroGap_of_primitiveLowerBound` converts power lower bounds for the values
at one into power lower bounds for `1 - β` at real zeros. The conversion uses
only two finite-packet tails and the variation of the finite packet between
`β` and `1`.
-/

namespace Siegel12

open Finset

noncomputable section

variable {q : ℕ}

private lemma gap_inv_weight {x X β : ℝ} (hx : 1 ≤ x) (hxX : x ≤ X) (hβ : β ≤ 1) :
    |(x ^ β)⁻¹ - x⁻¹| ≤ (X ^ (1 - β) * ((1 - β) * Real.log X)) * x⁻¹ := by
  have hx₀ := zero_lt_one.trans_le hx
  have hd := sub_nonneg.mpr hβ
  have hi : (x ^ β)⁻¹ = x ^ (1 - β) * x⁻¹ := by
    rw [← Real.rpow_neg hx₀.le, show -β = (1 - β) - 1 by ring,
      Real.rpow_sub_one hx₀.ne', div_eq_mul_inv]
  rw [hi, ← sub_one_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (Real.one_le_rpow hx hd))
    (inv_nonneg.mpr hx₀.le))]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hx₀.le)
  calc
    _ ≤ x ^ (1 - β) * Real.log (x ^ (1 - β)) :=
      Real.self_sub_one_le_mul_log (Real.rpow_nonneg hx₀.le _)
    _ ≤ _ := by
      rw [Real.log_rpow hx₀]
      exact mul_le_mul (Real.rpow_le_rpow hx₀.le hxX hd)
        (mul_le_mul_of_nonneg_left (Real.log_le_log hx₀ hxX) hd)
        (mul_nonneg hd (Real.log_nonneg hx)) (Real.rpow_nonneg (hx₀.le.trans hxX) _)

private lemma gap_sum_inv {Z : ℕ} (hZ : 1 ≤ Z) :
    (∑ n ∈ Ioc 1 Z, (n : ℝ)⁻¹) ≤ Real.log Z := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Rat.cast_add, Rat.cast_one,
    Icc_eq_cons_Ioc hZ, sum_cons, Nat.cast_one, inv_one, add_le_add_iff_left] using
    harmonic_le_one_add_log Z

/-- Variation of a finite real character sum. The term at one cancels, which
leaves `log Z` rather than `1 + log Z` in the harmonic estimate. -/
theorem realCoeff_packet_variation [NeZero q] (χ : DirichletCharacter ℂ q)
    {β : ℝ} (hβ : β ≤ 1) {Z : ℕ} (hZ : 1 ≤ Z) :
    |(∑ n ∈ Icc 1 Z, realCoeff χ n / (n : ℝ) ^ β) -
      ∑ n ∈ Icc 1 Z, realCoeff χ n / (n : ℝ)| ≤
      (1 - β) * (Real.log Z) ^ 2 * (Z : ℝ) ^ (1 - β) := by
  let B := (Z : ℝ) ^ (1 - β) * ((1 - β) * Real.log Z)
  have hB : 0 ≤ B := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (mul_nonneg (sub_nonneg.mpr hβ) (Real.log_natCast_nonneg _))
  rw [← sum_sub_distrib, Icc_eq_cons_Ioc hZ, sum_cons]
  simp only [Nat.cast_one, Real.one_rpow, div_one, sub_self, zero_add]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ Ioc 1 Z, B * (n : ℝ)⁻¹ := by
      refine sum_le_sum fun n hn ↦ ?_
      rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_sub, abs_mul]
      have hc : |realCoeff χ n| ≤ 1 := (Complex.abs_re_le_norm _).trans (χ.norm_le_one n)
      obtain ⟨hn₁, hn₂⟩ := mem_Ioc.mp hn
      simpa only [one_mul] using mul_le_mul hc
        (gap_inv_weight (Nat.one_le_cast.mpr hn₁.le) (Nat.cast_le.mpr hn₂) hβ)
        (abs_nonneg _) zero_le_one
    _ = B * ∑ n ∈ Ioc 1 Z, (n : ℝ)⁻¹ := (mul_sum ..).symm
    _ ≤ B * Real.log Z := mul_le_mul_of_nonneg_left (gap_sum_inv hZ) hB
    _ = _ := by dsimp only [B]; ring

/-- At a real zero, the norm at one is controlled by two tails and the
logarithmic variation of the finite sum, at any positive cutoff. -/
theorem norm_LFunction_one_le_of_realZero [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (h₂ : χ ^ 2 = 1) {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) 1)
    (hz : χ.LFunction (β : ℂ) = 0) {Z : ℕ} (hZ : 1 ≤ Z) :
    ‖χ.LFunction 1‖ ≤ 2 * ((q : ℝ) * (Z : ℝ) ^ (-β)) +
      (1 - β) * (Real.log Z) ^ 2 * (Z : ℝ) ^ (1 - β) := by
  let P := ∑ n ∈ Icc 1 Z, realCoeff χ n / (n : ℝ)
  let S := ∑ n ∈ Icc 1 Z, realCoeff χ n / (n : ℝ) ^ β
  have hcast : (P : ℂ) = ∑ n ∈ Icc 1 Z, χ n / (n : ℂ) ^ (1 : ℂ) := by
    simp only [P, Complex.ofReal_sum, Complex.ofReal_div, ofReal_realCoeff h₂,
      Complex.ofReal_natCast, Complex.cpow_one]
  have h₁ : ‖χ.LFunction 1 - (P : ℂ)‖ ≤ (q : ℝ) * (Z : ℝ) ^ (-(1 : ℝ)) := by
    simpa only [hcast, norm_one, Complex.one_re, div_one, one_mul] using
      norm_LFunction_sub_sum_le hχ (s := 1) (by norm_num) hZ
  have hS : |S| ≤ (q : ℝ) * (Z : ℝ) ^ (-β) := by
    rw [Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv]
    exact zero_packet_bound hχ hβ hz hZ
  have hP : |P| ≤ |S - P| + |S| := by
    simpa only [sub_zero, abs_sub_comm P S] using abs_sub_le P S 0
  have hV := realCoeff_packet_variation χ hβ.2 hZ
  have hE : (q : ℝ) * (Z : ℝ) ^ (-(1 : ℝ)) ≤ (q : ℝ) * (Z : ℝ) ^ (-β) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hZ)
      (neg_le_neg hβ.2)) (Nat.cast_nonneg _)
  have htri := norm_add_le (χ.LFunction 1 - (P : ℂ)) (P : ℂ)
  rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at htri
  change |S - P| ≤ _ at hV
  linarith only [h₁, hS, hP, hV, hE, htri]

-- Spending a small exponent on each logarithm lets us use a fixed-width
-- near case `1 - β ≤ η`, instead of a width depending on the modulus.
private lemma gap_log_upper {X η d : ℝ} (hX : 1 ≤ X) (hη : 0 < η) (hd : d ≤ η) :
    (Real.log X) ^ 2 * X ^ d ≤ X ^ (η + η + η) / η ^ 2 := by
  have hX₀ := zero_lt_one.trans_le hX
  calc
    _ ≤ (X ^ η / η) ^ 2 * X ^ η := mul_le_mul
      (pow_le_pow_left₀ (Real.log_nonneg hX) (Real.log_le_rpow_div hX₀.le hη) 2)
      (Real.rpow_le_rpow_of_exponent_le hX hd) (Real.rpow_nonneg hX₀.le _) (sq_nonneg _)
    _ = _ := by rw [div_pow, Real.rpow_add hX₀, Real.rpow_add hX₀]; ring

private lemma gap_tail_upper {Q T β a e : ℝ} (hT : 1 ≤ T) (hQT : Q ≤ T)
    (haT : 4 ≤ a * T) (hβ : 1 / 2 ≤ β) (he : e ≤ 1) :
    2 * (Q * (T ^ 8) ^ (-β)) ≤ (a / 2) * T ^ (-e) := by
  have hT₀ := zero_lt_one.trans_le hT
  calc
    _ ≤ 2 * (T * (T ^ 8) ^ (-β)) := by gcongr
    _ = 2 * T ^ (1 + 8 * (-β)) := by
      rw [Real.rpow_add hT₀, Real.rpow_one, ← Real.rpow_natCast_mul hT₀.le 8, Nat.cast_ofNat]
    _ ≤ 2 * T ^ (-(1 : ℝ) + (-e)) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hT (by linarith only [hβ, he])) (by norm_num)
    _ = (2 / T) * T ^ (-e) := by rw [Real.rpow_add hT₀, Real.rpow_neg_one]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hT₀).mpr (by linarith only [haT]))
      (Real.rpow_nonneg hT₀.le _)

-- At the cutoff T^8 the two tails cost at most half the available lower
-- bound. The other half must come from the variation of the finite packet.
private lemma gap_near {Q T β a e : ℝ} (hT : 1 ≤ T) (hQT : Q ≤ T) (haT : 4 ≤ a * T)
    (he : 0 < e) (he' : e ≤ 1) (hβ : β ∈ Set.Icc (1 / 2 : ℝ) 1) (hd : 1 - β ≤ e / 24)
    (h : a * T ^ (-e) ≤ 2 * (Q * (T ^ 8) ^ (-β)) +
      (1 - β) * (Real.log (T ^ 8)) ^ 2 * (T ^ 8) ^ (1 - β)) :
    (a / 2 * (e / 24) ^ 2) * T ^ (-(2 * e)) ≤ 1 - β := by
  let η := e / 24
  have hη : 0 < η := by dsimp [η]; positivity
  have hT₀ := zero_lt_one.trans_le hT
  have ht := gap_tail_upper hT hQT haT hβ.1 he'
  have hv := gap_log_upper (one_le_pow₀ (n := 8) hT) hη hd
  rw [← Real.rpow_natCast_mul hT₀.le 8 (η + η + η),
    show (8 : ℕ) * (η + η + η) = e by dsimp [η]; ring] at hv
  have hd' : (a / 2) * T ^ (-e) ≤ (1 - β) * (T ^ e / η ^ 2) := by
    linarith only [h, ht, mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hβ.2)]
  have hTe := Real.rpow_pos_of_pos hT₀ e
  calc
    _ = (a / 2 * T ^ (-e)) * (η ^ 2 * T ^ (-e)) := by
      rw [show -(2 * e) = -e + -e by ring, Real.rpow_add hT₀]
      dsimp only [η]
      ring
    _ ≤ ((1 - β) * (T ^ e / η ^ 2)) * (η ^ 2 * T ^ (-e)) :=
      mul_le_mul_of_nonneg_right hd' (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hT₀.le _))
    _ = _ := by rw [Real.rpow_neg hT₀.le]; field_simp [hη.ne', hTe.ne']

/-- Uniform power gaps for all real zeros in `[1/2, 1]`, conditional only on
uniform primitive-character power lower bounds for the values at one. -/
theorem realZeroGap_of_primitiveLowerBound
    (lower : ∀ (ε : ℝ), 0 < ε → OneCharacter.PrimitiveLowerBound ε) :
    ∀ (ε : ℝ), 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → χ ≠ 1 → χ ^ 2 = 1 →
        ∀ β ∈ Set.Icc (1 / 2 : ℝ) 1, χ.LFunction (β : ℂ) = 0 →
          β ≤ 1 - c * (q : ℝ) ^ (-ε) := by
  intro ε hε
  let e := min (ε / 2) 1
  have he : 0 < e := lt_min (by positivity) zero_lt_one
  have he' : e ≤ 1 := min_le_right ..
  have heε : 2 * e ≤ ε := by linarith only [show e ≤ ε / 2 from min_le_left ..]
  obtain ⟨a, ha, hL⟩ := lower e he
  obtain ⟨K, hK⟩ := exists_nat_ge (max 1 (4 / a))
  have hK₁ : 1 ≤ (K : ℝ) := (le_max_left ..).trans hK
  have hK₀ := zero_lt_one.trans_le hK₁
  have hKa : 4 ≤ (K : ℝ) * a := (div_le_iff₀ ha).mp ((le_max_right ..).trans hK)
  let A := a / 2 * (e / 24) ^ 2
  let c := min (e / 24) (A * (K : ℝ) ^ (-(2 * e)))
  have hA : 0 < A := by dsimp [A]; positivity
  have hc : 0 < c := lt_min (by positivity) (mul_pos hA (Real.rpow_pos_of_pos hK₀ _))
  refine ⟨c, hc, ?_⟩
  intro q inst χ hp hχ h₂ β hβ hz
  have hq : 1 ≤ (q : ℝ) := Nat.one_le_cast.mpr (NeZero.pos q)
  have hq₀ := zero_lt_one.trans_le hq
  by_cases hd : 1 - β ≤ e / 24
  · let T := (K : ℝ) * (q : ℝ)
    have hQT : (q : ℝ) ≤ T := le_mul_of_one_le_left hq₀.le hK₁
    have hKT : (K : ℝ) ≤ T := le_mul_of_one_le_right hK₀.le hq
    have haT : 4 ≤ a * T := by
      rw [mul_comm] at hKa
      exact hKa.trans (mul_le_mul_of_nonneg_left hKT ha.le)
    have hZ : 1 ≤ (K * q) ^ 8 := pow_pos (Nat.mul_pos (Nat.one_le_cast.mp hK₁) (NeZero.pos q)) _
    have H := (hL q χ hp hχ h₂).trans (norm_LFunction_one_le_of_realZero hχ h₂ hβ hz hZ)
    rw [Nat.cast_pow, Nat.cast_mul] at H
    have H' := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hq₀ hQT
      (neg_nonpos.mpr he.le)) ha.le).trans H
    have hnear := gap_near (hq.trans hQT) hQT haT he he' hβ hd H'
    have hgap : c * (q : ℝ) ^ (-ε) ≤ 1 - β := calc
      _ ≤ (A * (K : ℝ) ^ (-(2 * e))) * (q : ℝ) ^ (-(2 * e)) :=
        mul_le_mul (min_le_right ..) (Real.rpow_le_rpow_of_exponent_le hq (neg_le_neg heε))
          (Real.rpow_nonneg hq₀.le _) (mul_nonneg hA.le (Real.rpow_nonneg hK₀.le _))
      _ = A * T ^ (-(2 * e)) := by rw [mul_assoc, ← Real.mul_rpow hK₀.le hq₀.le]
      _ ≤ _ := hnear
    linarith only [hgap]
  · have hfar : c * (q : ℝ) ^ (-ε) ≤ e / 24 := calc
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hq
        (neg_nonpos.mpr hε.le)) hc.le
      _ = c := mul_one _
      _ ≤ _ := min_le_left ..
    linarith only [lt_of_not_ge hd, hfar]

end

end Siegel12
end

-- Work12.Repulsion
section
/- # Siegel's ineffective lower bound at one
A second-order character packet over a finite four-variable hyperbola has
nonnegative coefficients. A real zero of a fixed primitive real character
precludes too small an L-value for any other primitive real character.
-/
namespace Siegel12
open Finset Filter
open scoped Topology
noncomputable section

private lemma sign_real {q : ℕ} {χ : DirichletCharacter ℂ q} (h₂ : χ^2=1) :
    IsSignCharacter (realCoeff χ) :=
  ⟨realCoeff_one χ, realCoeff_mul h₂, realCoeff_values h₂⟩

private lemma IsSignCharacter.abs_bound {f : ℕ → ℝ} (hf : IsSignCharacter f) (n : ℕ) :
    |f n| ≤ 1 := by rcases hf.values n with h | h | h <;> simp [h]

private lemma abs_packet_le_L_plus {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (h₂ : χ^2=1) {Z : ℕ} (hZ : 1 ≤ Z) {b : ℝ} (hb : 0 < b) :
    |packet Z (realCoeff χ) b| ≤ ‖χ.LFunction b‖ + (q : ℝ) * (Z : ℝ)^(-b) := by
  have he : (packet Z (realCoeff χ) b : ℂ) = ∑ n ∈ Icc 1 Z, χ n / (n : ℂ)^(b : ℂ) := by
    simp only [packet, Complex.ofReal_sum, Complex.ofReal_mul, ofReal_realCoeff h₂,
      Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast, Complex.ofReal_neg,
      Complex.cpow_neg, div_eq_mul_inv]
  have h := norm_LFunction_sub_sum_le hχ (s := (b : ℂ)) hb hZ
  rw [←he, Complex.norm_of_nonneg hb.le, Complex.ofReal_re, div_self hb.ne', one_mul] at h
  calc
    _ = ‖(packet Z (realCoeff χ) b : ℂ)‖ := (Complex.norm_real _).symm
    _ ≤ ‖χ.LFunction b‖ + ‖χ.LFunction b - packet Z (realCoeff χ) b‖ := by
      have hh := norm_sub_le (χ.LFunction b) (χ.LFunction b - packet Z (realCoeff χ) b)
      simpa using hh
    _ ≤ _ := by linarith

/-- Finite pair repulsion at a real zero of `χ`. -/
theorem finite_repulsion {q r : ℕ} [NeZero q] [NeZero r] {χ : DirichletCharacter ℂ q}
    {ψ : DirichletCharacter ℂ r} (hp : χ.IsPrimitive) (hP : ψ.IsPrimitive)
    (hχ : χ ≠ 1) (hψ : ψ ≠ 1) (h₂ : χ^2=1) (h₂' : ψ^2=1) (hne : ∀ e : q = r, e ▸ χ ≠ ψ)
    {β : ℝ} (hb : 0<β) (hb' : β<1) (hzero : χ.LFunction β = 0)
    {N Z : ℕ} (hZ : 1 ≤ Z) (hZN : Z^3 ≤ N) :
    1 ≤ 3 * ((q : ℝ) * r) * (Z : ℝ)^(-β) * ((N : ℝ)^(1-β)*(1+Real.log N))^3 +
        (Z : ℝ)^3*(N : ℝ)^(-β) + ((N : ℝ)^(1-β)/(1-β))*(1+Real.log Z)^2*
          (‖ψ.LFunction 1‖ + (r : ℝ)/Z) +
        ((q : ℝ)/(1-β))*(Z : ℝ)^(-β)*((Z : ℝ)^(1-β)*(1+Real.log Z))^2 := by
  let f := realCoeff χ
  let g := realCoeff ψ
  let h := fun n ↦ f n * g n
  have hf := (sign_real h₂).abs_bound
  have hg := (sign_real h₂').abs_bound
  have hh (n : ℕ) : |h n| ≤ 1 := by
    dsimp [h]; rw [abs_mul]; exact mul_le_one₀ (hf n) (abs_nonneg _) (hg n)
  have hz : Z ≤ N := (Nat.le_self_pow (by decide : 3 ≠ 0) Z).trans hZN
  have hzR : (1 : ℝ) ≤ Z := Nat.one_le_cast.mpr hZ
  have hq : 1 ≤ (q : ℝ) := Nat.one_le_cast.mpr (NeZero.pos q)
  have hr : 1 ≤ (r : ℝ) := Nat.one_le_cast.mpr (NeZero.pos r)
  have hpos := hyper_rpow_ge_one (sign_real h₂) (sign_real h₂') β (hZ.trans hz)
  have htail := abs_hyper_sub_boxHyper_le (f:=f) (g:=g) (h:=h) hZ hz hb hb'.le hf hg hh
    (fun a b ↦ (abs_realCoeff_sum_Ioc_le hχ a b).trans (le_mul_of_one_le_right (Nat.cast_nonneg q) hr))
    (fun a b ↦ (abs_realCoeff_sum_Ioc_le hψ a b).trans (le_mul_of_one_le_left (Nat.cast_nonneg r) hq))
    (fun a b ↦ by simpa only [h, f, g, realCoeff_productChar h₂, Nat.cast_mul] using
      abs_realCoeff_sum_Ioc_le (productChar_ne_one_of_distinct hp hP h₂' hne) a b)
  have hbox := abs_boxSum_sub_main_le (f:=f) (g:=g) (h:=h) hZN hb.le hb' hf hg hh
  have hbZ (w : ℕ → ℝ) (hw : ∀ n, |w n| ≤ 1) (b : ℝ) (hble : b ≤ 1) :
      |packet Z w b| ≤ (Z : ℝ)^(1-b)*(1+Real.log Z) :=
    (abs_packet_le_powerSum Z b hw).trans (powerSum_le_mul_one_add_log hble hzR)
  have hf1 : |packet Z f 1| ≤ 1 + Real.log Z := by simpa using hbZ f hf 1 le_rfl
  have hh1 : |packet Z h 1| ≤ 1 + Real.log Z := by simpa using hbZ h hh 1 le_rfl
  have hg1 : |packet Z g 1| ≤ ‖ψ.LFunction 1‖ + (r:ℝ) / Z := by
    simpa only [g, Complex.ofReal_one, Real.rpow_neg_one, div_eq_mul_inv] using
      abs_packet_le_L_plus hψ h₂' hZ (show 0 < (1:ℝ) by norm_num)
  have hf0 : |packet Z f β| ≤ (q:ℝ) * (Z:ℝ)^(-β) := by
    simpa only [f, hzero, norm_zero, zero_add] using abs_packet_le_L_plus hχ h₂ hZ hb
  have hres : (N : ℝ)^(1-β)/(1-β)*(packet Z f 1 * packet Z g 1 * packet Z h 1) ≤
      ((N : ℝ)^(1-β)/(1-β))*(1+Real.log Z)^2*(‖ψ.LFunction 1‖+(r:ℝ)/Z) := by
    calc
      _ ≤ ((N : ℝ)^(1-β)/(1-β))*(|packet Z f 1| * |packet Z g 1| * |packet Z h 1|) := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sub_nonneg.mpr hb'.le))
        simpa only [abs_mul] using le_abs_self (packet Z f 1 * packet Z g 1 * packet Z h 1)
      _ ≤ ((N : ℝ)^(1-β)/(1-β))*((1+Real.log Z)*(‖ψ.LFunction 1‖+(r:ℝ)/Z)*(1+Real.log Z)) := by
        gcongr
      _ = _ := by ring
  have herr : powerSumConstant β*(packet Z f β*packet Z g β*packet Z h β) ≤
      ((q:ℝ)/(1-β))*(Z:ℝ)^(-β)*((Z:ℝ)^(1-β)*(1+Real.log Z))^2 := by
    have hg0 := hbZ g hg β hb'.le
    have hh0 := hbZ h hh β hb'.le
    have hP0 := abs_powerSumConstant_le hb.le hb'
    calc
      _ ≤ |powerSumConstant β| * (|packet Z f β| * |packet Z g β| * |packet Z h β|) := by
        simpa only [abs_mul] using le_abs_self (powerSumConstant β*(packet Z f β*packet Z g β*packet Z h β))
      _ ≤ (1/(1-β))*(((q:ℝ) * (Z:ℝ)^(-β))*((Z:ℝ)^(1-β)*(1+Real.log Z))*((Z:ℝ)^(1-β)*(1+Real.log Z))) := by
        gcongr
      _ = _ := by ring
  change 1 ≤ hyper N (fun i j k l ↦ f j * g k * h l * ((i*j*k*l : ℕ):ℝ)^(-β)) at hpos
  change |hyper N (fun i j k l ↦ f j * g k * h l * ((i*j*k*l : ℕ):ℝ)^(-β)) - boxSum N Z f g h β| ≤ _ at htail
  linarith only [hpos, le_of_abs_le htail, le_of_abs_le hbox, hres, herr]

/-- Siegel's ineffective `q⁻ᵋ` lower bound, for nonprincipal primitive
real Dirichlet characters of every positive modulus. -/
theorem primitiveLowerBound (ε : ℝ) (hε : 0 < ε) :
    OneCharacter.PrimitiveLowerBound ε := by
  let δ := min (1/100:ℝ) (ε/100)
  have hd : 0 < δ := lt_min (by norm_num) (by positivity)
  have hd₁ : δ ≤ 1/100 := min_le_left ..
  have hd₂ : δ ≤ ε/100 := min_le_right ..
  rcases OneCharacter.alternative_of_width hd (by linarith only [hd₁])
    (show 8*δ ≤ ε by linarith only [hd, hd₂]) with hex | hout
  · obtain ⟨q, inst, χ, hp, hχ, h₂, β, hβ, hzero⟩ := hex
    have hb₀ := hβ.1
    have hb₁ := hβ.2
    have hb : 99/100 ≤ β := by linarith only [hb₀, hd₁]
    obtain ⟨K, hK, hroom⟩ := repulsion_room hε hb hb₁ (by linarith only [hb₀, hd₂])
    let B := max K q
    have hB : 1 ≤ B := hK.trans (le_max_left ..)
    have hc : 0 < (B:ℝ)^(-ε) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hB) _
    have hL : 0 < ‖χ.LFunction 1‖ := norm_pos_iff.mpr (χ.LFunction_apply_one_ne_zero hχ)
    refine ⟨min ((B:ℝ)^(-ε)) ‖χ.LFunction 1‖, lt_min hc hL, ?_⟩
    intro r instR ψ hP hψ h₂'
    have hr : 1 ≤ r := NeZero.pos r
    by_cases h : ∃ e : q = r, e ▸ χ = ψ
    · obtain ⟨rfl, rfl⟩ := h
      calc
        _ ≤ min ((B:ℝ)^(-ε)) ‖χ.LFunction 1‖ * 1 :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos
            (Nat.one_le_cast.mpr hr) (neg_nonpos.mpr hε.le)) (le_min hc.le hL.le)
        _ ≤ _ := by rw [mul_one]; exact min_le_right ..
    · have hne : ∀ e : q = r, e ▸ χ ≠ ψ := fun e eq ↦ h ⟨e,eq⟩
      let T := B*r
      have htB : B ≤ T := Nat.le_mul_of_pos_right _ hr
      have htr : r ≤ T := Nat.le_mul_of_pos_left _ hB
      have ht1 : 1 ≤ T := hB.trans htB
      have hlarge : (T:ℝ)^(-ε) < ‖ψ.LFunction 1‖ := by
        by_contra! hf
        have hle := finite_repulsion hp hP hχ hψ h₂ h₂' hne
          (show 0 < β by linarith only [hb]) hb₁ hzero
          (N:=T^48) (Z:=T^8) (Nat.one_le_pow _ _ ht1)
          (show (T^8)^3 ≤ T^48 by rw [←pow_mul]; exact Nat.pow_le_pow_right ht1 (by decide))
        have hlt := hroom T q r ‖ψ.LFunction 1‖ (Nat.cast_le.mpr ((le_max_left ..).trans htB))
          (Nat.one_le_cast.mpr (NeZero.pos q)) (Nat.cast_le.mpr ((le_max_right ..).trans htB))
          (Nat.one_le_cast.mpr hr) (Nat.cast_le.mpr htr) (norm_nonneg _) hf
        push_cast at hle
        exact (not_lt_of_ge hle) hlt
      calc
        _ ≤ (B:ℝ)^(-ε) * (r:ℝ)^(-ε) := mul_le_mul_of_nonneg_right (min_le_left ..)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ = (T:ℝ)^(-ε) := by dsimp only [T]; rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        _ ≤ _ := hlarge.le
  · exact hout

/-- The real zero form, with the possible ineffective positive constant. -/
theorem realZeroGap (ε : ℝ) (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → χ ^ 2 = 1 → ∀ β ∈ Set.Icc (1/2:ℝ) 1,
      χ.LFunction (β:ℂ) = 0 → β ≤ 1 - c * (q:ℝ)^(-ε) :=
  realZeroGap_of_primitiveLowerBound primitiveLowerBound ε hε

end
end Siegel12
end

-- Work12.ZeroRegion
section
/- # The zero-free region, given a local logarithmic derivative bound
The constant in the near-real square-character case uses Siegel's theorem. -/
namespace SW12
open Complex DirichletCharacter
noncomputable section

private lemma zeta_regular_nonzero {s : ℂ} (hs : 1/2 ≤ s.re) (hd : ‖s - 1‖ ≤ 1/4) :
    reg (1 : DirichletCharacter ℂ 1) s ≠ 0 := by
  have hp : 0 < s.re := by linarith
  have hh := Siegel12.norm_zetaFloorIntegral_le hp
  have hh' : ‖Siegel12.zetaFloorIntegral s‖ ≤ 2 := hh.trans ((div_le_iff₀ hp).mpr (by linarith))
  have hw : ‖(s-1) * Siegel12.zetaFloorIntegral s‖ < 1 := by
    rw [norm_mul]; calc
      _ ≤ (1/4 : ℝ)*2 := mul_le_mul hd hh' (norm_nonneg _) (by norm_num)
      _ < _ := by norm_num
  rw [reg, if_pos rfl, Siegel12.LFunctionTrivChar₁_eq_floorIntegral hp,
    show s+s*(s-1)*Siegel12.zetaFloorIntegral s = s*(1+(s-1)*Siegel12.zetaFloorIntegral s) by ring]
  apply mul_ne_zero (ne_zero_of_re_pos hp); intro he
  have he' : (s-1)*Siegel12.zetaFloorIntegral s = -1 := by linear_combination he
  simp [he'] at hw

/-- A Vinogradov-style height convention for the elementary de la Vallée Poussin
part and the exceptional real zero part in a single denominator. -/
theorem region_of_landau {C : ℝ} (hC : 1 ≤ C) (hU : LandauUpper C) (ε : ℝ) (hε : 0<ε) :
    ∃ c : ℝ, 0<c ∧ c ≤ 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ (β t : ℝ), reg χ (atPoint β t) = 0 →
        β ≤ 1 - c/(ht q t + (q:ℝ)^ε) := by
  obtain ⟨k,hk,hV⟩ := Siegel12.realZeroGap ε hε
  let c := min (1/(2000000*C)) (min k (1/2))
  have hCp : 0<C := zero_lt_one.trans_le hC
  have hc : 0<c := lt_min (by positivity) (lt_min hk (by norm_num))
  have hc₁ : c≤1/(2000000*C) := min_le_left ..
  have hc₂ : c≤k := (min_le_right ..).trans (min_le_left ..)
  have hc₃ : c≤1/2 := (min_le_right ..).trans (min_le_right ..)
  refine ⟨c,hc,by linarith only [hc₃],?_⟩
  intro q inst χ hp β t hz
  have hq : 1≤(q:ℝ) := Nat.one_le_cast.mpr (NeZero.pos q)
  have hT := one_le_ht q t
  have hTp : 0<ht q t := zero_lt_one.trans_le hT
  have hQ : 0<(q:ℝ)^ε := Real.rpow_pos_of_pos (zero_lt_one.trans_le hq) _
  have hu : c/(ht q t + (q:ℝ)^ε) ≤ shift C q t / 20 := by
    calc
      _ ≤ (1 / (2000000 * C))/(ht q t) := div_le_div₀ (by positivity) hc₁ hTp (le_add_of_nonneg_right hQ.le)
      _ = _ := by rw [shift]; ring
  have hv : c/(ht q t + (q:ℝ)^ε) ≤ k * (q:ℝ)^(-ε) := by
    rw [Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv]
    exact div_le_div₀ hk.le hc₂ hQ (le_add_of_nonneg_left hTp.le)
  by_cases hcase : 4*shift C q t ≤ |t| ∨ χ^2≠1
  · linarith only [hu,trig_exclusion hC hU q χ β t hz hcase]
  push Not at hcase
  by_cases hχ : χ = 1
  · subst χ
    have hq' : q = 1 := hp.symm.trans conductor_one
    subst q
    by_contra! hnear
    have hb : β<1 := lt_of_not_ge (fun h ↦ reg_ne_zero_of_one_le_re (1:DirichletCharacter ℂ 1) (s:=atPoint β t) (by simpa) hz)
    have ha := shift_small hC 1 t
    have hs : 1/2 ≤ (atPoint β t).re := by simp; linarith only [hnear,hu,ha]
    apply zeta_regular_nonzero hs _ hz
    have hh : atPoint β t - 1 = ((β-1:ℝ):ℂ) + t*I := by simp [atPoint]; ring
    rw [hh]; apply (norm_add_le _ _).trans
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith only [hb] : β-1≤0), norm_mul,
      Complex.norm_real,Real.norm_eq_abs,norm_I,mul_one]
    linarith only [hnear, hu, hcase.1, ha]
  · by_cases ht : t = 0
    · subst t
      by_cases hβ : 1/2 ≤ β
      · have hb : β≤1 := le_of_not_ge (fun h ↦ reg_ne_zero_of_one_le_re χ (s:=atPoint β 0) (by simpa) hz)
        simp only [reg, if_neg hχ, atPoint_zero] at hz
        linarith only [hv, hV q χ hp hχ hcase.2 β ⟨hβ,hb⟩ hz]
      · have ha := shift_small hC q 0
        linarith only [lt_of_not_ge hβ, hu, ha]
    · linarith only [hu,low_pair_exclusion hC hU q χ hχ hcase.2 β t ht hcase.1.le hz]

end
end SW12
end

-- Work12.LocalLaw
section
/- # A counted local zero expansion sufficient for Siegel--Walfisz
Only ordinates at the center height and a narrow real slice around one
are needed. `S` consists of genuine zeros with multiplicities and contains
every zero near `1+it`; it can include further zeros at bounded distance.
-/
namespace SW12
open Complex Finset
noncomputable section

structure LocalData (C : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    (S : Finset ℂ) (m : ℂ → ℕ) : Prop where
  actual : ∀ ρ ∈ S, reg χ ρ = 0
  order : ∀ ρ ∈ S, 1 ≤ m ρ
  ordinate : ∀ ρ ∈ S, |ρ.im-t| ≤ 2
  includeNear : ∀ ρ, reg χ ρ = 0 → ‖ρ-atPoint 1 t‖ ≤ 1/16 → ρ∈S
  count : (∑ ρ ∈ S, (m ρ:ℝ)) ≤ C * ht q t
  approx : ∀ σ : ℝ, |σ-1| ≤ 1/16 → reg χ (atPoint σ t) ≠ 0 →
    ‖logDeriv (reg χ) (atPoint σ t) - ∑ ρ ∈ S, (m ρ : ℂ) / (atPoint σ t - ρ)‖ ≤ C * ht q t

def LocalLaw (C : ℝ) : Prop := ∀ q : ℕ, ∀ [NeZero q], ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
  ∃ S m, LocalData C χ t S m

lemma LocalLaw.landauUpper {C : ℝ} (h : LocalLaw C) : LandauUpper C := by
  classical
  intro q inst χ a t ha ha' U hU
  obtain ⟨S,m,D⟩ := h q χ t
  let z := atPoint (1+a) t
  have hz : z.re > 1 := by simp [z]; exact ha
  have hzR := reg_ne_zero_of_one_le_re χ hz.le
  have Hertz (ρ : ℂ) (hρ : ρ ∈ S) : ρ.re < 1 := lt_of_not_ge fun he ↦ reg_ne_zero_of_one_le_re χ he (D.actual ρ hρ)
  have hhit (ρ : ℂ) (hρ : ρ∈S) : 0 ≤ hit a t ρ := by
    change 0 ≤ ((z-ρ)⁻¹).re
    rw [inv_re]; exact mul_nonneg (sub_nonneg.mpr ((Hertz ρ hρ).le.trans hz.le)) (inv_nonneg.mpr (normSq_nonneg _))
  have hup : U ⊆ S := fun ρ hρ ↦ D.includeNear ρ (hU ρ hρ).1 (hU ρ hρ).2
  have htot : ∑ ρ∈U, hit a t ρ ≤ ∑ ρ∈S, (m ρ : ℝ)*hit a t ρ := by
    apply (sum_le_sum_of_subset_of_nonneg hup (fun ρ hρ _ ↦ hhit ρ hρ)).trans
    apply sum_le_sum; intro ρ hρ
    exact le_mul_of_one_le_left (hhit ρ hρ) (Nat.one_le_cast.mpr (D.order ρ hρ))
  have he := D.approx (1+a) (by rw [add_sub_cancel_left, abs_of_nonneg ha.le]; exact ha') hzR
  have he' := (abs_le.mp ((abs_re_le_norm _).trans he)).1
  rw [Complex.sub_re,Complex.re_sum] at he'
  have hsum (ρ : ℂ) : (((m ρ):ℂ)/(z-ρ)).re = (m ρ : ℝ)*hit a t ρ := by
    change (((m ρ):ℂ)/(z-ρ)).re = (m ρ:ℝ)*((z-ρ)⁻¹).re
    simp [div_eq_mul_inv,Complex.mul_re]
  change -(C * ht q t) ≤ (logDeriv (reg χ) z).re - ∑ ρ∈S, (((m ρ):ℂ)/(z-ρ)).re at he'
  simp only [hsum] at he'
  have hz₁ : z ≠ 1 := by intro e; simp [e] at hz
  have hL : χ.LFunction z ≠ 0 := χ.LFunction_ne_zero_of_one_le_re (Or.inr hz₁) hz.le
  have hs : ld χ a t = -(logDeriv (reg χ) z).re + pole χ a t := by
    unfold ld; change (-deriv χ.LFunction z / χ.LFunction z).re = _
    rw [logDeriv_reg χ hz₁ hL, Complex.add_re, neg_div, neg_re, logDeriv_apply]
    congr 1; by_cases hχ : χ=1
    · rw [if_pos hχ,pole,if_pos hχ,one_div]
      have hre : (z-1).re = a := by simp [z]
      have him : (z-1).im = t := by simp [z]
      rw [inv_re, normSq_apply, hre, him]; ring
    · simp [pole,hχ]
  linarith only [hs, he', htot]

end
end SW12
end

-- Work12.Window
section
/- # A uniform power-saving zero-free window for primitive L-functions
`window_of_local` only requires a counted local logarithmic-derivative expansion
for the entire regularized L-family. All character positivity and
ineffective real-zero separation are built into its proof.
-/
namespace SW12
open Complex Finset
noncomputable section

def scale (ε : ℝ) (q : ℕ) (t : ℝ) := ht q t + (q:ℝ)^ε

lemma ht_near {q : ℕ} [NeZero q] {t u : ℝ} (h : |u-t| ≤ 2) : ht q u ≤ 2 * ht q t := by
  have hq : 1 ≤ (q : ℝ) := Nat.one_le_cast.mpr (NeZero.pos q)
  have htu : |u| ≤ |t|+2 := by
    have hh := abs_add_le (u-t) t
    rw [sub_add_cancel] at hh; linarith only [h,hh]
  have H : (q:ℝ)*(2+|u|) ≤ ((q:ℝ)*(2+|t|))^2 := by
    rw [mul_pow]
    have hsq : (q:ℝ)≤(q:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hq) (Nat.cast_nonneg q)]
    gcongr
    nlinarith [sq_nonneg |t|, abs_nonneg t]
  have h' := Real.log_le_log (mul_pos (Nat.cast_pos.mpr (NeZero.pos q)) (by positivity)) H
  rw [Real.log_pow] at h'; unfold ht; push_cast at h'; linarith only [h']

/-- Nonvanishing and the regularized logarithmic derivative bound needed for
a Perron contour crossing `1`. -/
def Window (ε c K : ℝ) : Prop :=
  ∀ q : ℕ, ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
  ∀ (σ t : ℝ), 1 - c / scale ε q t ≤ σ → σ ≤ 17 / 16 →
    reg χ (atPoint σ t) ≠ 0 ∧ ‖logDeriv (reg χ) (atPoint σ t)‖ ≤ K * (scale ε q t)^2

theorem window_of_local {C : ℝ} (hC : 1 ≤ C) (hU : LocalLaw C) {ε : ℝ} (hε : 0<ε) :
    ∃ c : ℝ, 0<c ∧ c≤1 ∧ ∃ K : ℝ, 0<K ∧ Window ε c K := by
  obtain ⟨c,hc,hc1,hR⟩ := region_of_landau hC hU.landauUpper ε hε
  let d := c/16
  have hd : 0<d := by positivity
  have hd1 : d≤1/16 := by dsimp [d]; linarith only [hc1]
  have hCp : 0<C := zero_lt_one.trans_le hC
  refine ⟨d,hd,by linarith only [hd1], C * (1+1/d),by positivity,?_⟩
  intro q inst χ hp σ t hs hs'
  let D := scale ε q t
  have H := one_le_ht q t
  have hQ : 0≤(q:ℝ)^ε := Real.rpow_nonneg (Nat.cast_nonneg q) _
  have hD : 1 ≤ D := H.trans (le_add_of_nonneg_right hQ)
  have hD0 : 0<D := zero_lt_one.trans_le hD
  have hDh : ht q t ≤ D := le_add_of_nonneg_right hQ
  have hfrac : d/D ≤ d := div_le_self hd.le hD
  change 1-d/D ≤ σ at hs
  have hn : reg χ (atPoint σ t) ≠ 0 := by
    intro hzz
    have he := hR q χ hp σ t hzz
    change σ ≤ 1 - c / D at he
    have hl : d < c := by dsimp [d]; linarith only [hc]
    linarith only [hs, he, div_lt_div_of_pos_right hl hD0]
  refine ⟨hn,?_⟩
  obtain ⟨S,m,spec⟩ := hU q χ t
  have hμ (ρ : ℂ) (hρ : ρ∈S) : d/D ≤ σ - ρ.re := by
    have he := hR q χ hp ρ.re ρ.im (by simpa [atPoint] using spec.actual ρ hρ)
    have ht' := ht_near (q:=q) (spec.ordinate ρ hρ)
    have hsc : ht q ρ.im + (q:ℝ)^ε ≤ 2*D := by dsimp [D,scale]; linarith only [ht',hQ]
    have hcomp : c/(2*D) ≤ c/(ht q ρ.im + (q:ℝ)^ε) :=
      div_le_div_of_nonneg_left hc.le (by linarith only [one_le_ht q ρ.im,hQ]) hsc
    have hId : c/(2*D) = 8*(d/D) := by dsimp [d]; ring
    linarith only [he,hcomp,hs,hId,div_pos hd hD0]
  have hb : |σ-1| ≤ 1/16 := (abs_le.mpr ⟨by linarith only [hs, hfrac, hd1],by linarith only [hs']⟩)
  have he' := spec.approx σ hb hn
  let z := atPoint σ t
  have hsum : ‖∑ ρ∈S, (m ρ : ℂ)/(z-ρ)‖ ≤ C * ht q t * (D/d) := by
    calc
      _ ≤ ∑ ρ∈S, ‖(m ρ : ℂ)/(z-ρ)‖ := norm_sum_le ..
      _ ≤ ∑ ρ∈S, (m ρ : ℝ)*(D/d) := by
        apply sum_le_sum
        intro ρ hρ
        have hlo : d/D ≤ ‖z-ρ‖ := (hμ ρ hρ).trans (by simpa only [sub_re, z,atPoint_re] using re_le_norm (z-ρ))
        have hi := one_div_le_one_div_of_le (div_pos hd hD0) hlo
        rw [one_div_div] at hi
        rw [norm_div, Complex.norm_natCast,div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right spec.count (by positivity)
  change ‖logDeriv (reg χ) z‖ ≤ C*(1+1/d)*D^2
  calc
    _ ≤ C * ht q t + C * ht q t * (D/d) := by
      have hh := norm_add_le (logDeriv (reg χ) z - ∑ ρ∈S, (m ρ : ℂ)/(z-ρ)) (∑ ρ∈S, (m ρ : ℂ)/(z-ρ))
      rw [sub_add_cancel] at hh; exact hh.trans (add_le_add he' hsum)
    _ ≤ C*D^2 + C*D*(D/d) := by gcongr; exact hDh.trans (by nlinarith only [hD,sq_nonneg (D-1)])
    _ = _ := by ring

end
end SW12
end

-- Work12.RectangleParams
section
/- # A uniform Perron rectangle inside the zero-free window

Take `L = log x`. For levels `q ≤ L^B` and heights `|t| ≤ L^(A : ℝ)`,
`rectangleEps B` makes `scale` at most `√L` with leading constant one.
Thus the rectangle estimate keeps the *same* `c` and `K` as `Window`.
All levels, characters and points are quantified after the eventual threshold.
-/

namespace SW12
open Filter Set
noncomputable section

/-- Exponent used in the power-saving window for levels up to `L^B`. -/
def rectangleEps (B : ℕ) : ℝ := 1 / (4 * ((B : ℝ) + 1))

theorem rectangleEps_pos (B : ℕ) : 0 < rectangleEps B := by
  unfold rectangleEps
  positivity

private lemma mul_rectangleEps_le (B : ℕ) : (B : ℝ) * rectangleEps B ≤ 1 / 4 := by
  rw [rectangleEps, mul_one_div]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

private lemma log_height_le {A B : ℕ} {L : ℝ} (hL : 3 ≤ L) {q : ℕ} [NeZero q] {t : ℝ}
    (hq : (q : ℝ) ≤ L ^ B) (ht : |t| ≤ L ^ (A : ℝ)) :
    Real.log ((q : ℝ) * (2 + |t|)) ≤ ((B + A + 1 : ℕ) : ℝ) * Real.log L := by
  have hL₁ : 1 ≤ L := by linarith
  have hT : 1 ≤ L ^ A := one_le_pow₀ hL₁
  rw [Real.rpow_natCast] at ht
  have hprod : (q : ℝ) * (2 + |t|) ≤ L ^ (B + A + 1) := by
    rw [pow_succ, pow_add, mul_assoc]
    apply mul_le_mul hq _ (by positivity) (pow_nonneg (zero_le_one.trans hL₁) B)
    calc
      2 + |t| ≤ L ^ A * 3 := by linarith only [ht, hT]
      _ ≤ L ^ A * L := mul_le_mul_of_nonneg_left hL (pow_nonneg (zero_le_one.trans hL₁) A)
  have harg := mul_pos (Nat.cast_pos.mpr (NeZero.pos q) : 0 < (q : ℝ))
    (by positivity : 0 < 2 + |t|)
  simpa only [Real.log_pow] using Real.log_le_log harg hprod

/-- One threshold for *all* levels and ordinates, with no loss in front of `√L`. -/
theorem eventually_scale_le_sqrt (A B : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (t : ℝ),
      (q : ℝ) ≤ L ^ B → |t| ≤ L ^ (A : ℝ) → scale (rectangleEps B) q t ≤ Real.sqrt L := by
  let p : ℝ := 1 / 4
  have hp : 0 < p := by norm_num [p]
  let d : ℝ := (B + A + 1 : ℕ)
  filter_upwards [eventually_ge_atTop (3 : ℝ),
    ((isLittleO_log_rpow_atTop hp).const_mul_left d).eventuallyLE,
    (tendsto_rpow_atTop hp).eventually_ge_atTop 3] with L hL hlog hroot
  intro q _ t hq ht
  have hL₁ : 1 ≤ L := by linarith only [hL]
  have hL₀ := zero_lt_one.trans_le hL₁
  change ‖d * Real.log L‖ ≤ ‖L ^ p‖ at hlog
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL₀.le p)] at hlog
  have hheight := (log_height_le hL hq ht).trans ((Real.le_norm_self _).trans hlog)
  have hlevel : (q : ℝ) ^ rectangleEps B ≤ L ^ p := calc
    _ ≤ (L ^ B) ^ rectangleEps B := Real.rpow_le_rpow (Nat.cast_nonneg _) hq (rectangleEps_pos B).le
    _ = L ^ ((B : ℝ) * rectangleEps B) := (Real.rpow_natCast_mul hL₀.le B _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL₁ (mul_rectangleEps_le B)
  calc
    scale (rectangleEps B) q t ≤ 1 + L ^ p + L ^ p := add_le_add (add_le_add_right hheight 1) hlevel
    _ ≤ L ^ p * L ^ p := by nlinarith only [hroot, sq_nonneg (L ^ p - 3)]
    _ = Real.sqrt L := by rw [← Real.rpow_add hL₀, Real.sqrt_eq_rpow]; norm_num [p]

/-- Pointwise use of any window once its denominator fits under `√L`. -/
theorem Window.rectangle_of_scale_le_sqrt {ε c K L σ t : ℝ} (h : Window ε c K)
    (hc : 0 ≤ c) (hL : 16 ≤ L) {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hD : scale ε q t ≤ Real.sqrt L)
    (hσ : 1 - c / Real.sqrt L ≤ σ) (hσ' : σ ≤ 1 + 1 / L) :
    reg χ (atPoint σ t) ≠ 0 ∧ ‖logDeriv (reg χ) (atPoint σ t)‖ ≤ K * L := by
  have hD₀ : 0 < scale ε q t := add_pos_of_pos_of_nonneg (zero_lt_one.trans_le (one_le_ht q t))
    (Real.rpow_nonneg (Nat.cast_nonneg q) ε)
  have hl := sub_le_sub_left (div_le_div_of_nonneg_left hc hD₀ hD) 1
  have hr := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 16) hL
  obtain ⟨hn, hb⟩ := h q χ hχ σ t (hl.trans hσ) (by linarith only [hσ', hr])
  have hK := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hb) (pow_pos hD₀ 2)
  exact ⟨hn, hb.trans (mul_le_mul_of_nonneg_left ((Real.le_sqrt' hD₀).mp hD) hK)⟩

/-- Uniform, closed-coordinate form of the Perron rectangle estimate. -/
theorem Window.eventually_rectangle (A B : ℕ) {c K : ℝ} (h : Window (rectangleEps B) c K)
    (hc : 0 ≤ c) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → (q : ℝ) ≤ L ^ B → ∀ σ t : ℝ,
      1 - c / Real.sqrt L ≤ σ → σ ≤ 1 + 1 / L → |t| ≤ L ^ (A : ℝ) →
      reg χ (atPoint σ t) ≠ 0 ∧ ‖logDeriv (reg χ) (atPoint σ t)‖ ≤ K * L := by
  filter_upwards [eventually_scale_le_sqrt A B, eventually_ge_atTop (16 : ℝ)] with L hscale hL
  intro q _ χ hχ hq σ t hl hr ht
  exact h.rectangle_of_scale_le_sqrt hc hL hχ (hscale q t hq ht) hl hr

/-- Set form: the set here is definitionally `SW16.perronRect (1-c/√L) (1+1/L) (L^(A : ℝ))`,
without a dependency on the contour integration module. -/
theorem Window.eventually_perronRect (A B : ℕ) {c K : ℝ} (h : Window (rectangleEps B) c K)
    (hc : 0 ≤ c) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → (q : ℝ) ≤ L ^ B →
      ∀ s ∈ Icc (1 - c / Real.sqrt L) (1 + 1 / L) ×ℂ Icc (-(L ^ (A : ℝ))) (L ^ (A : ℝ)),
        reg χ s ≠ 0 ∧ ‖logDeriv (reg χ) s‖ ≤ K * L := by
  filter_upwards [h.eventually_rectangle A B hc] with L H
  intro q _ χ hχ hq s hs
  simpa only [atPoint, Complex.re_add_im] using H q χ hχ hq s.re s.im hs.1.1 hs.1.2 (abs_le.mpr hs.2)

end
end SW12
end

-- Work22.BC
section
/-
# Logarithmic derivative on a zero-free disk

If `f` is nonvanishing and holomorphic on `ball 0 R` and `‖f‖ ≤ exp M * ‖f 0‖` there,
then `‖f' / f‖ ≤ 8 * M * R / (R - r)^2` on the **closed** subdisk of radius `r < R`.
In particular, the constants in front of `M / R` are `32` for the half-disk and `200`
for the subdisk of radius `4 * R / 5`. No boundary regularity at radius `R` is required.
-/

namespace Landau22

open Metric

/-- Apply Borel–Carathéodory to the values on a Cauchy circle of radius `(R-r)/2` about `z`. -/
private theorem norm_deriv_le_of_re_le {g : ℂ → ℂ} {R M r : ℝ} {z : ℂ}
    (hR : 0 < R) (hM : 0 < M) (hg : DifferentiableOn ℂ g (ball 0 R))
    (hre : Set.MapsTo g (ball 0 R) {w | w.re ≤ M}) (hg0 : g 0 = 0)
    (hr : r < R) (hz : ‖z‖ ≤ r) : ‖deriv g z‖ ≤ 8 * M * R / (R - r) ^ 2 := by
  let d := (R - r) / 2
  have hd : 0 < d := half_pos (sub_pos.mpr hr)
  -- Every point of the closed Cauchy disk still has at least `d` clearance.
  have hinner {w : ℂ} (hw : w ∈ closedBall z d) : ‖w‖ ≤ R - d := by
    have ht : ‖w‖ ≤ dist w z + ‖z‖ := by
      simpa only [dist_zero_right] using dist_triangle w z 0
    have hwz : dist w z ≤ d := hw
    dsimp [d] at hwz ⊢
    linarith
  have hsub : closedBall z d ⊆ ball 0 R := fun _ hw ↦
    mem_ball_zero_iff.mpr ((hinner hw).trans_lt (sub_lt_self _ hd))
  calc
    ‖deriv g z‖ ≤ (2 * M * R / d) / d := by
      apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd (hg.diffContOnCl_ball hsub)
      intro w hw
      have hwc := sphere_subset_closedBall hw
      have hwR := hsub hwc
      calc
        ‖g w‖ ≤ 2 * M * ‖w‖ / (R - ‖w‖) :=
          Complex.borelCaratheodory_zero hM hg hre hR hwR hg0
        _ ≤ 2 * M * R / d := by
          apply div_le_div₀ (by positivity) ?_ hd ?_
          · exact mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hwR).le (by positivity)
          · linarith [hinner hwc]
    _ = 8 * M * R / (R - r) ^ 2 := by
      dsimp [d]
      field_simp [ne_of_gt (sub_pos.mpr hr)]
      ring

variable {f : ℂ → ℂ} {R M : ℝ}
variable (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball 0 R))
  (hnz : ∀ z ∈ ball 0 R, f z ≠ 0)
  (hbound : ∀ z ∈ ball 0 R, ‖f z‖ ≤ Real.exp M * ‖f 0‖) (hM : 0 < M)

include hR hf hnz hbound hM

/-- A zero-free holomorphic function with relative log-growth at most `M` on the open disk
has logarithmic derivative bounded on every strictly smaller closed disk. -/
theorem norm_logDeriv_le_of_radius {r : ℝ} (hr : r < R) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖deriv f z / f z‖ ≤ 8 * M * R / (R - r) ^ 2 := by
  have hsc : IsSimplyConnected (ball (0 : ℂ) R) := by
    let := contractibleSpace_ball (x := (0 : ℂ)) hR
    exact inferInstanceAs (SimplyConnectedSpace (ball (0 : ℂ) R))
  obtain ⟨L, hLc, hLift⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_ball
    hf.continuousOn (fun ⟨w, hw, he⟩ ↦ hnz w hw he)
  have hExp (w : ℂ) (hw : w ∈ ball 0 R) : Complex.exp (L w) = f w := hLift hw
  let g := fun w ↦ L w - L 0
  have hg' (w : ℂ) (hw : w ∈ ball 0 R) : HasDerivAt g (deriv f w / f w) w := by
    have hU := isOpen_ball.mem_nhds hw
    have hL : HasDerivAt L (deriv f w / Complex.exp (L w)) w :=
      HasDerivAt.of_comp_left (hLc.continuousAt hU) (Complex.hasDerivAt_exp _)
        (hf.differentiableAt hU).hasDerivAt (Complex.exp_ne_zero _) (hLift.eventuallyEq_of_mem hU)
    rw [hExp w hw] at hL
    exact hL.sub_const (L 0)
  have hg : DifferentiableOn ℂ g (ball 0 R) :=
    fun w hw ↦ (hg' w hw).differentiableAt.differentiableWithinAt
  have hnorm (w : ℂ) (hw : w ∈ ball 0 R) : Real.exp (L w).re = ‖f w‖ := by
    rw [← Complex.norm_exp, hExp w hw]
  have hre : Set.MapsTo g (ball 0 R) {w | w.re ≤ M} := by
    intro w hw
    change (L w).re - (L 0).re ≤ M
    rw [sub_le_iff_le_add, ← Real.exp_le_exp, Real.exp_add, hnorm w hw, hnorm 0 (mem_ball_self hR)]
    exact hbound w hw
  rw [← (hg' z (mem_ball_zero_iff.mpr (hz.trans_lt hr))).deriv]
  exact norm_deriv_le_of_re_le hR hM hg hre (by simp [g]) hr hz

/-- Fixed-fraction form with an explicit constant `8 / (1 - q)^2`. -/
theorem norm_logDeriv_le_of_fraction {q : ℝ} (hq : q < 1) {z : ℂ} (hz : ‖z‖ ≤ R * q) :
    ‖deriv f z / f z‖ ≤ (8 / (1 - q) ^ 2) * M / R := by
  have hr : R * q < R := by simpa only [mul_one] using mul_lt_mul_of_pos_left hq hR
  calc
    ‖deriv f z / f z‖ ≤ 8 * M * R / (R - R * q) ^ 2 :=
      norm_logDeriv_le_of_radius hR hf hnz hbound hM hr hz
    _ = (8 / (1 - q) ^ 2) * M / R := by
      rw [show R - R * q = R * (1 - q) by ring]
      field_simp [hR.ne', ne_of_gt (sub_pos.mpr hq)]

/-- Half-radius form: `C = 32`. -/
theorem norm_logDeriv_le_half {z : ℂ} (hz : ‖z‖ ≤ R / 2) :
    ‖deriv f z / f z‖ ≤ 32 * M / R := by
  have hz' : ‖z‖ ≤ R * (1 / 2) := by simpa only [mul_one_div] using hz
  convert norm_logDeriv_le_of_fraction hR hf hnz hbound hM (by norm_num : (1 / 2 : ℝ) < 1) hz'
    using 1
  norm_num

/-- Four-fifths-radius form: `C = 200`. -/
theorem norm_logDeriv_le_four_fifths {z : ℂ} (hz : ‖z‖ ≤ R * (4 / 5)) :
    ‖deriv f z / f z‖ ≤ 200 * M / R := by
  convert norm_logDeriv_le_of_fraction hR hf hnz hbound hM (by norm_num : (4 / 5 : ℝ) < 1) hz
    using 1
  norm_num

end Landau22
end

-- Work22.ZeroCount
section
/-
# Counting zeros in concentric closed disks

`diskZeros f r` is the finite support of the divisor of `f` on `closedBall 0 r`.
For `f` analytic there and nonzero at the center it consists exactly of the zeros,
including boundary zeros. Its weights are mathlib's natural multiplicities
`analyticOrderNatAt f z`. Their sum is `diskZeroCount f r`.

`diskZeroCount_le` bounds this count by `M / Real.log (R / r)` for `0 < r < R`,
assuming analyticity on the outer closed disk and `‖f z‖ ≤ Real.exp M * ‖f 0‖` on its sphere.
The proof applies mathlib's Jensen inequality `AnalyticOnNhd.sum_divisor_le` after rescaling
to absolute bound one.
-/

namespace Landau22

open MeromorphicOn Metric
open scoped Topology

/-- Compactness makes the support finite, even if the disk includes boundary zeros. -/
theorem divisor_closedBall_support_finite (f : ℂ → ℂ) (r : ℝ) :
    (divisor f (closedBall 0 r)).support.Finite :=
  (divisor f (closedBall 0 r)).finiteSupport (isCompact_closedBall 0 r)

/-- The support of the closed-disk divisor as a finset, with no proof arguments. -/
noncomputable def diskZeros (f : ℂ → ℂ) (r : ℝ) : Finset ℂ :=
  (divisor_closedBall_support_finite f r).toFinset

/-- The natural-number count of zeros with multiplicity. -/
noncomputable def diskZeroCount (f : ℂ → ℂ) (r : ℝ) : ℕ :=
  ∑ z ∈ diskZeros f r, analyticOrderNatAt f z

variable {f : ℂ → ℂ} {r R M : ℝ} {z : ℂ}

theorem coe_diskZeros_eq_support : (diskZeros f r : Set ℂ) = (divisor f (closedBall 0 r)).support :=
  Set.Finite.coe_toFinset _

theorem mem_diskZeros_iff_divisor_ne_zero :
    z ∈ diskZeros f r ↔ divisor f (closedBall 0 r) z ≠ 0 :=
  Set.Finite.mem_toFinset _

theorem diskZeros_subset_closedBall : (diskZeros f r : Set ℂ) ⊆ closedBall 0 r :=
  fun _ hz ↦ (divisor f (closedBall 0 r)).supportWithinDomain
    (mem_diskZeros_iff_divisor_ne_zero.mp hz)

/-- A divisor of an analytic function takes the natural multiplicity as its integer value. -/
theorem divisor_eq_analyticOrderNatAt {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U) (hz : z ∈ U) :
    divisor f U z = (analyticOrderNatAt f z : ℤ) := by
  rw [hf.divisor_apply hz, analyticOrderNatAt]
  cases analyticOrderAt f z using ENat.recTopCoe <;> rfl

/-- Since the center is not a zero, no point of the closed disk has infinite order. -/
theorem analyticOrderAt_ne_top_on_disk (hf : AnalyticOnNhd ℂ f (closedBall 0 r))
    (hf0 : f 0 ≠ 0) (hz : z ∈ closedBall 0 r) : analyticOrderAt f z ≠ ⊤ := by
  have hc : (0 : ℂ) ∈ closedBall 0 r := mem_closedBall_self (nonempty_closedBall.mp ⟨z, hz⟩)
  apply hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall _ _).isPreconnected hc hz
  simp [(hf 0 hc).analyticOrderAt_eq_zero.mpr hf0]

theorem analyticOrderNatAt_pos_iff_on_disk (hf : AnalyticOnNhd ℂ f (closedBall 0 r))
    (hf0 : f 0 ≠ 0) (hz : z ∈ closedBall 0 r) : 0 < analyticOrderNatAt f z ↔ f z = 0 := by
  rw [Nat.pos_iff_ne_zero, analyticOrderNatAt, ne_eq, ENat.toNat_eq_zero,
    or_iff_left (analyticOrderAt_ne_top_on_disk hf hf0 hz)]
  exact (hf z hz).analyticOrderAt_ne_zero

/-- On an analytic disk with nonzero center, the finset lists exactly the zeros. -/
theorem mem_diskZeros_iff (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (hf0 : f 0 ≠ 0) :
    z ∈ diskZeros f r ↔ z ∈ closedBall 0 r ∧ f z = 0 := by
  rw [mem_diskZeros_iff_divisor_ne_zero]
  by_cases hz : z ∈ closedBall 0 r
  · simp [hz, divisor_eq_analyticOrderNatAt hf hz, ← Nat.pos_iff_ne_zero,
      analyticOrderNatAt_pos_iff_on_disk hf hf0 hz]
  · simp [hz]

theorem coe_diskZeros (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (hf0 : f 0 ≠ 0) :
    (diskZeros f r : Set ℂ) = {z | z ∈ closedBall 0 r ∧ f z = 0} :=
  Set.ext fun _ ↦ mem_diskZeros_iff hf hf0

theorem finite_zeros_closedBall (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (hf0 : f 0 ≠ 0) :
    {z | z ∈ closedBall 0 r ∧ f z = 0}.Finite :=
  coe_diskZeros hf hf0 ▸ (diskZeros f r).finite_toSet

/-- Local analytic factorization with the same exponent used in `diskZeroCount`. -/
theorem exists_local_disk_factor (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (hf0 : f 0 ≠ 0)
    (hz : z ∈ closedBall 0 r) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ g z ≠ 0 ∧
      f =ᶠ[𝓝 z] fun w ↦ (w - z) ^ analyticOrderNatAt f z * g w :=
  (hf z hz).analyticOrderAt_ne_top.mp (analyticOrderAt_ne_top_on_disk hf hf0 hz)

/-- Conversion from the integer divisor sum in Jensen's formula to the natural finset count. -/
theorem finsum_divisor_eq_diskZeroCount (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) :
    (∑ᶠ z, divisor f (closedBall 0 r) z) = (diskZeroCount f r : ℤ) := by
  rw [finsum_eq_sum _ (divisor_closedBall_support_finite f r), diskZeroCount, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ hz ↦
    divisor_eq_analyticOrderNatAt hf (diskZeros_subset_closedBall hz)

/-- A finite set in the disk counts at most all its zeros; nonzero values contribute zero. -/
theorem sum_analyticOrderNatAt_le_diskZeroCount (hf : AnalyticOnNhd ℂ f (closedBall 0 r))
    {s : Finset ℂ} (hs : (s : Set ℂ) ⊆ closedBall 0 r) :
    ∑ z ∈ s, analyticOrderNatAt f z ≤ diskZeroCount f r := by
  classical
  calc
    _ = ∑ z ∈ s ∩ diskZeros f r, analyticOrderNatAt f z := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro z hz hnot
      have hd : divisor f (closedBall 0 r) z = 0 := by
        by_contra h
        exact hnot (Finset.mem_inter.mpr ⟨hz, mem_diskZeros_iff_divisor_ne_zero.mpr h⟩)
      rw [divisor_eq_analyticOrderNatAt hf (hs hz)] at hd
      exact_mod_cast hd
    _ ≤ _ := Finset.sum_le_sum_of_subset Finset.inter_subset_right

/-- Rescaling by a nonzero complex number does not affect the analytic divisor. -/
theorem divisor_mul_const {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U) {a : ℂ} (ha : a ≠ 0) :
    divisor (fun z ↦ f z * a) U = divisor f U := by
  ext z
  by_cases hz : z ∈ U
  · rw [(hf.mul (analyticOnNhd_const (v := a))).divisor_apply hz, hf.divisor_apply hz]
    have hord := analyticOrderAt_mul (hf z hz) (analyticAt_const (v := a))
    rw [(analyticAt_const (v := a)).analyticOrderAt_eq_zero.mpr ha, add_zero] at hord
    rw [show analyticOrderAt (fun w ↦ f w * a) z = analyticOrderAt f z from hord]
  · simp [hz]

/-- **Jensen zero count**. Relative growth on the outer sphere bounds the number of zeros
on the closed inner disk, counted with multiplicity. No sign assumption on `M` or
nonvanishing assumption on the outer sphere is needed. -/
theorem diskZeroCount_le (hr : 0 < r) (hrR : r < R) (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    (hf0 : f 0 ≠ 0) (hbound : ∀ z ∈ sphere 0 R, ‖f z‖ ≤ Real.exp M * ‖f 0‖) :
    (diskZeroCount f r : ℝ) ≤ M / Real.log (R / r) := by
  have hR := hr.trans hrR
  have hfr := hf.mono (closedBall_subset_closedBall hrR.le)
  -- Normalize to absolute bound 1 as required by `sum_divisor_le`.
  let B := Real.exp M * ‖f 0‖
  have hB : 0 < B := mul_pos (Real.exp_pos M) (norm_pos_iff.mpr hf0)
  let a : ℂ := (B : ℂ)⁻¹
  have ha : a ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hB.ne')
  have han : ‖a‖ = B⁻¹ := by simp [a, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]
  let g := fun z ↦ f z * a
  have hg : AnalyticOnNhd ℂ g (closedBall 0 R) := hf.mul analyticOnNhd_const
  have hg0 : g 0 ≠ 0 := mul_ne_zero hf0 ha
  have hn (z : ℂ) : ‖g z‖ = ‖f z‖ / B := by simp only [g, norm_mul, han, div_eq_mul_inv]
  have hgBound (z : ℂ) (hz : z ∈ sphere 0 R) : ‖g z‖ ≤ 1 := by
    rw [hn, div_le_one₀ hB]
    exact hbound z hz
  have hcenter : 1 / ‖g 0‖ = Real.exp M := by
    rw [hn, one_div, inv_div]
    exact mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hf0)
  have hJ := AnalyticOnNhd.sum_divisor_le (f := g) (r := r) (R := R) (M := 1)
    (by simpa only [abs_of_pos hr] using hr)
    (by simpa only [abs_of_pos hr, abs_of_pos hR] using hrR) le_rfl
    (by simpa only [abs_of_pos hR] using hg) hg0 (by simpa only [abs_of_pos hR] using hgBound)
  have hdiv : divisor g (closedBall 0 r) = divisor f (closedBall 0 r) := divisor_mul_const hfr ha
  rw [abs_of_pos hr, hdiv, finsum_divisor_eq_diskZeroCount hfr] at hJ
  simpa only [Int.cast_natCast, hcenter, Real.log_exp] using hJ

/-- Jensen bound for a user-supplied finset, without even requiring its members to be zeros. -/
theorem sum_analyticOrderNatAt_le (hr : 0 < r) (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) (hf0 : f 0 ≠ 0)
    (hbound : ∀ z ∈ sphere 0 R, ‖f z‖ ≤ Real.exp M * ‖f 0‖)
    {s : Finset ℂ} (hs : (s : Set ℂ) ⊆ closedBall 0 r) :
    ∑ z ∈ s, (analyticOrderNatAt f z : ℝ) ≤ M / Real.log (R / r) := by
  refine le_trans ?_ (diskZeroCount_le hr hrR hf hf0 hbound)
  exact_mod_cast sum_analyticOrderNatAt_le_diskZeroCount
    (hf.mono (closedBall_subset_closedBall hrR.le)) hs

/-- Convenience form for a relative norm bound given on the whole closed outer disk. -/
theorem diskZeroCount_le_of_closedBall (hr : 0 < r) (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) (hf0 : f 0 ≠ 0)
    (hbound : ∀ z ∈ closedBall 0 R, ‖f z‖ ≤ Real.exp M * ‖f 0‖) :
    (diskZeroCount f r : ℝ) ≤ M / Real.log (R / r) :=
  diskZeroCount_le hr hrR hf hf0 fun z hz ↦ hbound z (sphere_subset_closedBall hz)

/-- The useful fixed-radius case `r = 4R/5`. -/
theorem diskZeroCount_le_four_fifths (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    (hf0 : f 0 ≠ 0) (hbound : ∀ z ∈ sphere 0 R, ‖f z‖ ≤ Real.exp M * ‖f 0‖) :
    (diskZeroCount f (4 * R / 5) : ℝ) ≤ M / Real.log (5 / 4) := by
  have hratio : R / (4 * R / 5) = 5 / 4 := by field_simp [hR.ne']
  simpa only [hratio] using diskZeroCount_le (r := 4 * R / 5) (by positivity) (by linarith)
    hf hf0 hbound

end Landau22
end

-- Work22.RemoveZeros
section
/-
# Removing the zeros in a concentric closed disk

`exists_remove_zeros_closedBall` gives the exact finset of zeros on the closed inner disk
(including its boundary) and a zero-free factor there, analytic on a neighborhood of the
whole outer closed disk. The exponents are `analyticOrderNatAt f ρ = (analyticOrderAt f ρ).toNat`.
The factorization is pointwise, not just up to codiscrete equality. `DiskZeroRemoval.logDeriv_eq`
gives its logarithmic derivative at every nonzero of `f` on the outer closed disk.

Use `exists_remove_zeros_closedBall_of_finset` if the zero finset is already available.
-/

namespace Landau22

open Filter Metric
open scoped Topology

/-- Remove prescribed finite-order factors from an analytic function. The quotient extends
analytically across each selected point and is nonzero there. Away from those points we can
use the ordinary quotient, so the product identity can be arranged on all of `ℂ`. -/
theorem exists_remove_zeros_finset {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) (S : Finset ℂ) (hS : (S : Set ℂ) ⊆ U)
    (hord : ∀ ρ ∈ S, analyticOrderAt f ρ ≠ ⊤) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ (∀ ρ ∈ S, g ρ ≠ 0) ∧
      ∀ z, f z = g z * ∏ ρ ∈ S, (z - ρ) ^ analyticOrderNatAt f ρ := by
  classical
  let m := analyticOrderNatAt f
  let P (T : Finset ℂ) (z : ℂ) := ∏ ρ ∈ T, (z - ρ) ^ m ρ
  have hP {T : Finset ℂ} {z : ℂ} (hz : z ∉ T) : P T z ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ (sub_ne_zero.mpr (fun e ↦ hz (e ▸ hρ)))
  have hPa (T : Finset ℂ) (z : ℂ) : AnalyticAt ℂ (P T) z := by
    dsimp only [P]
    fun_prop
  have hsplit {a : ℂ} (ha : a ∈ S) (w : ℂ) :
      P S w = (w - a) ^ m a * P (S.erase a) w :=
    (Finset.mul_prod_erase S (fun ρ ↦ (w - ρ) ^ m ρ) ha).symm
  have hlocal (a : ℂ) (ha : a ∈ S) : ∃ u : ℂ → ℂ, AnalyticAt ℂ u a ∧ u a ≠ 0 ∧
      f =ᶠ[𝓝 a] fun w ↦ (w - a) ^ m a * u w :=
    (hf a (hS ha)).analyticOrderAt_ne_top.mp (hord a ha)
  choose! u hu hnu heq using hlocal
  let g (z : ℂ) := if z ∈ S then u z z / P (S.erase z) z else f z / P S z
  -- Near `a ∈ S`, cancel only its factor. All other factors are units at `a`.
  have hgerm (a : ℂ) (ha : a ∈ S) :
      g =ᶠ[𝓝 a] fun w ↦ u a w / P (S.erase a) w := by
    filter_upwards [(S.erase a).isClosed.isOpen_compl.mem_nhds (Finset.notMem_erase a S),
      heq a ha] with w hw hwf
    by_cases hwa : w = a
    · subst w
      simp [g, ha]
    · have hwS : w ∉ S := fun h ↦ hw (Finset.mem_erase.mpr ⟨hwa, h⟩)
      simp only [g, if_neg hwS, hwf, hsplit ha w]
      exact mul_div_mul_left _ _ (pow_ne_zero _ (sub_ne_zero.mpr hwa))
  refine ⟨g, ?_, ?_, ?_⟩
  · intro z hzU
    by_cases hz : z ∈ S
    · exact ((hu z hz).div (hPa _ z) (hP (Finset.notMem_erase z S))).congr (hgerm z hz).symm
    · apply ((hf z hzU).div (hPa S z) (hP hz)).congr
      filter_upwards [S.isClosed.isOpen_compl.mem_nhds hz] with w hw
      simp [g, show w ∉ S from hw]
  · intro z hz
    rw [(hgerm z hz).eq_of_nhds]
    exact div_ne_zero (hnu z hz) (hP (Finset.notMem_erase z S))
  · intro z
    change f z = g z * P S z
    by_cases hz : z ∈ S
    · rw [(heq z hz).eq_of_nhds, (hgerm z hz).eq_of_nhds, hsplit hz]
      rw [mul_left_comm, div_mul_cancel₀ _ (hP (Finset.notMem_erase z S))]
    · simp [g, hz, hP hz]

/-- Logarithmic differentiation of a local finite linear-factor decomposition. Only the
value of `f` needs a nonvanishing hypothesis: the product identity handles all its factors. -/
theorem logDeriv_eq_sum_add_of_factorization {f g : ℂ → ℂ} {S : Finset ℂ} {m : ℂ → ℕ} {z : ℂ}
    (hfac : f =ᶠ[𝓝 z] fun w ↦ g w * ∏ ρ ∈ S, (w - ρ) ^ m ρ)
    (hg : DifferentiableAt ℂ g z) (hfz : f z ≠ 0) :
    logDeriv f z = (∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ)) + logDeriv g z := by
  let P (w : ℂ) := ∏ ρ ∈ S, (w - ρ) ^ m ρ
  have hP : g z * P z ≠ 0 := hfac.eq_of_nhds ▸ hfz
  obtain ⟨hgz, hPz⟩ := mul_ne_zero_iff.mp hP
  have hdP : DifferentiableAt ℂ P z := by dsimp only [P]; fun_prop
  have heq : f =ᶠ[𝓝 z] fun w ↦ g w * P w := hfac
  rw [(logDeriv_congr_nhds heq).eq_of_nhds, logDeriv_mul z hgz hPz hg hdP, add_comm]
  congr 1
  change logDeriv (fun w ↦ ∏ ρ ∈ S, (w - ρ) ^ m ρ) z = _
  rw [logDeriv_prod (f := fun ρ w ↦ (w - ρ) ^ m ρ) (Finset.prod_ne_zero_iff.mp hPz)
    (fun ρ _ ↦ by fun_prop)]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [logDeriv_fun_pow (f := (· - ρ)) (by fun_prop)]
  simp [logDeriv_apply, div_eq_mul_inv]

/-- Specification of zero removal. The inner boundary is included in `S`; `g` need not
be zero-free outside the inner disk. No regularity outside the outer disk is asserted. -/
structure DiskZeroRemoval (f : ℂ → ℂ) (r R : ℝ) (S : Finset ℂ) (g : ℂ → ℂ) : Prop where
  mem_iff (ρ : ℂ) : ρ ∈ S ↔ ρ ∈ closedBall 0 r ∧ f ρ = 0
  order_pos (ρ : ℂ) (hρ : ρ ∈ S) : 0 < analyticOrderNatAt f ρ
  analyticOnNhd : AnalyticOnNhd ℂ g (closedBall 0 R)
  nonzero (z : ℂ) (hz : z ∈ closedBall 0 r) : g z ≠ 0
  factor (z : ℂ) : f z = g z * ∏ ρ ∈ S, (z - ρ) ^ analyticOrderNatAt f ρ

/-- The log derivative formula holds even on the outer boundary: `factor` is a global
identity and `g` is analytic in a full neighborhood of each point of the closed disk. -/
theorem DiskZeroRemoval.logDeriv_eq {f g : ℂ → ℂ} {r R : ℝ} {S : Finset ℂ}
    (h : DiskZeroRemoval f r R S g) {z : ℂ} (hz : z ∈ closedBall 0 R) (hfz : f z ≠ 0) :
    logDeriv f z = (∑ ρ ∈ S, (analyticOrderNatAt f ρ : ℂ) / (z - ρ)) + logDeriv g z :=
  logDeriv_eq_sum_add_of_factorization (Eventually.of_forall h.factor)
    (h.analyticOnNhd z hz).differentiableAt hfz

/-- Remove a given finset that enumerates exactly the zeros on the closed inner disk. -/
theorem exists_remove_zeros_closedBall_of_finset {f : ℂ → ℂ} {r R : ℝ} {S : Finset ℂ}
    (hr : 0 < r) (hrR : r < R) (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) (hf0 : f 0 ≠ 0)
    (hS : ∀ ρ, ρ ∈ S ↔ ρ ∈ closedBall 0 r ∧ f ρ = 0) :
    ∃ g : ℂ → ℂ, DiskZeroRemoval f r R S g := by
  have hsub : closedBall (0 : ℂ) r ⊆ closedBall 0 R := closedBall_subset_closedBall hrR.le
  have hfr := hf.mono hsub
  have h0 : (0 : ℂ) ∈ closedBall 0 r := mem_closedBall_self hr.le
  have hord (ρ : ℂ) (hρ : ρ ∈ S) : analyticOrderAt f ρ ≠ ⊤ := by
    apply hfr.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall _ _).isPreconnected h0
      ((hS ρ).mp hρ).1
    simp [(hfr 0 h0).analyticOrderAt_eq_zero.mpr hf0]
  obtain ⟨g, hg, hgn, hfac⟩ := exists_remove_zeros_finset hf S
    (fun ρ hρ ↦ hsub ((hS ρ).mp hρ).1) hord
  refine ⟨g, ⟨hS, ?_, hg, ?_, hfac⟩⟩
  · intro ρ hρ
    obtain ⟨hρr, hfρ⟩ := (hS ρ).mp hρ
    rw [Nat.pos_iff_ne_zero, analyticOrderNatAt, ne_eq, ENat.toNat_eq_zero,
      or_iff_left (hord ρ hρ)]
    exact (hfr ρ hρr).analyticOrderAt_ne_zero.mpr hfρ
  · intro z hz hgz
    have hfz : f z = 0 := by rw [hfac, hgz, zero_mul]
    exact hgn z ((hS z).mpr ⟨hz, hfz⟩) hgz

/-- Remove precisely the zeros of `f` on `closedBall 0 r`, with their natural analytic
multiplicities. The cofactor is analytic on the whole outer disk `closedBall 0 R` and
nonzero on the closed inner disk. See `DiskZeroRemoval.logDeriv_eq` for the derivative. -/
theorem exists_remove_zeros_closedBall {f : ℂ → ℂ} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) (hf0 : f 0 ≠ 0) :
    ∃ (S : Finset ℂ) (g : ℂ → ℂ), DiskZeroRemoval f r R S g := by
  have hfr := hf.mono (closedBall_subset_closedBall hrR.le)
  have hnz : ∀ᶠ z in codiscreteWithin (closedBall (0 : ℂ) r), f z ≠ 0 :=
    (hfr.eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_closedBall _ _).isPreconnected).resolve_left fun h ↦ hf0 (h (mem_closedBall_self hr.le))
  have hfin := (isCompact_closedBall (0 : ℂ) r).finite_sdiff_of_mem_codiscreteWithin
    (s := {z | f z ≠ 0}) hnz
  refine ⟨hfin.toFinset, exists_remove_zeros_closedBall_of_finset hr hrR hf hf0 (fun ρ ↦ ?_)⟩
  simp

end Landau22
end

-- Work12.LandauFrom22
section
/-
# A counted local Landau expansion for regularized Dirichlet L-functions

Use Jensen on the outer `7/4`-disk, remove the zeros of its closed `7/5`-subdisk,
and bound the relative growth of the resulting zero-free factor. This gives an
expansion with multiplicities throughout the closed `17/16`-disk. Translation
by `2 + t*I` then gives `SW12.LocalLaw 24000` with absolute zero coordinates.
-/

namespace SW12

open Complex Finset Metric Landau22

/-- After removing the zeros of the inner disk, the relative norm on the outer
sphere gains a factor of at most `4^N`, since `r/(R-r) = 4`. Transfer that
bound into the disk by the maximum modulus principle. -/
private theorem cofactor_growth7 {f g : ℂ → ℂ} {S : Finset ℂ} {M : ℝ}
    (D : DiskZeroRemoval f (7/5) (7/4) S g)
    (hB : ∀ z ∈ sphere 0 (7/4), ‖f z‖ ≤ Real.exp M * ‖f 0‖)
    (hN : (∑ ρ ∈ S, (analyticOrderNatAt f ρ : ℝ)) ≤ 5 * M) :
    ∀ z ∈ ball 0 (7/5), ‖g z‖ ≤ Real.exp (16 * M) * ‖g 0‖ := by
  let m := analyticOrderNatAt f
  let N := ∑ ρ ∈ S, m ρ
  let P (z : ℂ) := ∏ ρ ∈ S, ‖z - ρ‖ ^ m ρ
  have hcount : (N : ℝ) ≤ 5 * M := by simpa only [N, m, Nat.cast_sum] using hN
  have hfac (z : ℂ) : ‖f z‖ = ‖g z‖ * P z := by
    rw [D.factor z]
    simp only [P, m, norm_mul, Complex.norm_prod, norm_pow]
  have houter (z : ℂ) (hz : z ∈ sphere 0 (7/4)) : ‖g z‖ ≤ Real.exp (16 * M) * ‖g 0‖ := by
    have hzR := mem_sphere_zero_iff_norm.mp hz
    have hρr (ρ : ℂ) (hρ : ρ ∈ S) : ‖ρ‖ ≤ 7/5 :=
      mem_closedBall_zero_iff.mp ((D.mem_iff ρ).mp hρ).1
    have hgap (ρ : ℂ) (hρ : ρ ∈ S) : 7/20 ≤ ‖z - ρ‖ := by
      linarith only [norm_sub_norm_le z ρ, hzR, hρr ρ hρ]
    have hp : 0 < P z := Finset.prod_pos fun ρ hρ ↦
      pow_pos ((by norm_num : (0:ℝ) < 7/20).trans_le (hgap ρ hρ)) _
    have hcomp : P 0 ≤ 4 ^ N * P z := by
      dsimp only [P, N]
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      apply Finset.prod_le_prod (fun _ _ ↦ by positivity)
      intro ρ hρ
      rw [← mul_pow, zero_sub, norm_neg]
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith only [hρr ρ hρ, hgap ρ hρ]) _
    have hg : ‖g z‖ ≤ Real.exp M * 4 ^ N * ‖g 0‖ := by
      apply le_of_mul_le_mul_right (a := P z) _ hp
      calc
        ‖g z‖ * P z = ‖f z‖ := (hfac z).symm
        _ ≤ Real.exp M * ‖f 0‖ := hB z hz
        _ = (Real.exp M * ‖g 0‖) * P 0 := by rw [hfac 0, mul_assoc]
        _ ≤ (Real.exp M * ‖g 0‖) * (4 ^ N * P z) := mul_le_mul_of_nonneg_left hcomp (by positivity)
        _ = _ := by ring
    have hlog : M + (N : ℝ) * Real.log 4 ≤ 16 * M := by
      have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
      linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg N), hcount]
    refine hg.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    simpa only [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<4)]
      using Real.exp_le_exp.mpr hlog
  intro z hz
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (D.analyticOnNhd.differentiableOn.diffContOnCl_ball (Set.Subset.rfl))
    (fun w hw ↦ houter w (frontier_ball_subset_sphere hw))
  exact subset_closure ((ball_subset_ball (by norm_num : (7:ℝ)/5 ≤ 7/4)) hz)

/-- Fixed concentric-disk version of Landau's local expansion. Only a sphere
bound on `f` is required, and no nonvanishing on either boundary is assumed. -/
theorem exists_counted_disk_approx {f : ℂ → ℂ} {M : ℝ} (hM : 0 < M)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 (7/4))) (hf0 : f 0 ≠ 0)
    (hB : ∀ z ∈ sphere 0 (7/4), ‖f z‖ ≤ Real.exp M * ‖f 0‖) :
    ∃ S : Finset ℂ, (∀ w, w ∈ S ↔ ‖w‖ ≤ 7/5 ∧ f w = 0) ∧
      (∀ w ∈ S, 1 ≤ analyticOrderNatAt f w) ∧
      (∑ w ∈ S, (analyticOrderNatAt f w : ℝ)) ≤ 5 * M ∧
      ∀ z : ℂ, ‖z‖ ≤ 17/16 → f z ≠ 0 →
        ‖logDeriv f z - ∑ w ∈ S, (analyticOrderNatAt f w : ℂ) / (z-w)‖ ≤ 2000 * M := by
  have hr : (0:ℝ) < 7/5 := by norm_num
  have hrR : (7:ℝ)/5 < 7/4 := by norm_num
  obtain ⟨S, g, D⟩ := exists_remove_zeros_closedBall hr hrR hf hf0
  have hS : (S : Set ℂ) ⊆ closedBall 0 (7/5) := fun w hw ↦ ((D.mem_iff w).mp hw).1
  have hj := sum_analyticOrderNatAt_le hr hrR hf hf0 hB hS
  rw [show (7 / 4 : ℝ) / (7 / 5) = 5 / 4 by norm_num] at hj
  have hl : (1:ℝ)/5 ≤ Real.log (5/4) := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<5/4) using 1
    norm_num
  have hcount : (∑ w ∈ S, (analyticOrderNatAt f w : ℝ)) ≤ 5 * M :=
    hj.trans <| calc
      M / Real.log (5/4) ≤ M / (1/5) := div_le_div_of_nonneg_left hM.le (by norm_num) hl
      _ = 5*M := by ring
  refine ⟨S, fun w ↦ by simpa only [mem_closedBall_zero_iff] using D.mem_iff w,
    D.order_pos, hcount, ?_⟩
  intro z hz hfz
  have hsub : ball (0:ℂ) (7/5) ⊆ closedBall 0 (7/4) :=
    (ball_subset_ball hrR.le).trans ball_subset_closedBall
  have hbc := norm_logDeriv_le_of_radius hr (D.analyticOnNhd.differentiableOn.mono hsub)
    (fun w hw ↦ D.nonzero w (ball_subset_closedBall hw)) (cofactor_growth7 D hB hcount)
    (by positivity) (by norm_num : (17:ℝ)/16 < 7/5) hz
  have hzR : z ∈ closedBall 0 (7/4) := mem_closedBall_zero_iff.mpr (hz.trans (by norm_num))
  rw [D.logDeriv_eq hzR hfz, add_sub_cancel_left]
  exact hbc.trans (by norm_num; linarith only [hM])

/-- Explicit uniform Landau bound in the absolute-coordinate `LocalLaw` interface. -/
theorem localLaw_24000 : LocalLaw 24000 := by
  classical
  intro q inst χ t
  let c := atPoint 2 t
  let f (w : ℂ) := reg χ (c + w)
  let M := 12 * ht q t
  have hh := one_le_ht q t
  have hM : 0 < M := by dsimp [M]; linarith only [hh]
  have hf : Differentiable ℂ f := (differentiable_reg χ).comp (by fun_prop : Differentiable ℂ (fun z : ℂ ↦ c + z))
  have h0 : f 0 ≠ 0 := by
    dsimp only [f]; rw [add_zero]
    exact reg_ne_zero_of_one_le_re χ (by simp [c])
  have hB (z : ℂ) (hz : z ∈ sphere 0 (7/4)) : ‖f z‖ ≤ Real.exp M * ‖f 0‖ := by
    have hcz : c + z ∈ closedBall (2 + t*I) (7/4) := by
      change c + z ∈ closedBall c (7/4)
      simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_left] using
        (mem_sphere_zero_iff_norm.mp hz).le
    have hcmp : 12 * Real.log ((q:ℝ) * (2 + |t|)) ≤ M := by dsimp [M, ht]; linarith
    have hd := (disk_ratio χ t hcz).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hcmp) (norm_nonneg _))
    simpa only [f, add_zero, c, atPoint, Complex.ofReal_ofNat] using hd
  obtain ⟨U,hU,hm,hN,hA⟩ := exists_counted_disk_approx hM (fun z _ ↦ hf.analyticAt z) h0 hB
  -- Translate all points (not just ordinates) and pull back the multiplicities.
  let S := U.image (c + ·)
  let m (ρ : ℂ) := analyticOrderNatAt f (ρ - c)
  have hmem {ρ : ℂ} : ρ ∈ S ↔ ρ - c ∈ U := by
    dsimp only [S]
    constructor
    · rintro h
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
      simpa only [add_sub_cancel_left] using hw
    · intro h
      exact Finset.mem_image.mpr ⟨_,h,add_sub_cancel _ _⟩
  have hinj : Set.InjOn (c + ·) (U : Set ℂ) := (add_right_injective c).injOn
  have hdist (ρ : ℂ) (hρ : ‖ρ - atPoint 1 t‖ ≤ 1/16) : ‖ρ - c‖ ≤ 17/16 := by
    have hshift : atPoint 1 t - c = (-1 : ℂ) := by dsimp [c, atPoint]; ring
    calc
      ‖ρ - c‖ = ‖(ρ - atPoint 1 t) + (atPoint 1 t - c)‖ := by congr 1; abel
      _ ≤ ‖ρ - atPoint 1 t‖ + ‖atPoint 1 t - c‖ := norm_add_le ..
      _ ≤ _ := by rw [hshift, norm_neg, norm_one]; linarith only [hρ]
  refine ⟨S, m, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro ρ hρ
    have h := ((hU _).mp (hmem.mp hρ)).2
    simpa only [f, add_sub_cancel] using h
  · intro ρ hρ
    exact hm _ (hmem.mp hρ)
  · intro ρ hρ
    have h := (Complex.abs_im_le_norm (ρ - c)).trans ((hU _).mp (hmem.mp hρ)).1
    simpa only [Complex.sub_im, c, atPoint_im] using h.trans (by norm_num : (7:ℝ)/5 ≤ 2)
  · intro ρ hρ hd
    apply hmem.mpr ((hU _).mpr ⟨(hdist ρ hd).trans (by norm_num), ?_⟩)
    simpa only [f, add_sub_cancel] using hρ
  · dsimp only [S]
    rw [Finset.sum_image hinj]
    simp only [m, add_sub_cancel_left]
    exact hN.trans (by dsimp [M]; linarith only [hh])
  · intro σ hσ hreg
    let s := atPoint σ t
    have hsnear : ‖s - atPoint 1 t‖ ≤ 1/16 := by
      rw [show s - atPoint 1 t = ((σ-1 : ℝ) : ℂ) by dsimp [s, atPoint]; push_cast; ring]
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hσ
    have hs0 : f (s - c) ≠ 0 := by simpa only [f, add_sub_cancel] using hreg
    have h := hA (s - c) (hdist s hsnear) hs0
    have hld : logDeriv f (s - c) = logDeriv (reg χ) s := by
      simp only [logDeriv_apply, f, deriv_comp_const_add, add_sub_cancel]
    dsimp only [S]
    rw [Finset.sum_image hinj]
    simp only [m, add_sub_cancel_left]
    have heq (w : ℂ) : atPoint σ t - (c + w) = (s-c)-w := by dsimp [s]; abel
    simp only [heq]
    rw [hld] at h
    exact h.trans (by dsimp [M]; ring_nf; rfl)

/-- The unconditional counted local logarithmic-derivative law for the entire
regularized Dirichlet family, uniform in both level and height. -/
theorem exists_localLaw : ∃ C : ℝ, 1 ≤ C ∧ LocalLaw C :=
  ⟨24000, by norm_num, localLaw_24000⟩

end SW12
end

-- Work16.PerronKernel
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/- # Finite-height Perron kernel

Adapted from `TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron` (Apache 2.0).
Only the finite-height step estimate and ingredients of its proof are needed here. -/

namespace SW16

open Complex Filter MeasureTheory Topology

open scoped Real

variable {x c : ℝ}

/-- The integrand of the truncated Perron integral: the value of `s ↦ x ^ s / s` at the point
`s = c + i t` of the vertical line `Re s = c`. -/
noncomputable def perronIntegrand (x c t : ℝ) : ℂ :=
  (x : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I)

/-- A point of the vertical line `Re s = c` is nonzero as soon as `c` is.  Mathlib's
`Complex.ne_zero_of_re_pos` covers only the positive-real-part case. -/
private theorem ofReal_add_mul_I_ne_zero_of_re (hc : c ≠ 0) (t : ℝ) : (c : ℂ) + t * I ≠ 0 :=
  fun h => hc (by simpa using congrArg Complex.re h)

/-- At the endpoint `x = 1` the Perron integrand is the reciprocal of the point of the line. -/
@[simp]
theorem perronIntegrand_one (c t : ℝ) : perronIntegrand 1 c t = ((c : ℂ) + t * I)⁻¹ := by
  rw [perronIntegrand, Complex.ofReal_one, Complex.one_cpow, inv_eq_one_div]

/-- The Perron integrand is continuous in the height along any vertical line off the imaginary
axis. -/
theorem continuous_perronIntegrand (hx : x ≠ 0) (hc : c ≠ 0) :
    Continuous (perronIntegrand x c) := by
  have hline : Continuous fun t : ℝ => (c : ℂ) + t * I :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hcpow : Continuous fun s : ℂ => (x : ℂ) ^ s :=
    continuous_iff_continuousAt.2 fun _ => continuousAt_const_cpow (mod_cast hx)
  exact (hcpow.comp hline).div hline fun t => ofReal_add_mul_I_ne_zero_of_re hc t

/-- The Perron integrand is integrable over every bounded piece of a vertical line off the
imaginary axis. -/
theorem intervalIntegrable_perronIntegrand (hx : x ≠ 0) (hc : c ≠ 0) (a b : ℝ) :
    IntervalIntegrable (perronIntegrand x c) volume a b :=
  (continuous_perronIntegrand hx hc).intervalIntegrable a b

/-- The **truncated Perron kernel** of height `T` on the vertical line `Re s = c`: the value of
`(2πi)⁻¹ ∫ x ^ s / s ds` over the segment from `c - iT` to `c + iT`.

The segment is parameterized by `s = c + i t` for `t` in `[-T, T]`, so `ds = i dt` and the
visible prefactor is `(2π)⁻¹` rather than `(2πi)⁻¹`. -/
noncomputable def truncatedPerronKernel (x c T : ℝ) : ℂ :=
  ((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in -T..T, perronIntegrand x c t

/-- On the line `Re s = c` off the imaginary axis, the map
`t ↦ arctan (t / c) - (i / 2) * log (c ^ 2 + t ^ 2)` is a primitive of the Perron integrand at
`x = 1`; its real part contributes the arctangent and its imaginary part cancels over a symmetric
interval. -/
private theorem hasDerivAt_perronPrimitive (hc : c ≠ 0) (t : ℝ) :
    HasDerivAt
      (fun u : ℝ => (Real.arctan (u / c) : ℂ) - I / 2 * (Real.log (c ^ 2 + u ^ 2) : ℂ))
      (perronIntegrand 1 c t) t := by
  have hpos : (0 : ℝ) < c ^ 2 + t ^ 2 := by positivity
  have harctan : HasDerivAt (fun u : ℝ => Real.arctan (u / c)) (c / (c ^ 2 + t ^ 2)) t := by
    have h := ((hasDerivAt_id t).div_const c).arctan
    simp only [id_eq] at h
    convert h using 1
    field_simp
  have hlog : HasDerivAt (fun u : ℝ => Real.log (c ^ 2 + u ^ 2)) (2 * t / (c ^ 2 + t ^ 2)) t := by
    have hsq : HasDerivAt (fun u : ℝ => c ^ 2 + u ^ 2) (2 * t) t :=
      ((hasDerivAt_pow 2 t).const_add (c ^ 2)).congr_deriv (by norm_num)
    exact hsq.log hpos.ne'
  have h := harctan.ofReal_comp.sub (hlog.ofReal_comp.const_mul (I / 2))
  refine h.congr_deriv ?_
  have hne : ((c : ℂ) + t * I) ≠ 0 := ofReal_add_mul_I_ne_zero_of_re hc t
  have hposC : ((c : ℂ) ^ 2 + (t : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (by exact_mod_cast hpos.ne' : ((c ^ 2 + t ^ 2 : ℝ) : ℂ) ≠ 0)
  rw [perronIntegrand_one]
  refine eq_inv_of_mul_eq_one_left ?_
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The exact value of the truncated Perron kernel at the endpoint `x = 1`. -/
theorem truncatedPerronKernel_one (hc : c ≠ 0) (T : ℝ) :
    truncatedPerronKernel 1 c T = (π⁻¹ * Real.arctan (T / c) : ℝ) := by
  have hint : (∫ t in -T..T, perronIntegrand 1 c t)
      = ((Real.arctan (T / c) : ℂ) - I / 2 * (Real.log (c ^ 2 + T ^ 2) : ℂ))
        - ((Real.arctan (-T / c) : ℂ) - I / 2 * (Real.log (c ^ 2 + (-T) ^ 2) : ℂ)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hasDerivAt_perronPrimitive hc u)
      (intervalIntegrable_perronIntegrand one_ne_zero hc _ _)
  rw [truncatedPerronKernel, hint, neg_div, Real.arctan_neg, neg_sq]
  have hpi : (π : ℂ) ≠ 0 := mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-
### Moving the segment sideways

The estimates below all rest on the same device: the integral of `x ^ s / s` over the boundary of
a rectangle vanishes when the origin is outside it, so the segment of integration may be pushed
horizontally at the cost of the two horizontal sides.  The material of this section is the book
keeping that device needs: the integrand as a function of `s`, its size on horizontal and
vertical sides, and the integral of `x ^ σ` that bounds a horizontal side.
-/

variable {T a b : ℝ}

/-- The Perron integrand as a function of the complex variable: `s ↦ x ^ s / s`, of which
`SW16.perronIntegrand` is the restriction to a vertical line. -/
private noncomputable def perronFn (x : ℝ) (s : ℂ) : ℂ := (x : ℂ) ^ s / s

private theorem perronIntegrand_eq_perronFn (x c t : ℝ) :
    perronIntegrand x c t = perronFn x ((c : ℂ) + t * I) := rfl

private theorem perronFn_one (s : ℂ) : perronFn 1 s = s⁻¹ := by
  rw [perronFn, Complex.ofReal_one, Complex.one_cpow, inv_eq_one_div]

/-- A point of the horizontal line `Im s = T` is nonzero as soon as `T` is. -/
private theorem ofReal_add_mul_I_ne_zero_of_im (hT : T ≠ 0) (σ : ℝ) : (σ : ℂ) + T * I ≠ 0 :=
  fun h => hT (by simpa using congrArg Complex.im h)

private theorem norm_perronFn (hx : 0 < x) (s : ℂ) : ‖perronFn x s‖ = x ^ s.re / ‖s‖ := by
  rw [perronFn, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx]

private theorem norm_perronFn_le_re (hx : 0 < x) {s : ℂ} (hs : s.re ≠ 0) :
    ‖perronFn x s‖ ≤ x ^ s.re / |s.re| := by
  rw [norm_perronFn hx]
  gcongr
  exact Complex.abs_re_le_norm s

private theorem norm_perronFn_le_im (hx : 0 < x) {s : ℂ} (hs : s.im ≠ 0) :
    ‖perronFn x s‖ ≤ x ^ s.re / |s.im| := by
  rw [norm_perronFn hx]
  gcongr
  exact Complex.abs_im_le_norm s

private theorem differentiable_ofReal_cpow (hx : x ≠ 0) :
    Differentiable ℂ fun s : ℂ => (x : ℂ) ^ s :=
  differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.2 hx))

private theorem differentiableAt_perronFn (hx : x ≠ 0) {s : ℂ} (hs : s ≠ 0) :
    DifferentiableAt ℂ (perronFn x) s :=
  ((differentiable_ofReal_cpow hx) s).div differentiableAt_id hs

private theorem continuous_perronFn_comp (hx : x ≠ 0) {g : ℝ → ℂ} (hg : Continuous g)
    (hg0 : ∀ t, g t ≠ 0) : Continuous fun t => perronFn x (g t) :=
  (((differentiable_ofReal_cpow hx).continuous).comp hg).div hg hg0

private theorem intervalIntegrable_perronFn_comp (hx : x ≠ 0) {g : ℝ → ℂ} (hg : Continuous g)
    (hg0 : ∀ t, g t ≠ 0) (u v : ℝ) :
    IntervalIntegrable (fun t => perronFn x (g t)) volume u v :=
  (continuous_perronFn_comp hx hg hg0).intervalIntegrable u v

private theorem continuous_horizontalLine (T : ℝ) : Continuous fun σ : ℝ => (σ : ℂ) + T * I :=
  Complex.continuous_ofReal.add continuous_const

private theorem continuous_verticalLine (c : ℝ) : Continuous fun t : ℝ => (c : ℂ) + t * I :=
  continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

/-- The integral of `σ ↦ x ^ σ` along a horizontal side, in closed form. -/
private theorem integral_rpow_const_base (hx : 0 < x) (hx1 : x ≠ 1) (a b : ℝ) :
    (∫ σ in a..b, x ^ σ) = (x ^ b - x ^ a) / Real.log x := by
  have hlog : Real.log x ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hx hx1
  have hderiv : ∀ σ : ℝ, HasDerivAt (fun u : ℝ => x ^ u / Real.log x) (x ^ σ) σ := fun σ => by
    refine (((hasDerivAt_id σ).const_rpow hx).div_const (Real.log x)).congr_deriv ?_
    simp only [id_eq]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ => hderiv σ)
    ((Real.continuous_const_rpow hx.ne').intervalIntegrable a b), sub_div]

/-- A horizontal side of the rectangle contributes at most `|T|⁻¹` times the integral of
`x ^ σ`. -/
private theorem norm_integral_perronFn_horizontal_le (hx : 0 < x) (hT : T ≠ 0) (hab : a ≤ b) :
    ‖∫ σ in a..b, perronFn x ((σ : ℂ) + T * I)‖ ≤ (∫ σ in a..b, x ^ σ) / |T| := by
  rw [← intervalIntegral.integral_div]
  refine intervalIntegral.norm_integral_le_of_norm_le hab (.of_forall fun σ _ => ?_)
    (((Real.continuous_const_rpow hx.ne').div_const _).intervalIntegrable a b)
  simpa using norm_perronFn_le_im hx (s := (σ : ℂ) + T * I) (by simpa using hT)

/-- A vertical side of the rectangle contributes at most its length times `x ^ c / |c|`. -/
private theorem norm_integral_perronFn_vertical_le (hx : 0 < x) (hc : c ≠ 0) (hT : 0 ≤ T) :
    ‖∫ t in (-T)..T, perronFn x ((c : ℂ) + t * I)‖ ≤ x ^ c / |c| * (2 * T) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t : ℝ => perronFn x ((c : ℂ) + t * I)) (C := x ^ c / |c|) (a := -T) (b := T)
    fun t _ => by simpa using norm_perronFn_le_re hx (s := (c : ℂ) + t * I) (by simpa using hc)
  -- `norm_integral_le_of_norm_le_const` measures the segment by `|b - a|`; here that is `2 * T`.
  have hlen : |T - -T| = 2 * T := by
    rw [sub_neg_eq_add, abs_of_nonneg (by linarith : (0 : ℝ) ≤ T + T)]
    ring
  rwa [hlen] at h

/-- The Cauchy–Goursat theorem for the rectangle with horizontal sides at heights `±T` and
vertical sides at abscissae `a` and `b`, in the parameterization used throughout this file. -/
theorem integral_perronRectangle_eq_zero (f : ℂ → ℂ) (a b T : ℝ)
    (hf : DifferentiableOn ℂ f (Set.uIcc a b ×ℂ Set.uIcc (-T) T)) :
    ((∫ σ in a..b, f ((σ : ℂ) + (-T : ℝ) * I)) - ∫ σ in a..b, f ((σ : ℂ) + (T : ℝ) * I))
        + I * (∫ t in (-T)..T, f ((b : ℂ) + t * I)) - I * ∫ t in (-T)..T, f ((a : ℂ) + t * I)
      = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a, -T⟩ ⟨b, T⟩
    (by simpa using hf)
  simpa [smul_eq_mul] using h

private theorem norm_I_mul (z : ℂ) : ‖I * z‖ = ‖z‖ := by
  rw [norm_mul, Complex.norm_I, one_mul]

/-- The triangle inequality in the shape in which the three surviving sides of the rectangle are
combined: two horizontal sides and one vertical one. -/
private theorem norm_sub_add_I_mul_le (u v w : ℂ) : ‖u - v + I * w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_I_mul]
  gcongr
  exact norm_sub_le u v

/-
### Below the endpoint

For `x < 1` the function `x ^ s` decays as `Re s` grows, so the segment may be pushed to the line
`Re s = B` with `B → ∞`.  The far side then vanishes in the limit and only the two horizontal
sides survive; each of them is at most `x ^ c / (T * |log x|)`.
-/

private theorem norm_integral_perronFn_le_of_lt_one (hx : 0 < x) (hx1 : x < 1) (hc : 0 < c)
    (hT : 0 < T) :
    ‖∫ t in (-T)..T, perronFn x ((c : ℂ) + t * I)‖ ≤ 2 * (x ^ c / (T * |Real.log x|)) := by
  have hlogneg : Real.log x < 0 := Real.log_neg hx hx1
  have hL : 0 < |Real.log x| := abs_pos.2 hlogneg.ne
  have key : ∀ B, c ≤ B → ‖∫ t in (-T)..T, perronFn x ((c : ℂ) + t * I)‖
      ≤ 2 * (x ^ c / (T * |Real.log x|)) + x ^ B / c * (2 * T) := by
    intro B hcB
    have hB0 : 0 < B := lt_of_lt_of_le hc hcB
    have hdiff : DifferentiableOn ℂ (perronFn x) (Set.uIcc c B ×ℂ Set.uIcc (-T) T) := by
      intro s hs
      refine (differentiableAt_perronFn hx.ne' ?_).differentiableWithinAt
      have hre : s.re ∈ Set.uIcc c B := hs.1
      rw [Set.uIcc_of_le hcB] at hre
      have hpos : 0 < s.re := lt_of_lt_of_le hc hre.1
      exact fun h0 => by simp [h0] at hpos
    have hcauchy := integral_perronRectangle_eq_zero (perronFn x) c B T hdiff
    -- Cauchy's theorem rewrites the segment as the far side plus the two horizontal sides.
    have hsplit : I * ∫ t in (-T)..T, perronFn x ((c : ℂ) + t * I)
        = ((∫ σ in c..B, perronFn x ((σ : ℂ) + (-T : ℝ) * I))
            - ∫ σ in c..B, perronFn x ((σ : ℂ) + (T : ℝ) * I))
          + I * ∫ t in (-T)..T, perronFn x ((B : ℂ) + t * I) := by
      linear_combination -hcauchy
    have hhoriz : ∀ u : ℝ, u ≠ 0 → |u| = T →
        ‖∫ σ in c..B, perronFn x ((σ : ℂ) + u * I)‖ ≤ x ^ c / (T * |Real.log x|) := by
      intro u hu habs
      refine (norm_integral_perronFn_horizontal_le hx hu hcB).trans ?_
      -- `log x` is negative here, so moving to `|log x|` also swaps the two powers.
      have hflip : (x ^ B - x ^ c) / Real.log x = (x ^ c - x ^ B) / |Real.log x| := by
        rw [abs_of_neg hlogneg]
        ring
      rw [habs, integral_rpow_const_base hx hx1.ne, hflip]
      have hxB : 0 ≤ x ^ B := Real.rpow_nonneg hx.le B
      calc (x ^ c - x ^ B) / |Real.log x| / T ≤ x ^ c / |Real.log x| / T := by
            gcongr
            linarith
        _ = x ^ c / (T * |Real.log x|) := by ring
    have hfar : ‖∫ t in (-T)..T, perronFn x ((B : ℂ) + t * I)‖ ≤ x ^ B / c * (2 * T) := by
      refine (norm_integral_perronFn_vertical_le hx hB0.ne' hT.le).trans ?_
      rw [abs_of_pos hB0]
      gcongr
    rw [← norm_I_mul (∫ t in (-T)..T, perronFn x ((c : ℂ) + t * I)), hsplit]
    refine (norm_sub_add_I_mul_le _ _ _).trans ?_
    have h₁ := hhoriz (-T) (neg_ne_zero.2 hT.ne') (by rw [abs_neg, abs_of_pos hT])
    have h₂ := hhoriz T hT.ne' (abs_of_pos hT)
    linarith
  have hlim : Tendsto (fun B : ℝ => 2 * (x ^ c / (T * |Real.log x|)) + x ^ B / c * (2 * T)) atTop
      (𝓝 (2 * (x ^ c / (T * |Real.log x|)))) := by
    have h0 : Tendsto (fun B : ℝ => x ^ B) atTop (𝓝 0) :=
      tendsto_rpow_atTop_of_base_lt_one x (by linarith) hx1
    simpa using tendsto_const_nhds.add ((h0.div_const c).mul tendsto_const_nhds)
  exact ge_of_tendsto hlim (eventually_atTop.2 ⟨c, key⟩)

/-- **Below the endpoint the truncated Perron kernel is small.**  For `0 < x < 1` it differs from
`0` by at most `x ^ c / (π * T * |log x|)`. -/
theorem norm_truncatedPerronKernel_le_of_lt_one (hx : 0 < x) (hx1 : x < 1) (hc : 0 < c)
    (hT : 0 < T) : ‖truncatedPerronKernel x c T‖ ≤ x ^ c / (π * T * |Real.log x|) := by
  have hL : 0 < |Real.log x| := abs_pos.2 (Real.log_neg hx hx1).ne
  have hnorm : ‖((2 * π : ℝ) : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [truncatedPerronKernel, norm_mul, hnorm]
  simp only [perronIntegrand_eq_perronFn]
  calc (2 * π)⁻¹ * ‖∫ t in (-T)..T, perronFn x ((c : ℂ) + t * I)‖
      ≤ (2 * π)⁻¹ * (2 * (x ^ c / (T * |Real.log x|))) := by
        gcongr
        exact norm_integral_perronFn_le_of_lt_one hx hx1 hc hT
    _ = x ^ c / (π * T * |Real.log x|) := by
        have hπ : π ≠ 0 := Real.pi_ne_zero
        have hT' : T ≠ 0 := hT.ne'
        have hL' : |Real.log x| ≠ 0 := hL.ne'
        field_simp

/-
### Above the endpoint

For `x > 1` the function `x ^ s` decays as `Re s` decreases, so the segment is pushed to the left
instead.  That move crosses the pole of `x ^ s / s` at the origin.  Rather than invoke a residue
theorem, the integrand is split as `(x ^ s - 1) / s + 1 / s`: the first summand extends across the
origin as `dslope`, so Cauchy's theorem applies to it verbatim, and the second is integrated in
closed form, its four sides contributing the four arctangents that add up to `2 π i`.
-/

private theorem arctan_div_add_arctan_div (ha : 0 < a) (hb : 0 < b) :
    Real.arctan (a / b) + Real.arctan (b / a) = π / 2 := by
  rw [← inv_div a b, Real.arctan_inv_of_pos (by positivity)]
  ring

/-- The Perron integrand with its pole removed: `s ↦ (x ^ s - 1) / s`, given the value `log x` at
the origin.  Off the origin it is the difference of the integrands at `x` and at `1`. -/
private noncomputable def perronDslope (x : ℝ) : ℂ → ℂ := dslope (fun s : ℂ => (x : ℂ) ^ s) 0

private theorem perronDslope_eq_sub {s : ℂ} (hs : s ≠ 0) :
    perronDslope x s = perronFn x s - perronFn 1 s := by
  rw [perronDslope, dslope_of_ne _ hs, slope_def_field, perronFn_one, perronFn, Complex.cpow_zero,
    sub_zero, sub_div, one_div]

private theorem differentiable_perronDslope (hx : x ≠ 0) : Differentiable ℂ (perronDslope x) := by
  rw [perronDslope, ← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).2
    (differentiable_ofReal_cpow hx).differentiableOn

private theorem integral_perronDslope_comp (hx : 0 < x) {g : ℝ → ℂ} (hg : Continuous g)
    (hg0 : ∀ t, g t ≠ 0) (u v : ℝ) :
    (∫ t in u..v, perronDslope x (g t))
      = (∫ t in u..v, perronFn x (g t)) - ∫ t in u..v, perronFn 1 (g t) := by
  rw [← intervalIntegral.integral_sub (intervalIntegrable_perronFn_comp hx.ne' hg hg0 u v)
    (intervalIntegrable_perronFn_comp one_ne_zero hg hg0 u v)]
  exact intervalIntegral.integral_congr fun t _ => perronDslope_eq_sub (hg0 t)

/-- A vertical side contributes `2 arctan (T / c)` to the integral of `1 / s`. -/
private theorem integral_perronFn_one_vertical (hc : c ≠ 0) (T : ℝ) :
    (∫ t in (-T)..T, perronFn 1 ((c : ℂ) + t * I)) = 2 * Real.arctan (T / c) := by
  have h := truncatedPerronKernel_one hc T
  rw [truncatedPerronKernel] at h
  simp only [perronIntegrand_eq_perronFn] at h
  have hpi : ((2 * π : ℝ) : ℂ) ≠ 0 := by simp
  have h' := congrArg (fun z : ℂ => ((2 * π : ℝ) : ℂ) * z) h
  simp only [← mul_assoc, mul_inv_cancel₀ hpi, one_mul] at h'
  rw [h']
  have hπ : (π : ℂ) ≠ 0 := mod_cast Real.pi_ne_zero
  push_cast
  field_simp

/-- The two horizontal sides contribute the two remaining arctangents to the integral of
`1 / s`. -/
private theorem integral_perronFn_one_horizontal_diff (hT : T ≠ 0) (a b : ℝ) :
    ((∫ σ in a..b, perronFn 1 ((σ : ℂ) + (-T : ℝ) * I))
        - ∫ σ in a..b, perronFn 1 ((σ : ℂ) + (T : ℝ) * I))
      = 2 * I * ((Real.arctan (b / T) : ℂ) - (Real.arctan (a / T) : ℂ)) := by
  have hcont : ∀ u : ℝ, u ≠ 0 →
      IntervalIntegrable (fun σ : ℝ => perronFn 1 ((σ : ℂ) + u * I)) volume a b := fun u hu =>
    intervalIntegrable_perronFn_comp one_ne_zero (continuous_horizontalLine u)
      (ofReal_add_mul_I_ne_zero_of_im hu) a b
  rw [← intervalIntegral.integral_sub (hcont _ (neg_ne_zero.2 hT)) (hcont _ hT)]
  have hderiv : ∀ σ : ℝ, HasDerivAt (fun u : ℝ => 2 * I * (Real.arctan (u / T) : ℂ))
      (perronFn 1 ((σ : ℂ) + (-T : ℝ) * I) - perronFn 1 ((σ : ℂ) + (T : ℝ) * I)) σ := by
    intro σ
    have harctan : HasDerivAt (fun u : ℝ => Real.arctan (u / T)) (T / (T ^ 2 + σ ^ 2)) σ := by
      have h := ((hasDerivAt_id σ).div_const T).arctan
      simp only [id_eq] at h
      refine h.congr_deriv ?_
      field_simp
    refine (harctan.ofReal_comp.const_mul (2 * I)).congr_deriv ?_
    have hne₁ : ((σ : ℂ) + -(T : ℂ) * I) ≠ 0 := by
      simpa using ofReal_add_mul_I_ne_zero_of_im (neg_ne_zero.2 hT) σ
    have hne₂ : ((σ : ℂ) + (T : ℂ) * I) ≠ 0 := ofReal_add_mul_I_ne_zero_of_im hT σ
    have hsq : ((T : ℂ) ^ 2 + (σ : ℂ) ^ 2) ≠ 0 := by
      have h : (0 : ℝ) < T ^ 2 + σ ^ 2 := by positivity
      simpa using Complex.ofReal_ne_zero.2 h.ne'
    have key : ((σ : ℂ) + -(T : ℂ) * I) * ((σ : ℂ) + (T : ℂ) * I) = (T : ℂ) ^ 2 + (σ : ℂ) ^ 2 := by
      linear_combination (-(T : ℂ) ^ 2) * Complex.I_sq
    rw [perronFn_one, perronFn_one]
    push_cast
    rw [inv_sub_inv hne₁ hne₂, key]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ => hderiv σ)
    (((hcont _ (neg_ne_zero.2 hT)).sub (hcont _ hT)))]
  ring

private theorem norm_integral_perronFn_sub_two_pi_le_of_one_lt (hx1 : 1 < x) (hc : 0 < c)
    (hT : 0 < T) :
    ‖(∫ t in (-T)..T, perronFn x ((c : ℂ) + t * I)) - 2 * π‖
      ≤ 2 * (x ^ c / (T * |Real.log x|)) := by
  have hx : 0 < x := lt_trans zero_lt_one hx1
  have hL : |Real.log x| = Real.log x := abs_of_pos (Real.log_pos hx1)
  have key : ∀ B, c ≤ B → ‖(∫ t in (-T)..T, perronFn x ((c : ℂ) + t * I)) - 2 * π‖
      ≤ 2 * (x ^ c / (T * |Real.log x|)) + x ^ (-B) / c * (2 * T) := by
    intro B hcB
    have hB0 : 0 < B := lt_of_lt_of_le hc hcB
    have hab : (-B : ℝ) ≤ c := by linarith
    have hcauchy := integral_perronRectangle_eq_zero (perronDslope x) (-B) c T
      (differentiable_perronDslope hx.ne').differentiableOn
    -- Split the entire integrand into the integrand at `x` and the integrand at `1`.
    rw [integral_perronDslope_comp hx (continuous_horizontalLine (-T))
        (ofReal_add_mul_I_ne_zero_of_im (neg_ne_zero.2 hT.ne')),
      integral_perronDslope_comp hx (continuous_horizontalLine T)
        (ofReal_add_mul_I_ne_zero_of_im hT.ne'),
      integral_perronDslope_comp hx (continuous_verticalLine c)
        (ofReal_add_mul_I_ne_zero_of_re hc.ne'),
      integral_perronDslope_comp hx (continuous_verticalLine (-B))
        (ofReal_add_mul_I_ne_zero_of_re (neg_ne_zero.2 hB0.ne'))] at hcauchy
    -- The four sides of the integrand at `1` contribute the residue `2 π i`.
    have e₁ := integral_perronFn_one_horizontal_diff hT.ne' (-B) c
    have e₂ := integral_perronFn_one_vertical hc.ne' T
    have e₃ := integral_perronFn_one_vertical (neg_ne_zero.2 hB0.ne') T
    have hres : 2 * I * ((Real.arctan (c / T) : ℂ) - (Real.arctan (-B / T) : ℂ))
        + I * (2 * (Real.arctan (T / c) : ℂ)) - I * (2 * (Real.arctan (T / -B) : ℂ))
        = 2 * π * I := by
      have hA : ((Real.arctan (c / T) : ℝ) : ℂ) + ((Real.arctan (T / c) : ℝ) : ℂ)
          = (π : ℂ) / 2 := by
        rw [← Complex.ofReal_add, arctan_div_add_arctan_div hc hT]
        push_cast
        ring
      have hB : ((Real.arctan (B / T) : ℝ) : ℂ) + ((Real.arctan (T / B) : ℝ) : ℂ)
          = (π : ℂ) / 2 := by
        rw [← Complex.ofReal_add, arctan_div_add_arctan_div hB0 hT]
        push_cast
        ring
      rw [neg_div, Real.arctan_neg, div_neg, Real.arctan_neg]
      simp only [Complex.ofReal_neg]
      linear_combination (2 * I) * hA + (2 * I) * hB
    have hmain : I * ((∫ t in (-T)..T, perronFn x ((c : ℂ) + t * I)) - 2 * π)
        = (∫ σ in (-B)..c, perronFn x ((σ : ℂ) + (T : ℝ) * I))
          - (∫ σ in (-B)..c, perronFn x ((σ : ℂ) + (-T : ℝ) * I))
          + I * ∫ t in (-T)..T, perronFn x (((-B : ℝ) : ℂ) + t * I) := by
      linear_combination hcauchy + e₁ + I * e₂ - I * e₃ + hres
    have hhoriz : ∀ u : ℝ, u ≠ 0 → |u| = T →
        ‖∫ σ in (-B)..c, perronFn x ((σ : ℂ) + u * I)‖ ≤ x ^ c / (T * |Real.log x|) := by
      intro u hu habs
      refine (norm_integral_perronFn_horizontal_le hx hu hab).trans ?_
      rw [habs, hL, integral_rpow_const_base hx hx1.ne']
      have hxB : 0 < x ^ (-B) := Real.rpow_pos_of_pos hx _
      have hlog : 0 < Real.log x := Real.log_pos hx1
      calc (x ^ c - x ^ (-B)) / Real.log x / T ≤ x ^ c / Real.log x / T := by
            gcongr
            linarith
        _ = x ^ c / (T * Real.log x) := by ring
    have hfar : ‖∫ t in (-T)..T, perronFn x (((-B : ℝ) : ℂ) + t * I)‖
        ≤ x ^ (-B) / c * (2 * T) := by
      refine (norm_integral_perronFn_vertical_le hx (neg_ne_zero.2 hB0.ne') hT.le).trans ?_
      rw [abs_neg, abs_of_pos hB0]
      gcongr
    rw [← norm_I_mul ((∫ t in (-T)..T, perronFn x ((c : ℂ) + t * I)) - 2 * π), hmain]
    refine (norm_sub_add_I_mul_le _ _ _).trans ?_
    have h₁ := hhoriz (-T) (neg_ne_zero.2 hT.ne') (by rw [abs_neg, abs_of_pos hT])
    have h₂ := hhoriz T hT.ne' (abs_of_pos hT)
    linarith
  have hlim : Tendsto (fun B : ℝ => 2 * (x ^ c / (T * |Real.log x|)) + x ^ (-B) / c * (2 * T))
      atTop (𝓝 (2 * (x ^ c / (T * |Real.log x|)))) := by
    have h0 : Tendsto (fun B : ℝ => x ^ (-B)) atTop (𝓝 0) := by
      refine (tendsto_rpow_atTop_of_base_gt_one x hx1).inv_tendsto_atTop.congr fun B => ?_
      rw [Pi.inv_apply, ← Real.rpow_neg hx.le]
    simpa using tendsto_const_nhds.add ((h0.div_const c).mul tendsto_const_nhds)
  exact ge_of_tendsto hlim (eventually_atTop.2 ⟨c, key⟩)

/-- **Above the endpoint the truncated Perron kernel is close to one.**  For `1 < x` it differs
from `1` by at most `x ^ c / (π * T * |log x|)`. -/
theorem norm_truncatedPerronKernel_sub_one_le_of_one_lt (hx1 : 1 < x) (hc : 0 < c) (hT : 0 < T) :
    ‖truncatedPerronKernel x c T - 1‖ ≤ x ^ c / (π * T * |Real.log x|) := by
  have hL : 0 < |Real.log x| := abs_pos.2 (Real.log_pos hx1).ne'
  have hpi : ((2 * π : ℝ) : ℂ) ≠ 0 := by simp
  have hnorm : ‖((2 * π : ℝ) : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hrw : truncatedPerronKernel x c T - 1
      = ((2 * π : ℝ) : ℂ)⁻¹ * ((∫ t in (-T)..T, perronFn x ((c : ℂ) + t * I)) - 2 * π) := by
    have hcancel : ((2 * π : ℝ) : ℂ)⁻¹ * (2 * (π : ℂ)) = 1 := by
      -- The factor `2 * π` reaches the goal built up in `ℂ`, not pushed through the coercion.
      have hcast : (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, inv_mul_cancel₀ hpi]
    rw [truncatedPerronKernel]
    simp only [perronIntegrand_eq_perronFn]
    rw [mul_sub, hcancel]
  rw [hrw, norm_mul, hnorm]
  calc (2 * π)⁻¹ * ‖(∫ t in (-T)..T, perronFn x ((c : ℂ) + t * I)) - 2 * π‖
      ≤ (2 * π)⁻¹ * (2 * (x ^ c / (T * |Real.log x|))) := by
        gcongr
        exact norm_integral_perronFn_sub_two_pi_le_of_one_lt hx1 hc hT
    _ = x ^ c / (π * T * |Real.log x|) := by
        have hπ : π ≠ 0 := Real.pi_ne_zero
        have hT' : T ≠ 0 := hT.ne'
        have hL' : |Real.log x| ≠ 0 := hL.ne'
        field_simp

/-- The sharp Perron step, with half weight at its endpoint. -/
noncomputable def perronStep (x : ℝ) : ℂ := if 1 < x then 1 else if x = 1 then 1 / 2 else 0

@[simp]
theorem perronStep_of_one_lt (hx : 1 < x) : perronStep x = 1 := by
  simp [perronStep, hx]

@[simp]
theorem perronStep_of_lt_one (hx : x < 1) : perronStep x = 0 := by
  simp [perronStep, not_lt.2 hx.le, hx.ne]

/-- **The truncated Perron kernel is a smoothed step.**  Away from the endpoint `x = 1` it differs
from `SW16.perronStep` by at most `x ^ c / (π * T * |log x|)`.

The endpoint `x = 1` is genuinely excluded: there the error is `|π⁻¹ arctan (T / c) - 1 / 2|`,
which no bound of this shape controls, and the kernel never attains the half-weight
at finite height. -/
theorem norm_truncatedPerronKernel_sub_step_le (hx : 0 < x) (hx1 : x ≠ 1) (hc : 0 < c)
    (hT : 0 < T) :
    ‖truncatedPerronKernel x c T - perronStep x‖ ≤ x ^ c / (π * T * |Real.log x|) := by
  rcases hx1.lt_or_gt with h | h
  · simpa [perronStep_of_lt_one h] using norm_truncatedPerronKernel_le_of_lt_one hx h hc hT
  · simpa [perronStep_of_one_lt h] using norm_truncatedPerronKernel_sub_one_le_of_one_lt h hc hT

end SW16
end

-- Work16.PerronWeights
section
/- # The two scalar estimates in truncated Perron inversion

The far terms use the integral test for a p-series. In the window about a
half-integer the two halves reflect into the same harmonic sum. -/

noncomputable section
namespace SW16
open Finset Filter MeasureTheory

/-- Abscissa of absolute convergence used for the finite-height integral. -/
def perronAbscissa (x : ℝ) := 1 + 1 / Real.log x

/-- The midpoint between two successive integers avoids endpoint weights. -/
def perronHalf (N : ℕ) : ℝ := N + 1/2

theorem perronAbscissa_rpow {x : ℝ} (hx : 1 < x) : x ^ perronAbscissa x ≤ 3*x := by
  rw [perronAbscissa, Real.rpow_add (by linarith), Real.rpow_one, one_div,
    Real.rpow_inv_log (by linarith) hx.ne', mul_comm]
  gcongr; exact Real.exp_one_lt_three.le

private theorem pSeries_le {d : ℝ} (hd : 0 < d) :
    ∑' n : ℕ, (n : ℝ) ^ (-1-d) ≤ 1 + 1/d := by
  have he : -1-d < -1 := by linarith
  have hs := Real.summable_nat_rpow.mpr he
  have ha : AntitoneOn (fun t : ℝ ↦ t ^ (-1-d)) (Set.Ici (1:ℝ)) :=
    fun t ht _ _ h ↦ Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one ht) h (by linarith)
  have h := AntitoneOn.tsum_comp_add_le_integral (f := fun t : ℝ ↦ t ^ (-1-d)) 1
    (by simpa using ha) (by simpa using integrableOn_Ioi_rpow_of_lt he zero_lt_one)
    (fun t ht ↦ Real.rpow_nonneg (le_of_lt (lt_trans (by norm_num) ht)) _)
  simp only [Nat.cast_one, integral_Ioi_rpow_of_lt he zero_lt_one, Real.one_rpow] at h
  rw [← hs.sum_add_tsum_nat_add 2]
  simp only [sum_range_succ, sum_range_zero, Nat.cast_zero, Real.zero_rpow (show -1-d ≠ 0 by linarith),
    Nat.cast_one, Real.one_rpow, zero_add]
  convert add_le_add_left h 1 using 1 <;> ring

private theorem log_weight_aux {d : ℝ} (hd : 0 < d) (n : ℕ) :
    Real.log n / (n : ℝ) ^ (1+2*d) ≤ (1/d) * (n : ℝ) ^ (-1-d) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow (show -1-d ≠ 0 by linarith)]
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  calc _ ≤ ((n:ℝ)^d / d) / (n:ℝ)^(1+2*d) := by
          gcongr; exact Real.log_le_rpow_div hp.le hd
       _ = _ := by rw [show -1-d = d - (1+2*d) by ring, Real.rpow_sub hp]; ring

/-- The absolute Dirichlet weight is summable, with a uniform `O(log² x)` sum. -/
theorem perron_log_weight {x : ℝ} (hL : 1 ≤ Real.log x) :
    Summable (fun n : ℕ ↦ Real.log n / (n:ℝ)^perronAbscissa x) ∧
      ∑' n : ℕ, Real.log n / (n:ℝ)^perronAbscissa x ≤ 6*(Real.log x)^2 := by
  let d := 1/(2*Real.log x)
  have hd : 0 < d := by dsimp [d]; positivity
  have he : perronAbscissa x = 1+2*d := by dsimp [d, perronAbscissa]; ring
  have hs := (Real.summable_nat_rpow.mpr (show -1-d < -1 by linarith)).mul_left (1/d)
  rw [he]
  have hs' := hs.of_nonneg_of_le (fun n ↦ div_nonneg (Real.log_natCast_nonneg n)
    (Real.rpow_nonneg n.cast_nonneg _)) (log_weight_aux hd)
  refine ⟨hs', (hs'.tsum_le_tsum (log_weight_aux hd) hs).trans ?_⟩
  rw [tsum_mul_left]
  have h := mul_le_mul_of_nonneg_left (pSeries_le hd) (show 0 ≤ 1/d by positivity)
  refine h.trans ?_
  simp only [d, one_div, inv_inv]; nlinarith

/-- The harmonic cost of the central window, including the two nearest integers. -/
theorem perron_window_sum (N : ℕ) :
    ∑ n ∈ range ((N+1)+(N+1)), |perronHalf N - n|⁻¹ ≤ 4*(1+Real.log (N+1:ℕ)) := by
  let f (n:ℕ) := |perronHalf N - n|⁻¹
  let g (j:ℕ) := ((j:ℝ)+1/2)⁻¹
  have e₁ : ∑ n ∈ range (N+1), f n = ∑ j ∈ range (N+1), g j := by
    rw [← sum_range_reflect f]; apply sum_congr rfl
    intro j hj
    have hj' : j ≤ N := by simpa using mem_range.mp hj
    simp [f, g, perronHalf, Nat.cast_sub hj']
    ring_nf; rw [abs_of_nonneg (by positivity)]
  have e₂ (j : ℕ) : f (N+1+j) = g j := by
    simp only [f,g,perronHalf,Nat.cast_add,Nat.cast_one]
    rw [show (N:ℝ)+1/2-(N+1+j) = -((j:ℝ)+1/2) by ring, abs_neg, abs_of_nonneg (by positivity)]
  have hg : ∑ j ∈ range (N+1), g j ≤ 2*(harmonic (N+1):ℝ) := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, mul_sum]
    apply sum_le_sum; intro j _
    simp only [g, Nat.cast_add, Nat.cast_one]; rw [← div_eq_mul_inv, ← one_div]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  change (∑ n ∈ range _, f n) ≤ _
  rw [sum_range_add, e₁]; simp_rw [e₂]
  linarith [harmonic_le_one_add_log (N+1)]

private lemma near_log_dist {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hy' : y ≤ 2*x) :
    |x-y| ≤ (2*x)*|Real.log (x/y)| := by
  have aux (u v : ℝ) (hu : 0 < u) (hv : 0 < v) : u-v ≤ u*Real.log (u/v) := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hu hv)
    rw [inv_div] at h
    calc u-v = u*(1-v/u) := by field_simp
         _ ≤ _ := by gcongr
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    calc _ ≤ x*Real.log (x/y) := aux _ _ hx hy
         _ ≤ (2*x)*|Real.log (x/y)| := mul_le_mul (by linarith) (le_abs_self _)
            (Real.log_nonneg ((one_le_div hy).mpr h)) (by positivity)
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    have e : Real.log (y/x) = -Real.log (x/y) := by rw [← Real.log_inv, inv_div]
    exact (aux _ _ hy hx).trans (mul_le_mul hy' (e.trans_le (neg_le_abs _))
      (Real.log_nonneg ((one_le_div hx).mpr h)) (by positivity))

/-- Pointwise near/far majorant with the factors `π T` suppressed. -/
theorem perron_weight_split (N n : ℕ) (hn : 0 < n) {x : ℝ} (hxN : x = perronHalf N)
    (hx : 2 ≤ x) (hL : 1 ≤ Real.log x) (hne : x ≠ n) :
    Real.log n * (x/n)^perronAbscissa x / |Real.log (x/n)| ≤
      6*x*(Real.log n / (n:ℝ)^perronAbscissa x) +
        (if n < (N+1)+(N+1) then 16*x*Real.log x * |x-n|⁻¹ else 0) := by
  have hnp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hxp : 0 < x := by linarith
  have hl : 0 < Real.log x := by linarith
  let b := perronAbscissa x
  have hb : 0 < b := by dsimp [b,perronAbscissa]; positivity
  have hb2 : b ≤ 2 := by dsimp [b,perronAbscissa]; linarith [(div_le_one hl).mpr hL]
  have hpos := div_pos hxp hnp
  have hln : 0 < |Real.log (x/n)| := abs_pos.mpr <| Real.log_ne_zero_of_pos_of_ne_one hpos
    (fun h ↦ hne ((div_eq_one_iff_eq hnp.ne').mp h))
  by_cases h : x/2 ≤ n ∧ (n:ℝ) ≤ 2*x
  · have hi : n < (N+1)+(N+1) := by
      rw [hxN] at h; obtain ⟨_,ht⟩ := h; unfold perronHalf at ht
      exact_mod_cast (show (n:ℝ) < ((N:ℝ)+1)+((N:ℝ)+1) by linarith)
    rw [if_pos hi]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have hr : (x/n)^b ≤ 4 := calc
      _ ≤ (2:ℝ)^b := Real.rpow_le_rpow hpos.le ((div_le_iff₀ hnp).mpr (by linarith [h.1])) hb.le
      _ ≤ (2:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hb2
      _ = _ := by norm_num
    have hy : Real.log n ≤ 2*Real.log x := calc
      _ ≤ Real.log (2*x) := Real.log_le_log hnp h.2
      _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hxp.ne'
      _ ≤ _ := by linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hx]
    have hd := near_log_dist hxp hnp h.2
    have hD : 0 < |x-n| := abs_pos.mpr (sub_ne_zero.mpr hne)
    rw [← div_eq_mul_inv, div_le_div_iff₀ hln hD]
    calc _ ≤ (2*Real.log x * 4)*((2*x)*|Real.log (x/n)|) := by gcongr
         _ = _ := by ring
  · have H : 1/2 ≤ |Real.log (x/n)| := by
      push Not at h
      by_cases h₁ : x/2 ≤ n
      · have h₂ : 2 ≤ (n:ℝ)/x := (le_div_iff₀ hxp).mpr (by linarith [h h₁])
        have h₃ := Real.log_le_log (by norm_num : (0:ℝ)<2) h₂
        rw [← inv_div x (n:ℝ), Real.log_inv] at h₃
        linarith [neg_le_abs (Real.log (x/n)), Real.log_two_gt_d9]
      · have h₂ : 2 ≤ x/n := (le_div_iff₀ hnp).mpr (by linarith)
        linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) h₂, le_abs_self (Real.log (x/n)), Real.log_two_gt_d9]
    refine le_add_of_le_of_nonneg ?_ (by split <;> positivity)
    rw [Real.div_rpow hxp.le hnp.le, div_le_iff₀ hln]
    calc _ = x^b*(Real.log n / (n:ℝ)^b) := by ring
         _ ≤ (3*x)*(Real.log n / (n:ℝ)^b) := by gcongr; exact perronAbscissa_rpow (by linarith)
         _ = (6*x*(Real.log n / (n:ℝ)^b))*(1/2) := by ring
         _ ≤ _ := by gcongr

end SW16
end
end

-- Work16.PerronSeries
section
/- # Dirichlet series under the finite-height Perron integral -/

noncomputable section
namespace SW16
open Complex MeasureTheory Filter
open scoped Real

/-- Normalized vertical integral, parametrized upwards. -/
def perronVertical (F : ℂ → ℂ) (x b T : ℝ) : ℂ :=
  ((2*π:ℝ):ℂ)⁻¹ * ∫ t in -T..T, F ((b:ℂ)+t*I) * perronIntegrand x b t

/-- Arithmetic form of the exact finite-height formula. Absolute convergence on
this line is proved by a uniform summable majorant, not by formal interchange. -/
theorem hasSum_perronVertical {a : ℕ → ℂ} (ha₀ : a 0 = 0)
    (ha : ∀ n, ‖a n‖ ≤ Real.log n) {x b : ℝ} (hx : 0 < x) (hb : 0 < b)
    (hs : Summable fun n : ℕ ↦ Real.log n / (n:ℝ)^b) (T : ℝ) :
    HasSum (fun n : ℕ ↦ a n * truncatedPerronKernel (x/n) b T)
      (perronVertical (LSeries a) x b T) := by
  let z (t : ℝ) : ℂ := (b:ℂ)+t*I
  let G (n:ℕ) (t:ℝ) := LSeries.term a (z t) n * perronIntegrand x b t
  have hz (t : ℝ) : (z t).re = b := by simp [z]
  have hc : Continuous z := continuous_const.add (continuous_ofReal.mul continuous_const)
  have hm (n : ℕ) (t : ℝ) : ‖LSeries.term a (z t) n‖ ≤ Real.log n / (n:ℝ)^b := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [LSeries.term_of_ne_zero hn, norm_div, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), hz]
    gcongr; exact ha n
  have hP (t : ℝ) : ‖perronIntegrand x b t‖ ≤ x^b/b := by
    change ‖(x:ℂ)^(z t) / z t‖ ≤ _
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, hz]
    gcongr; simpa [hz,abs_of_pos hb] using Complex.abs_re_le_norm (z t)
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := -T) (b := T) (μ := volume) (F := G)
    (f := fun t ↦ LSeries a (z t) * perronIntegrand x b t)
    (fun n _ ↦ (Real.log n / (n:ℝ)^b) * (x^b/b))
    (fun n ↦ (((continuous_iff_continuousAt.mpr (fun s ↦ (LSeries.hasDerivAt_term a n s).continuousAt)).comp hc).mul
      (continuous_perronIntegrand hx.ne' hb.ne')).aestronglyMeasurable)
    (fun n ↦ .of_forall fun t _ ↦ (norm_mul_le_of_le (hm n t) (hP t)))
    (.of_forall fun _ _ ↦ hs.mul_right _) intervalIntegrable_const
    (.of_forall fun t _ ↦ ((hs.of_norm_bounded (hm · t)).hasSum.mul_right _))
  refine (hsum.mul_left (((2*π:ℝ):ℂ)⁻¹)).congr_fun fun n ↦ ?_
  have e (t : ℝ) : G n t = a n * perronIntegrand (x/n) b t := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [G,ha₀]
    have ec : ((x/(n:ℝ):ℝ):ℂ) ^ z t = (x:ℂ)^z t / (n:ℂ)^z t := by
      rw [ofReal_div, Complex.div_cpow_ofReal_nonneg hx.le (Nat.cast_nonneg n)]
      rfl
    change LSeries.term a (z t) n * ((x:ℂ)^z t / z t) = a n * (((x/(n:ℝ):ℝ):ℂ)^z t / z t)
    rw [LSeries.term_of_ne_zero hn, ec]
    ring
  simp only [e, intervalIntegral.integral_const_mul, truncatedPerronKernel]; ring

end SW16
end
end

-- Work16.PerronTruncation
section
/- # Truncated Perron at a half-integer

The constant in the error is absolute and independent of the coefficients and height.
The zeroth coefficient is included in the sum but is assumed to vanish. -/

noncomputable section
namespace SW16
open Finset Complex Filter
open scoped Real

private lemma perronHalf_ne_nat (N n : ℕ) : perronHalf N ≠ n := by
  unfold perronHalf
  rcases le_or_gt n N with h | h
  · have : (n:ℝ) ≤ N := by exact_mod_cast h
    linarith
  · have : (N:ℝ)+1 ≤ n := by exact_mod_cast h
    linarith

/-- Truncating the right vertical line costs at most `240 x log²(x)/T`. -/
theorem perron_truncation {a : ℕ → ℂ} (ha₀ : a 0 = 0) (ha : ∀ n, ‖a n‖ ≤ Real.log n)
    {N : ℕ} (hN : 3 ≤ N) {T : ℝ} (hT : 0 < T) :
    let x := perronHalf N
    ‖perronVertical (LSeries a) x (perronAbscissa x) T - ∑ n ∈ range (N+1), a n‖ ≤
      240*x*(Real.log x)^2/T := by
  intro x
  have hx : 3 ≤ x := by dsimp [x,perronHalf]; linarith [show (3:ℝ) ≤ N by exact_mod_cast hN]
  have hxp : 0 < x := by linarith
  let L := Real.log x
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le hxp).mpr (Real.exp_one_lt_three.le.trans hx)
  let b := perronAbscissa x
  have hl : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hL
  have hb : 0 < b := by dsimp [b,perronAbscissa]; positivity
  obtain ⟨hs,hsle⟩ := perron_log_weight hL
  let w (n : ℕ) := Real.log n / (n:ℝ)^b
  let M := (N+1)+(N+1)
  let d (n : ℕ) := if n < M then |x-n|⁻¹ else 0
  have hd : HasSum d (∑ n ∈ range M, |x-n|⁻¹) := by
    have he : (∑ n ∈ range M, d n) = ∑ n ∈ range M, |x-n|⁻¹ :=
      sum_congr rfl fun n hn ↦ if_pos (mem_range.mp hn)
    rw [← he]; exact hasSum_sum_of_ne_finset_zero fun n hn ↦ if_neg (fun h ↦ hn (mem_range.mpr h))
  let cut (n:ℕ) := if n ≤ N then a n else 0
  have hcut : HasSum cut (∑ n ∈ range (N+1), a n) := by
    have he : (∑ n ∈ range (N+1), cut n) = ∑ n ∈ range (N+1), a n :=
      sum_congr rfl fun n hn ↦ if_pos (Nat.le_of_lt_succ (mem_range.mp hn))
    rw [← he]; exact hasSum_sum_of_ne_finset_zero fun n hn ↦ if_neg (fun h ↦ hn (mem_range.mpr (by omega)))
  have H := ((hasSum_perronVertical ha₀ ha hxp hb hs T).sub hcut).norm_le_of_bounded
    (((hs.hasSum.mul_left (6*x)).add (hd.mul_left (16*x*L))).mul_left (1/T))
  have hpoint (n : ℕ) : ‖a n * truncatedPerronKernel (x/n) b T - cut n‖ ≤
      (1/T)*(6*x*w n + 16*x*L*d n) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [cut, ha₀, w]; positivity
    have hn' : 0 < n := Nat.pos_of_ne_zero hn
    have hr : 0 < (n:ℝ) := Nat.cast_pos.mpr hn'
    have hxp' := div_pos hxp hr
    have hne := perronHalf_ne_nat N n
    have hrat : x/n ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hr.ne').mp h)
    have hstep : cut n = a n * perronStep (x/n) := by
      by_cases h : n ≤ N
      · have j : (n:ℝ) ≤ N := by exact_mod_cast h
        rw [perronStep_of_one_lt ((one_lt_div hr).mpr (show (n:ℝ) < x by dsimp [x,perronHalf]; linarith))]
        simp [cut,h]
      · have j : (N:ℝ)+1 ≤ n := by exact_mod_cast Nat.lt_of_not_ge h
        rw [perronStep_of_lt_one ((div_lt_one hr).mpr (show x < n by dsimp [x,perronHalf]; linarith))]
        simp [cut,h]
    rw [hstep, ← mul_sub, norm_mul]
    have hker := norm_truncatedPerronKernel_sub_step_le hxp' hrat hb hT
    have H₀ := mul_le_mul (ha n) hker (norm_nonneg _) (Real.log_natCast_nonneg n)
    refine H₀.trans ?_
    have hlog : 0 < |Real.log (x/n)| := abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hxp' hrat)
    calc Real.log n * ((x/n)^b / (π*T*|Real.log (x/n)|))
        ≤ Real.log n * ((x/n)^b / (1*T*|Real.log (x/n)|)) := by
          gcongr; linarith [Real.pi_gt_three]
      _ = (1/T)*(Real.log n * (x/n)^b / |Real.log (x/n)|) := by ring
      _ ≤ _ := by
        gcongr
        simpa only [d, mul_ite, mul_zero] using perron_weight_split N n hn' rfl (by linarith) hL hne
  refine (H hpoint).trans ?_
  have hM : (N+1:ℕ) ≤ 2*x := by dsimp [x,perronHalf]; push_cast; linarith
  have hlM : Real.log (N+1:ℕ) ≤ 2*L := calc
    _ ≤ Real.log (2*x) := Real.log_le_log (by positivity) hM
    _ ≤ _ := by rw [Real.log_mul (by norm_num) hxp.ne']; dsimp [L]; linarith [Real.log_two_lt_d9]
  have hD : (∑ n ∈ range M, |x-n|⁻¹) ≤ 12*L := (perron_window_sum N).trans (by linarith)
  calc _ ≤ (1/T)*(6*x*(6*L^2) + 16*x*L*(12*L)) := by gcongr
       _ ≤ _ := by dsimp [L]; ring_nf; gcongr; norm_num

end SW16
end
end

-- Work16.PerronContour
section
/- # The contour shift and the pole at one

Only the regular part goes around the rectangle. The principal part can be
integrated on the original line by partial fractions, with the same finite-height
kernel as in the truncation. In particular no value of `LSeries a` at its pole,
and no unproved contour-shift or residue formula, is used. -/

noncomputable section
namespace SW16
open Complex Set MeasureTheory
open scoped Real

/-- Closed rectangle with vertical sides at `l,b` and height `±T`. -/
def perronRect (l b T : ℝ) : Set ℂ := Icc l b ×ℂ Icc (-T) T

private def pt (u t : ℝ) : ℂ := (u:ℂ)+t*I
@[simp] private lemma pt_re (u t : ℝ) : (pt u t).re = u := by simp [pt]
@[simp] private lemma pt_im (u t : ℝ) : (pt u t).im = t := by simp [pt]
private lemma pt_mem {l b T u t : ℝ} (hu : u ∈ Icc l b) (ht : t ∈ Icc (-T) T) :
    pt u t ∈ perronRect l b T := ⟨by simpa using hu, by simpa using ht⟩

/-- Each (unnormalized) horizontal integral separately gains a full factor
`1/T`. Only the bound, not analyticity, is needed on this side. -/
theorem perron_horizontal_bound {F : ℂ → ℂ} {x l b T M u : ℝ} (hx : 1 ≤ x)
    (hlb : l ≤ b) (hw : b-l ≤ 1) (hT : 0 < T) (hM : 0 ≤ M) (hu : |u| = T)
    (hF : ∀ s ∈ perronRect l b T, ‖F s‖ ≤ M) :
    ‖∫ v in l..b, F ((v:ℂ)+u*I) * ((x:ℂ)^((v:ℂ)+u*I) / ((v:ℂ)+u*I))‖ ≤ M*x^b/T := by
  let f (s : ℂ) := F s * ((x:ℂ)^s / s)
  have hxp : 0 < x := by linarith
  have huu := abs_le.mp (le_of_eq hu)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := l) (b := b)
    (f := fun v ↦ f (pt v u)) (C := M*x^b/T) fun v hv ↦ by
      have hv' : v ∈ Icc l b := by simpa only [uIcc_of_le hlb] using uIoc_subset_uIcc hv
      have hu' : T ≤ ‖pt v u‖ := by simpa [hu] using abs_im_le_norm (pt v u)
      simp only [f, norm_mul, norm_div, norm_cpow_eq_rpow_re_of_pos hxp,pt_re]
      calc _ ≤ M*(x^b/T) := by
              gcongr
              · exact hF _ (pt_mem hv' huu)
              · exact hv'.2
           _ = _ := by ring
  rw [abs_of_nonneg (sub_nonneg.mpr hlb)] at h
  exact h.trans (mul_le_of_le_one_right (by positivity) hw)

/-- For a box of width at most one the two horizontal sides together cost
`≤ 2 M x^b/T`. The left vertical side is bounded crudely by its length. -/
theorem perron_shift {F : ℂ → ℂ} {x l b T M : ℝ} (hx : 1 ≤ x) (hl : 1/2 ≤ l)
    (hlb : l ≤ b) (hw : b-l ≤ 1) (hT : 0 < T) (hM : 0 ≤ M)
    (hd : DifferentiableOn ℂ F (perronRect l b T))
    (hF : ∀ s ∈ perronRect l b T, ‖F s‖ ≤ M) :
    ‖perronVertical F x b T‖ ≤ 2*M*x^b/T + 4*M*x^l*T := by
  let f (s : ℂ) := F s * ((x:ℂ)^s / s)
  have hxp : 0 < x := by linarith
  have hlp : 0 < l := by linarith
  have hTT : -T ≤ T := by linarith
  have hdiff : DifferentiableOn ℂ f (perronRect l b T) := hd.mul <|
    (differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hxp.ne'))).differentiableOn.div
      differentiableOn_id (fun s hs ↦ Complex.ne_zero_of_re_pos (hlp.trans_le hs.1.1))
  let H (u : ℝ) := ∫ v in l..b, f (pt v u)
  let V (u : ℝ) := ∫ t in -T..T, f (pt u t)
  have hr := integral_perronRectangle_eq_zero f l b T
    (by simpa only [perronRect, uIcc_of_le hlb, uIcc_of_le hTT] using hdiff)
  change H (-T) - H T + I * V b - I * V l = 0 at hr
  have hH (u : ℝ) (hu : |u| = T) : ‖H u‖ ≤ M*x^b/T :=
    perron_horizontal_bound hx hlb hw hT hM hu hF
  have hV : ‖V l‖ ≤ 4*M*x^l*T := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -T) (b := T)
      (f := fun t ↦ f (pt l t)) (C := 2*M*x^l) fun t ht ↦ by
        have ht' : t ∈ Icc (-T) T := by simpa only [uIcc_of_le hTT] using uIoc_subset_uIcc ht
        have hz : 1/2 ≤ ‖pt l t‖ := hl.trans (by simpa [abs_of_pos hlp] using abs_re_le_norm (pt l t))
        simp only [f,norm_mul,norm_div,norm_cpow_eq_rpow_re_of_pos hxp,pt_re]
        calc _ ≤ M*(x^l/(1/2)) := by gcongr; exact hF _ (pt_mem ⟨le_rfl,hlb⟩ ht')
             _ = _ := by ring
    rw [abs_of_nonneg (by linarith : 0 ≤ T - -T)] at h
    exact h.trans_eq (by ring)
  have hsplit : I * V b = H T - H (-T) + I * V l := by linear_combination hr
  have hVb : ‖V b‖ ≤ 2*M*x^b/T + 4*M*x^l*T := by
    have hj := norm_add_le (H T - H (-T)) (I * V l)
    rw [← hsplit, norm_mul, norm_mul, norm_I, one_mul, one_mul] at hj
    have hsub := norm_sub_le_of_le (hH T (abs_of_pos hT)) (hH (-T) (by simp [abs_of_pos hT]))
    exact (hj.trans (add_le_add hsub hV)).trans_eq (by ring)
  change ‖((2*π:ℝ):ℂ)⁻¹ * V b‖ ≤ _
  rw [norm_mul, norm_inv, Complex.norm_of_nonneg (by positivity : 0 ≤ 2*π)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three]))).trans hVb

/-- On the right edge `L=F+δ/(s-1)`. Partial fractions give the exact
polar contribution `δ (x K(x,b-1,T) - K(x,b,T))`. -/
theorem perron_pole_identity {L F : ℂ → ℂ} {δ : ℂ} {x l b T : ℝ}
    (hx : 0 < x) (hb : 1 < b) (hlb : l ≤ b) (hT : 0 < T)
    (hc : ContinuousOn F (perronRect l b T))
    (heq : ∀ t ∈ Icc (-T) T, L ((b:ℂ)+t*I) = F ((b:ℂ)+t*I) + δ / (((b:ℂ)+t*I)-1)) :
    perronVertical L x b T = perronVertical F x b T + δ *
      ((x:ℂ) * truncatedPerronKernel x (b-1) T - truncatedPerronKernel x b T) := by
  let P := perronIntegrand x b
  let Q := perronIntegrand x (b-1)
  have hTT : -T ≤ T := by linarith
  have hbp : 0 < b := by linarith
  have hp : Continuous P := continuous_perronIntegrand hx.ne' hbp.ne'
  have hq : Continuous Q := continuous_perronIntegrand hx.ne' (sub_pos.mpr hb).ne'
  have hline : Continuous (pt b) := continuous_const.add (continuous_ofReal.mul continuous_const)
  have hf : ContinuousOn (fun t ↦ F (pt b t) * P t) (uIcc (-T) T) :=
    (hc.comp hline.continuousOn fun t ht ↦ pt_mem ⟨hlb,le_rfl⟩ (by simpa only [uIcc_of_le hTT] using ht)).mul hp.continuousOn
  have e (t : ℝ) : P t / (pt b t - 1) = (x:ℂ)*Q t - P t := by
    have hz : pt b t ≠ 0 := ne_zero_of_re_pos (by simpa using hbp)
    have hz' : pt b t - 1 ≠ 0 := ne_zero_of_re_pos (by simpa using sub_pos.mpr hb)
    have hsub : pt (b-1) t = pt b t - 1 := by simp [pt]; ring
    have hpow : (x:ℂ)^(pt b t - 1) = (x:ℂ)^pt b t / (x:ℂ) := by
      rw [Complex.cpow_sub _ _ (ofReal_ne_zero.mpr hx.ne'), Complex.cpow_one]
    change ((x:ℂ)^pt b t / pt b t) / (pt b t - 1) =
      (x:ℂ)*((x:ℂ)^(pt (b-1) t) / pt (b-1) t) - (x:ℂ)^pt b t / pt b t
    rw [hsub, hpow]; field_simp [hz,hz',ofReal_ne_zero.mpr hx.ne']; ring
  have he : (∫ t in -T..T, L (pt b t)*P t) = ∫ t in -T..T,
      F (pt b t)*P t + δ*((x:ℂ)*Q t - P t) := by
    apply intervalIntegral.integral_congr; intro t ht
    change L (pt b t)*P t = F (pt b t)*P t + δ*((x:ℂ)*Q t - P t)
    have heqt : L (pt b t) = F (pt b t) + δ/(pt b t-1) := heq t (by simpa only [uIcc_of_le hTT] using ht)
    rw [heqt, ← e]; ring
  unfold perronVertical truncatedPerronKernel
  change _ * (∫ t in -T..T, L (pt b t)*P t) = _
  have hqI : IntervalIntegrable (fun t ↦ (x:ℂ)*Q t) volume (-T) T := (continuous_const.mul hq).intervalIntegrable _ _
  have hδI : IntervalIntegrable (fun t ↦ δ*((x:ℂ)*Q t - P t)) volume (-T) T :=
    (continuous_const.mul ((continuous_const.mul hq).sub hp)).intervalIntegrable _ _
  rw [he, intervalIntegral.integral_add hf.intervalIntegrable hδI,
    intervalIntegral.integral_const_mul δ, intervalIntegral.integral_sub hqI (hp.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul (x:ℂ)]
  dsimp only [P,Q,pt]; ring

/-- Error when the polar part is replaced by `δ x`. The constant term accounts
for the second kernel in the partial fractions identity. -/
theorem perron_pole_error (δ : ℂ) {x T : ℝ} (hx : 1 < x) (hL : 1 ≤ Real.log x) (hT : 0 < T) :
    let b := perronAbscissa x
    ‖δ*((x:ℂ)*truncatedPerronKernel x (b-1) T - truncatedPerronKernel x b T) - δ*x‖ ≤
      ‖δ‖*(1+6*x/T) := by
  intro b
  have hxp : 0 < x := by linarith
  have hl : 0 < Real.log x := by linarith
  have hb : 1 < b := by dsimp [b,perronAbscissa]; linarith [one_div_pos.mpr hl]
  let K (σ : ℝ) := truncatedPerronKernel x σ T
  have hk (σ : ℝ) (hσ : 0 < σ) : ‖K σ - 1‖ ≤ x^σ/T := by
    refine (norm_truncatedPerronKernel_sub_one_le_of_one_lt hx hσ hT).trans ?_
    rw [abs_of_pos hl]
    gcongr
    calc T ≤ π*T := le_mul_of_one_le_left hT.le (by linarith [Real.pi_gt_three])
         _ ≤ _ := le_mul_of_one_le_right (by positivity) hL
  have h₁ := norm_mul_le_of_le (le_of_eq (Complex.norm_of_nonneg hxp.le)) (hk (b-1) (sub_pos.mpr hb))
  have h₂ := norm_sub_le_of_le h₁ (hk b (by linarith))
  have h₃ := norm_sub_le_of_le h₂ (le_of_eq (norm_one (α := ℂ)))
  have e : δ*((x:ℂ)*K (b-1) - K b) - δ*x = δ*(((x:ℂ)*(K (b-1)-1) - (K b-1)) - 1) := by ring
  rw [e,norm_mul]; gcongr
  refine h₃.trans ?_
  rw [Real.rpow_sub hxp, Real.rpow_one]
  calc x*(x^b/x/T) + x^b/T + 1 = 1+2*x^b/T := by field_simp; ring
       _ ≤ 1+2*(3*x)/T := by gcongr; exact perronAbscissa_rpow hx
       _ = _ := by ring

end SW16
end
end

-- Work16.Perron
section
/- # A quantitative Perron theorem for logarithmically bounded coefficients

`perron_summatory_isBigO` gives the real-cutoff asymptotic. Write `L = log x`.
The rectangle is `[1-c/√L, 1+1/L] × [-L^A,L^A]`. The regular part may
be a different function on every rectangle; only its agreement with the
Dirichlet series minus the pole **on the right edge** is needed. An upper bound
`C L^K` is sufficient when `A ≥ B+K` and `A ≥ B+2`.

`perron_half_uniform` puts the coefficients, regular part, size constant and
residue **after** the eventual quantifier. In particular the threshold is
independent of the character in a family of applications.
-/

noncomputable section
namespace SW16
open Complex Set Filter Finset Asymptotics
open scoped Topology

/-- Analytic input on one box. `F` is the *regular part*, including its
holomorphic value at `1`, not the literal difference of two totalized poles. -/
def PerronBox (a : ℕ → ℂ) (δ : ℂ) (x c A K C : ℝ) : Prop :=
  let l := 1-c/Real.sqrt (Real.log x)
  let b := perronAbscissa x
  let T := (Real.log x)^A
  ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (perronRect l b T) ∧
    (∀ s ∈ perronRect l b T, ‖F s‖ ≤ C*(Real.log x)^K) ∧
    ∀ t ∈ Set.Icc (-T) T, LSeries a ((b:ℂ)+t*I) = F ((b:ℂ)+t*I) + δ / (((b:ℂ)+t*I)-1)

/-- Finite estimate with the four errors separated: truncation, horizontal
edges, left edge, and the elementary polar term. -/
theorem perron_rectangle_bound {a : ℕ → ℂ} {δ : ℂ} (ha₀ : a 0 = 0)
    (ha : ∀ n, ‖a n‖ ≤ Real.log n) {N : ℕ} (hN : 3 ≤ N) {T l M : ℝ}
    (hT : 0 < T) (hl : 1/2 ≤ l) (hlb : l ≤ perronAbscissa (perronHalf N))
    (hw : perronAbscissa (perronHalf N)-l ≤ 1) (hM : 0 ≤ M) :
    let x := perronHalf N
    let b := perronAbscissa x
    ∀ {F : ℂ → ℂ}, DifferentiableOn ℂ F (perronRect l b T) →
      (∀ s ∈ perronRect l b T, ‖F s‖ ≤ M) →
      (∀ t ∈ Set.Icc (-T) T, LSeries a ((b:ℂ)+t*I) = F ((b:ℂ)+t*I) + δ / (((b:ℂ)+t*I)-1)) →
    ‖(∑ n ∈ range (N+1), a n) - δ*x‖ ≤
      240*x*(Real.log x)^2/T + (2*M*x^b/T + 4*M*x^l*T) + ‖δ‖*(1+6*x/T) := by
  intro x b F hd hF heq
  have hx : 3 ≤ x := by dsimp [x,perronHalf]; linarith [show (3:ℝ) ≤ N by exact_mod_cast hN]
  have hxp : 0 < x := by linarith
  have hL : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hxp).mpr (Real.exp_one_lt_three.le.trans hx)
  have hb : 1 < b := by dsimp [b,perronAbscissa]; linarith [one_div_pos.mpr (show 0 < Real.log x by linarith)]
  have ht := perron_truncation ha₀ ha hN hT
  change ‖perronVertical (LSeries a) x b T - ∑ n ∈ range (N+1), a n‖ ≤ 240*x*(Real.log x)^2/T at ht
  rw [norm_sub_rev] at ht
  have hf := perron_shift (by linarith : 1 ≤ x) hl hlb hw hT hM hd hF
  have hp := perron_pole_error δ (by linarith : 1 < x) hL hT
  have hi := perron_pole_identity hxp hb hlb hT hd.continuousOn heq
  have H := norm_add_le_of_le ht (norm_add_le_of_le hf hp)
  refine le_trans (le_of_eq (congrArg norm ?_)) (H.trans_eq (by ring))
  rw [hi]; ring

theorem tendsto_perronHalf : Tendsto perronHalf atTop atTop :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds

private lemma perron_log_power_le (B : ℝ) : ∀ᶠ x : ℝ in atTop, (Real.log x)^B ≤ x := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop B (s := 1) zero_lt_one).eventuallyLE,
    eventually_ge_atTop (1:ℝ)] with x h hx
  simpa only [Real.rpow_one, Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx) B),
    Real.norm_of_nonneg (zero_le_one.trans hx)] using h

private lemma perron_left_decay {c : ℝ} (hc : 0 < c) (P : ℝ) :
    ∀ᶠ x : ℝ in atTop, (Real.log x)^P ≤ Real.exp (c*Real.sqrt (Real.log x)) := by
  have h := (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).eventually
    ((isLittleO_rpow_exp_pos_mul_atTop (2*P) hc).eventuallyLE)
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with x h hx
  have hL := Real.log_nonneg hx
  simpa only [Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _),
    ← Real.rpow_div_two_eq_sqrt _ hL, mul_div_cancel_left₀ P (by norm_num : (2:ℝ) ≠ 0),
    Real.norm_of_nonneg (Real.rpow_nonneg hL P)] using h

/-- Uniform midpoint theorem. The explicit constant and eventual threshold
allow the coefficients or the pole to vary with the cutoff. -/
theorem perron_half_uniform {c A B K : ℝ} (hc : 0 < c) (htr : B+2 ≤ A) (hhor : B+K ≤ A) :
    ∀ᶠ N : ℕ in atTop, ∀ (a : ℕ → ℂ) (δ : ℂ) (C : ℝ), a 0 = 0 →
      (∀ n, ‖a n‖ ≤ Real.log n) → 0 ≤ C →
      let x := perronHalf N
      PerronBox a δ x c A K C → ‖(∑ n ∈ range (N+1), a n) - δ*x‖ ≤
        (240 + 10*C + 7*‖δ‖)*(x/(Real.log x)^B) := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_perronHalf
  filter_upwards [eventually_ge_atTop (3:ℕ), hlog.eventually_ge_atTop 2,
    (Real.tendsto_sqrt_atTop.comp hlog).eventually_ge_atTop (2*c),
    tendsto_perronHalf.eventually (perron_log_power_le B),
    tendsto_perronHalf.eventually (perron_left_decay hc (A+K+B))] with N hN hL hsqrt hg hdec
  intro a δ C ha₀ ha hC x hbox
  let L := Real.log x
  let T := L^A
  let l := 1-c/Real.sqrt L
  let E := x/L^B
  change 2 ≤ L at hL
  change 2*c ≤ Real.sqrt L at hsqrt
  change L^B ≤ x at hg
  change L^(A+K+B) ≤ Real.exp (c*Real.sqrt L) at hdec
  obtain ⟨F,hd,hF,heq⟩ := hbox
  have hx : 1 < x := by dsimp [x,perronHalf]; linarith [show (3:ℝ) ≤ N by exact_mod_cast hN]
  have hxp : 0 < x := by linarith
  have hlp : 0 < L := by linarith
  have hsp := Real.sqrt_pos.mpr hlp
  have hl₀ : c/Real.sqrt L ≤ 1/2 := (div_le_iff₀ hsp).mpr (by linarith)
  have hl₁ := div_pos hc hsp
  have h₁ : 1/L ≤ 1/2 := (div_le_iff₀ hlp).mpr (by linarith)
  have hb : perronAbscissa x = 1+1/L := rfl
  have H := perron_rectangle_bound ha₀ ha hN (show 0 < T by dsimp [T]; positivity)
    (l := l) (by dsimp [l]; linarith) (by change l ≤ perronAbscissa x; rw [hb]; dsimp [l]; linarith [one_div_pos.mpr hlp])
    (by change perronAbscissa x-l ≤ 1; rw [hb]; dsimp [l]; linarith)
    (show 0 ≤ C*L^K by positivity) hd hF heq
  have hscale (v : ℝ) (hv : B+v ≤ A) : x*L^v/T ≤ E := by
    dsimp [T,E]; rw [mul_div_assoc, ← Real.rpow_sub hlp, div_eq_mul_inv x, ← Real.rpow_neg hlp.le]
    gcongr <;> linarith
  have h₂ : x*L^2/T ≤ E := by simpa only [Real.rpow_two] using hscale 2 htr
  have h₀ : x/T ≤ E := by simpa using hscale 0 (by linarith)
  have hE : 1 ≤ E := (one_le_div (Real.rpow_pos_of_pos hlp B)).mpr hg
  have hpow : x^l = x/Real.exp (c*Real.sqrt L) := by
    rw [show l = 1-c/Real.sqrt L from rfl, Real.rpow_sub hxp, Real.rpow_one, Real.rpow_def_of_pos hxp]
    congr 2
    change L*(c/Real.sqrt L) = c*Real.sqrt L
    field_simp; nlinarith [Real.sq_sqrt hlp.le]
  have hleft : L^K*x^l*T ≤ E := by
    rw [hpow]; dsimp [E,T]
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff₀ (Real.exp_pos _) (Real.rpow_pos_of_pos hlp _)]
    calc _ = x*L^(A+K+B) := by rw [Real.rpow_add hlp, Real.rpow_add hlp]; ring
         _ ≤ _ := by gcongr
  have hbd := perronAbscissa_rpow hx
  have hH : 2*(C*L^K)*x^perronAbscissa x/T ≤ 6*C*E := calc
    _ ≤ 2*(C*L^K)*(3*x)/T := by gcongr
    _ = 6*C*(x*L^K/T) := by ring
    _ ≤ _ := by gcongr; exact hscale K hhor
  refine H.trans ?_
  change 240*x*L^2/T + (2*(C*L^K)*x^perronAbscissa x/T + 4*(C*L^K)*x^l*T) + ‖δ‖*(1+6*x/T) ≤ _
  calc _ = 240*(x*L^2/T) + (2*(C*L^K)*x^perronAbscissa x/T + 4*C*(L^K*x^l*T)) + ‖δ‖*(1+6*(x/T)) := by ring
       _ ≤ 240*E + (6*C*E + 4*C*E) + ‖δ‖*(E+6*E) := by gcongr
       _ = _ := by ring

/-- Real-cutoff form of the uniform theorem. It suffices to supply the box
at the midpoint with the same integer part as the cutoff. -/
theorem perron_real_uniform {c A B K : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (htr : B+2 ≤ A) (hhor : B+K ≤ A) :
    ∀ᶠ x : ℝ in atTop, ∀ (a : ℕ → ℂ) (δ : ℂ) (C : ℝ), a 0 = 0 →
      (∀ n, ‖a n‖ ≤ Real.log n) → 0 ≤ C → PerronBox a δ (perronHalf ⌊x⌋₊) c A K C →
      ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) - δ*x‖ ≤
        ((240+10*C+7*‖δ‖)*(2*(2:ℝ)^B)+‖δ‖)*(x/(Real.log x)^B) := by
  filter_upwards [tendsto_nat_floor_atTop.eventually (perron_half_uniform hc htr hhor),
    eventually_ge_atTop (4:ℝ), perron_log_power_le B] with x h hx hg
  intro a δ C ha₀ ha hC hbox
  let N := ⌊x⌋₊
  let y := perronHalf N
  let D := 240+10*C+7*‖δ‖
  have hxp : 0 < x := by linarith
  have hN₁ : (N:ℝ) ≤ x := Nat.floor_le hxp.le
  have hN₂ : x < (N:ℝ)+1 := Nat.lt_floor_add_one x
  have hy : 2 ≤ y := by dsimp [y,perronHalf]; linarith
  have hyp : 0 < y := by linarith
  have hxy : x ≤ 2*y := by dsimp [y,perronHalf]; linarith
  have hyx : y ≤ 2*x := by dsimp [y,perronHalf]; linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlxy : Real.log x ≤ 2*Real.log y := calc
    _ ≤ Real.log (2*y) := Real.log_le_log hxp hxy
    _ ≤ _ := by rw [Real.log_mul (by norm_num) hyp.ne']; linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hy]
  have hpow := Real.rpow_le_rpow hlx.le hlxy hB
  rw [Real.mul_rpow (by norm_num) hly.le] at hpow
  have hscale : y/(Real.log y)^B ≤ (2*(2:ℝ)^B)*(x/(Real.log x)^B) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ (2*x)*((2:ℝ)^B*(Real.log y)^B) := by gcongr
         _ = _ := by ring
  have hmain := h a δ C ha₀ ha hC hbox
  have hdiff : ‖(y:ℂ)-(x:ℂ)‖ ≤ 1 := by
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le]; dsimp [y,perronHalf]; constructor <;> linarith
  have hδ : ‖δ*((y:ℂ)-x)‖ ≤ ‖δ‖ := by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hdiff
  have es : (∑ n ∈ range (N+1), a n) = ∑ n ∈ Finset.Icc 1 N, a n := by
    rw [Nat.range_succ_eq_Icc_zero, Icc_eq_cons_Ioc (Nat.zero_le N), sum_cons, ha₀, zero_add,
      ← Finset.Icc_add_one_left_eq_Ioc, zero_add]
  change ‖(∑ n ∈ Finset.Icc 1 N, a n) - δ*x‖ ≤ _
  rw [← es]
  have H := norm_add_le_of_le hmain hδ
  calc _ = ‖((∑ n ∈ range (N+1), a n) - δ*y) + δ*((y:ℂ)-x)‖ := by congr 1; ring
       _ ≤ D*(y/(Real.log y)^B) + ‖δ‖ := H
       _ ≤ D*((2*(2:ℝ)^B)*(x/(Real.log x)^B)) + ‖δ‖*(x/(Real.log x)^B) := by
         apply add_le_add (mul_le_mul_of_nonneg_left hscale (by dsimp [D]; positivity))
         exact le_mul_of_one_le_right (norm_nonneg _) ((one_le_div (Real.rpow_pos_of_pos hlx _)).mpr hg)
       _ = _ := by dsimp [D]; ring

/-- Perron summatory theorem: a holomorphic, polynomially bounded regular part
on all sufficiently large boxes gives `∑_{n≤x} a(n) = δ x + O(x/log(x)^B)`.
All exponents are real; for a desired `B`, the height exponent `A` must
outstrip both the coefficient cost `2` and the regular-part exponent `K` by `B`. -/
theorem perron_summatory_isBigO {a : ℕ → ℂ} {δ : ℂ} {c A B K C : ℝ}
    (ha₀ : a 0 = 0) (ha : ∀ n, ‖a n‖ ≤ Real.log n) (hc : 0 < c) (hC : 0 ≤ C)
    (hB : 0 ≤ B) (htr : B+2 ≤ A) (hhor : B+K ≤ A)
    (hbox : ∀ᶠ x : ℝ in atTop, PerronBox a δ x c A K C) :
    (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) - δ*x) =O[atTop]
      (fun x : ℝ ↦ x/(Real.log x)^B) := by
  refine IsBigO.of_bound ((240+10*C+7*‖δ‖)*(2*(2:ℝ)^B)+‖δ‖) ?_
  filter_upwards [perron_real_uniform hc hB htr hhor,
    (tendsto_perronHalf.comp tendsto_nat_floor_atTop).eventually hbox,
    eventually_ge_atTop (1:ℝ)] with x h hb hx
  simpa only [Real.norm_of_nonneg (div_nonneg (zero_le_one.trans hx) (Real.rpow_nonneg (Real.log_nonneg hx) _))]
    using h a δ C ha₀ ha hC hb

section Twist
variable {q : ℕ}

/-- Coefficients for the logarithmic-derivative application. -/
def perronTwist (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ := χ n * (ArithmeticFunction.vonMangoldt n:ℂ)

@[simp] theorem perronTwist_zero (χ : DirichletCharacter ℂ q) : perronTwist χ 0 = 0 := by simp [perronTwist]

theorem norm_perronTwist_le (χ : DirichletCharacter ℂ q) (n : ℕ) : ‖perronTwist χ n‖ ≤ Real.log n := by
  rw [perronTwist, norm_mul, Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)).trans
    ArithmeticFunction.vonMangoldt_le_log

/-- Right-edge identification for principal and nonprincipal characters alike.
The small-power bound for the continued regular part is a separate analytic input. -/
theorem LSeries_perronTwist [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeries (perronTwist χ) s = -deriv χ.LFunction s / χ.LFunction s := by
  rw [χ.deriv_LFunction_eq_deriv_LSeries hs, χ.LFunction_eq_LSeries hs]
  exact χ.LSeries_twist_vonMangoldt_eq hs

end Twist
end SW16
end
end

-- Work12.Maximal
section
/- # From a uniform midpoint estimate to a maximal prefix estimate

`HalfBound` uses the exact midpoint and summation convention of Perron inversion.
`maximal_of_half` switches to integer prefixes and a common cutoff `Y`, with
leading constant one and with the conductor allowed to grow with `Y`.
-/

namespace SW12
open Filter Finset

variable {ι : Type*}

/-- A half-integer estimate uniform in the index, including its conductor cutoff. -/
def HalfBound (q : ι → ℕ) (a : ι → ℕ → ℂ) (δ : ι → ℂ) : Prop :=
  ∀ A B : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ i,
    (q i : ℝ) ≤ (Real.log (SW16.perronHalf n)) ^ B →
    ‖(∑ k ∈ range (n + 1), a i k) - δ i * (SW16.perronHalf n : ℂ)‖ ≤
      C * (SW16.perronHalf n / (Real.log (SW16.perronHalf n)) ^ A)

private lemma weight_le_three_log {y : ℝ} (hy : 3 ≤ y) :
    1 + Real.log (y + 2) ≤ 3 * Real.log y := by
  have hlog : 1 ≤ Real.log y := (Real.le_log_iff_exp_le (by linarith)).mpr
    (Real.exp_one_lt_three.le.trans hy)
  have h := Real.log_le_log (by linarith : 0 < y + 2)
    (show y + 2 ≤ y ^ 2 by nlinarith only [hy, sq_nonneg (y - 2)])
  rw [Real.log_pow, Nat.cast_ofNat] at h
  linarith only [h, hlog]

private lemma eventually_weight_pow_le_sqrt (k : ℕ) :
    ∀ᶠ y : ℝ in atTop, (1 + Real.log (y + 2)) ^ k ≤ Real.sqrt y := by
  filter_upwards [eventually_ge_atTop (3 : ℝ),
    ((isLittleO_log_rpow_rpow_atTop (k : ℝ) (s := 1 / 2) (by norm_num)).const_mul_left
      ((3 : ℝ) ^ k)).eventuallyLE] with y hy h
  change ‖(3 : ℝ) ^ k * (Real.log y) ^ (k : ℝ)‖ ≤ ‖y ^ (1 / 2 : ℝ)‖ at h
  rw [Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h
  have hW : 0 ≤ 1 + Real.log (y + 2) := by linarith [Real.log_nonneg (by linarith : 1 ≤ y + 2)]
  calc
    _ ≤ (3 * Real.log y) ^ k := pow_le_pow_left₀ hW (weight_le_three_log hy) _
    _ = 3 ^ k * (Real.log y) ^ k := mul_pow ..
    _ ≤ _ := (Real.le_norm_self _).trans h

private lemma prefix_trivial {a : ℕ → ℂ} {δ : ℂ}
    (ha : ∀ k, ‖a k‖ ≤ Real.log k) (hδ : ‖δ‖ ≤ 1) {n Y : ℕ} (hn : n ≤ Y) :
    ‖(∑ k ∈ Ioc 0 n, a k) - δ * (n : ℂ)‖ ≤ n * (1 + Real.log ((Y : ℝ) + 2)) := by
  have hs : ‖∑ k ∈ Ioc 0 n, a k‖ ≤ n * Real.log ((Y : ℝ) + 2) := calc
    _ ≤ ∑ _k ∈ Ioc 0 n, Real.log ((Y : ℝ) + 2) := by
      apply norm_sum_le_of_le
      intro k hk
      obtain ⟨hk₀, hkn⟩ := mem_Ioc.mp hk
      have hkY : (k : ℝ) ≤ Y := Nat.cast_le.mpr (hkn.trans hn)
      exact (ha k).trans (Real.log_le_log (Nat.cast_pos.mpr hk₀) (by linarith))
    _ = _ := by simp [nsmul_eq_mul]
  have hd : ‖δ * (n : ℂ)‖ ≤ n := by
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_of_le_one_left (Nat.cast_nonneg n) hδ
  calc
    _ ≤ ‖∑ k ∈ Ioc 0 n, a k‖ + ‖δ * (n : ℂ)‖ := norm_sub_le ..
    _ ≤ n * Real.log ((Y : ℝ) + 2) + n := add_le_add hs hd
    _ = _ := by ring

/-- Removing the zero term and moving the pole from the midpoint costs at most `1/2`. -/
private lemma prefix_le_half {a : ℕ → ℂ} {δ : ℂ} (ha₀ : a 0 = 0) (hδ : ‖δ‖ ≤ 1) (n : ℕ) :
    ‖(∑ k ∈ Ioc 0 n, a k) - δ * (n : ℂ)‖ ≤
      ‖(∑ k ∈ range (n + 1), a k) - δ * (SW16.perronHalf n : ℂ)‖ + 1 / 2 := by
  rw [Nat.range_succ_eq_Icc_zero, Icc_eq_cons_Ioc (Nat.zero_le n), sum_cons, ha₀, zero_add]
  have hd : ‖δ / 2‖ ≤ 1 / 2 := by
    simpa [norm_div] using div_le_div_of_nonneg_right hδ (by norm_num : (0 : ℝ) ≤ 2)
  calc
    _ = ‖((∑ k ∈ Ioc 0 n, a k) - δ * (SW16.perronHalf n : ℂ)) + δ / 2‖ := by
      congr 1
      push_cast [SW16.perronHalf]
      ring
    _ ≤ _ := norm_add_le_of_le le_rfl hd

private lemma absorb_half_error {C x y W L : ℝ} (A : ℕ) (hC : 0 ≤ C)
    (hxy : x ≤ 2 * y) (hW : 0 < W) (hL : 0 < L) (hcmp : W ≤ 6 * L)
    (hroom : 4 * C * 6 ^ A ≤ L) (hWy : W ^ A ≤ y) :
    C * (x / L ^ (A + 1)) + 1 / 2 ≤ y / W ^ A := by
  have hy : 0 ≤ y := (pow_nonneg hW.le A).trans hWy
  have hpow := pow_le_pow_left₀ hW.le hcmp A
  rw [mul_pow] at hpow
  have hmain : C * (x / L ^ (A + 1)) ≤ (y / W ^ A) / 2 := by
    rw [← mul_div_assoc, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      C * x * (W ^ A * 2) ≤ C * (2 * y) * ((6 ^ A * L ^ A) * 2) := by gcongr
      _ = y * (L ^ A * (4 * C * 6 ^ A)) := by ring
      _ ≤ y * L ^ (A + 1) := by rw [pow_succ]; gcongr
  linarith only [hmain, (one_le_div (pow_pos hW A)).mpr hWy]

/-- Uniform midpoint estimates with arbitrary log savings imply a constant-one
bound for *every* integer prefix up to `Y`, including zero. Both the conductor
cutoff and the error are measured at `Y`, not at the prefix endpoint. -/
theorem maximal_of_half {q : ι → ℕ} {a : ι → ℕ → ℂ} {δ : ι → ℂ}
    (ha₀ : ∀ i, a i 0 = 0) (ha : ∀ i k, ‖a i k‖ ≤ Real.log k) (hδ : ∀ i, ‖δ i‖ ≤ 1)
    (hhalf : HalfBound q a δ) : ∀ A B : ℕ, ∀ᶠ Y : ℕ in atTop, ∀ i,
      (q i : ℝ) ≤ (1 + Real.log ((Y : ℝ) + 2)) ^ B → ∀ n ≤ Y,
      ‖(∑ k ∈ Ioc 0 n, a i k) - δ i * (n : ℂ)‖ ≤ (Y : ℝ) / (1 + Real.log ((Y : ℝ) + 2)) ^ A := by
  intro A B
  obtain ⟨C, hC, hh⟩ := hhalf (A + 1) (B + 1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hh
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp hcast
  filter_upwards [hcast.eventually_ge_atTop 3,
    (Real.tendsto_sqrt_atTop.comp hcast).eventually_ge_atTop (N : ℝ),
    hcast.eventually (eventually_weight_pow_le_sqrt (A + 1)),
    hlog.eventually_ge_atTop (2 * (6 : ℝ) ^ B),
    hlog.eventually_ge_atTop (2 * (4 * C * 6 ^ A))] with Y hY hNY hg hB hA
  let W := 1 + Real.log ((Y : ℝ) + 2)
  change (3 : ℝ) ≤ Y at hY
  change (N : ℝ) ≤ Real.sqrt Y at hNY
  change W ^ (A + 1) ≤ Real.sqrt Y at hg
  change 2 * (6 : ℝ) ^ B ≤ Real.log Y at hB
  change 2 * (4 * C * 6 ^ A) ≤ Real.log Y at hA
  have hW₁ : 1 ≤ W := le_add_of_nonneg_right (Real.log_nonneg (by linarith : 1 ≤ (Y : ℝ) + 2))
  have hW := zero_lt_one.trans_le hW₁
  intro i hq n hn
  change (q i : ℝ) ≤ W ^ B at hq
  change _ ≤ (Y : ℝ) / W ^ A
  by_cases hs : (n : ℝ) ≤ Real.sqrt Y
  · -- No conductor condition is needed below the square root.
    refine (prefix_trivial (ha i) (hδ i) hn).trans ?_
    apply (le_div_iff₀ (pow_pos hW A)).mpr
    calc
      (n : ℝ) * W * W ^ A = n * W ^ (A + 1) := by rw [pow_succ]; ring
      _ ≤ Real.sqrt Y * Real.sqrt Y := mul_le_mul hs hg (pow_nonneg hW.le _) (Real.sqrt_nonneg _)
      _ = Y := Real.mul_self_sqrt (Nat.cast_nonneg _)
  · -- These prefixes are past the uniform threshold, with comparable logarithms.
    have hs' := (not_le.mp hs).le
    have hnN : N ≤ n := Nat.cast_le.mp (hNY.trans hs')
    let x := SW16.perronHalf n
    let L := Real.log x
    have hnx : (n : ℝ) ≤ x := by dsimp [x, SW16.perronHalf]; linarith
    have hLY : Real.log Y / 2 ≤ L := by
      rw [← Real.log_sqrt (Nat.cast_nonneg Y)]
      exact Real.log_le_log (Real.sqrt_pos.mpr (by linarith only [hY])) (hs'.trans hnx)
    have hcmp : W ≤ 6 * L := (weight_le_three_log hY).trans (by linarith only [hLY])
    have hLB : (6 : ℝ) ^ B ≤ L := by linarith only [hB, hLY]
    have hL := (pow_pos (by norm_num : (0 : ℝ) < 6) B).trans_le hLB
    have hpow := pow_le_pow_left₀ hW.le hcmp B
    rw [mul_pow] at hpow
    have hcut : (q i : ℝ) ≤ L ^ (B + 1) := calc
      _ ≤ 6 ^ B * L ^ B := hq.trans hpow
      _ ≤ L * L ^ B := mul_le_mul_of_nonneg_right hLB (pow_nonneg hL.le B)
      _ = _ := by rw [pow_succ, mul_comm]
    have hm := hN n hnN i hcut
    have hWy : W ^ A ≤ (Y : ℝ) := ((pow_le_pow_right₀ hW₁ (Nat.le_succ A)).trans hg).trans
      (Real.sqrt_le_self_iff.mpr (Or.inr (by linarith only [hY])))
    have hxy : x ≤ 2 * (Y : ℝ) := by
      dsimp [x, SW16.perronHalf]
      linarith only [show (n : ℝ) ≤ Y from Nat.cast_le.mpr hn, hY]
    have herr := absorb_half_error A hC hxy hW hL hcmp (by linarith only [hA, hLY]) hWy
    exact (prefix_le_half (ha₀ i) (hδ i) n).trans ((add_le_add hm le_rfl).trans herr)

end SW12
end

-- Work12.SiegelWalfisz
section
/- # The Siegel–Walfisz prime number theorem in the small-conductor character form
All constants and onsets are uniform in conductors bounded by arbitrary fixed
powers of log and in all prefixes. The pole at one of the principal character
is treated through its entire continuation with the simple pole canceled.
-/
namespace SW12
open Complex Filter Finset SW16
open scoped Topology Classical
noncomputable section

/-- Residue of the *negative logarithmic derivative* of the original L-function. -/
def residue {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := if χ = 1 then 1 else 0
lemma norm_residue_le {q : ℕ} (χ : DirichletCharacter ℂ q) : ‖residue χ‖ ≤ 1 := by
  by_cases hχ : χ=1 <;> simp [residue,hχ]

/-- Exact matching of the regularized L-function to the generic Perron box. -/
lemma perronBox_of_rectangle {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {N A : ℕ} {c K : ℝ} (hp : 0 < Real.log (perronHalf N))
    (hR : let L := Real.log (perronHalf N)
          ∀ s ∈ perronRect (1-c/Real.sqrt L) (1+1/L) (L^(A:ℝ)),
            reg χ s ≠ 0 ∧ ‖logDeriv (reg χ) s‖ ≤ K * L) :
    PerronBox (perronTwist χ) (residue χ) (perronHalf N) c (A:ℝ) 1 K := by
  let L := Real.log (perronHalf N)
  refine ⟨fun s ↦ -logDeriv (reg χ) s, ?_, ?_, ?_⟩
  · intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.neg
    unfold logDeriv
    apply DifferentiableAt.div _ (differentiable_reg χ z) (hR z hz).1
    exact ((differentiable_reg χ).analyticAt z).deriv.differentiableAt
  · intro s hs; simpa only [norm_neg,Real.rpow_one] using (hR s hs).2
  · intro t _
    let s : ℂ := (perronAbscissa (perronHalf N) : ℝ) + t * I
    have hre : 1 < s.re := by
      simp only [s,add_re, ofReal_re, mul_I_re,ofReal_im, neg_zero, add_zero,perronAbscissa]
      linarith only [one_div_pos.mpr hp]
    have hn : s ≠ 1 := by intro hh; simp [hh] at hre
    have hL := χ.LFunction_ne_zero_of_one_le_re (s:=s) (.inr hn) hre.le
    rw [LSeries_perronTwist χ (show 1 < s.re from hre)]
    change -deriv χ.LFunction s / χ.LFunction s = -logDeriv (reg χ) s + residue χ / (s-1)
    rw [logDeriv_reg χ hn hL,logDeriv_apply,neg_div]
    split_ifs <;> simp_all [residue]

/-- Bundle conductors and their varying primitive-character types in one family. -/
structure CharFamily where
  q : ℕ
  nz : NeZero q
  χ : DirichletCharacter ℂ q
  primitive : χ.IsPrimitive

/-- Uniform Siegel–Walfisz at half-integer endpoints, in the generic character family. -/
theorem half_SW : HalfBound CharFamily.q (fun i ↦ perronTwist i.χ) (fun i ↦ residue i.χ) := by
  intro A B
  let E : ℕ := A+2
  obtain ⟨c,hc,_,K,hK,hW⟩ := window_of_local (C:=24000) (by norm_num) localLaw_24000 (rectangleEps_pos B)
  have hRect := hW.eventually_perronRect E B hc.le
  have hTr : (A:ℝ)+2 ≤ (E:ℝ) := by simp [E]
  have hHor : (A:ℝ)+1 ≤ (E:ℝ) := by dsimp [E]; push_cast; linarith
  have hP := perron_half_uniform hc hTr hHor
  let D := 240+10*K+7
  refine ⟨D, by positivity, ?_⟩
  have hlog := Real.tendsto_log_atTop.comp tendsto_perronHalf
  filter_upwards [hlog.eventually hRect,hP,hlog.eventually_gt_atTop 0] with N hR H hN i (hq : (i.q : ℝ) ≤ _)
  let := i.nz
  have ha := perronBox_of_rectangle (A:=E) i.χ hN (hR i.q i.χ i.primitive hq)
  have he := H (perronTwist i.χ) (residue i.χ) K (perronTwist_zero _) (norm_perronTwist_le _) hK.le ha
  rw [Real.rpow_natCast] at he
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (div_nonneg (show 0 ≤ perronHalf N by unfold perronHalf; positivity) (pow_nonneg hN.le _)))
  dsimp [D]; linarith only [norm_residue_le i.χ]

/-- All prefixes, all polylog conductors, all logarithm powers. The real threshold
is uniform in the varying character as well as the endpoint. -/
theorem smallPrefixes (A B : ℕ) : ∀ᶠ Y : ℕ in atTop,
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → (q : ℝ) ≤ (1 + Real.log ((Y:ℝ)+2))^B → ∀ n ≤ Y,
        ‖(∑ i ∈ Ioc 0 n, (ArithmeticFunction.vonMangoldt i : ℂ) * χ i) -
          (if χ = 1 then (n:ℂ) else 0)‖ ≤ (Y:ℝ)/(1+Real.log ((Y:ℝ)+2))^A := by
  have HH := maximal_of_half (q:=CharFamily.q) (a:=fun i ↦ perronTwist i.χ)
      (δ:=fun i ↦ residue i.χ) (fun i ↦ perronTwist_zero i.χ) (fun i ↦ norm_perronTwist_le i.χ)
      (fun i ↦ norm_residue_le i.χ) half_SW A B
  filter_upwards [HH] with Y h q inst χ hP hq n hn
  have hh := h ⟨q,inst,χ,hP⟩ hq n hn
  by_cases hp : χ=1 <;> simpa [perronTwist,residue,hp,mul_comm] using hh

end
end SW12
end
