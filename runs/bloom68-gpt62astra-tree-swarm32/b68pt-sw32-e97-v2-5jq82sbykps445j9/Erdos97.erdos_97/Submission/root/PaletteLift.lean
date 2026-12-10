import Submission.PaletteSigns
import Submission.PaletteNorm
/-! Lifting exact rational evaluations and their sign margins to the true parameters. -/
open Complex Erdos97Palette
open scoped ComplexConjugate BigOperators
namespace Torus97

noncomputable def x8 (l : Fin 4) (j : Fin 8) : ℝ :=
  if j.val < 4 then xApprox l ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩ else
    -xApprox l ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩

private theorem cast_epsQ : (epsQ : ℝ) = eps := by norm_num [eps, epsQ]
private theorem cast_vsQ (k : Fin 4) : (vsQ k : ℝ) = vs k := by fin_cases k <;> norm_num [vsQ, vs]
private theorem cast_deltaQ (k : Fin 4) : (deltaQ k : ℝ) = delta k := by fin_cases k <;> norm_num [deltaQ, delta]
private theorem cast_Qfac (x v : ℚ) : (Qfac x v : ℝ) = fac eps x v := by
  simp only [Qfac, fac, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow,
    Rat.cast_one, Rat.cast_ofNat, cast_epsQ]

private theorem cay_parts (t : ℝ) : (cay t).re = (1-t^2)/(1+t^2) ∧
    (cay t).im = 2*t/(1+t^2) := by
  simp [cay, Complex.div_re, Complex.div_im, Complex.normSq_apply]
  constructor <;> ring

private theorem cast_Qnorm (x : ℚ) (k : Fin 3) :
    (Qnorm x k : ℝ) = Complex.normSq (cay (eps*x/2)-poleApprox k) := by
  have h := cay_parts (eps * (x : ℝ) / 2)
  simp only [Qnorm, Rat.cast_div, Rat.cast_pow, Rat.cast_sub, Rat.cast_ofNat, Rat.cast_mul,
    Rat.cast_one, Rat.cast_add, cast_epsQ, Rat.cast_intCast, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, poleApprox, h.1, h.2]; ring

theorem cast_Qtest (l : Fin 4) (x : ℚ) : (Qtest l x : ℝ) = test eps (delta l) x vs poleApprox := by
  simp only [test, Qtest, Rat.cast_add, Rat.cast_mul, Rat.cast_prod, cast_Qfac, cast_vsQ, cast_deltaQ, cast_Qnorm]

@[simp] theorem cast_x8Q (l : Fin 4) (j : Fin 8) : (x8Q l j : ℝ) = x8 l j := by
  unfold x8Q x8 xApproxQ xApprox; split <;> push_cast <;> rfl

@[simp] theorem cast_hQ : (hQ : ℝ) = 1 / 10^195 := by norm_num [hQ]

theorem poleApprox_bound (r : Fin 3) : ‖poleApprox r‖ ≤ 3 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm]
  fin_cases r <;> norm_num [Complex.normSq_apply, poleApprox, apre, apim]

private theorem test_close (a : Fin 3 → ℂ) (ha : ∀ k, ‖a k - poleApprox k‖ ≤ 1/10^245)
    (l : Fin 4) (x : ℝ) :
    |test eps (delta l) x vs a - test eps (delta l) x vs poleApprox| < 1/10^200 := by
  have h := normSq_prod_three_lip a poleApprox (cay (eps*x/2)) (1/10^245) (by norm_num)
    (by norm_num) (cay_norm _) poleApprox_bound ha
  have hδ : |delta l| ≤ 1000 := by fin_cases l <;> norm_num [delta]
  simpa only [test, add_sub_add_left_eq_sub, ← mul_sub, abs_mul] using
    lt_of_le_of_lt (mul_le_mul hδ h (abs_nonneg _) (by norm_num)) (by norm_num)

private theorem exists_root_bracket {F : ℝ → ℝ} (hc : Continuous F) (y H : ℝ) (hH : 0 ≤ H)
    (hs : F (y-H) * F (y+H) ≤ 0) : ∃ x : ℝ, F x = 0 ∧ |x-y| ≤ H := by
  have hab : y - H ≤ y + H := by linarith
  have hex : (0 : ℝ) ∈ F '' Set.Icc (y - H) (y + H) := by
    rcases (mul_nonpos_iff.mp hs) with h | h
    · exact intermediate_value_Icc' hab hc.continuousOn ⟨h.2, h.1⟩
    · exact intermediate_value_Icc hab hc.continuousOn h
  obtain ⟨x,hx,hfx⟩ := hex
  refine ⟨x,hfx,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith [hx.1,hx.2]

/-- The approximate orbit-break parameters have genuine roots in every small bracket. -/
theorem pal_roots (a : Fin 3 → ℂ) (ha : ∀ k, ‖a k - poleApprox k‖ ≤ 1/10^245) :
    ∃ x : Fin 4 → Fin 8 → ℝ, (∀ l j, test eps (delta l) (x l j) vs a = 0) ∧
      (∀ l j, |x l j - x8 l j| ≤ 1/10^195) := by
  classical
  have h (l : Fin 4) (j : Fin 8) :
      test eps (delta l) (x8 l j - 1/10^195) vs a * test eps (delta l) (x8 l j + 1/10^195) vs a ≤ 0 := by
    let m : ℚ := 1/10^200
    have hs := pal_brackets l j
    change (Qtest l (x8Q l j - hQ) < -m ∧ m < Qtest l (x8Q l j + hQ)) ∨
      (Qtest l (x8Q l j + hQ) < -m ∧ m < Qtest l (x8Q l j - hQ)) at hs
    have hp (y : ℚ) (hy : m < Qtest l y) : 0 ≤ test eps (delta l) y vs a := by
      have hy' : (m : ℝ) < (Qtest l y : ℝ) := by exact_mod_cast hy
      rw [cast_Qtest] at hy'
      have hm : (m : ℝ) = 1/10^200 := by norm_num [m]
      rw [hm] at hy'
      linarith [(abs_lt.mp (test_close a ha l y)).1]
    have hn (y : ℚ) (hy : Qtest l y < -m) : test eps (delta l) y vs a ≤ 0 := by
      have hy' : (Qtest l y : ℝ) < -(m : ℝ) := by exact_mod_cast hy
      rw [cast_Qtest] at hy'
      have hm : (m : ℝ) = 1/10^200 := by norm_num [m]
      rw [hm] at hy'
      linarith [(abs_lt.mp (test_close a ha l y)).2]
    rcases hs with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · simpa only [Rat.cast_sub, Rat.cast_add, cast_hQ, cast_x8Q] using
        (mul_nonpos_of_nonpos_of_nonneg (hn _ h1) (hp _ h2))
    · simpa only [Rat.cast_sub, Rat.cast_add, cast_hQ, cast_x8Q] using
        (mul_nonpos_of_nonneg_of_nonpos (hp _ h2) (hn _ h1))
  choose x hx hy using fun l j ↦ exists_root_bracket
    (test_continuous_x eps (delta l) vs a) (x8 l j) _ (by positivity) (h l j)
  exact ⟨x,hx,hy⟩

theorem pal_inj {l : Fin 4} {x : Fin 8 → ℝ} (hx : ∀ j, |x j - x8 l j| ≤ 1/10^195) :
    Function.Injective (fun j ↦ cay (eps*x j/2)) := by
  intro j k h
  by_contra hne
  have hsepQ := pal_sep l j k hne
  have hsep : (2:ℝ) < 10 * |x8 l j - x8 l k| := by
    simpa only [Rat.cast_sub, Rat.cast_mul, Rat.cast_abs, Rat.cast_ofNat, cast_x8Q] using
      (show ((2:ℚ):ℝ) < ((10 * |x8Q l j-x8Q l k| : ℚ):ℝ) by exact_mod_cast hsepQ)
  have he := cay_inj h
  have epspos : 0 < eps := by norm_num [eps]
  have heq : x j = x k := by
    apply mul_left_cancel₀ epspos.ne'
    linarith
  have hbd : |x8 l j - x8 l k| ≤ (1/10^195 : ℝ) + 1/10^195 := by
    calc
      _ ≤ |x8 l j - x j| + |x j - x8 l k| := abs_sub_le _ _ _
      _ ≤ _ := add_le_add (by rw [abs_sub_comm]; exact hx j) (by rw [heq]; exact hx k)
  linarith
end Torus97
