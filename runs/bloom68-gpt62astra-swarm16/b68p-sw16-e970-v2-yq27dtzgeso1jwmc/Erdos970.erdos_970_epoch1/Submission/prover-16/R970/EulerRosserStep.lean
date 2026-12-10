import Submission.R970.LossRosser

/-!
# Scaling a Rosser step on an Euler interval

All integrals are real Lebesgue integrals. With remaining threshold `T > 0` and
previous maximum `U > 0`, `u ↦ T / u - 1` maps `(0,U]` bijectively onto
`[T/U-1,∞)`. Its absolute Jacobian is `T / u^2`. In particular the
substitution never requires differentiability at `0`.

`integral_B_succ_pullback` and `integral_extend_L_pullback` are the two
scaled recursions. Their comparison forms allow integration over a measurable
subset of `(0,U]`. `integral_eulerAtom` normalizes the single-bin Euler law.
-/

namespace Erdos970.LossRosser

open Set MeasureTheory Function

noncomputable section

variable {T U : ℝ}

private theorem image_div_sub_one_Ioc (hU : 0 < U) (hT : 0 < T) :
    (fun u : ℝ => T / u - 1) '' Ioc 0 U = Ici (T / U - 1) := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact sub_le_sub_right (div_le_div_of_nonneg_left hT.le hu.1 hu.2) 1
  · intro hv
    change T / U - 1 ≤ v at hv
    have hv' : T / U ≤ v + 1 := by linarith
    have hvpos := (div_pos hT hU).trans_le hv'
    refine ⟨T / (v + 1), ⟨div_pos hT hvpos, (div_le_iff₀ hvpos).2 ?_⟩, ?_⟩
    · simpa only [mul_comm U] using (div_le_iff₀ hU).1 hv'
    · dsimp
      field_simp [hT.ne', hvpos.ne']
      ring

private theorem injective_div_sub_one (hT : 0 < T) :
    Injective (fun u : ℝ => T / u - 1) := by
  intro x y h
  simpa [div_eq_mul_inv, hT.ne'] using h

private theorem hasDerivAt_const_div (T u : ℝ) (hu : u ≠ 0) :
    HasDerivAt (fun x : ℝ => T / x) (-(T / u ^ 2)) u := by
  simpa [neg_div] using (hasDerivAt_const u T).fun_div (hasDerivAt_id u) hu

private theorem hasDerivWithinAt_div_sub_one_Ioc (T U : ℝ) :
    ∀ u ∈ Ioc 0 U, HasDerivWithinAt (fun x => T / x - 1) (-(T / u ^ 2)) (Ioc 0 U) u :=
  fun u hu => ((hasDerivAt_const_div T u hu.1.ne').sub_const 1).hasDerivWithinAt

private theorem div_sub_one_integrand (hT : 0 < T) (f : ℝ → ℝ) :
    (fun u : ℝ => |-(T / u ^ 2)| • (f (T / u - 1) / T)) =
      fun u => f (T / u - 1) / u ^ 2 := by
  funext u
  rw [abs_neg, abs_of_nonneg (div_nonneg hT.le (sq_nonneg u)), smul_eq_mul,
    div_mul_div_comm, mul_comm (u ^ 2) T, mul_div_mul_left _ _ hT.ne']

/-- Reciprocal substitution on a half-open interval, in its unnormalized tail form.
For a non-integrable integrand this uses the Bochner integral's zero convention;
`integrableOn_div_sub_one_Ioc` transfers actual integrability. -/
theorem integral_div_sub_one_Ioc (hU : 0 < U) (hT : 0 < T) (f : ℝ → ℝ) :
    (∫ u in Ioc 0 U, f (T / u - 1) / u ^ 2) = (∫ v in Ici (T / U - 1), f v) / T := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
    (hasDerivWithinAt_div_sub_one_Ioc T U) (injective_div_sub_one hT).injOn (fun v => f v / T)
  rw [image_div_sub_one_Ioc hU hT, div_sub_one_integrand hT, integral_div] at h
  exact h.symm

/-- The pullback is integrable as soon as the kernel is integrable on the image ray. -/
theorem integrableOn_div_sub_one_Ioc (hU : 0 < U) (hT : 0 < T) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ici (T / U - 1))) :
    IntegrableOn (fun u => f (T / u - 1) / u ^ 2) (Ioc 0 U) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc
    (hasDerivWithinAt_div_sub_one_Ioc T U) (injective_div_sub_one hT).injOn (fun v => f v / T)
  rw [image_div_sub_one_Ioc hU hT, div_sub_one_integrand hT] at h
  exact h.mp (hf.div_const T)

/-- Finite upper support of a kernel becomes a positive lower cutoff on the Euler scale:
for `T > 0`, the weighted integrand vanishes throughout `(0,T/(hi+1))`. -/
theorem KernelOn.div_sub_one_eq_zero {lo hi u : ℝ} {f : ℝ → ℝ}
    (hf : KernelOn lo hi f) (hhi : 0 < hi + 1) (hu : 0 < u) (hcut : u < T / (hi + 1)) :
    f (T / u - 1) / u ^ 2 = 0 := by
  have hlt : hi + 1 < T / u := (lt_div_iff₀ hu).2 <| by
    simpa only [mul_comm u] using (lt_div_iff₀ hhi).1 hcut
  have hout : T / u - 1 ∉ Icc lo hi := fun h => by linarith [h.2]
  rw [support_subset_iff'.1 hf.supp _ hout, zero_div]

/-- Weak homogeneity for the normalized tail operator, whenever its cutoff is active. -/
theorem integral_pullback_eq_step (a : ℝ) (f : ℝ → ℝ) (hU : 0 < U) (hT : 0 < T)
    (ha : a ≤ T / U) :
    (∫ u in Ioc 0 U, f (T / u - 1) / u ^ 2) = step a f (T / U) / U := by
  rw [integral_div_sub_one_Ioc hU hT, step, if_pos ha, shiftedTail, div_div,
    div_mul_cancel₀ _ hU.ne']

/-- Integrability for the intermediate Rosser kernel, including at all successor depths. -/
theorem integrableOn_B_pullback (n : ℕ) (hU : 0 < U) (hT : 0 < T) :
    IntegrableOn (fun u => B n (T / u - 1) / u ^ 2) (Ioc 0 U) :=
  integrableOn_div_sub_one_Ioc hU hT (B_kernel n).integrable.integrableOn

/-- Integrability for the old loss extended by ones on `[0,2)`. -/
theorem integrableOn_extend_L_pullback (n : ℕ) (hU : 0 < U) (hT : 0 < T) :
    IntegrableOn (fun u => extend (L n) (T / u - 1) / u ^ 2) (Ioc 0 U) :=
  integrableOn_div_sub_one_Ioc hU hT (extend_L_kernel n).integrable.integrableOn

/-- Outer recursion at remaining threshold `T` and previous maximum `U`. -/
theorem integral_B_succ_pullback (n : ℕ) (hU : 0 < U) (hT : 2 * U ≤ T) :
    (∫ u in Ioc 0 U, B (n + 1) (T / u - 1) / u ^ 2) = L (n + 1) (T / U) / U := by
  rw [L_succ]
  exact integral_pullback_eq_step 2 _ hU (by linarith) ((le_div_iff₀ hU).2 hT)

/-- Inner recursion at remaining threshold `T` and previous maximum `U`. -/
theorem integral_extend_L_pullback (n : ℕ) (hU : 0 < U) (hT : U ≤ T) :
    (∫ u in Ioc 0 U, extend (L n) (T / u - 1) / u ^ 2) = B (n + 1) (T / U) / U := by
  rw [B_succ]
  exact integral_pullback_eq_step 1 _ hU (hU.trans_le hT) ((one_le_div hU).2 hT)

private theorem integral_le_of_domination {f g : ℝ → ℝ} {s t : Set ℝ} (hs : MeasurableSet s)
    (hst : s ⊆ t) (hg : IntegrableOn g s) (hf : IntegrableOn f t) (h₀ : 0 ≤ f)
    (hle : ∀ u ∈ s, g u ≤ f u) : (∫ u in s, g u) ≤ ∫ u in t, f u :=
  (setIntegral_mono_on hg (hf.mono_set hst) hs hle).trans
    (setIntegral_mono_set hf (Filter.Eventually.of_forall h₀)
      (Filter.Eventually.of_forall (fun _ hu => hst hu)))

/-- Comparison form of the outer recursion. `s` can be one Euler interval, a union
of eligible intervals, or the entire previous interval. -/
theorem integral_le_L_succ_of_le_B (n : ℕ) (hU : 0 < U) (hT : 2 * U ≤ T) {s : Set ℝ}
    (hs : MeasurableSet s) (hsU : s ⊆ Ioc 0 U) {g : ℝ → ℝ} (hg : IntegrableOn g s)
    (hle : ∀ u ∈ s, g u ≤ B (n + 1) (T / u - 1) / u ^ 2) :
    (∫ u in s, g u) ≤ L (n + 1) (T / U) / U := by
  rw [← integral_B_succ_pullback n hU hT]
  exact integral_le_of_domination hs hsU hg (integrableOn_B_pullback (n + 1) hU (by linarith))
    (fun u => div_nonneg ((B_kernel (n + 1)).nonneg _) (sq_nonneg u)) hle

/-- Comparison form of the inner recursion, including the boundary loss on `[0,2)`. -/
theorem integral_le_B_succ_of_le_extend_L (n : ℕ) (hU : 0 < U) (hT : U ≤ T) {s : Set ℝ}
    (hs : MeasurableSet s) (hsU : s ⊆ Ioc 0 U) {g : ℝ → ℝ} (hg : IntegrableOn g s)
    (hle : ∀ u ∈ s, g u ≤ extend (L n) (T / u - 1) / u ^ 2) :
    (∫ u in s, g u) ≤ B (n + 1) (T / U) / U := by
  rw [← integral_extend_L_pullback n hU hT]
  exact integral_le_of_domination hs hsU hg (integrableOn_extend_L_pullback n hU (hU.trans_le hT))
    (fun u => div_nonneg ((extend_L_kernel n).nonneg _) (sq_nonneg u)) hle

/-- The outer-step scale-free estimate becomes `2/T`, uniformly in the previous maximum. -/
theorem integral_B_succ_pullback_le_two_div (n : ℕ) (hU : 0 < U) (hT : 2 * U ≤ T) :
    (∫ u in Ioc 0 U, B (n + 1) (T / u - 1) / u ^ 2) ≤ 2 / T := by
  rw [integral_B_succ_pullback n hU hT]
  calc
    _ ≤ (2 / (T / U)) / U :=
      div_le_div_of_nonneg_right (L_le_two_div _ ((le_div_iff₀ hU).2 hT)) hU.le
    _ = _ := by rw [div_div, div_mul_cancel₀ _ hU.ne']

/-- A reciprocal-square density on a single interval away from zero is integrable. -/
theorem integrableOn_const_div_sq_Ioc (c : ℝ) {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u => c / u ^ 2) (Ioc a b) := by
  have hc : ContinuousOn (fun u : ℝ => c / u ^ 2) (Icc a b) :=
    continuousOn_const.div (continuous_id.pow 2).continuousOn
      (fun _ hx => pow_ne_zero _ (ha.trans_le hx.1).ne')
  exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- The primitive of `c/u²` is `-c/u` on a positive interval. -/
theorem integral_const_div_sq_Ioc (c : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ u in Ioc a b, c / u ^ 2) = c / a - c / b := by
  have hd : ∀ u ∈ uIcc a b, HasDerivAt (fun x : ℝ => (-c) / x) (c / u ^ 2) u := by
    rw [uIcc_of_le hab]
    intro u hu
    simpa [neg_div] using hasDerivAt_const_div (-c) u (ha.trans_le hu.1).ne'
  rw [← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 (integrableOn_const_div_sq_Ioc c ha))]
  ring

/-- The mass assigned to the Euler bin `(a, a/(1-1/p)]` is exactly one.
Neither primality nor integrality of `p` is needed. -/
theorem integral_eulerAtom {a b p : ℝ} (ha : 0 < a) (hp : 1 < p) (hb : b = a / (1 - 1 / p)) :
    (∫ u in Ioc a b, a * p / u ^ 2) = 1 := by
  subst b
  have hp₀ : 0 < p := by linarith
  have hd : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one hp₀).2 hp)
  have hab : a ≤ a / (1 - 1 / p) := (le_div_iff₀ hd).2 <| by
    nlinarith [mul_nonneg ha.le (by positivity : 0 ≤ 1 / p)]
  rw [integral_const_div_sq_Ioc _ ha hab]
  field_simp [ha.ne', hp₀.ne', hd.ne']
  ring

/-- Off the terminal prime, the Euler density with a `1/p` factor costs at most `1/u`
when `u` lies above the bin's lower endpoint. -/
theorem eulerAtom_weight_le_inv {a p u : ℝ} (hp : 0 < p) (hu : 0 < u) (hau : a ≤ u) :
    (1 / p) * (a * p / u ^ 2) ≤ 1 / u := by
  calc
    _ = a / u ^ 2 := by field_simp
    _ ≤ u / u ^ 2 := div_le_div_of_nonneg_right hau (sq_nonneg u)
    _ = _ := by field_simp

/-- At the terminal prime the additional `Z/a` factor gives exactly `Z/u²`. -/
theorem eulerAtom_terminal_weight {a p : ℝ} (ha : 0 < a) (hp : 0 < p) (Z u : ℝ) :
    (Z / a) * (1 / p) * (a * p / u ^ 2) = Z / u ^ 2 := by
  rw [← mul_div_assoc]
  congr 1
  field_simp

end

/- Axiom audit of the public interface. -/
#print axioms integral_div_sub_one_Ioc
#print axioms integrableOn_div_sub_one_Ioc
#print axioms KernelOn.div_sub_one_eq_zero
#print axioms integral_pullback_eq_step
#print axioms integrableOn_B_pullback
#print axioms integrableOn_extend_L_pullback
#print axioms integral_B_succ_pullback
#print axioms integral_extend_L_pullback
#print axioms integral_le_L_succ_of_le_B
#print axioms integral_le_B_succ_of_le_extend_L
#print axioms integral_B_succ_pullback_le_two_div
#print axioms integrableOn_const_div_sq_Ioc
#print axioms integral_const_div_sq_Ioc
#print axioms integral_eulerAtom
#print axioms eulerAtom_weight_le_inv
#print axioms eulerAtom_terminal_weight

end Erdos970.LossRosser
