import Submission.E97PairDefs

/-! # Generating paired factors with two exact radii

The parameter sum `s` is fixed at every scale. We solve for the product `p`
using the regular branch of the exact quadratic (`PairAlg.cleared`), then take
the larger of the two roots of `t² - s t + p`. No extraction or reindexing
of the common sequence of scales is needed.
-/

namespace E97
noncomputable section
open Filter Complex
open scoped Topology

/- Primary circle and normalized expansion -/

/-- Half of the purely imaginary Cayley parameter. -/
def pairD (Y : ℝ) : ℂ := Complex.I * (((1 - pairLam Y) / 2 : ℝ) : ℂ)

def pairGen (Y q : ℝ) : ℂ :=
  pairU Y * (1 + pairG Y * (q : ℂ) / (1 - pairD Y * (q : ℂ)))

@[simp] theorem curve_pairU_re (Y : ℝ) : (pairU Y).re = -1/2 := by
  norm_num [pairU, Complex.div_re, Complex.normSq_apply]
@[simp] theorem curve_pairU_im (Y : ℝ) : (pairU Y).im = Y := by
  norm_num [pairU, Complex.div_im, Complex.normSq_apply]
@[simp] theorem curve_pairG_re (Y : ℝ) : (pairG Y).re = - (Y / (pairM Y + 1/2)) := by
  simp only [pairG, pairN, Complex.I_mul_re, Complex.I_mul_im, Complex.add_im,
    Complex.one_im, Complex.ofReal_re, zero_add]
@[simp] theorem curve_pairG_im (Y : ℝ) : (pairG Y).im = 1 := by
  simp only [pairG, pairN, Complex.I_mul_re, Complex.I_mul_im, Complex.add_re,
    Complex.one_re, Complex.ofReal_im, neg_zero, add_zero]
@[simp] theorem curve_pairD_re (Y : ℝ) : (pairD Y).re = 0 := by simp [pairD]
@[simp] theorem curve_pairD_im (Y : ℝ) : (pairD Y).im = (1 - pairLam Y) / 2 := by simp [pairD]

theorem curve_pairU_ne_zero (Y : ℝ) : pairU Y ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  norm_num at this

theorem pairDen_ne_zero (Y q : ℝ) : 1 - pairD Y * (q : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [Complex.mul_re] at this

private theorem pair_cayley (Y : ℝ) :
    pairU Y * pairG Y = 2 * pairD Y * (pairU Y - 1) := by
  have h₁ : 0 < 2 * (Y^2 + 1/4) + 1 := by positivity
  have h₂ : 0 < (Y^2 + 1/4) + 1/2 := by positivity
  apply Complex.ext <;>
    norm_num [Complex.mul_re, Complex.mul_im, pairLam, pairM] <;>
    field_simp [ne_of_gt h₁, ne_of_gt h₂] <;> ring

/-- The primary generator is *exactly* on its circle, not just to order two. -/
theorem pairGen_native (Y q : ℝ) : ‖1 - pairGen Y q‖ = ‖1 - pairU Y‖ := by
  have h := pair_cayley Y
  have hn : 1 - pairGen Y q =
      (1 - pairU Y) * ((1 + pairD Y * (q : ℂ)) / (1 - pairD Y * (q : ℂ))) := by
    unfold pairGen
    have hd := pairDen_ne_zero Y q
    generalize hh : 1 - pairD Y * (q : ℂ) = D at hd ⊢
    field_simp [hd]
    subst D
    linear_combination -(q : ℂ) * h
  have hq : ‖1 + pairD Y * (q : ℂ)‖ = ‖1 - pairD Y * (q : ℂ)‖ := by
    rw [Complex.norm_def, Complex.norm_def]
    congr 1
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  rw [hn, norm_mul, norm_div, hq, div_self (norm_ne_zero_iff.mpr (pairDen_ne_zero Y q)), mul_one]

theorem pairGen_ne_zero (Y q : ℝ) : pairGen Y q ≠ 0 := by
  intro he
  have h := pairGen_native Y q
  rw [he, sub_zero, norm_one] at h
  have h' := Complex.sq_norm (1 - pairU Y)
  rw [← h] at h'
  norm_num [Complex.normSq_apply] at h'
  nlinarith [sq_nonneg Y]

private theorem pairGD (Y : ℝ) : pairG Y * pairD Y = pairK Y := by
  unfold pairG pairD pairK
  push_cast
  linear_combination (1-(pairLam Y:ℂ)) * pairN Y/2 * Complex.I_sq

/-- This explicit expression for the centered quotient has a nonsingular denominator
at scale zero; the input `t` need not be constant. -/
theorem pairGen_exp (Y : ℝ) {t : ℕ → ℝ} {x : ℝ} (ht : Tendsto t atTop (𝓝 x)) :
    Exp (fun n => pairGen Y (eps n * t n) / pairU Y)
      (fun n => pairG Y * (t n : ℂ)) (pairK Y * (x : ℂ)^2) := by
  have he : Tendsto eps atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0)
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hq : Tendsto (fun n => ((eps n * t n : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa using (he.mul ht).ofReal
  have hd : Tendsto (fun n => (1 : ℂ) - pairD Y * ↑(eps n * t n)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub (hq.const_mul (pairD Y))
  have hn := ((ht.ofReal.pow 2).const_mul (pairK Y)).div hd (by norm_num)
  simp only [div_one] at hn
  apply hn.congr
  intro n
  dsimp only [Pi.div_apply]
  have hne : (eps n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [eps]; positivity)
  rw [pairGen, mul_div_cancel_left₀ _ (curve_pairU_ne_zero Y), ← pairGD]
  push_cast
  have hdne := pairDen_ne_zero Y (eps n * t n)
  push_cast at hdne
  generalize hh : 1 - pairD Y * ((eps n : ℂ) * (t n : ℂ)) = D at hdne ⊢
  field_simp [hne, hdne]
  subst D
  ring

namespace PairAlg

/- Secondary equation in the product variable -/

/-- Bilinear dot product, used to expand squared complex norms. -/
def dot (z w : ℂ) : ℝ := z.re*w.re + z.im*w.im

def H (Y : ℝ) : ℂ := pairG Y - pairD Y

def V0 (Y : ℝ) : ℂ := pairU Y ^ 2 - 1
def V1 (Y : ℝ) : ℂ := pairU Y ^ 2 * H Y + pairD Y
def V2 (Y : ℝ) : ℂ := pairU Y ^ 2 * H Y ^ 2 - pairD Y ^ 2

/-- Before dividing by `normSq (u²)`, the radius changes by `C e²`. -/
def C (Y : ℝ) : ℝ := normSq (pairN Y) * (pairM Y + 1/2)
def target (Y e : ℝ) : ℝ := normSq (V0 Y) - C Y * e^2

@[simp] theorem pairN_re (Y : ℝ) : (pairN Y).re = 1 := by
  simp only [pairN, add_re, one_re, I_mul_re, ofReal_im, neg_zero, add_zero]
@[simp] theorem pairN_im (Y : ℝ) : (pairN Y).im = Y / (pairM Y + 1/2) := by
  simp only [pairN, add_im, one_im, I_mul_im, ofReal_re, zero_add]

theorem C_pos (Y : ℝ) : 0 < C Y := by
  apply mul_pos (normSq_pos.mpr ?_) (by unfold pairM; positivity)
  exact ne_of_apply_ne Complex.re (by simp)

theorem lam_pos (Y : ℝ) : 0 < pairLam Y := by unfold pairLam pairM; positivity

theorem V0_ne (Y : ℝ) : V0 Y ≠ 0 := by
  apply ne_of_apply_ne Complex.re
  norm_num [V0, pow_two, Complex.mul_re]
  nlinarith [sq_nonneg Y]

/- The three leading coefficient identities. These require no limits. -/
set_option maxHeartbeats 4000000 in
private theorem leading (Y : ℝ) :
    dot (V0 Y) (V1 Y) = normSq (V0 Y) * dot 1 (H Y) ∧
    normSq (V1 Y) - normSq (V0 Y)*normSq (H Y) = -C Y*(1-pairLam Y) ∧
    2*(dot (V0 Y) (V2 Y) - normSq (V0 Y)*dot 1 (H Y ^ 2)) = 2*pairLam Y*C Y := by
  have h₁ : 0 < 2 * (Y^2 + 1/4) + 1 := by positivity
  have h₂ : 0 < (Y^2 + 1/4) + 1/2 := by positivity
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [dot, V0, V1, V2, H, C, Complex.normSq_apply, pow_two, Complex.mul_re,
      Complex.mul_im, pairM, pairLam] <;>
    field_simp [ne_of_gt h₁, ne_of_gt h₂] <;> ring

/-- The first two terms of a complex quadratic in the scale. -/
def lin (a b : ℂ) (e s : ℝ) : ℂ := a + (e : ℂ) * (s : ℂ) * b
/-- A quadratic with real sum and product parameters. -/
def poly (a b c : ℂ) (e s p : ℝ) : ℂ := lin a b e s + (e : ℂ)^2 * (p : ℂ) * c

private theorem norm_lin (a b : ℂ) (e s : ℝ) :
    normSq (lin a b e s) = normSq a + 2*e*s*dot a b + e^2*s^2*normSq b := by
  simp [lin, dot, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

private theorem norm_poly (a b c : ℂ) (e s p : ℝ) :
    normSq (poly a b c e s p) = normSq (lin a b e s) +
      e^2 * (2*p*dot (lin a b e s) c + e^2*p^2*normSq c) := by
  simp [poly, dot, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two]
  ring

/-- The three *exact* real coefficients, ordered from quadratic to constant. -/
def coefA (Y e : ℝ) : ℝ := e^2 * (normSq (V2 Y) - target Y e * normSq (H Y ^ 2))
def coefB (Y s e : ℝ) : ℝ := 2*(dot (lin (V0 Y) (V1 Y) e s) (V2 Y) -
  target Y e * dot (lin 1 (H Y) e s) (H Y ^ 2))
def coefC (Y s e : ℝ) : ℝ := C Y * (normSq (lin 1 (H Y) e s) - (1-pairLam Y)*s^2)

@[simp] theorem coefA_zero (Y : ℝ) : coefA Y 0 = 0 := by simp [coefA]
@[simp] theorem coefB_zero (Y s : ℝ) : coefB Y s 0 = 2*pairLam Y*C Y := by
  simpa [coefB, lin, target] using (leading Y).2.2
@[simp] theorem coefC_zero (Y s : ℝ) : coefC Y s 0 = C Y * (1-(1-pairLam Y)*s^2) := by
  simp [coefC, lin]

/-- Vanishing of the quadratic is sufficient for the exact secondary squared-radius
equation. The identity itself still holds when the scale is zero. -/
theorem cleared (Y e s p : ℝ) :
    normSq (poly (V0 Y) (V1 Y) (V2 Y) e s p) - target Y e * normSq (poly 1 (H Y) (H Y ^ 2) e s p)
      = e^2 * (coefA Y e*p^2 + coefB Y s e*p + coefC Y s e) := by
  obtain ⟨hl, hs, _⟩ := leading Y
  have hlin : normSq (lin (V0 Y) (V1 Y) e s) - normSq (V0 Y)*normSq (lin 1 (H Y) e s) =
      -C Y*(1-pairLam Y)*e^2*s^2 := by
    rw [norm_lin, norm_lin, normSq_one]
    linear_combination (2*e*s)*hl + (e^2*s^2)*hs
  rw [norm_poly, norm_poly]
  unfold coefA coefB coefC target
  linear_combination hlin

/-- Recover the radius after clearing a complex numerator and denominator. -/
private theorem radius_of_cleared {f u A D : ℂ} {T : ℝ} (hf : f ≠ 0) (hu : u ≠ 0) (hD : D ≠ 0)
    (he : f*D = u*A) (hr : normSq (u*A-D) = T*normSq A) :
    normSq (1-1/f) = T/normSq u := by
  have hua : u*A ≠ 0 := he ▸ mul_ne_zero hf hD
  have ha : normSq A ≠ 0 := (normSq_pos.mpr (right_ne_zero_of_mul hua)).ne'
  have h : 1-1/f = (u*A-D)/(u*A) := by
    apply (eq_div_iff hua).mpr
    rw [← he]
    field_simp [hf]
  rw [h, normSq_div, normSq_mul, hr]
  field_simp [(normSq_pos.mpr hu).ne', ha]

private theorem factor (Y q : ℝ) :
    pairGen Y q * (1-pairD Y*(q : ℂ)) = pairU Y * (1+H Y * (q : ℂ)) := by
  simp only [pairGen, H]
  have hd := pairDen_ne_zero Y q
  generalize h : 1-pairD Y*(q : ℂ) = D at hd ⊢
  field_simp [hd]
  subst D
  ring

/-- For any two inputs, a root of the cleared quadratic gives the desired circle. -/
theorem radius_of_quadratic (Y e s p x y : ℝ) (hs : x+y = s) (hp : x*y = p)
    (hr : coefA Y e*p^2 + coefB Y s e*p + coefC Y s e = 0) :
    normSq (1 - 1 / (pairGen Y (e*x) * pairGen Y (e*y))) = target Y e / normSq (pairU Y ^ 2) := by
  let A := poly 1 (H Y) (H Y ^ 2) e s p
  let D := (1-pairD Y*((e*x : ℝ) : ℂ))*(1-pairD Y*((e*y : ℝ) : ℂ))
  have hD : D ≠ 0 := mul_ne_zero (pairDen_ne_zero _ _) (pairDen_ne_zero _ _)
  have he : (pairGen Y (e*x) * pairGen Y (e*y))*D = pairU Y^2*A := by
    calc
      _ = (pairGen Y (e*x)*(1-pairD Y*↑(e*x))) * (pairGen Y (e*y)*(1-pairD Y*↑(e*y))) := by
        dsimp [D]; ring
      _ = _ := by
        rw [factor, factor]
        dsimp only [A, poly, lin]
        rw [← hs, ← hp]
        push_cast
        ring
  have hV : pairU Y^2*A-D = poly (V0 Y) (V1 Y) (V2 Y) e s p := by
    dsimp [A, D, poly, lin, V0, V1, V2]
    rw [← hs, ← hp]
    push_cast
    ring
  have h := cleared Y e s p
  rw [hr, mul_zero, sub_eq_zero] at h
  apply radius_of_cleared (A := A) (D := D) (mul_ne_zero (pairGen_ne_zero _ _) (pairGen_ne_zero _ _))
    (pow_ne_zero 2 (curve_pairU_ne_zero _)) hD he
  rwa [hV]

/- Explicit regular root when the quadratic term tends to zero -/

/-- Unlike division by `2a`, this formula also gives the desired root at `a = 0`. -/
def stableRoot (a b c : ℝ) : ℝ := -2*c / (b + Real.sqrt (b^2-4*a*c))

theorem stableRoot_eq {a b c : ℝ} (hb : 0 < b) (hd : 0 ≤ b^2-4*a*c) :
    a*(stableRoot a b c)^2 + b*stableRoot a b c + c = 0 := by
  let r := Real.sqrt (b^2-4*a*c)
  have hr : r^2 = b^2-4*a*c := Real.sq_sqrt hd
  have hbr : b+r ≠ 0 := (add_pos_of_pos_of_nonneg hb (Real.sqrt_nonneg _)).ne'
  change a*(-2*c/(b+r))^2 + b*(-2*c/(b+r)) + c = 0
  generalize h : b+r = D at hbr ⊢
  field_simp [hbr]
  subst D
  linear_combination c * hr

@[simp] theorem stableRoot_zero (b c : ℝ) (hb : 0 < b) : stableRoot 0 b c = -c / b := by
  simp only [stableRoot, mul_zero, zero_mul, sub_zero, Real.sqrt_sq hb.le]
  have hb2 : b+b ≠ 0 := (add_pos hb hb).ne'
  field_simp [hb.ne', hb2]
  ring

theorem stableRoot_branch {a b c : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (ha0 : a 0 = 0) (hb0 : 0 < b 0) :
    ContinuousAt (fun e => stableRoot (a e) (b e) (c e)) 0 ∧
    (∀ᶠ e in 𝓝 0, a e*(stableRoot (a e) (b e) (c e))^2 +
      b e*stableRoot (a e) (b e) (c e) + c e = 0) := by
  have hdelta : Continuous (fun e => b e^2-4*a e*c e) := by fun_prop
  have hd0 : 0 < b 0^2 - 4*a 0*c 0 := by simpa [ha0] using sq_pos_of_pos hb0
  constructor
  · unfold stableRoot
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    exact (add_pos_of_pos_of_nonneg hb0 (Real.sqrt_nonneg _)).ne'
  · filter_upwards [hb.continuousAt.eventually_const_lt hb0,
      hdelta.continuousAt.eventually_const_lt hd0] with e he hd
    exact stableRoot_eq he hd.le

/- Continuous branches of the two real parameters -/

def prodBranch (Y s e : ℝ) : ℝ := stableRoot (coefA Y e) (coefB Y s e) (coefC Y s e)
def gap (Y s e : ℝ) : ℝ := (s/2)^2 - prodBranch Y s e
def leftParam (Y s e : ℝ) : ℝ := s/2 + Real.sqrt (gap Y s e)
def param (Y s e : ℝ) (b : Bool) : ℝ := if b then leftParam Y s e else s-leftParam Y s e

private theorem branch (Y s : ℝ) : ContinuousAt (prodBranch Y s) 0 ∧
    (∀ᶠ e in 𝓝 0, coefA Y e * (prodBranch Y s e)^2 + coefB Y s e * prodBranch Y s e +
      coefC Y s e = 0) := by
  have ha : Continuous (coefA Y) := by unfold coefA target; fun_prop
  have hb : Continuous (coefB Y s) := by unfold coefB dot lin target; fun_prop
  have hc : Continuous (coefC Y s) := by unfold coefC lin; fun_prop
  exact stableRoot_branch ha hb hc (coefA_zero _) (by rw [coefB_zero]; positivity [lam_pos Y, C_pos Y])

private theorem prod_zero (Y s : ℝ) :
    prodBranch Y s 0 = -(1-(1-pairLam Y)*s^2)/(2*pairLam Y) := by
  have hl := lam_pos Y
  have hc := C_pos Y
  rw [prodBranch, coefA_zero, coefB_zero, coefC_zero, stableRoot_zero _ _ (by positivity)]
  field_simp [hl.ne', hc.ne']

private theorem gap_zero (Y s : ℝ) : gap Y s 0 = (1-(1-3*pairLam Y/2)*s^2)/(2*pairLam Y) := by
  rw [gap, prod_zero]
  field_simp [(lam_pos Y).ne']
  ring

private theorem gap_zero_pos (Y s : ℝ) (hs : 0 < s ∧ s < 1) : 0 < gap Y s 0 := by
  have hsq : s^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hs.2) (show 0 < 1+s by linarith [hs.1])]
  rw [gap_zero]
  apply div_pos _ (mul_pos (by norm_num) (lam_pos Y))
  nlinarith [mul_nonneg (lam_pos Y).le (sq_nonneg s)]

private theorem gap_cont (Y s : ℝ) : ContinuousAt (gap Y s) 0 :=
  continuousAt_const.sub (branch Y s).1

private theorem param_cont (Y s : ℝ) (b : Bool) : ContinuousAt (fun e => param Y s e b) 0 := by
  have h : ContinuousAt (leftParam Y s) 0 := continuousAt_const.add (gap_cont Y s).sqrt
  cases b
  · exact continuousAt_const.sub h
  · exact h

@[simp] theorem param_zero (Y s : ℝ) (b : Bool) : param Y s 0 b = pairTLim Y s b := by
  simp [param, pairTLim, leftParam, pairX, gap_zero]

@[simp] theorem param_sum (Y s e : ℝ) : param Y s e true + param Y s e false = s := by simp [param]

private theorem param_prod {Y s e : ℝ} (h : 0 ≤ gap Y s e) :
    param Y s e true * param Y s e false = prodBranch Y s e := by
  simp only [param, Bool.false_eq_true, ↓reduceIte, leftParam]
  have hsq := Real.sq_sqrt h
  simp only [gap] at hsq ⊢
  linear_combination -hsq

/-- For all small `e`, not just along a specially selected sequence. -/
theorem secondary (Y s : ℝ) (hs : 0 < s ∧ s < 1) : ∀ᶠ e in 𝓝 0,
    normSq (1 - 1 / (pairGen Y (e*param Y s e true) * pairGen Y (e*param Y s e false))) =
      target Y e / normSq (pairU Y ^ 2) := by
  filter_upwards [(branch Y s).2, (gap_cont Y s).eventually_const_lt (gap_zero_pos Y s hs)] with e hr hg
  exact radius_of_quadratic Y e s _ _ _ (param_sum Y s e) (param_prod hg.le) hr

/-- The chosen limiting parameters solve the prescribed real quadratic form. -/
theorem limit_quad (Y s : ℝ) (hs : 0 < s ∧ s < 1) :
    pairLam Y * ((pairTLim Y s true)^2 + (pairTLim Y s false)^2) + pairMu Y*s^2 = 1 := by
  have hp := param_prod (gap_zero_pos Y s hs).le
  have ha := param_sum Y s 0
  simp only [param_zero, prod_zero] at hp ha
  rw [eq_div_iff (mul_ne_zero (by norm_num) (lam_pos Y).ne')] at hp
  unfold pairMu
  linear_combination pairLam Y*(pairTLim Y s true+pairTLim Y s false+s)*ha - hp

/-- The squared radius produced by clearing denominators is the native squared
radius at `w = u⁻²` minus the prescribed decrement of order `e²`. -/
theorem target_radius (Y e : ℝ) : target Y e / normSq (pairU Y^2) =
    ‖1 - pairW Y‖^2 - e^2 * ‖pairW Y‖^2 * ‖pairN Y‖^2 * (pairM Y + 1/2) := by
  have hu : pairU Y^2 ≠ 0 := pow_ne_zero 2 (curve_pairU_ne_zero Y)
  have hw : pairW Y = (pairU Y^2)⁻¹ := by rw [pairW, pow_two]
  have hv : 1-pairW Y = V0 Y / (pairU Y^2) := by
    rw [hw, V0]; generalize hh : pairU Y^2 = u at hu ⊢
    field_simp [hu]
  rw [Complex.sq_norm, hv, normSq_div, Complex.sq_norm, hw, normSq_inv, Complex.sq_norm]
  unfold target C
  ring

end PairAlg

private theorem scale_tendsto : Tendsto eps atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0)
  simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- Exact two-radius generation for finitely many prescribed pair sums. The first
radius and parameter sums hold at every index; the common positive secondary
radius holds on a single tail for all labels. -/
theorem exists_pairs {J : Type*} [Fintype J] (Y : ℝ) (hY : 1 < Y) (s : J → ℝ)
    (hs : ∀ j, 0 < s j ∧ s j < 1) :
    ∃ (F : ℕ → J → Bool → ℂ) (t : ℕ → J → Bool → ℝ),
      (∀ n j b, F n j b ≠ 0) ∧ (∀ n j, t n j true + t n j false = s j) ∧
      (∀ j b, Tendsto (fun n => t n j b) atTop (𝓝 (pairTLim Y (s j) b))) ∧
      (∀ j b, Exp (fun n => F n j b / pairU Y) (fun n => pairG Y * (t n j b : ℂ))
        (pairK Y * (pairTLim Y (s j) b : ℂ)^2)) ∧
      (∀ n j b, ‖1 - F n j b‖ = ‖1 - pairU Y‖) ∧
      (∀ᶠ n in atTop, ∃ R : ℝ, 0 < R ∧ ∀ j, ‖1 - 1 / (F n j true * F n j false)‖ = R) := by
  let t (n : ℕ) (j : J) (b : Bool) := PairAlg.param Y (s j) (eps n) b
  let F (n : ℕ) (j : J) (b : Bool) := pairGen Y (eps n * t n j b)
  have ht (j : J) (b : Bool) : Tendsto (fun n => t n j b) atTop (𝓝 (pairTLim Y (s j) b)) := by
    rw [← PairAlg.param_zero]
    exact (PairAlg.param_cont Y (s j) b).tendsto.comp scale_tendsto
  refine ⟨F, t, (fun n j b => pairGen_ne_zero _ _), (fun n j => PairAlg.param_sum _ _ _), ht,
    (fun j b => pairGen_exp Y (ht j b)), (fun n j b => pairGen_native _ _), ?_⟩
  have hsec : ∀ᶠ n in atTop, ∀ j, normSq (1-1/(F n j true*F n j false)) =
      PairAlg.target Y (eps n) / normSq (pairU Y^2) :=
    eventually_all.mpr fun j => scale_tendsto.eventually (PairAlg.secondary Y (s j) (hs j))
  have htar : Continuous (PairAlg.target Y) := by unfold PairAlg.target; fun_prop
  have hbase : 0 < PairAlg.target Y 0 := by simpa [PairAlg.target] using normSq_pos.mpr (PairAlg.V0_ne Y)
  have hu : pairU Y ≠ 0 := ne_of_apply_ne Complex.im (by simpa only [curve_pairU_im, zero_im] using
    (show Y ≠ 0 by linarith))
  filter_upwards [hsec, scale_tendsto.eventually (htar.continuousAt.eventually_const_lt hbase)] with n hn hpos
  refine ⟨Real.sqrt (PairAlg.target Y (eps n) / normSq (pairU Y^2)),
    Real.sqrt_pos.mpr (div_pos hpos (normSq_pos.mpr (pow_ne_zero 2 hu))), ?_⟩
  intro j
  rw [Complex.norm_def, hn]

end
end E97
