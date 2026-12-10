import FormalConjecturesUtil

/-! # Small unit rotations with exact prescribed chords

`dir x h` has angular velocity `x` at zero.  `gain x y a b h` corrects the
relative direction of two sites without altering that first-order motion.
-/

namespace Spin

open Filter
open scoped Topology

noncomputable section

/-- Stereographic parametrization of the complex unit circle. -/
def cay (p : ℝ) : ℂ := (1 + (p : ℂ) * Complex.I) / (1 - (p : ℂ) * Complex.I)

@[simp] theorem cay_zero : cay 0 = 1 := by simp [cay]

private theorem denom_ne (p : ℝ) : (1 - (p : ℂ) * Complex.I) ≠ 0 := by
  intro he
  simpa [Complex.mul_re] using congrArg Complex.re he

@[simp] theorem norm_cay (p : ℝ) : ‖cay p‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, cay, Complex.normSq_div]
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, div_self (by nlinarith only [sq_nonneg p] : 1 + p * p ≠ 0)]

/-- Unsigned base direction. -/
def dir (x h : ℝ) : ℂ := cay (h * x / 2)

@[simp] theorem dir_zero (x : ℝ) : dir x 0 = 1 := by simp [dir]
@[simp] theorem norm_dir (x h : ℝ) : ‖dir x h‖ = 1 := norm_cay _

private theorem deriv_cay_comp {p : ℝ → ℝ} {v : ℝ} (hp : HasDerivAt p v 0) (hp0 : p 0 = 0) :
    HasDerivAt (fun h => cay (p h)) (2 * (v : ℂ) * Complex.I) 0 := by
  have H := hp.ofReal_comp.mul_const Complex.I
  apply ((H.const_add 1).fun_div (H.const_sub 1) (denom_ne _)).congr_deriv
  simp [hp0]; ring

theorem hasDerivAt_dir (x : ℝ) : HasDerivAt (dir x) ((x : ℂ) * Complex.I) 0 := by
  apply (deriv_cay_comp ((hasDerivAt_mul_const (x := (0 : ℝ)) x).div_const 2) (by simp)).congr_deriv
  push_cast; ring

private def factor (d a b h : ℝ) : ℝ :=
  Real.sqrt ((1 + h ^ 2 * d ^ 2 / 16) / (4 - h ^ 4 * (a-b) ^ 2))

private theorem factor_zero (d a b : ℝ) : factor d a b 0 = 1 / 2 := by
  norm_num [factor, Real.sqrt_div]

private def arg (d a b h : ℝ) : ℝ := h * d * factor d a b h

@[simp] private theorem arg_zero (d a b : ℝ) : arg d a b 0 = 0 := by simp [arg]

private theorem deriv_arg (d a b : ℝ) : HasDerivAt (arg d a b) (d / 2) 0 := by
  have H : DifferentiableAt ℝ (factor d a b) 0 := by unfold factor; fun_prop (disch := norm_num)
  apply ((hasDerivAt_mul_const (x := (0 : ℝ)) d).fun_mul H.hasDerivAt).congr_deriv
  rw [factor_zero]; ring

/-- Phase correcting one edge; the source is positive and the target negative. -/
def gain (x y a b h : ℝ) : ℂ := dir x h * cay (arg (y-x) a b h) / dir y h

@[simp] theorem gain_zero (x y a b : ℝ) : gain x y a b 0 = 1 := by simp [gain]
@[simp] theorem norm_gain (x y a b h : ℝ) : ‖gain x y a b h‖ = 1 := by simp [gain]

theorem hasDerivAt_gain (x y a b : ℝ) : HasDerivAt (gain x y a b) 0 0 := by
  have H := deriv_cay_comp (deriv_arg (y-x) a b) (arg_zero ..)
  apply (((hasDerivAt_dir x).fun_mul H).fun_div (hasDerivAt_dir y) (by simp)).congr_deriv
  simp; ring


private theorem chord_identity (r q p : ℝ)
    (he : (r+q)^2 + (q-r)^2 * p^2 = 4 * (1+p^2)) :
    ‖(r : ℂ) + (q : ℂ) * cay p‖ = 2 := by
  have hfrac : (r : ℂ) + (q : ℂ) * cay p =
      (((r+q : ℝ) : ℂ) + (((q-r)*p : ℝ) : ℂ)*Complex.I) / (1-(p : ℂ)*Complex.I) := by
    unfold cay
    push_cast
    field_simp [denom_ne]; ring
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).mp
  rw [hfrac, Complex.sq_norm, Complex.normSq_div]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, zero_sub,
    sub_zero, add_zero, Complex.add_im, Complex.mul_im, zero_add, Complex.sub_re,
    Complex.one_re, Complex.sub_im, Complex.one_im, neg_mul_neg]
  apply (div_eq_iff (by nlinarith only [sq_nonneg p])).mpr
  nlinarith only [he]

private theorem corrected_chord (d a b h : ℝ) (hab : 4*(a+b)=d^2)
    (hden : 0 < 4-h^4*(a-b)^2) :
    ‖((1+h^2*a : ℝ) : ℂ) + ((1+h^2*b : ℝ) : ℂ)*cay (arg d a b h)‖ = 2 := by
  have hs : (factor d a b h)^2 = (1+h^2*d^2/16)/(4-h^4*(a-b)^2) :=
    Real.sq_sqrt (div_nonneg (by positivity) hden.le)
  have hk : (arg d a b h)^2 * (4-h^4*(a-b)^2) = h^2*d^2*(1+h^2*d^2/16) := by
    unfold arg
    linear_combination h^2*d^2*((eq_div_iff hden.ne').mp hs)
  apply chord_identity
  calc
    _ = (2+h^2*(a+b))^2 + h^4*(a-b)^2*(arg d a b h)^2 := by ring
    _ = _ := by rw [show a+b = d^2/4 by linarith only [hab]]; nlinarith only [hk]

/-- Near zero the corrected edge has length exactly two, including when the
signed slope difference is negative or zero. -/
theorem eventually_chord (x y a b : ℝ) (hab : 4*(a+b)=(y-x)^2) :
    ∀ᶠ h : ℝ in 𝓝 0, ‖((1+h^2*a : ℝ) : ℂ)*dir x h -
      gain x y a b h * (-(((1+h^2*b : ℝ) : ℂ)*dir y h))‖ = 2 := by
  have hd : ContinuousAt (fun h : ℝ => 4-h^4*(a-b)^2) 0 := by fun_prop
  filter_upwards [continuousAt_const.eventually_lt hd (show (0:ℝ) < 4-0^4*(a-b)^2 by norm_num)] with h hh
  have hy : dir y h ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have he : ((1+h^2*a : ℝ) : ℂ)*dir x h - gain x y a b h * (-(((1+h^2*b : ℝ) : ℂ)*dir y h)) =
      dir x h * (((1+h^2*a : ℝ) : ℂ) + ((1+h^2*b : ℝ) : ℂ) * cay (arg (y-x) a b h)) := by
    unfold gain
    field_simp [hy]; ring
  rw [he, norm_mul, norm_dir, one_mul, corrected_chord _ _ _ _ hab hh]


/-- `true` denotes the positive cap. -/
def pole (c : Bool) : ℂ := if c then 1 else -1

@[simp] theorem norm_pole (c : Bool) : ‖pole c‖ = 1 := by cases c <;> simp [pole]

/-- Signed site on a cap. -/
def base (c : Bool) (x f h : ℝ) : ℂ := pole c * ((1+h^2*f : ℝ) : ℂ) * dir x h

theorem base_true (x f h : ℝ) : base true x f h = ((1+h^2*f : ℝ) : ℂ) * dir x h := by
  rw [base, show pole true = 1 by rfl, one_mul]

theorem base_false (x f h : ℝ) : base false x f h = -(((1+h^2*f : ℝ) : ℂ) * dir x h) := by
  rw [base, show pole false = -1 by rfl, neg_one_mul, neg_mul]

@[simp] theorem base_zero (c : Bool) (x f : ℝ) : base c x f 0 = pole c := by simp [base]

theorem norm_base_sq (c : Bool) (x f h : ℝ) : ‖base c x f h‖^2 = (1+h^2*f)^2 := by
  simp only [base, norm_mul, norm_pole, norm_dir, one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem hasDerivAt_base (c : Bool) (x f : ℝ) :
    HasDerivAt (base c x f) (pole c * ((x : ℂ)*Complex.I)) 0 := by
  have hr : HasDerivAt (fun h : ℝ => ((1+h^2*f : ℝ) : ℂ)) 0 0 := by
    simpa using ((((hasDerivAt_id' (0:ℝ)).fun_pow 2).mul_const f).const_add 1).ofReal_comp
  apply ((hr.const_mul (pole c)).fun_mul (hasDerivAt_dir x)).congr_deriv
  simp

variable {E : Type*} [Fintype E]

/-- Rotation of the entire copy indexed by the indicated bit vector. -/
def phase (u : E → ℂ) (b : E → Bool) : ℂ := ∏ e, if b e then u e else 1

@[simp] theorem phase_one (b : E → Bool) : phase (fun _ => 1) b = 1 := by simp [phase]

theorem norm_phase {u : E → ℂ} (hu : ∀ e, ‖u e‖ = 1) (b : E → Bool) : ‖phase u b‖ = 1 := by
  simp [phase, norm_prod, apply_ite, hu]

theorem hasDerivAt_phase {u : E → ℝ → ℂ} (hu : ∀ e, HasDerivAt (u e) 0 0) (b : E → Bool) :
    HasDerivAt (fun h => phase (fun e => u e h) b) 0 0 := by
  classical
  have H (i : E) (_ : i ∈ Finset.univ) :
      HasDerivAt (fun h : ℝ => if b i then u i h else 1) 0 0 := by
    cases b i <;> simp only [Bool.false_eq_true, if_false, if_true]
    · exact hasDerivAt_const ..
    · exact hu i
  simpa only [phase, smul_zero, Finset.sum_const_zero] using HasDerivAt.fun_finsetProd H

/-- For paths with the same limiting site, strict separation can be checked
using just their derivatives and the exact squared moduli. -/
theorem eventually_radial_same {p q : ℝ → ℂ} {v w : ℂ} {a b : ℝ}
    (hp : HasDerivAt p v 0) (hq : HasDerivAt q w 0) (hpq : p 0 = q 0)
    (hnp : ∀ h, ‖p h‖^2 = (1+h^2*a)^2) (hnq : ∀ h, ‖q h‖^2 = (1+h^2*b)^2)
    (hsep : 2*(b-a) < ‖v-w‖^2) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ‖q h‖^2 < ‖p h‖^2 + ‖p h - q h‖^2 := by
  have hd : Tendsto (fun h : ℝ => ‖p h-q h‖^2 / h^2) (𝓝[>] 0) (𝓝 (‖v-w‖^2)) := by
    simpa [hpq, norm_smul, mul_pow, Real.norm_eq_abs, div_eq_inv_mul] using
      (hp.fun_sub hq).tendsto_slope_zero_right.norm.pow 2
  have hc : ContinuousAt (fun h : ℝ => 2*(b-a)+h^2*(b^2-a^2)) 0 := by fun_prop
  have H := (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt hd (by simpa using hsep)
  filter_upwards [H, self_mem_nhdsWithin] with h hlt hpos
  have hh : 0 < h := hpos
  have HH := (lt_div_iff₀ (sq_pos_of_pos hh)).mp hlt
  rw [hnp, hnq]
  nlinarith only [HH]


private theorem velocity_dist (c : Bool) (x y : ℝ) :
    ‖pole c * ((x : ℂ)*Complex.I) - pole c * ((y : ℂ)*Complex.I)‖^2 = (x-y)^2 := by
  rw [← mul_sub, ← sub_mul, ← Complex.ofReal_sub]
  simp only [norm_mul, norm_pole, one_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem pole_injective : Function.Injective pole := by
  intro a b he
  cases a <;> cases b <;> norm_num [pole] at *

private theorem eventually_radial_opp {p q : ℝ → ℂ} {c d : Bool} (hp : ContinuousAt p 0)
    (hq : ContinuousAt q 0) (hp0 : p 0 = pole c) (hq0 : q 0 = pole d) (hcd : c ≠ d) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ‖q h‖^2 < ‖p h‖^2 + ‖p h - q h‖^2 := by
  apply Eventually.filter_mono nhdsWithin_le_nhds
  apply (hq.norm.pow 2).eventually_lt ((hp.norm.pow 2).add ((hp.sub hq).norm.pow 2))
  change ‖q 0‖^2 < ‖p 0‖^2 + ‖p 0 - q 0‖^2
  rw [hp0, hq0, norm_pole, norm_pole]
  exact lt_add_of_pos_right _ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (pole_injective.ne hcd))))

variable {I : Type*} [Finite I]

/-- The strict squared-distance support inequality holds between every pair
of *different labels*, uniformly in all selected products of flat unit phases. -/
theorem eventually_support (c : I → Bool) (x f : I → ℝ)
    (hsep : ∀ i j, i ≠ j → c i = c j → 2*|f i-f j| < (x i-x j)^2)
    (u : E → ℝ → ℂ) (hu0 : ∀ e, u e 0 = 1) (hun : ∀ e h, ‖u e h‖ = 1)
    (hud : ∀ e, HasDerivAt (u e) 0 0) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      let Z := fun i bi => phase (fun e => u e h) bi * base (c i) (x i) (f i) h
      ∀ i j bi bj, i ≠ j → ‖Z j bj‖^2 < ‖Z i bi‖^2 + ‖Z i bi - Z j bj‖^2 := by
  classical
  let z (i : I) (b : E → Bool) (h : ℝ) := phase (fun e => u e h) b * base (c i) (x i) (f i) h
  have z0 (i b) : z i b 0 = pole (c i) := by simp [z, hu0]
  have zn (i b h) : ‖z i b h‖^2 = (1+h^2*f i)^2 := by
    simp only [z, norm_mul, norm_phase (fun e => hun e h), one_mul, norm_base_sq]
  have zd (i b) : HasDerivAt (z i b) (pole (c i) * ((x i : ℂ)*Complex.I)) 0 := by
    apply ((hasDerivAt_phase hud b).fun_mul (hasDerivAt_base (c i) (x i) (f i))).congr_deriv
    simp [hu0]
  change ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i j bi bj, i ≠ j →
    ‖z j bj h‖^2 < ‖z i bi h‖^2 + ‖z i bi h - z j bj h‖^2
  simp only [eventually_all]
  intro i j bi bj hij
  by_cases hc : c i = c j
  · have H := eventually_radial_same (zd i bi) (zd j bj) (by rw [z0,z0,hc]) (zn i bi) (zn j bj) (by
      rw [← hc, velocity_dist]
      have hab : f j - f i ≤ |f i - f j| := by rw [abs_sub_comm]; exact le_abs_self _
      linarith only [hsep i j hij hc, hab])
    exact H
  · exact eventually_radial_opp (zd i bi).continuousAt (zd j bj).continuousAt (z0 i bi) (z0 j bj) hc

/-- Simultaneous length-two realization with radially exposed Boolean-box clones.
Different labels give different positions; coincident clones of the same label
are permitted, and radial exposure is asserted precisely for unequal positions. -/
theorem exists_box (c : I → Bool) (x f : I → ℝ) (s t : E → I)
    (hs : ∀ e, c (s e) = true) (ht : ∀ e, c (t e) = false)
    (he : ∀ e, 4*(f (s e)+f (t e))=(x (t e)-x (s e))^2)
    (hsep : ∀ i j, i ≠ j → c i = c j → 2*|f i-f j| < (x i-x j)^2) :
    ∃ (h : ℝ) (u : E → ℂ), 0 < h ∧ (∀ e, ‖u e‖ = 1) ∧
      (∀ e, ‖base (c (s e)) (x (s e)) (f (s e)) h - u e * base (c (t e)) (x (t e)) (f (t e)) h‖ = 2) ∧
      (let Z := fun i b => phase u b * base (c i) (x i) (f i) h
       (∀ i j bi bj, i ≠ j → Z i bi ≠ Z j bj) ∧
       (∀ i j bi bj, Z i bi ≠ Z j bj → ‖Z j bj‖^2 < ‖Z i bi‖^2 + ‖Z i bi - Z j bj‖^2)) := by
  classical
  let u (e : E) := gain (x (s e)) (x (t e)) (f (s e)) (f (t e))
  have hedge : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ e,
      ‖base (c (s e)) (x (s e)) (f (s e)) h - u e h * base (c (t e)) (x (t e)) (f (t e)) h‖ = 2 := by
    apply eventually_all.mpr
    intro e
    simpa only [hs, ht, base_true, base_false, u] using
      (eventually_chord _ _ _ _ (he e)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  obtain ⟨h, hh, heg, hsup⟩ := (hpos.and
    (hedge.and (eventually_support c x f hsep u (fun _ => gain_zero ..) (fun _ _ => norm_gain ..)
      (fun _ => hasDerivAt_gain ..)))).exists
  let Z (i : I) (b : E → Bool) := phase (fun e => u e h) b * base (c i) (x i) (f i) h
  change ∀ i j bi bj, i ≠ j → ‖Z j bj‖^2 < ‖Z i bi‖^2 + ‖Z i bi - Z j bj‖^2 at hsup
  refine ⟨h, fun e => u e h, hh, fun _ => norm_gain .., heg, ?_, ?_⟩
  · intro i j bi bj hij hz
    change Z i bi = Z j bj at hz
    simpa [hz] using hsup i j bi bj hij
  · intro i j bi bj hn
    by_cases hij : i = j
    · subst j
      change Z i bi ≠ Z i bj at hn
      change ‖Z i bj‖^2 < ‖Z i bi‖^2 + ‖Z i bi - Z i bj‖^2
      have hnrm (b : E → Bool) : ‖Z i b‖ = ‖base (c i) (x i) (f i) h‖ := by
        dsimp only [Z]; rw [norm_mul, norm_phase (fun _ => norm_gain ..), one_mul]
      rw [hnrm, hnrm]
      exact lt_add_of_pos_right _ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)))
    · exact hsup i j bi bj hij

end
end Spin
