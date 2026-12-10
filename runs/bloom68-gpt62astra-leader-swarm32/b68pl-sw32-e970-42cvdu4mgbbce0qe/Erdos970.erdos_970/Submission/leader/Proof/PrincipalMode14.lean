import Submission.Proof.MobiusMode14

/-! # Principal-character logarithmic Möbius modes

The denominator ζ has a pole at `s = 1`, so its positive derivatives need not
be small even though the reciprocal is regular. This implements the local
regularization and its finite-level missing Euler correction. Away from the
pole, a thin-strip value bound gives all derivative bounds by Cauchy.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.PrincipalMode14
open Complex DirichletCharacter Filter Metric MobiusMode14
open scoped Topology

private noncomputable abbrev invZetaReg : ℂ → ℂ :=
  (fun z => z-1) / LFunctionTrivChar₁ 1

private lemma regular_analytic : AnalyticAt ℂ invZetaReg 1 :=
  (analyticAt_id.sub analyticAt_const).div
    ((differentiable_LFunctionTrivChar₁ 1).analyticAt _) (LFunctionTrivChar₁_apply_one_ne_zero 1)

private lemma regular_eq {s : ℂ} (hs : 1 < s.re) : invZetaReg s = (riemannZeta s)⁻¹ := by
  have hne : s ≠ 1 := by rintro rfl; norm_num at hs
  simp only [invZetaReg, Pi.div_apply, LFunctionTrivChar₁, Function.update_of_ne hne,
    LFunctionTrivChar, LFunction_modOne_eq]
  field_simp [sub_ne_zero.mpr hne]

private lemma analytic_jets {f : ℂ → ℂ} {z₀ : ℂ} (ha : AnalyticAt ℂ f z₀) (k : ℕ) :
    AnalyticAt ℂ (iteratedDeriv k f) z₀ := by
  induction k with
  | zero => simpa using ha
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

private lemma bounded_jets {f : ℂ → ℂ} {c : ℂ} (ha : AnalyticAt ℂ f c) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ z in 𝓝 c, ∀ j ≤ k, ‖iteratedDeriv j f z‖ ≤ C := by
  induction k with
  | zero =>
    refine ⟨‖f c‖+1, by linarith [norm_nonneg (f c)], ?_⟩
    filter_upwards [ha.continuousAt.norm.tendsto.eventually_lt_const
      (lt_add_one ‖f c‖)] with z hz j hj
    simp only [nonpos_iff_eq_zero] at hj
    simpa [hj] using hz.le
  | succ k ih =>
    obtain ⟨C,hC,H⟩ := ih
    refine ⟨max C (‖iteratedDeriv (k+1) f c‖+1), le_max_of_le_left hC, ?_⟩
    filter_upwards [H,(analytic_jets ha (k+1)).continuousAt.norm.tendsto.eventually_lt_const
      (lt_add_one ‖iteratedDeriv (k+1) f c‖)] with z hz hz' j hj
    rcases Nat.lt_or_eq_of_le hj with hj|rfl
    · exact le_max_of_le_left (hz _ (by omega))
    · exact le_max_of_le_right hz'.le

/-- All derivatives of `ζ⁻¹` through order `k` are bounded uniformly on the
right half-plane part of a fixed neighborhood of 1. -/
theorem near_zeta (k : ℕ) : ∃ r > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ (s : ℂ), 1 < s.re → dist s 1 < r →
    ∀ j ≤ k, ‖iteratedDeriv j (fun z => (riemannZeta z)⁻¹) s‖ ≤ C := by
  obtain ⟨C,hC,H⟩ := bounded_jets regular_analytic k
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp H
  refine ⟨r,hr,C,hC,fun s hs hd j hj => ?_⟩
  have he : invZetaReg =ᶠ[𝓝 s] fun z => (riemannZeta z)⁻¹ :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds hs)
      (fun _ => regular_eq)
  rw [← he.iteratedDeriv_eq]
  exact hh hd j hj

/-- Missing Euler factor at the principal character. -/
noncomputable abbrev euler (q : ℕ) (s : ℂ) : ℂ := ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))

private lemma euler_analytic (q : ℕ) (s : ℂ) : AnalyticAt ℂ (euler q) s := by
  apply Differentiable.analyticAt
  intro z
  apply DifferentiableAt.fun_finsetProd
  intro p hp
  exact (differentiableAt_const 1).sub (differentiableAt_id.neg.const_cpow
    (.inl (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)))

private lemma euler_nonzero (q : ℕ) [NeZero q] {s : ℂ} (hs : 1 < s.re) : euler q s ≠ 0 := by
  have h := (1 : DirichletCharacter ℂ q).LSeries_ne_zero_of_one_lt_re hs
  rw [← LFunction_eq_LSeries _ hs] at h
  change LFunctionTrivChar q s ≠ 0 at h
  rw [LFunctionTrivChar_eq_mul_riemannZeta (by rintro rfl; norm_num at hs)] at h
  exact left_ne_zero_of_mul h

/-- Transfer of the near-pole estimate to arbitrarily ramified principal characters.
Needs the inverse *value* and the positive derivatives of the finite Euler product
only. The constants `C,r` do not depend on the modulus. -/
theorem near_mode (k : ℕ) : ∃ r > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ (q : ℕ) [NeZero q] {L : ℝ},
    0 < L → ∀ (s : ℂ), 1 < s.re → dist s 1 < r → ∀ B M : ℝ, 1 ≤ B → 1 ≤ M →
    ‖(euler q s)⁻¹‖ ≤ B → (∀ j, 0 < j → j ≤ k → ‖iteratedDeriv j (euler q) s‖ ≤ M) →
    ‖mode (1 : DirichletCharacter ℂ q) k L s‖ ≤ C*B * (((1+2^k)*B*M)/L)^k := by
  obtain ⟨r,hr,C,hC,hjets⟩ := near_zeta k
  refine ⟨r,hr,C,hC,?_⟩
  intro q _ L hL s hs hdist B M hB hM hinv hder
  have he : (fun z => (LFunctionTrivChar q z)⁻¹) * euler q =ᶠ[𝓝 s] fun z => (riemannZeta z)⁻¹ := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with z hz
    have hn : z ≠ 1 := by rintro rfl; norm_num at hz
    change (LFunctionTrivChar q z)⁻¹ * euler q z = _
    rw [LFunctionTrivChar_eq_mul_riemannZeta hn, mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ (euler_nonzero q hz), mul_one]
  exact mode_quotient 1 k hL hs (euler_analytic q s) he (euler_nonzero q hs)
    (by linarith) hB hM hinv (hjets _ hs hdist) hder

/-- Cauchy on any non-pole disk. A bound on ζ itself on the sphere
suffices for all positive derivatives and includes order zero. -/
theorem far_zeta (k : ℕ) {s : ℂ} {R D : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (hsafe : R < dist s 1) (hD : 0 ≤ D) (hsp : ∀ z ∈ Metric.sphere s R, ‖riemannZeta z‖ ≤ D) :
    ∀ j ≤ k, ‖iteratedDeriv j riemannZeta s‖ ≤ k.factorial*D/R^k := by
  have hdiff : DifferentiableOn ℂ riemannZeta {z | z ≠ 1} :=
    fun _ hz => (differentiableAt_riemannZeta hz).differentiableWithinAt
  have hst : Metric.closedBall s R ⊆ {z | z ≠ 1} := by
    intro z hz; change z ≠ 1
    rintro rfl
    exact not_lt_of_ge (by simpa only [dist_comm] using Metric.mem_closedBall.mp hz) hsafe
  intro j hj
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hR
    (hdiff.diffContOnCl_ball hst) hsp).trans ?_
  apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right _ hD) (pow_pos hR k)
  · exact pow_le_pow_of_le_one hR.le hR1 hj
  · exact_mod_cast Nat.factorial_le hj

/-- Fixed-order jet costs for `1/ζ` from finite center costs of ζ. -/
theorem recip_jets (k : ℕ) {s : ℂ} (hs : 1 < s.re) {B M : ℝ} (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hi : ‖(riemannZeta s)⁻¹‖ ≤ B) (hd : ∀ j, 0 < j → j ≤ k → ‖iteratedDeriv j riemannZeta s‖ ≤ M) :
    ∀ j ≤ k, ‖iteratedDeriv j (fun z => (riemannZeta z)⁻¹) s‖ ≤ B*((1+2^k)*B*M)^k := by
  have h0 := riemannZeta_ne_zero_of_one_lt_re hs
  have ha : AnalyticAt ℂ riemannZeta s := by
    apply DifferentiableOn.analyticOnNhd (s := {z | z ≠ 1})
      (fun _ hz => (differentiableAt_riemannZeta hz).differentiableWithinAt) isOpen_ne
    rintro rfl; norm_num at hs
  have he : (fun z => (riemannZeta z)⁻¹) * riemannZeta =ᶠ[𝓝 s] (fun _ => 1) := by
    filter_upwards [ha.continuousAt.eventually_ne h0] with z hz using inv_mul_cancel₀ hz
  intro j hj
  have hh := quotient_bound j (ha.inv h0) ha he h0 (by norm_num : (0:ℝ) ≤ 1) hB hM hi
    (fun u _ => by simp only [iteratedDeriv_const]; split <;> simp)
    (fun u hu hu' => hd u hu (hu'.trans hj))
  rw [one_mul, Pi.inv_def] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  have hjk : (1+2^j)*B*M ≤ (1+2^k)*B*M := by gcongr; norm_num
  apply (pow_le_pow_left₀ (by positivity) hjk j).trans
  refine pow_le_pow_right₀ ?_ hj
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 2) k]) hB) hM

/-- All-level transfer at a point, written with unregularized `1/ζ`
on the half-plane of absolute convergence. -/
theorem mode_of_zeta (k q : ℕ) [NeZero q] {L : ℝ} (hL : 0 < L) {s : ℂ} (hs : 1 < s.re)
    {A B M : ℝ} (hA : 0 ≤ A) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hj : ∀ j ≤ k, ‖iteratedDeriv j (fun z => (riemannZeta z)⁻¹) s‖ ≤ A)
    (hi : ‖(euler q s)⁻¹‖ ≤ B) (hd : ∀ j, 0 < j → j ≤ k → ‖iteratedDeriv j (euler q) s‖ ≤ M) :
    ‖mode (1 : DirichletCharacter ℂ q) k L s‖ ≤ A*B * (((1+2^k)*B*M)/L)^k := by
  have he : (fun z => (LFunctionTrivChar q z)⁻¹) * euler q =ᶠ[𝓝 s] fun z => (riemannZeta z)⁻¹ := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with z hz
    have hn : z ≠ 1 := by rintro rfl; norm_num at hz
    change (LFunctionTrivChar q z)⁻¹ * euler q z = _
    rw [LFunctionTrivChar_eq_mul_riemannZeta hn, mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ (euler_nonzero q hz), mul_one]
  exact mode_quotient 1 k hL hs (euler_analytic q s) he (euler_nonzero q hs) hA hB hM hi hj hd

/-- A deliberately weak high-frequency bound on ζ in a thin strip, uniform at
polynomial height. The fixed punctured ball may be arbitrarily small. -/
def ThinStrip : Prop := ∀ (K c δ ε : ℝ), 0 < K → 0 < c → 0 < δ → 0 < ε →
    ∀ᶠ L : ℝ in atTop, ∀ z : ℂ, ‖z‖ ≤ L^K → 1-L^(-δ) ≤ z.re → c ≤ dist z 1 →
    ‖riemannZeta z‖ ≤ L^ε

/-- Center of the Fourier mode. -/
noncomputable abbrev line (L t : ℝ) : ℂ := 1 + ((1/L : ℝ):ℂ) + I*(t:ℂ)

@[simp] lemma line_re (L t : ℝ) : (line L t).re = 1+1/L := by simp [line]
@[simp] lemma line_im (L t : ℝ) : (line L t).im = t := by simp [line]

private lemma line_norm {L : ℝ} (hL : 1 ≤ L) (t : ℝ) : ‖line L t‖ ≤ 2+|t| := by
  have hLp : 0 < L := by linarith
  have h := (norm_add_le (1+(↑(1/L:ℝ):ℂ)) (I*t)).trans
    (add_le_add_left (norm_add_le (1:ℂ) (↑(1/L:ℝ))) _)
  rw [norm_one,norm_mul,norm_I,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/L)] at h
  exact h.trans (by linarith [(div_le_one hLp).2 hL])

/-- Convert the high-frequency strip to all fixed jets at the center. -/
theorem strip_jets (hs : ThinStrip) (k : ℕ) {K c ε : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (t : ℝ), |t| ≤ L^K → c ≤ dist (line L t) 1 → ∀ j ≤ k,
    ‖iteratedDeriv j riemannZeta (line L t)‖ ≤ L^ε := by
  let δ := ε/(3*(k+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδk : δ*k ≤ ε/3 := by
    dsimp [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  have H := hs (K+1) (c/2) δ (ε/3) (by linarith) (by linarith) hδ (by linarith)
  filter_upwards [H, (tendsto_rpow_atTop (by linarith : 0<ε/3)).eventually_ge_atTop (k.factorial : ℝ),
    (tendsto_rpow_neg_atTop hδ).eventually_lt_const (by linarith : 0 < c/2),
    eventually_ge_atTop (4:ℝ)] with L hstrip hfact hrsmall hL t ht hfar j hj
  have hLp : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hR : 0 < L^(-δ) := Real.rpow_pos_of_pos hLp _
  have hR1 : L^(-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hz := far_zeta k (s := line L t) hR hR1 (by linarith) (Real.rpow_nonneg hLp.le (ε/3))
  have hsp : ∀ z ∈ sphere (line L t) (L^(-δ)), ‖riemannZeta z‖ ≤ L^(ε/3) := by
    intro z hzs
    have hrad := (mem_sphere_iff_norm.mp hzs)
    apply hstrip
    · have h := norm_add_le (z-line L t) (line L t)
      rw [sub_add_cancel,hrad] at h
      have hp := Real.one_le_rpow hL1 hK
      rw [Real.rpow_add hLp, Real.rpow_one]
      nlinarith [line_norm hL1 t, mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hp)]
    · have h := (Complex.abs_re_le_norm (z-line L t))
      rw [hrad,Complex.sub_re,line_re] at h
      linarith [(abs_le.mp h).1, (by positivity : 0 ≤ 1/L)]
    · have h := dist_triangle (line L t) z 1
      rw [dist_comm (line L t) z,Metric.mem_sphere.mp hzs] at h
      linarith
  apply (hz hsp j hj).trans
  have heq : (L^(-δ))^k = (L^(δ*k))⁻¹ := by
    rw [Real.rpow_neg hLp.le, inv_pow, Real.rpow_mul_natCast hLp.le]
  rw [heq, div_inv_eq_mul]
  calc
    _ ≤ L^(ε/3)*L^(ε/3)*L^(δ*k) := by gcongr
    _ = L^(ε/3+ε/3+δ*k) := by rw [← Real.rpow_add hLp, ← Real.rpow_add hLp]
    _ ≤ L^ε := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)

private lemma pole_horizontal : ∀ᶠ L : ℝ in atTop,
    ‖riemannZeta (1+((1/L : ℝ):ℂ))‖ ≤ L^(101/100 : ℝ) := by
  have hlim : Tendsto (fun L : ℝ => (1+((1/L : ℝ):ℂ))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, one_div, Complex.ofReal_zero, add_zero] using
      (tendsto_const_nhds (x := (1:ℂ))).add (continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero (𝕜 := ℝ)))
  have hc := ((differentiable_LFunctionTrivChar₁ 1).continuous.continuousAt (x := 1)).norm.tendsto.comp hlim
  have hval : LFunctionTrivChar₁ 1 1 = 1 := by simp [LFunctionTrivChar₁]
  rw [hval,norm_one] at hc
  filter_upwards [hc.eventually_lt_const (by norm_num : (1:ℝ)<2), eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).eventually_ge_atTop 2] with L hz hL h2
  have hne : (1+((1/L : ℝ):ℂ)) ≠ 1 := by simpa using div_ne_zero (one_ne_zero' ℝ) hL.ne'
  change ‖LFunctionTrivChar₁ 1 (1+((1/L:ℝ):ℂ))‖ < 2 at hz
  simp only [LFunctionTrivChar₁,Function.update_of_ne hne,add_sub_cancel_left,
    LFunctionTrivChar,LFunction_modOne_eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 1/L)] at hz
  rw [show (101/100:ℝ) = 1+(1/100:ℝ) by norm_num,Real.rpow_add hL,Real.rpow_one]
  have H : ‖riemannZeta (1 + ((1 / L : ℝ):ℂ))‖ ≤ L*2 := by
    rw [one_div, inv_mul_lt_iff₀ hL] at hz
    simpa only [one_div] using hz.le
  exact H.trans (mul_le_mul_of_nonneg_left h2 hL.le)

private lemma line_double (L t : ℝ) : dist (line L t) 1 ≤ dist (line L (2*t)) 1 := by
  simp only [Complex.dist_eq_re_im, line_re, line_im, one_re, one_im, sub_zero]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg t]

/-- Weak inverse bound for the principal character, with no real-character
zero input: use Mathlib's Euler inequality and the same strip bound at twice the height. -/
theorem strip_inverse (H : ThinStrip) {K c : ℝ} (hK : 0 ≤ K) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ t : ℝ, |t| ≤ L^K → c ≤ dist (line L t) 1 →
      ‖(riemannZeta (line L t))⁻¹‖ ≤ L^(9/10:ℝ) := by
  have h2 := strip_jets H 0 (K := K+1) (ε := 1/100) (by linarith) hc (by norm_num)
  filter_upwards [h2,pole_horizontal,eventually_ge_atTop (2:ℝ)] with L hz hp hL t ht hdist
  have hL1 : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have htc : |2*t| ≤ L^(K+1) := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_add hLp,Real.rpow_one]
    rw [mul_comm (L^K) L]
    exact mul_le_mul hL ht (abs_nonneg _) hLp.le
  have he2 := hz (2*t) htc (hdist.trans (line_double L t)) 0 le_rfl
  rw [iteratedDeriv_zero] at he2
  have he := (1 : DirichletCharacter ℂ 1).norm_LFunction_product_ge_one
    (by positivity : 0 < 1/L) t
  have hpoint : 1+((1/L:ℝ):ℂ)+2*I*(t:ℂ) = line L (2*t) := by unfold line; push_cast; ring
  simp only [LFunctionTrivChar,LFunction_modOne_eq,norm_mul,norm_pow,hpoint] at he
  have hg0 : 0 < ‖riemannZeta (line L t)‖ := by
    exact norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by rw [line_re]; linarith [one_div_pos.mpr hLp]))
  rw [norm_inv]
  apply (pow_le_pow_iff_left₀ (inv_nonneg.mpr hg0.le) (Real.rpow_nonneg hLp.le _) (by decide : 4 ≠ 0)).mp
  rw [inv_pow]
  calc
    _ ≤ ‖riemannZeta (1 + ((1/L:ℝ):ℂ))‖^3 * ‖riemannZeta (line L (2*t))‖ := by
      apply (inv_le_iff_one_le_mul₀ (pow_pos hg0 4)).mpr
      rw [mul_right_comm]
      exact he
    _ ≤ (L^(101/100:ℝ))^3 * L^(1/100:ℝ) := by gcongr
    _ = L^((101/100:ℝ)*3+1/100) := by rw [← Real.rpow_mul_natCast hLp.le _ 3, ← Real.rpow_add hLp]; norm_num
    _ ≤ (L^(9/10:ℝ))^4 := by
      rw [← Real.rpow_mul_natCast hLp.le _ 4]
      apply Real.rpow_le_rpow_of_exponent_le hL1; norm_num

/-- The only missing-prime input needed: finite Euler-factor inverse value
and positive jets are subpower at polynomial modulus. -/
def EulerControl : Prop := ∀ (K : ℝ) (k : ℕ) (ε : ℝ), 0 ≤ K → 0 < ε →
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ L^K → ∀ (s : ℂ), 1 < s.re →
    ‖(euler q s)⁻¹‖ ≤ L^ε ∧ (∀ j, 0 < j → j ≤ k → ‖iteratedDeriv j (euler q) s‖ ≤ L^ε)

/-- Principal mode estimate over the entire polynomial-height/modulus box,
including frequencies approaching or equaling zero. No character Siegel bound
or hypothesis regarding zeros or inverse ζ on a strip. -/
theorem principal_mode (hstrip : ThinStrip) (heuler : EulerControl) (k : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ L^K → ∀ t : ℝ, |t| ≤ L^K →
      ‖mode (1 : DirichletCharacter ℂ q) k L (line L t)‖ ≤ L^(91/100 - (5/100)*k : ℝ) := by
  obtain ⟨r,hr,C,hC,H⟩ := near_zeta k
  have hz := strip_jets hstrip k (ε := 1/100) hK hr (by norm_num)
  have hzi := strip_inverse hstrip hK hr
  let d : ℝ := 9/10+(92/100)*k
  filter_upwards [hz,hzi,heuler K k (1/100) hK (by norm_num),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).eventually_ge_atTop (1+2^k),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9/10)).eventually_ge_atTop C,
    eventually_ge_atTop (1:ℝ)] with L hZ hI hE hK0 hC0 hL q _ hq t ht
  have hLp : 0 < L := by linarith
  have hs : 1 < (line L t).re := by rw [line_re]; linarith [one_div_pos.mpr hLp]
  have hM := Real.one_le_rpow hL (by norm_num : (0:ℝ) ≤ 1/100)
  have hB := Real.one_le_rpow hL (by norm_num : (0:ℝ) ≤ 9/10)
  have hjet : ∀ j ≤ k, ‖iteratedDeriv j (fun z => (riemannZeta z)⁻¹) (line L t)‖ ≤ L^d := by
    rcases lt_or_ge (dist (line L t) 1) r with hn | hf
    · intro j hj
      refine (H (line L t) hs hn j hj).trans <| hC0.trans ?_
      apply Real.rpow_le_rpow_of_exponent_le hL
      dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) k]
    · intro j hj
      apply (recip_jets k hs hB hM (hI t ht hf) (fun u _ hu => hZ t ht hf u hu) j hj).trans
      calc
        _ ≤ L^(9/10:ℝ)*(L^(1/100:ℝ)*L^(9/10:ℝ)*L^(1/100:ℝ))^k := by gcongr
        _ = L^d := by
          rw [← Real.rpow_add hLp, ← Real.rpow_add hLp, ← Real.rpow_mul_natCast hLp.le,
            ← Real.rpow_add hLp]; dsimp [d]; congr 1; ring
  have ⟨he,hed⟩ := hE q hq (line L t) hs
  apply (mode_of_zeta k q hLp hs (Real.rpow_nonneg hLp.le d) hM hM hjet he hed).trans
  have hb : ((1+2^k)*L^(1/100:ℝ)*L^(1/100:ℝ))/L ≤ L^(-97/100:ℝ) := by
    calc
      _ ≤ (L^(1/100:ℝ)*L^(1/100:ℝ)*L^(1/100:ℝ))/L := by gcongr
      _ = L^(-97/100:ℝ) := by
        rw [← Real.rpow_add hLp, ← Real.rpow_add hLp,
          show (-97/100:ℝ) = (1/100+1/100+1/100)-1 by norm_num, Real.rpow_sub hLp, Real.rpow_one]
  calc
    _ ≤ L^d*L^(1/100:ℝ)*(L^(-97/100:ℝ))^k := by gcongr
    _ = L^(91/100-(5/100)*k : ℝ) := by
      rw [← Real.rpow_add hLp, ← Real.rpow_mul_natCast hLp.le, ← Real.rpow_add hLp]; dsimp [d]; congr 1; ring

/-- Every prescribed power saving, with a single log-moment order and
uniform threshold for all principal characters and all tested frequencies. -/
theorem principal_saving (hstrip : ThinStrip) (heuler : EulerControl) (a : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ k : ℕ, ∀ᶠ L : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ L^K → ∀ t : ℝ, |t| ≤ L^K →
      ‖mode (1 : DirichletCharacter ℂ q) k L (1+1/(L:ℂ)+I*t)‖ ≤ L^(-a) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (20*(a+1))
  refine ⟨k,?_⟩
  filter_upwards [principal_mode hstrip heuler k hK,eventually_ge_atTop (1:ℝ)] with L H hL q _ hq t ht
  have h := H q hq t ht
  simp only [line, Complex.ofReal_div, Complex.ofReal_one] at h
  exact h.trans (Real.rpow_le_rpow_of_exponent_le hL (by linarith))

end Erdos970.PrincipalMode14
