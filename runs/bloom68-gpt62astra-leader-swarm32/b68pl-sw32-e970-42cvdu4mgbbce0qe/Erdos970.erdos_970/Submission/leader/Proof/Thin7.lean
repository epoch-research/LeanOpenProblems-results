import FormalConjecturesUtil
import Submission.Proof.Reindex28
/-! Uniform estimates for zeta throughout a thin strip across `Re s = 1`
and for all fixed-order derivatives at points in the right half-plane away from the real axis. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Complex Set Finset Filter
open scoped Topology
namespace Erdos970.Thin7

/-- Complex truncation, available via Euler summation and analytic continuation. -/
def Cutoff : Prop := ∀ (K:ℕ), 0<K → ∀ s:ℂ, 0<s.re → s≠1 →
  ‖riemannZeta s-(∑ n∈Finset.Icc 1 K, (n:ℂ)^(-s))-(K:ℂ)^(1-s)/(s-1)‖ ≤
    (1+‖s‖/s.re)*(K:ℝ)^(-s.re)

private lemma wiggle {M:ℕ} (_hM:0<M) (hm:2≤Real.log M) {σ:ℝ} (hs:1-(Real.log M)⁻¹≤σ)
    {x:ℝ} (hx:1≤x) (hxM:x≤M) : x^(1-σ) ≤ 3 := by
  have h0:=zero_lt_one.trans_le hx
  have hl:=Real.log_nonneg hx
  have hm0:0<Real.log M:=by linarith
  rw [Real.rpow_def_of_pos h0]
  apply (Real.exp_le_exp.mpr _).trans (show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9])
  calc _ ≤ Real.log x * (Real.log M)⁻¹ := by gcongr; linarith
       _ ≤ Real.log M * (Real.log M)⁻¹ := by gcongr
       _ = _ := mul_inv_cancel₀ hm0.ne'

/-- Uniform high-imaginary-part estimate down to the edge `1-1/log M`. -/
theorem strip_of_cut (h:Cutoff) {M:ℕ} (hM:0<M) (hm:2≤Real.log M) {s:ℂ}
    (hs:1-(Real.log M)⁻¹≤ s.re) (hb:‖s‖≤M) {d:ℝ} (hd:0<d) (hsep:d≤‖s-1‖) :
    ‖riemannZeta s‖ ≤ 12 + 3*Real.log M + 3/d := by
  have hM1 : 1≤(M:ℝ) :=by exact_mod_cast hM
  have h0 : 0 < (M:ℝ) := by exact_mod_cast hM
  have hσ:s.re≥1/2 := by
    have := one_div_le_one_div_of_le (by norm_num : 0<(2:ℝ)) hm
    rw [one_div] at this;linarith
  have hne : s≠1 := by rintro rfl;simpa using hd.trans_le hsep
  let H:= ∑ n∈Finset.Icc 1 M, (n:ℂ)^(-s)
  let U:= (M:ℂ)^(1-s)/(s-1)
  have hE:=h M hM s (by linarith) hne
  change ‖riemannZeta s-H-U‖≤ _ at hE
  have h3:=wiggle hM hm hs hM1 le_rfl
  have hterm {x:ℝ} (hx:1≤x) (hxM:x≤M) : x^(-s.re) ≤ 3*x⁻¹ := by
    have hx0:=zero_lt_one.trans_le hx
    rw [← div_eq_mul_inv,show -s.re= (1-s.re)-1 by ring]
    -- Move the exponent `-1` to the denominator on both sides.
    rw [Real.rpow_sub hx0,Real.rpow_one]
    gcongr
    exact wiggle hM hm hs hx hxM
  have hh : ‖H‖ ≤ 3*(1+Real.log M) := by
    apply (norm_sum_le ..).trans
    calc _ ≤ ∑ n∈Finset.Icc 1 M,3*(n:ℝ)⁻¹ := by
           apply sum_le_sum; intro n hn
           obtain ⟨hn₁,hn₂⟩:=Finset.mem_Icc.mp hn
           rw [norm_natCast_cpow_of_pos (by omega) _,neg_re]
           exact hterm (by exact_mod_cast hn₁) (by exact_mod_cast hn₂)
         _ ≤ _ := by
           rw [←mul_sum];gcongr
           simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log M
  have hu : ‖U‖ ≤ 3/d := by
    dsimp only [U];rw [norm_div, norm_natCast_cpow_of_pos hM,sub_re,one_re]
    exact div_le_div₀ (by norm_num) h3 hd hsep
  have he : ‖riemannZeta s-H-U‖≤9 := by
    apply hE.trans
    have hq:‖s‖/s.re≤ 2*M := by
      apply (div_le_iff₀ (by linarith)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hσ (show 0≤2*(M:ℝ) by positivity)]
    calc _ ≤ (1+2*(M:ℝ))*(3*(M:ℝ)⁻¹) := by gcongr;exact hterm hM1 le_rfl
         _ ≤ _ := by
           rw [← div_eq_mul_inv,←mul_div_assoc,div_le_iff₀ h0];linarith
  calc ‖riemannZeta s‖ = ‖(riemannZeta s-H-U) + (H+U)‖ := by congr 1;abel
       _ ≤ ‖riemannZeta s-H-U‖ + (‖H‖+‖U‖) := (norm_add_le ..).trans (by gcongr;exact norm_add_le ..)
       _ ≤ _ := by linarith

/-- Cauchy on a disk crossing the line. The radius `1/log M` costs one logarithm per derivative. -/
theorem deriv_of_cut (h:Cutoff) {M:ℕ} (hM:0<M) (hm:2≤Real.log M) {s:ℂ}
    (hs:1≤ s.re) (hb:‖s‖+1≤M) {d:ℝ} (hd:0<d) (ht:d≤|s.im|) (hdM:2/d≤Real.log M) (j:ℕ) :
    ‖iteratedDeriv j riemannZeta s‖ ≤ j.factorial*(12+3*Real.log M+6/d)*(Real.log M)^j := by
  let R:ℝ := (Real.log M)⁻¹
  have hR:0<R:=inv_pos.mpr (by linarith)
  have hR₁ : R≤1:=inv_le_one_of_one_le₀ (by linarith)
  have hR₂ : R≤d/2 := by
    rw [show d/2=(2/d)⁻¹ by field_simp]
    exact inv_anti₀ (by positivity) hdM
  have ball {z:ℂ} (hz:‖z-s‖≤R): |s.im|-R≤|z.im| ∧ s.re-R≤z.re ∧ ‖z‖≤M := by
    have ha:=abs_sub_abs_le_abs_sub s.im z.im
    rw [abs_sub_comm] at ha
    have hi:=Complex.abs_im_le_norm (z-s)
    have hr:=neg_le_abs (z.re-s.re)
    have hr':=Complex.abs_re_le_norm (z-s)
    simp only [sub_im,sub_re] at hi hr'
    refine ⟨by linarith, by linarith, ?_⟩
    have := norm_add_le (z-s) s; rw [sub_add_cancel] at this;linarith
  have hh:= Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hR
    (differentiableOn_riemannZeta.diffContOnCl_ball (fun z hz => by
      have h₁:= (ball (mem_closedBall_iff_norm.mp hz)).1
      rintro rfl; simp at h₁;linarith))
    (C:=12+3*Real.log M+6/d) (c:=s) (fun z hz=>by
      obtain ⟨h₁,h₂,h₃⟩:=ball (mem_sphere_iff_norm.mp hz).le
      have hzσ:1-R≤z.re:=by linarith
      have hband : d/2≤|z.im|:=by linarith
      have := strip_of_cut h hM hm hzσ h₃ (d:=d/2) (by positivity) (hband.trans (by simpa using abs_im_le_norm (z-1)))
      convert! this using 1;ring)
  simpa [R,div_eq_mul_inv] using hh

/-- Eventual specialization for a right half-plane whose edge tends to 1 at any polynomial
rate, at arbitrary fixed-power heights, with any fixed positive pole separation. -/
theorem strip_eventually_of_cut (h:Cutoff) (K c δ ε:ℝ) (hK:0≤K) (hc:0<c) (hδ:0<δ) (hε:0<ε) :
    ∀ᶠ L:ℝ in atTop, ∀ z:ℂ, ‖z‖≤L^K → 1-L^(-δ)≤z.re → c≤dist z 1 →
      ‖riemannZeta z‖≤L^ε := by
  let C:=12+3*(K+2)+3/c
  have hC : 0<C := by dsimp [C];positivity
  have hO {r A:ℝ} (hr:0<r) (hA:0<A) : ∀ᶠ L:ℝ in atTop, A*Real.log L ≤ L^r := by
    have h1:=(isLittleO_log_rpow_atTop hr).bound (inv_pos.mpr hA)
    filter_upwards [eventually_ge_atTop (1:ℝ),h1] with L hL h1
    rw [Real.norm_of_nonneg (Real.log_nonneg hL),Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h1
    rw [← le_div_iff₀' hA,div_eq_inv_mul];exact h1
  filter_upwards [eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 2,
       hO hδ (show 0<K+2 by positivity),hO hε hC] with L hL hl hδL hεL
  intro z hz hs hc'
  let M:=⌈L^(K+1)⌉₊
  have hL0:0<L:=by linarith
  have hL1:1≤L:=by linarith
  have hx:=Real.one_le_rpow hL1 hK
  have hKM : L^(K+1) ≤ (M:ℝ):=Nat.le_ceil _
  have hKM' : L^K * L ≤ M := by simpa [Real.rpow_add hL0] using hKM
  have hLim : L≤M := by nlinarith [mul_le_mul_of_nonneg_right hx hL0.le]
  have hM:0<M:=by exact_mod_cast lt_of_lt_of_le hL0 hLim
  have hm:=Real.log_le_log hL0 hLim
  have hm' : Real.log M ≤ (K+2)*Real.log L := by
    have h1:= Nat.ceil_lt_add_one (show 0≤L^(K+1) by positivity)
    have h2 : (M:ℝ) ≤ L^(K+1)*L :=by
      have ha := mul_le_mul_of_nonneg_left hL (Real.rpow_nonneg hL0.le (K+1))
      have hb := Real.one_le_rpow hL1 (show 0≤K+1 by positivity)
      exact h1.le.trans (by linarith)
    apply (Real.log_le_log (Nat.cast_pos.mpr hM) h2).trans_eq
    rw [Real.log_mul (by positivity) hL0.ne',Real.log_rpow hL0];ring
  have hshift : L^(-δ) ≤ (Real.log M)⁻¹ := by
    rw [Real.rpow_neg hL0.le]
    exact inv_anti₀ (by linarith) (hm'.trans hδL)
  have hzb:‖z‖≤M :=hz.trans (by nlinarith [mul_le_mul_of_nonneg_left hL1 (Real.rpow_nonneg hL0.le K)])
  have hv:=strip_of_cut h hM (by linarith) (by linarith:1-(Real.log M)⁻¹≤ z.re) hzb hc
      (show c≤‖z-1‖ by rwa [←dist_eq_norm])
  apply hv.trans; apply le_trans _ hεL
  have hc0:0≤3/c:=by positivity
  dsimp [C]
  nlinarith [mul_le_mul_of_nonneg_right (show 1≤Real.log L by linarith) hc0]

end Erdos970.Thin7
