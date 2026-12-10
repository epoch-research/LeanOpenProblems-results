import Submission.Proof.Mertens10
import Submission.Proof.GraftFiscal23

/-! Positive finite quadrature at logarithmic prime ordinates; sharp secondary
term for the Jacobsthal one-split critical prime band. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Real Finset MeasureTheory intervalIntegral Filter Set
open scoped Classical Topology Interval BigOperators
namespace Abel25

/-- A monotone Abel quadrature. Its remainder has no dependence on the
cardinality or number of distinct ordinate values. -/
theorem upper_quadrature {α:Type*} (s:Finset α) (u m:α→ℝ) {a b E:ℝ} (hab:a ≤ b)
    (hu:∀i∈s,u i ∈ Set.Icc a b) (f f' G G': ℝ→ℝ) (hfa:0 ≤ f a)
    (hf:∀ x∈Set.Icc a b, HasDerivAt f (f' x) x) (hG:∀ x∈Set.Icc a b, HasDerivAt G (G' x) x)
    (hc:ContinuousOn f' (Set.Icc a b)) (hcG:ContinuousOn G' (Set.Icc a b)) (hpos:∀x∈Set.Icc a b, 0 ≤ f' x)
    (hband:∀x∈Set.Icc a b, ∑ i∈s with x ≤ u i, m i ≤ G b - G x + E) :
    ∑i∈s,m i*f (u i) ≤ (∫x in a..b,f x*G' x)+E*f b := by
  let W (i:α) (x:ℝ) := m i * (Set.Iic (u i)).indicator f' x
  have m_int i : IntervalIntegrable (W i) volume a b := by
    apply IntervalIntegrable.const_mul
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr ((hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator measurableSet_Iic)
  have hdiff i (hi:i∈s) : ∫x in a..b,W i x = m i * (f (u i)-f a) := by
    have hh : (∫x in a..b,(Set.Iic (u i)).indicator f' x) = ∫x in a..u i, f' x := intervalIntegral.integral_indicator (hu i hi)
    dsimp [W];rw [intervalIntegral.integral_const_mul,hh]
    rw [integral_eq_sub_of_hasDerivAt_of_le (hu i hi).1]
    · intro x hx;exact (hf x ⟨hx.1,hx.2.trans (hu i hi).2⟩).continuousAt.continuousWithinAt
    · intro x hx;exact hf x ⟨hx.1.le,hx.2.le.trans (hu i hi).2⟩
    · exact (hc.mono (Icc_subset_Icc_right (hu i hi).2)).intervalIntegrable_of_Icc (hu i hi).1
  have hW x : ∑ i∈s,W i x = (∑ i∈s with x ≤ u i,m i)*f' x := by
    rw [sum_filter,sum_mul];apply sum_congr rfl;intro i _
    by_cases h:x ≤ u i <;> simp [W,Set.indicator,h]
  have ff : ContinuousOn f (Set.Icc a b) := fun x hx=>(hf x hx).continuousAt.continuousWithinAt
  have gg : ContinuousOn G (Set.Icc a b) := fun x hx=>(hG x hx).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun x=>(G b-G x+E)*f' x) (Set.Icc a b) := ((continuousOn_const.sub gg).add continuousOn_const).mul hc
  have havg : ∑i∈s, m i*(f (u i)-f a) ≤ ∫x in a..b,(G b-G x+E)*f' x := by
    calc _ = ∑i∈s,∫x in a..b, W i x := sum_congr rfl fun i hi=>(hdiff i hi).symm
         _ = ∫x in a..b,∑i∈s,W i x := (integral_finsetSum fun i _=>m_int i).symm
         _ ≤ _ := by
           have hI : IntervalIntegrable (fun x=>∑i∈s,W i x) volume a b := by
             convert! IntervalIntegrable.sum s (fun i _=>m_int i) using 1; ext; simp
           apply integral_mono_on hab hI (hcont.intervalIntegrable_of_Icc hab)
           intro x hx;rw [hW];exact mul_le_mul_of_nonneg_right (hband x hx) (hpos x hx)
  have hseeds : (∑i∈s, m i) * f a ≤ (G b-G a+E)*f a := by
    have h := hband a ⟨le_rfl,hab⟩
    rw [filter_eq_self.mpr (fun i hi=>(hu i hi).1)] at h
    exact mul_le_mul_of_nonneg_right h hfa
  have hid : ∫x in a..b,((G b-G x+E)*f' x - f x*G' x) =
      (G b-G b+E)*f b - (G b-G a+E)*f a := by
    apply integral_eq_sub_of_hasDerivAt_of_le hab (((continuousOn_const.sub gg).add continuousOn_const).mul ff)
    · intro x hx
      have hgg := hG x ⟨hx.1.le,hx.2.le⟩
      have hff := hf x ⟨hx.1.le,hx.2.le⟩
      convert! ((((hasDerivAt_const x (G b)).sub hgg).add_const E).mul hff) using 1; dsimp;ring
    · exact (hcont.sub (ff.mul hcG)).intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_sub (g:=fun x=>f x * G' x) (hcont.intervalIntegrable_of_Icc hab) ((ff.mul hcG).intervalIntegrable_of_Icc hab)] at hid
  simp only [mul_sub,sum_sub_distrib,←sum_mul] at havg
  linarith only [havg,hseeds,hid]

/-- Analytic primitive of `1/(x(D-x))` on the macroscopic band. -/
def integralBand (b D:ℝ) := (log b-log (D-b)-(log (1/3)-log (D-1/3)))/D

/-- Weighted Mertens estimate with an additive `O(1/L)` error; the selected
primes can be any subset with arbitrary cardinality. -/
theorem weighted_band : ∃ K > (0:ℝ), ∀ (L b D:ℝ) (P:Finset ℕ), 12 ≤ L →
    1/3 ≤ b → b ≤ 3/4 → 1 ≤ D →
    (∀p∈P,p.Prime ∧ 1/3 ≤ log p/L ∧ log p/L ≤ b) →
    ∑p∈P,(p:ℝ)⁻¹/(D-log p/L) ≤ integralBand b D + K/L := by
  obtain ⟨K,hK,hK'⟩ := Erdos970.Mertens10.prime_sum_inv_le_real
  refine ⟨24*(K+1),by positivity,?_⟩
  intro L b D P hL hb hb' hD hP
  have hLp : 0<L := by linarith
  let a : ℝ := 1/3
  have ha : 0<a := by norm_num [a]
  have hxpos (x:ℝ) (hx:x ∈ Set.Icc a b) : 0<x := ha.trans_le hx.1
  have hden (x:ℝ) (hx:x ∈ Set.Icc a b) : 0<D-x := by have := hx.2;linarith
  let u (p:ℕ) := log p/L
  let E := 6*(K+1)/L
  have htail (x:ℝ) (hx:x∈Set.Icc a b) :
      ∑p∈P with x ≤ u p, (p:ℝ)⁻¹ ≤ log b-log x+E := by
    have hxl : L/3 ≤ L*x := by have hh := mul_le_mul_of_nonneg_left hx.1 hLp.le;dsimp [a] at hh;linarith only [hh]
    have hxl' : 0<L*x-1 := by linarith
    have hab' : exp (L*x-1) ≤ exp (L*b) := exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hx.2 hLp.le])
    have h := hK' (exp (L*x-1)) (exp (L*b)) (P.filter fun p=>x ≤ u p)
      (by linarith [add_one_le_exp (L*x-1)]) hab' (by
        intro p hp;obtain ⟨hp,hx'⟩ := mem_filter.mp hp
        obtain ⟨hpp,_,hr'⟩ := hP p hp
        have hp0 : 0<(p:ℝ) := by exact_mod_cast hpp.pos
        refine ⟨hpp,?_,?_⟩
        · rw [←exp_log hp0];apply exp_lt_exp.mpr
          have hh := (le_div_iff₀ hLp).mp hx';linarith only [hh]
        · rw [←exp_log hp0];apply exp_le_exp.mpr;linarith only [(div_le_iff₀ hLp).mp hr'])
    rw [log_exp,log_exp,log_mul hLp.ne' (ha.trans_le hb).ne'] at h
    have hlog := log_le_sub_one_of_pos (div_pos (mul_pos hLp (hxpos x hx)) hxl')
    rw [log_div (mul_pos hLp (hxpos x hx)).ne' hxl'.ne',log_mul hLp.ne' (hxpos x hx).ne'] at hlog
    have hre : L*x/(L*x-1)-1=1/(L*x-1) := by field_simp;ring
    rw [hre] at hlog
    have hbound : (1+K)/(L*x-1) ≤ E := (div_le_div_iff₀ hxl' hLp).mpr (by
      nlinarith [mul_nonneg (by linarith : 0 ≤ K+1) (show 0 ≤ 6*(L*x-1)-L by linarith)])
    rw [add_div] at hbound;linarith only [h,hlog,hbound]
  let f (x:ℝ) := (D-x)⁻¹
  let f' (x:ℝ) := ((D-x)^2)⁻¹
  have hf (x) (hx:x∈Set.Icc a b) : HasDerivAt f (f' x) x := by
    unfold f f';convert! (((hasDerivAt_const x D).sub (hasDerivAt_id x)).inv (hden x hx).ne') using 1;dsimp;simp
  have hp := upper_quadrature P u (fun p=>(p:ℝ)⁻¹) (a:=a) (b:=b) (E:=E) hb (fun p hp=> (hP p hp).2)
    f f' log (fun x=>x⁻¹) (inv_nonneg.mpr (hden a ⟨le_rfl,hb⟩).le) hf
    (fun x hx=>hasDerivAt_log (hxpos x hx).ne')
    ((continuousOn_const.sub continuousOn_id).pow 2 |>.inv₀ (fun x hx=>pow_ne_zero _ (hden x hx).ne'))
    (continuousOn_id.inv₀ (fun x hx=>(hxpos x hx).ne')) (by intro x _;dsimp [f']; positivity) htail
  have hint : ∫x in a..b, f x*x⁻¹ = integralBand b D := by
    have hDp : 0<D := by linarith
    unfold integralBand
    rw [sub_div]
    apply integral_eq_sub_of_hasDerivAt_of_le hb (f:=fun x=>(log x-log (D-x))/D)
    · exact ((continuousOn_id.log (fun x hx=>(hxpos x hx).ne')).sub ((continuousOn_const.sub continuousOn_id).log (fun x hx=>(hden x hx).ne'))).div_const _
    · intro x hx;have hxc : x∈Set.Icc a b := ⟨hx.1.le,hx.2.le⟩
      convert! ((hasDerivAt_log (hxpos x hxc).ne').sub (((hasDerivAt_const x D).sub (hasDerivAt_id x)).log (hden x hxc).ne')).div_const D using 1
      dsimp [f];field_simp [(hxpos x hxc).ne',(hden x hxc).ne'];ring
    · apply ContinuousOn.intervalIntegrable_of_Icc hb
      exact ((continuousOn_const.sub continuousOn_id).inv₀ (fun x hx=>(hden x hx).ne')).mul (continuousOn_id.inv₀ (fun x hx=>(hxpos x hx).ne'))
  rw [hint] at hp
  have hdec : f b ≤ 4 := by unfold f; rw [inv_le_comm₀ (by linarith) (by norm_num)];norm_num;linarith
  simp only [u,f,←div_eq_mul_inv] at hp
  apply hp.trans;apply add_le_add_right
  calc E*f b ≤ E*4 := mul_le_mul_of_nonneg_left hdec (by dsimp [E];positivity)
       _ = _ := by dsimp [E]; ring

end Abel25
