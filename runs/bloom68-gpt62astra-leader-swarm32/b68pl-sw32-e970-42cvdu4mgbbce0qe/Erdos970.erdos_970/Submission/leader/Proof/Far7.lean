import Submission.Proof.Coef7
import Submission.Proof.Deflate7
import Submission.Proof.Cumul7
import Submission.Proof.Scalar7
/-! Actual deep pairs for the rough Selberg square, with the true row count, sieve coefficients,
endpoint roundings and interval location. This module uses no assumption about the prime phases. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Finset Real Filter
open scoped Topology
namespace Erdos970.Deep7

def smallPr (w:ℕ):Finset ℕ := (w^2).primesLE
def SV (w:ℕ) : ℝ := Brun18.vol (smallPr w) Brun18.recp
def rowSites (w Y:ℕ) (a:ℤ) := Brun18.Deep.avoid a Y (smallPr w) (fun _ => 0)
def rowError (w Y:ℕ) (a:ℤ) (m:ℕ) : ℝ :=
  (((rowSites w Y a).filter (fun x:ℤ=>(m:ℤ)∣x)).card:ℝ) - (Y:ℝ)*SV w/m

def rate:ℝ:=log 2/512

private lemma scalar_pos : 0<rate :=by dsimp [rate];positivity
private lemma sv_nonnegative (w:ℕ):0≤SV w := Brun18.vol_nonneg (fun p hp=>by
  dsimp only [Brun18.recp];exact inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le))

/-- Convert the exact deep fundamental lemma from its integer row length to the real length
`Y/m`, simultaneously paying the endpoint error. -/
theorem row_error_bound {w Y m:ℕ} (a:ℤ) (hw:3≤w) (hm:0< m) (hY:0<Y)
    (hcop:∀ p∈(w^2).primesLE,m.Coprime p) (ht:1024≤depth (log w) ((Y:ℝ)/m)) :
    |rowError w Y a m| ≤ 17*SV w*((Y:ℝ)/m)*exp (-rate*depth (log w) ((Y:ℝ)/m)) := by
  obtain ⟨k,H,hcount,hround⟩:=deflate a Y m (w^2) hm hcop
  let n:ℝ:=(Y:ℝ)/m
  let L:= log (w:ℝ)
  let t:=depth L n
  have hn0:0<n:=div_pos (Nat.cast_pos.mpr hY) (Nat.cast_pos.mpr hm)
  have hwc:(3:ℝ)≤w:=by exact_mod_cast hw
  have hL1:1≤L:=(le_log_iff_exp_le (by linarith)).mpr (exp_one_lt_three.le.trans hwc)
  have hL0:=zero_lt_one.trans_le hL1
  change 1024≤log n/L at ht
  have hlogn:= (le_div_iff₀ hL0).mp ht
  have hn : 4≤n := by linarith [Real.log_le_self hn0.le]
  change |(H:ℝ)-n| ≤ 1 at hround
  have hr := abs_le.mp hround
  have hH2:2≤(H:ℝ):=by linarith
  have hH0:0<(H:ℝ):=by linarith
  have hHn: (H:ℝ)≤2*n := by linarith
  have hln:log n≤2*log H:=by
    have := Real.log_le_log hn0 (show n≤(H:ℝ)^2 by nlinarith [mul_self_le_mul_self (by norm_num:0≤(2:ℝ)) hH2]);simpa using this
  have hb0:0<(w:ℝ)^2:=by positivity
  have hbigR:((w:ℝ)^2)^256 ≤ H :=by rw [←Real.log_le_log_iff (pow_pos hb0 _) hH0,log_pow,log_pow];dsimp only [L] at hlogn;push_cast;linarith
  have hbig : (w^2)^256≤H:=by exact_mod_cast hbigR
  have hact:=Brun18.Deep.exponential_log k H (w^2) (smallPr w) (fun _=>0) (by nlinarith)
    (fun _ hp=>⟨Nat.prime_of_mem_primesLE hp,Nat.le_of_mem_primesLE hp⟩) hbig
  change |((Brun18.Deep.avoid k H (smallPr w) (fun _=>0)).card:ℝ) - H*SV w|≤ (H*SV w) * _ at hact
  have he : exp (-(log 2/128)*(log H/log ((w^2:ℕ):ℝ))) ≤ exp (-rate*t) := by
    rw [exp_le_exp,Nat.cast_pow,log_pow,Nat.cast_ofNat]
    change -(log 2/128)*(log H/(2*L)) ≤ -rate*(log n/L)
    rw [show -(log 2/128)*(log H/(2*L))= -rate*(2*log H/L) by dsimp [rate];ring]
    exact mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_right hln hL0.le) (neg_nonpos.mpr scalar_pos.le)
  have hfee : 1≤n*exp (-rate*t) := by
    nth_rw 1 [←Real.exp_log hn0];rw [←exp_add,one_le_exp_iff]
    have ht0:0≤t:=le_trans (by norm_num) ht
    have hrl:rate≤L :=by dsimp [rate];linarith [log_le_self (by norm_num:0≤(2:ℝ))]
    have hh:=mul_le_mul_of_nonneg_right hrl ht0
    have hnt:L*t=log n:=by dsimp [t,depth];field_simp
    linarith
  dsimp only [rowError,rowSites,smallPr];rw [hcount]
  change |(_ :ℝ)-Y*SV w/m|≤ _
  have hbound : (H*SV w) * (8*exp (-(log 2/128)*(log H/log ((w^2:ℕ):ℝ)))) ≤ 16*SV w*n*exp (-rate*t) := by
    calc _ ≤ (2*n*SV w)*(8*exp (-rate*t)) := by have hV:=sv_nonnegative w;gcongr
         _ = _ := by ring
  have hV:=sv_nonnegative w
  have hse : |(H:ℝ)*SV w-Y*SV w/m| ≤ SV w := by
    rw [show (H:ℝ)*SV w-Y*SV w/m = ((H:ℝ)-n)*SV w by dsimp [n];ring,abs_mul,abs_of_nonneg hV]
    exact mul_le_of_le_one_left hV hround
  calc _ ≤ _ := abs_sub_le _ ((H:ℝ)*SV w) _
       _ ≤ _ := add_le_add (hact.trans hbound) hse
       _ ≤ _ := by change 16*SV w*n*exp (-rate*t)+SV w ≤ 17*SV w*n*exp (-rate*t);nlinarith [mul_le_mul_of_nonneg_left hfee hV]

open KernelCoeff1

/-- Uniform far-tail estimate for the true signed-interval Selberg expansion at `W=w²`. The
coefficient `weight` is the actual unnormalized Selberg weight; in particular no `G` factor is
missing from the bound. Applicable to any subcollection of deep queried pairs. -/
theorem far_tail (ε:ℝ) (he:0<ε) : ∀ᶠ T:ℝ in atTop, ∀ {w R Y:ℕ}, 2^128≤w → 1≤R → R^2≤Y →
    log R ≤ (w^2:ℕ) → ∀ (a:ℤ) (P:Finset ℕ), (∀ p∈P,p.Prime ∧ w^2<p) → ∀ S:Finset (ℕ×ℕ),
    S⊆moduli P R ×ˢ moduli P R → (∀ v∈S, T≤depth (log w) ((Y:ℝ)/v.1.lcm v.2)) →
    ∑ v∈S, |weight P R v.1.primeFactors * weight P R v.2.primeFactors * rowError w Y a (v.1.lcm v.2)| ≤
      ε * Y * log w * (SV w)^2 := by
  let ν:=1/(3*exp 48)
  have hν:0<ν:=by dsimp [ν];positivity
  have hs := small_tail rate 512 (2^2*(1+512)) 17 ν ε scalar_pos (by norm_num) (by norm_num) (by norm_num) hν he
  filter_upwards [hs,eventually_ge_atTop (1024:ℝ)] with T hT hT₀
  intro w R Y hw hR hRY hlog a P hP S hS hdepth
  have hw3:3≤w:=(by decide: 3≤(2:ℕ)^128).trans hw
  have hw9:9≤w^2:=Nat.pow_le_pow_left hw3 2
  have hL1:1≤log (w:ℝ):=(le_log_iff_exp_le (by exact_mod_cast lt_of_lt_of_le (by decide:0<3) hw3)).mpr (exp_one_lt_three.le.trans (by exact_mod_cast hw3))
  have hrate : rate ≤4*log (w:ℝ) :=by dsimp [rate];linarith [log_le_self (by norm_num:0≤(2:ℝ))]
  have hY:0<Y:=(pow_pos (show 0<R from hR) 2).trans_le hRY
  let hSQ := coefRough (w^2)
  have hdv:∀ n∈hSQ,∀ g:ℕ,g ∣ n → g∈hSQ := fun n hn g hg p hp hpg=>hn p hp (hpg.trans hg)
  have hp':∀ p∈P,p.Prime:=fun p hp=>(hP p hp).1
  have hr':∀ p∈P,w^2<p:=fun p hp=>(hP p hp).2
  have hφ:∀ n∈bank hSQ R,(n:ℝ)/n.totient≤2:=fun n hn=>
    rough_totient_le_two_nat hw9 (mem_bank.mp hn).1 (Nat.cast_le.mp (mem_bank.mp hn).2.1) hlog (mem_bank.mp hn).2.2
  have ham:= supportedWeight_arm hp' hr' (by norm_num :0≤(512:ℝ)) hL1 hR (by norm_num :0≤(2:ℝ)) (cumulative_rough_sq hw) hφ
  have hdom : moduli P R⊆bank hSQ R:=moduli_subset_coefBank hp' hr' le_rfl
  have hB:S⊆bank hSQ R ×ˢ bank hSQ R:= hS.trans (Finset.product_subset_product hdom hdom)
  have herr := fun v (hv:v∈S) => by
    have hm:0<v.1.lcm v.2 :=Nat.lcm_pos (mem_bank.mp (mem_product.mp (hB hv)).1).1 (mem_bank.mp (mem_product.mp (hB hv)).2).1
    have hc:∀ p∈(w^2).primesLE,(v.1.lcm v.2).Coprime p :=by
      intro p hp;have hpp:=Nat.prime_of_mem_primesLE hp
      rw [Nat.coprime_comm,hpp.coprime_iff_not_dvd]; exact hpp.not_dvd_lcm ((mem_bank.mp (mem_product.mp (hB hv)).1).2.2 p hp) ((mem_bank.mp (mem_product.mp (hB hv)).2).2.2 p hp)
    exact row_error_bound a hw3 hm hY hc (hT₀.trans (hdepth v hv))
  have H:=hT hdv (by exact_mod_cast hR : 1≤(R:ℝ)) (by exact_mod_cast hRY : (R:ℝ)^2≤Y) hL1 hrate (sv_nonnegative w)
    (mertens_lower_sq hw3) (cumulative_rough_sq hw) _ _ ham ham (fun v=>rowError w Y a (v.1.lcm v.2)) S hB hdepth herr
  refine le_trans (le_of_eq ?_) H
  apply sum_congr rfl;intro v hv;obtain ⟨h₁,h₂⟩:=mem_product.mp (hS hv);rw [supportedWeight_eq h₁,supportedWeight_eq h₂]

end Erdos970.Deep7
#print axioms Erdos970.Deep7.far_tail
