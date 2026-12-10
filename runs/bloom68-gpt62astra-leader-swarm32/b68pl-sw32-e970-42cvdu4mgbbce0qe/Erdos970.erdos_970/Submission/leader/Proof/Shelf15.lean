import FormalConjecturesUtil
import Submission.Proof.DiagLink10

/-! First and exponential moment bounds for a sparse-sieve width with additive budget.
The input is its moment differential system on [0,1]; no arithmetic typicality is assumed
in these calculus lemmas. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Shelf15
open Set Real

private def unitI := Icc (0:ℝ) 1
private def unitO := Ioo (0:ℝ) 1

private theorem cmp {f g : ℝ → ℝ} (cf : ContinuousOn f unitI) (cg : ContinuousOn g unitI)
    (hb : f 0 ≤ g 0)
    (hd : ∀ x ∈ unitO, ∃ v : ℝ, HasDerivAt (fun x => g x - f x) v x ∧ 0 ≤ v) :
    ∀ x ∈ unitI, f x ≤ g x := by
  have hmono : MonotoneOn (fun x ↦ g x - f x) unitI :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (cg.sub cf)
      (fun x hx ↦ ((hd x (by simpa [unitI, unitO] using hx)).choose_spec.1).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        obtain ⟨v,hv,hp⟩ := hd x (by simpa [unitI,unitO] using hx)
        exact hv.deriv.symm ▸ hp)
  intro x hx
  have hl := hmono (a := 0) (by simp [unitI]) hx hx.1
  linarith

private noncomputable def upper0 (x : ℝ) := (Real.log (1+x) + x/(1+x))/2
private noncomputable def upper1 (x : ℝ) := x/2 + (x-1)*Real.log (1+x)/2 - (Real.log (1+x))^2/4

private theorem aux0 {x : ℝ} (h : 0 < 1+x) :
    HasDerivAt upper0 ((1 - x/(2*(1+x)))/(1+x)) x := by
  have hl := ((hasDerivAt_id x).const_add 1).log h.ne'
  have hq := (hasDerivAt_id x).div ((hasDerivAt_id x).const_add 1) h.ne'
  convert! ((hl.add hq).div_const 2) using 1
  simp only [id_eq]; field_simp; ring

private theorem aux1 {x : ℝ} (h : 0 < 1+x) :
    HasDerivAt upper1 (x/(1+x)*(1+Real.log (1+x)/2)) x := by
  have hl := ((hasDerivAt_id x).const_add 1).log h.ne'
  have hx := hasDerivAt_id x
  convert! ((hx.div_const 2).add (((hx.sub_const 1).mul hl).div_const 2)).sub ((hl.pow 2).div_const 4) using 1
  simp only [id_eq]; field_simp; ring

/-- The boundary jump A may be bounded on just the triangular strip r>s/2;
    the bound on the first budget moment still improves strictly on 0.760. -/
theorem first {A m0 m1 : ℝ → ℝ} (h00 : m0 0=0) (h10 : m1 0=0)
    (c0 : ContinuousOn m0 (Icc 0 1)) (c1 : ContinuousOn m1 (Icc 0 1))
    (d0 : ∀ s ∈ Ioo 0 1, HasDerivAt m0 (A s + m0 s/(1+s)) s)
    (d1 : ∀ s ∈ Ioo 0 1, HasDerivAt m1 (s*A s + (s*m0 s + m1 s)/(1+s)) s)
    (hA : ∀ s ∈ Ioo 0 1, A s ≤ 1-s/(2*(1+s))) :
    m1 1 ≤ 1 - (Real.log 2)^2/2 := by
  have hden (x : ℝ) (h : x ∈ unitI) : 0 < 1+x := by linarith [h.1]
  have cden : ContinuousOn (fun x : ℝ => 1+x) unitI := continuous_const.continuousOn.add continuous_id.continuousOn
  have bound0 : ∀ s ∈ unitI, m0 s/(1+s) ≤ upper0 s := cmp (c0.div cden fun x hx => (hden x hx).ne')
    (fun x hx ↦ (aux0 (hden x hx)).continuousAt.continuousWithinAt) (by simp [h00,upper0])
    (fun x hx ↦ by
      have H : 0 < 1+x := by linarith [hx.1]
      refine ⟨_,(aux0 H).sub ((d0 x hx).div ((hasDerivAt_id x).const_add 1) H.ne'),?_⟩
      have ha := hA x hx
      field_simp at ha ⊢
      nlinarith)
  have bound1 : ∀ s ∈ unitI, m1 s/(1+s) ≤ upper1 s := cmp (c1.div cden fun x hx => (hden x hx).ne')
    (fun x hx ↦ (aux1 (hden x hx)).continuousAt.continuousWithinAt) (by simp [h10,upper1])
    (fun x hx ↦ by
      have H : 0 < 1+x := by linarith [hx.1]
      refine ⟨_,(aux1 H).sub ((d1 x hx).div ((hasDerivAt_id x).const_add 1) H.ne'),?_⟩
      have ha := hA x hx
      have hb := bound0 x ⟨hx.1.le,hx.2.le⟩
      dsimp [upper0] at hb
      have q : A x + m0 x / (1+x) ≤ 1+log (1+x)/2 := by
        field_simp at ha hb ⊢; linarith
      have pos := mul_nonneg (div_nonneg hx.1.le H.le) (sub_nonneg.mpr q)
      convert! pos using 1; field_simp; ring)
  have h := bound1 1 ⟨by norm_num,by norm_num⟩
  norm_num [upper1] at h
  linarith

private noncomputable def ig (x : ℝ) := ((5-2*x)*exp (2*x) - 5)/8
private theorem dig (s : ℝ) : HasDerivAt ig (exp (2*s)*(1-s/2)) s := by
  have ds := (hasDerivAt_id s).const_mul 2
  convert! (((ds.const_sub 5).mul ds.exp).sub_const 5).div_const 8 using 1
  simp only [id_eq]; ring

/-- Exponential budget for the shifted polynomial tails. -/
theorem expMoment {A E : ℝ → ℝ} (h0 : E 0=0) (he : ∀ s ∈ Icc 0 1, 0 ≤ E s)
    (cE : ContinuousOn E (Icc 0 1))
    (dE : ∀ s ∈ Ioo 0 1, HasDerivAt E (exp (2*s)*(A s + E s/(1+s))) s)
    (hA : ∀ s ∈ Ioo 0 1, A s ≤ 1) : E 1 ≤ 16 := by
  have hi : ContinuousOn ig unitI := fun x _ ↦ (dig x).continuousAt.continuousWithinAt
  have hi0 : ig 0 = 0 := by norm_num [ig]
  have b : ∀ x ∈ unitI, (2 + E x)*exp (-(ig x)) ≤ 2 := cmp
    ((continuousOn_const.add cE).mul (Real.continuous_exp.comp_continuousOn hi.neg))
    continuousOn_const (by simp [h0,hi0]) (fun s hs ↦ by
      have ds := ((dE s hs).const_add 2).mul (dig s).neg.exp
      refine ⟨_,ds.const_sub 2,?_⟩
      have hs0 := hs.1.le
      have hs1 := hs.2.le
      have hden : 0 < 1+s := by linarith
      have hse := he s ⟨hs0,hs1⟩
      have hdiv : E s/(1+s) ≤ E s*(1-s/2) := by
        apply (div_le_iff₀ hden).2
        nlinarith [mul_nonneg hse (mul_nonneg hs0 (sub_nonneg.mpr hs1))]
      have ha : A s + E s/(1+s) ≤ (2+E s)*(1-s/2) := by linarith [hA s hs]
      have hh := mul_nonneg (mul_nonneg (exp_pos (2*s)).le (exp_pos (-(ig s))).le) (sub_nonneg.mpr ha)
      convert! hh using 1; simp only [Pi.neg_apply]; ring)
  have h := b 1 ⟨by norm_num,by norm_num⟩
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at h
  have he2 : exp 2 < (74:ℝ)/10 := by
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith [mul_self_lt_mul_self (exp_pos 1).le (show exp 1 < 2719/1000 by linarith [Real.exp_one_lt_d9])]
  have hI : ig 1 ≤ 2+3/20 := by norm_num [ig]; linarith
  have hfrac := exp_bound_div_one_sub_of_interval (show (0:ℝ) ≤ 3/20 by norm_num) (show (3:ℝ)/20 < 1 by norm_num)
  have hU : exp (ig 1) < 9 := by
    apply (exp_le_exp.mpr hI).trans_lt
    rw [exp_add]
    calc
      _ ≤ (74:ℝ)/10 * (1/(1-3/20)) := mul_le_mul he2.le hfrac (exp_pos _).le (by norm_num)
      _ < _ := by norm_num
  linarith

/-- Uniform envelope for polynomial growth after a positive shift, against exp(2t). -/
private theorem expEnvelope {n : ℕ} (hn : 0<n) {x a : ℝ} (hx : a ≤ x) :
    (x-a)^n ≤ ((n:ℝ)/2)^n * exp (-2*a-n) * exp (2*x) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let y := 2*(x-a)/(n:ℝ)
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have h : y ≤ exp (y-1) := by linarith [add_one_le_exp (y-1)]
  have hw := pow_le_pow_left₀ hy h n
  have hm : (x-a) = ((n:ℝ)/2)*y := by dsimp [y]; field_simp
  rw [hm,mul_pow, mul_assoc]
  gcongr
  rw [← exp_add]
  rw [← exp_nat_mul] at hw
  convert! hw using 2
  dsimp [y]; field_simp; ring

private theorem posEnvelope {n : ℕ} (hn : 0<n) (x a : ℝ) :
    (max (x-a) 0)^n ≤ ((n:ℝ)/2)^n * exp (-2*a-n) * exp (2*x) := by
  by_cases H : a ≤ x
  · simpa [max_eq_left (sub_nonneg.mpr H)] using expEnvelope hn H
  · rw [max_eq_right (by linarith : x-a≤0),zero_pow hn.ne']; positivity

noncomputable def rho (t : ℝ) := t + 3/4*(max (t-2) 0)^2 + 1/8*(max (t-4) 0)^3 + 1/192*(max (t-6) 0)^4

private theorem expNegNat (n : ℕ) : exp (-(n:ℝ)) ≤ (0.368:ℝ)^n := by
  rw [show -(n:ℝ)=(n:ℝ)*(-1) by ring,exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (by linarith [Real.exp_neg_one_lt_d9]) n

/-- Replacement for the delayed rough-harmonic convolution, using one exponential tilt. -/
theorem rho_le (t : ℝ) : rho t ≤ t + (19/10000)*exp (2*t) := by
  have a := posEnvelope (by norm_num : 0 < 2) t 2
  have b := posEnvelope (by norm_num : 0 < 3) t 4
  have c := posEnvelope (by norm_num : 0 < 4) t 6
  norm_num at a b c
  have A := expNegNat 6; have B := expNegNat 11; have C := expNegNat 16
  norm_num only [Nat.cast_ofNat] at A B C
  have e := (exp_pos (2*t)).le
  dsimp [rho]
  linarith [mul_le_mul_of_nonneg_right A e,mul_le_mul_of_nonneg_right B e,mul_le_mul_of_nonneg_right C e]

/-- A modest effective bound on the Mertens constant suffices for this budget. -/
theorem mertens_le : exp (-Real.eulerMascheroniConstant) ≤ 0.585 := by
  have hc := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 15
  norm_num [eulerMascheroniSeq] at hc
  have hl : log 16 = 4* log 2 := by rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]; norm_num
  rw [hl] at hc
  have hg : 0.54 < Real.eulerMascheroniConstant := by linarith [Real.log_two_lt_d9]
  have ht := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (0.54:ℝ)) 4
  norm_num [Finset.sum_range_succ] at ht
  rw [Real.exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]
  have hm := exp_le_exp.mpr hg.le
  linarith

/-- Insert the first/exp moment budgets into the one-third split threshold.
The 1/4 correction uses an independent 1/2 target in the uncertain t<1 slice. -/
theorem strict_saving (m E : ℝ) (hm : m ≤ 1 - (log 2)^2/2) (hE : E ≤ 16) :
    2/(log 2 + 1/2) < 2 - exp (-Real.eulerMascheroniConstant)*(m - 1/4 + (19/10000)*E) := by
  have hlog : (0.693 : ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
  have hcc : m - 1/4 + (19/10000)*E ≤ 0.542 := by
    nlinarith [pow_le_pow_left₀ (by norm_num : 0≤(0.693:ℝ)) hlog 2]
  have hh : exp (-eulerMascheroniConstant)*(m - 1/4 + (19/10000)*E) ≤ 0.585*0.542 :=
    (mul_le_mul_of_nonneg_left hcc (exp_pos _).le).trans (mul_le_mul_of_nonneg_right mertens_le (by norm_num))
  have hpos : 0 < log 2 + 1/2 := by linarith
  have hth : 2/(log 2 + 1/2) < (1.68:ℝ) := by apply (div_lt_iff₀ hpos).mpr; linarith
  linarith

#print axioms first
#print axioms expMoment
#print axioms rho_le
#print axioms strict_saving
end Erdos970.Shelf15
