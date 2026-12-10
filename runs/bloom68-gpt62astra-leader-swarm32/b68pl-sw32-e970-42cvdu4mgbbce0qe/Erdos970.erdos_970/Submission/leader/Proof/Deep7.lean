import FormalConjecturesUtil
import Submission.Proof.SplitCore10
/-! Uniform exponential tail bound for the paired Selberg boundary, allowing either cofactor arm to
be short. Only the unweighted cumulative estimate for nonunit rough integers is used. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Finset Real MeasureTheory Filter
namespace Erdos970.Deep7
open scoped Topology

def bank (S:Set ℕ) (X:ℝ) : Finset ℕ := by classical exact (Icc 1 ⌊X⌋₊).filter (· ∈ S)

def Cumulative (S:Set ℕ) (C:ℝ) : Prop := by classical exact ∀ N:ℕ, (((Ioc 1 N).filter (·∈S)).card:ℝ) ≤ C*N

@[simp] lemma mem_bank {S:Set ℕ} {X:ℝ} {n:ℕ}: n∈bank S X ↔ 0<n ∧ (n:ℝ)≤X ∧ n∈S := by
  classical
  simp only [bank,mem_filter,mem_Icc];constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩;refine ⟨h₁,?_,h₃⟩
    exact (Nat.le_floor_iff ((Nat.pos_of_floor_pos (Nat.lt_of_lt_of_le h₁ h₂)).le)).mp h₂
  · rintro ⟨h₁,h₂,h₃⟩;exact ⟨⟨h₁,Nat.le_floor h₂⟩,h₃⟩

private lemma sum_power {S:Set ℕ} {C:ℝ} (h:Cumulative S C) (hC:0≤C) {X:ℝ} (hX:1≤X)
    (v:ℝ) (hv:v≤0) :
    ∑ n∈bank S X, (n:ℝ)^v ≤ 1+C*(X^(v+1) - v*(∫ t:ℝ in (1:ℝ)..X,t^v)) := by
  classical
  let c (n:ℕ):ℝ := if 1<n ∧ n∈S then 1 else 0
  have hc0:c 0=0:=by simp [c]
  have hpos:0<X:=by linarith
  have hp : ∀ t:ℝ,1≤t→ ∑ n∈Icc 0 ⌊t⌋₊,c n ≤ C*t := by
    intro t ht
    have he:(Icc 0 ⌊t⌋₊).filter (fun n=>1<n ∧ n∈S)=(Ioc 1 ⌊t⌋₊).filter (·∈S) :=by ext n;simp;tauto
    simp only [c,sum_boole,he];exact (h _).trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) hC)
  have hd (x:ℝ) (hx:x∈Set.Icc (1:ℝ) X) := Real.hasDerivAt_rpow_const (p:=v) (Or.inl (show x≠0 by linarith [hx.1]))
  have hi₀ (e:ℝ): IntegrableOn (fun x:ℝ=>x^e) (Set.Icc 1 X) :=
    (continuousOn_of_forall_continuousAt (fun x hx=> Real.continuousAt_rpow_const x e (Or.inl (by linarith [hx.1])))).integrableOn_Icc
  have hi : IntegrableOn (deriv (fun x:ℝ=>x^v)) (Set.Icc 1 X) :=by
    change IntegrableOn (fun x:ℝ => deriv (fun y:ℝ=>y^v) x) _
    simp_rw [Real.deriv_rpow_const]; exact (hi₀ (v-1)).const_mul v
  have ha:=sum_mul_eq_sub_integral_mul₀ c hc0 X (fun x hx=>(hd x hx).differentiableAt) hi
  have hI := (integrableOn_mul_sum_Icc (m:=0) c zero_le_one hi).mono_set Set.Ioc_subset_Icc_self
  have hlim:IntegrableOn (fun x:ℝ => (v*C)*x^v) (Set.Ioc 1 X) := (hi₀ v |>.mono_set Set.Ioc_subset_Icc_self).const_mul _
  have hInt:=setIntegral_mono_on hlim hI measurableSet_Ioc (fun x (hx:x∈Set.Ioc (1:ℝ) X)=>by
    change (v*C)*x^v ≤ deriv (fun x:ℝ=>x^v) x * _
    rw [Real.deriv_rpow_const,Real.rpow_sub_one (by linarith [hx.1])]
    have hst : (v*(x^v/x)) * (C*x) ≤ _ :=
      mul_le_mul_of_nonpos_left (hp x hx.1.le) (mul_nonpos_of_nonpos_of_nonneg hv (by have := hx.1;positivity))
    refine le_trans (le_of_eq ?_) hst;field_simp [show x≠0 by linarith [hx.1]])
  rw [integral_const_mul,←intervalIntegral.integral_of_le hX] at hInt
  have htotal : ∑ n∈bank S X,(n:ℝ)^v ≤ 1 + ∑ k∈Icc 0 ⌊X⌋₊,(k:ℝ)^v*c k := by
    have he : (Icc 0 ⌊X⌋₊).filter (fun n=>1<n ∧ n∈S) = (bank S X).erase 1 :=by
      ext n;simp only [bank, mem_filter, mem_erase, mem_Icc, zero_le, true_and];grind
    have hsum : ∑ k∈Icc 0 ⌊X⌋₊,(k:ℝ)^v*c k = ∑ n∈(bank S X).erase 1,(n:ℝ)^v :=by
      simp only [c,mul_ite,mul_one,mul_zero,←sum_filter,he]
    rw [hsum];by_cases h1:1∈bank S X
    · rw [← add_sum_erase (bank S X) _ h1];norm_num
    · simp [Finset.erase_eq_of_notMem h1]
  apply htotal.trans;rw [ha,Real.rpow_add_one hpos.ne']
  nlinarith [mul_le_mul_of_nonneg_left (hp X hX) (Real.rpow_nonneg hpos.le v)]

/-- The two one-dimensional estimates needed on opposite sides of the Mellin exponent zero.
They hold for ALL real endpoints, including the short arms. -/
theorem arm {S:Set ℕ} {C:ℝ} (h:Cumulative S C) (hC:0≤C) {η X:ℝ}
    (hη:0<η) (h₁:η≤1) (hX:1≤X) :
    ∑ n∈bank S X, (n:ℝ)^(η-1)/X^η ≤ 1+C*(1+1/η) := by
  have hX0:=zero_lt_one.trans_le hX
  have hpow:=Real.one_le_rpow hX hη.le
  have hpos:=Real.rpow_pos_of_pos hX0 η
  have H:=sum_power h hC hX (η-1) (by linarith)
  rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel,Real.one_rpow] at H
  rw [←Finset.sum_div,div_le_iff₀ hpos]
  apply H.trans
  have hratio : 0≤(X^η-1)/η:=by positivity
  have hratio' : (X^η-1)/η≤X^η/η:=by gcongr;linarith
  have hlim:=mul_le_mul_of_nonneg_left (show -(η-1)*((X^η-1)/η) ≤ X^η/η by nlinarith) hC
  nlinarith [div_mul_cancel₀ (X^η) hη.ne',show X^η/η=(1/η)*X^η by ring]

theorem kernel {S:Set ℕ} {C:ℝ} (h:Cumulative S C) (hC:0≤C) {η X:ℝ}
    (hη:0<η) (h₁:η≤1) (hX:1≤X) :
    ∑ n∈bank S X,(n:ℝ)^(-η-1) ≤ 1+C*(1+2/η) := by
  have hX0:=zero_lt_one.trans_le hX
  have hpow:=Real.rpow_le_one_of_one_le_of_nonpos hX (neg_nonpos.mpr hη.le)
  have hpos:=Real.rpow_pos_of_pos hX0 (-η)
  have H:=sum_power h hC hX (-η-1) (by linarith)
  rw [integral_rpow (Or.inr ⟨by linarith,by rw [Set.uIcc_of_le hX];simp⟩), sub_add_cancel,Real.one_rpow] at H
  apply H.trans;rw [add_le_add_iff_left];apply mul_le_mul_of_nonneg_left _ hC
  have ht : (X^(-η)-1)/(-η) ≤ 1/η := by rw [div_neg,←neg_div,div_le_div_iff_of_pos_right hη];linarith
  have ht0 : 0≤(X^(-η)-1)/(-η):=div_nonneg_of_nonpos (by linarith) (by linarith)
  have H2 := mul_le_mul_of_nonneg_left ht (show 0≤(2:ℝ) by norm_num)
  change X^(-η) - (-η-1)*((X^(-η)-1)/(-η)) ≤ 1+2/η
  rw [show 2/η=2*(1/η) by ring]
  linarith [mul_le_mul_of_nonneg_right h₁ ht0]

private lemma split_cost {R X g m n η:ℝ} (hR:0<R) (hg:0<g) (hm:0< m) (hn:0<n)
    (hX:R^2≤X) (hη:0≤η):
    (X/(g*m*n))^(-η)/(g*m*n) ≤
      g^(-η-1) * ((m^(η-1)/(R/g)^η)*(n^(η-1)/(R/g)^η)) := by
  apply (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos
    (by positivity : 0<R^2/(g*m*n)) (div_le_div_of_nonneg_right hX (by positivity)) (neg_nonpos.mpr hη))
      (by positivity : 0≤ g*m*n)).trans_eq
  rw [Real.rpow_neg (by positivity : 0≤R^2/(g*m*n)),Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity :0≤ g*m) hn.le,Real.mul_rpow hg.le hm.le,
    sq,Real.mul_rpow hR.le hR.le, Real.rpow_sub_one hg.ne',Real.rpow_neg hg.le,
    Real.rpow_sub_one hm.ne',Real.rpow_sub_one hn.ne',Real.div_rpow hR.le hg.le]
  field_simp

private def pack (P:ℕ×ℕ) : Σ _:ℕ, ℕ×ℕ := let g:=P.1.gcd P.2; ⟨g,(P.1/g,P.2/g)⟩
private lemma pack_div (P:ℕ×ℕ) : (pack P).2.1*(pack P).1=P.1 ∧ (pack P).2.2*(pack P).1=P.2 :=
  ⟨Nat.div_mul_cancel (Nat.gcd_dvd_left ..),Nat.div_mul_cancel (Nat.gcd_dvd_right ..)⟩
private lemma pack_inj : Function.Injective pack := by
  intro u v h
  obtain ⟨hu,hu'⟩:=pack_div u;obtain ⟨hv,hv'⟩:=pack_div v
  rw [h] at hu hu';exact Prod.ext (hu.symm.trans hv) (hu'.symm.trans hv')

private def kcost (R η:ℝ) (p:Σ _:ℕ, ℕ×ℕ):ℝ :=
  (p.1:ℝ)^(-η-1)*(((p.2.1:ℝ)^(η-1)/(R/p.1)^η)*((p.2.2:ℝ)^(η-1)/(R/p.1)^η))

/-- Damped sum over all pairs of elements of a divisor-closed natural bank.
The bound is independent of the cutoff and the interval whenever `C = O(η)`. -/
theorem damped {S:Set ℕ} (hdiv:∀ n∈S,∀ g:ℕ,g ∣ n→ g∈S) {C:ℝ} (h:Cumulative S C) (hC:0≤C)
    {R X η:ℝ} (hR:1≤R) (hX:R^2≤X) (hη:0<η) (hη₁:η≤1) :
    ∑ p∈(bank S R ×ˢ bank S R),(X/(p.1.lcm p.2))^(-η)/(p.1.lcm p.2) ≤
      (1+C*(1+2/η))*(1+C*(1+1/η))^2 := by
  classical
  let D:= bank S R;let B (g:ℕ):=bank S (R/g)
  let U:= D.sigma (fun g=>B g ×ˢ B g)
  let f (p:ℕ×ℕ):ℝ:=(X/(p.1.lcm p.2))^(-η)/(p.1.lcm p.2)
  have mpack {p:ℕ×ℕ} (hp:p∈D×ˢD) : pack p∈U := by
    obtain ⟨hu,hv⟩:=mem_product.mp hp
    obtain ⟨hu0,huR,huS⟩:=mem_bank.mp hu
    obtain ⟨hv0,hvR,hvS⟩:=mem_bank.mp hv
    let g:=p.1.gcd p.2
    have hg:0<g:=Nat.gcd_pos_of_pos_left _ hu0
    have hd:g∣p.1:=Nat.gcd_dvd_left ..;have he:g∣p.2:=Nat.gcd_dvd_right ..
    have hb (k:ℕ) (hk:0<k) (hkR:(k:ℝ)≤R) (hkS:k∈S) (hdk:g∣k) : k/g∈B g := by
      refine mem_bank.mpr ⟨Nat.div_pos (Nat.le_of_dvd hk hdk) hg, ?_, hdiv k hkS _ (Nat.div_dvd_of_dvd hdk)⟩
      rw [le_div_iff₀ (Nat.cast_pos.mpr hg),←Nat.cast_mul,Nat.div_mul_cancel hdk];exact hkR
    exact mem_sigma.mpr ⟨mem_bank.mpr ⟨hg,(Nat.cast_le.mpr (Nat.le_of_dvd hu0 hd)).trans huR,hdiv _ huS _ hd⟩,
      mem_product.mpr ⟨hb _ hu0 huR huS hd,hb _ hv0 hvR hvS he⟩⟩
  have kbound {p:ℕ×ℕ} (hp:p∈D×ˢD) : f p ≤ kcost R η (pack p) := by
    obtain ⟨h₁,h₂⟩:=mem_sigma.mp (mpack hp)
    obtain ⟨m₁,m₂⟩:=mem_product.mp h₂
    have hg0:= (mem_bank.mp h₁).1
    have H := split_cost (lt_of_lt_of_le zero_lt_one hR) (Nat.cast_pos.mpr hg0)
      (Nat.cast_pos.mpr (mem_bank.mp m₁).1) (Nat.cast_pos.mpr (mem_bank.mp m₂).1) hX hη.le
    have hd := (pack_div p).1; have he:=(pack_div p).2
    have hx := Nat.gcd_mul_lcm p.1 p.2;change (pack p).1*_=_ at hx
    have heq : (pack p).1 * (pack p).2.1 * (pack p).2.2 = p.1.lcm p.2 := by
      apply Nat.eq_of_mul_eq_mul_left hg0
      rw [hx,←hd,←he];ring
    rw [←Nat.cast_mul,←Nat.cast_mul,heq] at H;exact H
  calc _ ≤ ∑ p∈D×ˢD,kcost R η (pack p) := sum_le_sum fun _ hp=> kbound hp
       _ = ∑ a∈(D×ˢD).image pack,kcost R η a := (sum_image pack_inj.injOn).symm
       _ ≤ ∑ a∈U,kcost R η a := by
         apply sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr (fun _ hp=>mpack hp));intro a _ _;dsimp [kcost];positivity
       _ = ∑ g∈D,(g:ℝ)^(-η-1) * (∑ k∈B g,(k:ℝ)^(η-1)/(R/g)^η)^2 := by
         rw [sum_sigma];apply sum_congr rfl;intro g _
         simp only [kcost,sum_product];rw [sq,sum_mul_sum];simp_rw [mul_sum]
       _ ≤ ∑ g∈D,(g:ℝ)^(-η-1)*(1+C*(1+1/η))^2 := by
         apply sum_le_sum;intro g hg;apply mul_le_mul_of_nonneg_left _ (by positivity);apply pow_le_pow_left₀ (sum_nonneg (fun _ _=>by positivity))
         exact arm h hC hη hη₁ ((one_le_div (Nat.cast_pos.mpr (mem_bank.mp hg).1)).mpr (mem_bank.mp hg).2.1)
       _ ≤ _ := by rw [←sum_mul];exact mul_le_mul_of_nonneg_right (kernel h hC hη hη₁ hR) (by positivity)

/-- Ordinary cofactor kernel, covering the unit mass separately. -/
theorem harmonic {S:Set ℕ} {C:ℝ} (h:Cumulative S C) (hC:0≤C) {X:ℝ} (hX:1≤X) :
    ∑ n∈bank S X,(n:ℝ)⁻¹ ≤ 1+C*(1+log X) := by
  have H:=sum_power h hC hX (-1) (by norm_num)
  simpa [Real.rpow_neg_one,integral_inv (show (0:ℝ)∉ Set.uIcc 1 X by rw [Set.uIcc_of_le hX];simp)] using H

/-- Exponent-scale coordinate (the scale parameter is `L = log w`). -/
def depth (L x:ℝ):ℝ:=log x / L

private lemma decay {c t T:ℝ} (hc:0<c) (ht:0≤t) (hT:T≤t):
    (1+t)^2 * exp (-c*t) ≤ (1+8/c)^2 * exp (-c*T/2) * exp (-c*t/4) := by
  let a:=exp (c*t/8)
  have ha:1≤a:=one_le_exp_iff.mpr (by positivity)
  have ha':1+c*t/8≤a:=by dsimp [a];linarith [add_one_le_exp (c*t/8)]
  have hmul:= (div_le_div_iff_of_pos_right hc).mpr (by linarith : 8*(1+c*t/8)≤8*a)
  have hb : 1+t ≤ (1+8/c)*a := by field_simp [hc.ne'] at hmul ⊢;nlinarith
  have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb 2) (exp_pos (-c*t)).le
  apply h1.trans;rw [mul_pow,mul_assoc,mul_assoc];apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  dsimp only [a];rw [sq,←exp_add,←exp_add,←exp_add,exp_le_exp];nlinarith [mul_le_mul_of_nonneg_left hT hc.le]

/-- The true pair-sum deep-tail consumer. `A` prices the rough cofactor summatory weight for one
Selberg arm, `E` prices one row's exponentially small error. Arbitrary edge subfamilies allowed. -/
theorem pair_tail {S:Set ℕ} (hdiv:∀ n∈S,∀ g:ℕ,g ∣ n → g∈S) {C:ℝ} (h:Cumulative S C) (hC:0≤C)
    {R X L a T A E:ℝ} (hR:1≤R) (hX:R^2≤X) (hL:0<L) (ha:0<a) (haL:a≤4*L)
    (hA:0≤A) (hE:0≤E) (l₀ l₁:ℕ→ℝ) (err:ℕ×ℕ→ℝ)
    (h₀:∀ n∈bank S R,|l₀ n|≤A*(1+depth L (R/n)))
    (h₁:∀ n∈bank S R,|l₁ n|≤A*(1+depth L (R/n)))
    (P:Finset (ℕ×ℕ)) (hP:P⊆bank S R ×ˢ bank S R)
    (hd:∀ p∈P,T≤depth L (X/p.1.lcm p.2))
    (herr:∀ p∈P,|err p| ≤ E*(X/p.1.lcm p.2)*exp (-a*depth L (X/p.1.lcm p.2))) :
    ∑ p∈P,|l₀ p.1*l₁ p.2*err p| ≤
    (A^2*E*X*(1+8/a)^2*exp (-a*T/2)) *
      ((1+C*(1+2/(a/(4*L))))*(1+C*(1+1/(a/(4*L))))^2) := by
  let η:=a/(4*L)
  let B:= A^2*E*X*(1+8/a)^2*exp (-a*T/2)
  have hη:0<η:=by dsimp [η];positivity
  have hη₁:η≤1:=(div_le_one (by positivity)).mpr haL
  have hX0:0<X:=(sq_pos_of_pos (zero_lt_one.trans_le hR)).trans_le hX
  have hB:0≤B:=by dsimp [B];positivity
  let cost (p:ℕ×ℕ):ℝ := (X/p.1.lcm p.2)^(-η)/(p.1.lcm p.2)
  have hcost (p:ℕ×ℕ):0≤cost p:=by dsimp [cost];positivity
  have hterm {p:ℕ×ℕ} (hp:p∈P): |l₀ p.1*l₁ p.2*err p|≤ B*cost p := by
    obtain ⟨hd₁,hd₂⟩:=mem_product.mp (hP hp)
    have hx₁:=mem_bank.mp hd₁;have hx₂:=mem_bank.mp hd₂
    let b:=p.1.lcm p.2
    have hb:0<b:=Nat.lcm_pos hx₁.1 hx₂.1
    have hb0:0<(b:ℝ):=by exact_mod_cast hb
    have hb₁:(b:ℝ)≤p.1*p.2:= by exact_mod_cast Nat.lcm_le_mul hx₁.1 hx₂.1
    have h₁b : R/p.1 ≤ X/b := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hx₁.1) hb0]
      calc _ ≤ R*(p.1*p.2) := mul_le_mul_of_nonneg_left hb₁ (by linarith)
           _ ≤ R^2*p.1 := by nlinarith [mul_le_mul_of_nonneg_left hx₂.2.1 (show 0≤R*p.1 by positivity)]
           _ ≤ _ := by gcongr
    have h₂b : R/p.2 ≤ X/b := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hx₂.1) hb0]
      calc _ ≤ R*(p.1*p.2) := mul_le_mul_of_nonneg_left hb₁ (by linarith)
           _ ≤ R^2*p.2 := by nlinarith [mul_le_mul_of_nonneg_left hx₁.2.1 (show 0≤R*p.2 by positivity)]
           _ ≤ _ := by gcongr
    let t:=depth L (X/b)
    have ht : 0≤t:= div_nonneg (log_nonneg ((one_le_div (Nat.cast_pos.mpr hx₁.1)).mpr hx₁.2.1 |>.trans h₁b)) hL.le
    have hsa : |l₀ p.1|≤A*(1+t) := by apply (h₀ _ hd₁).trans;dsimp [depth,t];gcongr;exact div_pos (zero_lt_one.trans_le hR) (Nat.cast_pos.mpr hx₁.1)
    have hsb : |l₁ p.2|≤A*(1+t) := by apply (h₁ _ hd₂).trans;dsimp [depth,t];gcongr;exact div_pos (zero_lt_one.trans_le hR) (Nat.cast_pos.mpr hx₂.1)
    have hs:=decay ha ht (hd p hp)
    have hres:= mul_le_mul (mul_le_mul hsa hsb (abs_nonneg _) (by positivity)) (herr p hp) (abs_nonneg _) (by positivity)
    simp only [abs_mul]
    apply hres.trans
    change (A*(1+t))*(A*(1+t))*(E*(X/b)*exp (-a*t)) ≤ B*cost p
    have heq : exp (-a*t/4) = (X/(b:ℝ))^(-η) := by
      rw [Real.rpow_def_of_pos (by positivity)];congr 1; dsimp [t,depth,η];ring
    have HH:= mul_le_mul_of_nonneg_left hs (show 0≤A^2*E*(X/b) by positivity)
    dsimp only [B,cost];change _ ≤ _ * ((X/(b:ℝ))^(-η)/b)
    rw [heq] at HH;convert! HH using 1 <;> ring
  calc _ ≤ ∑ p∈P,B*cost p := sum_le_sum (fun _ hp=>hterm hp)
       _ ≤ B*∑ p∈(bank S R ×ˢ bank S R),cost p := by rw [←mul_sum]; apply mul_le_mul_of_nonneg_left _ hB;exact sum_le_sum_of_subset_of_nonneg hP (fun p _ _=> hcost p)
       _ ≤ _ := mul_le_mul_of_nonneg_left (damped hdiv h hC hR hX hη hη₁) hB

/-- Actual cofactor arithmetic: even if one cofactor bank is as short as a singleton, an optimal
masked Selberg arm has an affine envelope in its logarithmic depth. The hypothesis on `l` is the
usual sum over available cofactors, relaxed by dropping the coprimality restriction. -/
theorem arm_coef {S:Set ℕ} {D L R U:ℝ} (hD:0≤D) (hL:1≤L) (hR:1≤R) (hU:0≤U)
    (hC:Cumulative S (D/L)) (hφ:∀ n∈bank S R, (n:ℝ)/n.totient≤U)
    (l:ℕ→ℝ) (hc:∀ n∈bank S R, |l n| ≤ ((n:ℝ)/n.totient)*∑ k∈bank S (R/n), (k.totient:ℝ)⁻¹)
    {n:ℕ} (hn:n∈bank S R) : |l n| ≤ (U^2*(1+D)) * (1+depth L (R/n)) := by
  have hL0:=zero_lt_one.trans_le hL
  obtain ⟨hn0,hnR,-⟩:=mem_bank.mp hn
  have hn0':0<(n:ℝ):=Nat.cast_pos.mpr hn0
  have hY0:1≤R/n:=(one_le_div hn0').mpr hnR
  have hY:R/n≤R:=(div_le_self (by linarith) (by exact_mod_cast hn0))
  have hC' := harmonic hC (by positivity) hY0
  have hdiff : D/L ≤ D := div_le_self hD hL
  let u:=depth L (R/n)
  have hu:0≤u:=div_nonneg (log_nonneg hY0) hL0.le
  have hc' : ∑ k∈bank S (R/n),(k.totient:ℝ)⁻¹ ≤ U*(1+D)*(1+u) := by
    calc _ ≤ ∑ k∈bank S (R/n),U*(k:ℝ)⁻¹ := by
           apply sum_le_sum;intro k hk
           obtain ⟨hk0,hkY,hkS⟩:=mem_bank.mp hk
           have :=hφ k (mem_bank.mpr ⟨hk0,hkY.trans hY,hkS⟩)
           rw [←div_eq_mul_inv,le_div_iff₀ (Nat.cast_pos.mpr hk0),mul_comm,←div_eq_mul_inv]
           exact this
         _ ≤ _ := by
           rw [←mul_sum,mul_assoc];apply mul_le_mul_of_nonneg_left _ hU
           apply hC'.trans
           rw [show (D/L)*(1+log (R/n))=D/L+D*u by dsimp [u,depth];ring];nlinarith
  apply (hc n hn).trans
  exact (mul_le_mul (hφ n hn) hc' (sum_nonneg (fun k _=>by positivity)) hU).trans_eq (by ring)

/-- Any prescribed fraction of the secondary scale can be spent on all deep pairs, with a cutoff
depending only on fixed absolute estimates, not on the actual bank, interval, or phases. -/
theorem small_tail (a D A E ν ε:ℝ) (ha:0<a) (hD:0≤D) (hA:0≤A) (hE:0≤E) (hν:0<ν) (he:0<ε) :
    ∀ᶠ T:ℝ in atTop, ∀ {S:Set ℕ}, (∀ n∈S,∀ g:ℕ,g ∣ n → g∈S) → ∀ {R X L V:ℝ},
    1≤R → R^2≤X → 1≤L → a≤4*L → 0≤V → ν≤L*V → Cumulative S (D/L) →
    ∀ l₀ l₁:ℕ→ℝ, (∀ n∈bank S R, |l₀ n|≤A*(1+depth L (R/n))) →
    (∀ n∈bank S R, |l₁ n|≤A*(1+depth L (R/n))) → ∀ (err:ℕ×ℕ→ℝ) (P:Finset (ℕ×ℕ)),
    P⊆bank S R ×ˢ bank S R → (∀ p∈P,T≤depth L (X/p.1.lcm p.2)) →
    (∀ p∈P, |err p|≤E*V*(X/p.1.lcm p.2)*exp (-a*depth L (X/p.1.lcm p.2))) →
    ∑ p∈P, |l₀ p.1*l₁ p.2*err p| ≤ ε * X * L * V^2 := by
  let K:=A^2*E*(1+8/a)^2 * ((1+D*(1+8/a))*(1+D*(1+4/a))^2)
  have hlim : Tendsto (fun T:ℝ=>K*exp ((-a/2)*T)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -a/2<0))).const_mul K
  filter_upwards [hlim.eventually_lt_const (mul_pos he hν)] with T ht
  intro S hd R X L V hR hRX hL haL hV hvm hc l₀ l₁ hl₀ hl₁ err P hP hdepth herr
  have hX:0<X:=(sq_pos_of_pos (zero_lt_one.trans_le hR)).trans_le hRX
  have hL0:=zero_lt_one.trans_le hL
  have H:=pair_tail hd hc (by positivity) hR hRX hL0 ha haL hA (mul_nonneg hE hV) l₀ l₁ err hl₀ hl₁ P hP hdepth herr
  apply H.trans
  have H₁(k:ℝ): (D/L)*(1+k/(a/(4*L))) ≤ D*(1+4*k/a) := by
    rw [show (D/L)*(1+k/(a/(4*L)))=D/L+D*(4*k/a) by field_simp];linarith [div_le_self hD hL]
  have Hp : (1+D/L*(1+2/(a/(4*L))))*(1+D/L*(1+1/(a/(4*L))))^2
      ≤ (1+D*(1+8/a))*(1+D*(1+4/a))^2 := by
    apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) _ 2) (by positivity) (by positivity)
    · nlinarith only [H₁ 2]
    · nlinarith only [H₁ 1]
  have fee := mul_le_mul_of_nonneg_right (ht.le.trans (mul_le_mul_of_nonneg_left hvm he.le)) (mul_nonneg hX.le hV)
  apply (mul_le_mul_of_nonneg_left Hp (by positivity)).trans
  dsimp only [K] at fee;convert! fee using 1 <;> ring_nf
