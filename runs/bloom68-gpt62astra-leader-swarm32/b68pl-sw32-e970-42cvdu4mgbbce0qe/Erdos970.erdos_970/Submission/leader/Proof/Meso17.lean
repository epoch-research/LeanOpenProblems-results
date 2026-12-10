import FormalConjecturesUtil
/-! Explicit separated prime-tag shelves at factorial scales.  A prime-shell reciprocal
lower bound is proved with the elementary Chebyshev functions only. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Meso17
open Finset Filter
open scoped Topology
noncomputable section

/-- A shell `2 B² < p ≤ 16 B²` has Chebyshev mass at least `2 B²`. -/
theorem theta_shell {B:ℕ} (hB:10^9≤B) :
    2*(B:ℝ)^2 ≤ ∑ p ∈ ((16*B^2).primesLE\(2*B^2).primesLE:Finset ℕ), Real.log (p:ℝ) := by
  let b:ℝ:=B
  have hb : (10^9:ℝ)≤b := by dsimp [b]; exact_mod_cast hB
  have b0 : 0<b := by linarith
  have b1 : 1≤b := by linarith
  have LB : Real.log b ≤ b/1000 := by
    have h:= Real.log_le_sub_one_of_pos (show (0:ℝ)<b/10000 by positivity)
    rw [Real.log_div b0.ne' (by norm_num)] at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10000)]
  have L : Real.log (16*b^2)≤b/100 := by
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)]
  have L' : Real.log (16*b^2+1)≤b/100 := by
    apply (Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (b-1)] : 16*b^2+1≤32*b^2)).trans
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)]
  let Q:=(16*B^2).primesLE\(2*B^2).primesLE
  have hsm:=Chebyshev.theta_le_log4_mul_x (show 0≤2*b^2 by positivity)
  have hlg:=Chebyshev.theta_ge (16*B^2)
  push_cast at hlg
  change 16*b^2*Real.log 2 - Real.log (16*b^2+1) - 2*Real.sqrt (16*b^2)*Real.log (16*b^2) ≤ _ at hlg
  rw [show 16*b^2=(4*b)^2 by ring, Real.sqrt_sq (by positivity), show (4*b)^2=16*b^2 by ring] at hlg
  have hlo : 6*b^2 ≤ Chebyshev.theta (16*b^2) := by
    nlinarith [mul_le_mul_of_nonneg_left (show (1/2:ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) (sq_nonneg b), mul_le_mul_of_nonneg_left L b0.le, mul_le_mul_of_nonneg_left b1 b0.le]
  have hup : Chebyshev.theta (2*b^2) ≤ 4*b^2 := by
    have l4 : Real.log 4 ≤ 2 := by rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
    exact hsm.trans (by nlinarith [mul_le_mul_of_nonneg_right l4 (sq_nonneg b)])
  have eq : (∑p∈Q,Real.log (p:ℝ)) = Chebyshev.theta (16*b^2) - Chebyshev.theta (2*b^2) := by
    have hsub := Nat.primesLE_mono (show 2*B^2 ≤ 16*B^2 by omega)
    simpa only [Q,b,← Chebyshev.theta_eq_sum_primesLE_log,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      (sum_sdiff_eq_sub (f:=fun p:ℕ=>Real.log (p:ℝ)) hsub)
  rw [eq]; linarith

def shell (t:ℕ) := (16*(4^t)^2).primesLE\(2*(4^t)^2).primesLE

theorem shell_info {p t:ℕ} (hp:p∈shell t) : p.Prime ∧ 2*16^t < p ∧ p≤16^(t+1) := by
  obtain ⟨h1,h2⟩:=mem_sdiff.mp hp
  have h:=Nat.mem_primesLE.mp h1
  have eq : (4^t)^2=16^t := by rw [←pow_mul, Nat.mul_comm t 2, pow_mul]; rfl
  have l : 2*(4^t)^2 < p := lt_of_not_ge (fun e=>h2 (Nat.mem_primesLE.mpr ⟨e,h.2⟩))
  exact ⟨h.2, by simpa only [eq] using l, by simpa only [eq,pow_succ,mul_comm] using h.1⟩

def harm (A:Finset ℕ) : ℝ := ∑p∈A,(p:ℝ)⁻¹

theorem shell_harm (t:ℕ) (ht:15≤t) : 1 ≤ 32*(t+1:ℝ)*harm (shell t) := by
  have b : 10^9≤4^t := (by decide : 10^9≤4^15) |>.trans (Nat.pow_le_pow_right (by decide) ht)
  have hh:=theta_shell b
  have e : (((4:ℕ)^t:ℕ):ℝ)^2=16^t := by push_cast; rw [←pow_mul,Nat.mul_comm t 2, pow_mul]; norm_num
  change _≤∑p∈shell t,Real.log (p:ℝ) at hh
  rw [e] at hh
  have unit : ∀p∈shell t, Real.log p ≤ (4*(t+1:ℝ)*16^(t+1))*(p:ℝ)⁻¹ := by
    intro p hp
    obtain ⟨pr,_,hi⟩:=shell_info hp
    have p0:0<(p:ℝ) := by exact_mod_cast pr.pos
    have hp': (p:ℝ) ≤ 16^(t+1) := by exact_mod_cast hi
    have logp : Real.log p≤4*(t+1:ℝ) := by
      apply (Real.log_le_log p0 hp').trans
      rw [Real.log_pow,show (16:ℝ)=(2:ℝ)^4 by norm_num,Real.log_pow]
      push_cast
      nlinarith [Real.log_two_lt_d9, mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_lt_d9) (show (0:ℝ)≤t by positivity)]
    have h1 : 1 ≤ 16^(t+1)*(p:ℝ)⁻¹ := by rwa [← div_eq_mul_inv,one_le_div p0]
    calc _ ≤ 4*(t+1:ℝ)*1 := by simpa using logp
         _ ≤ 4*(t+1:ℝ)*(16^(t+1)*(p:ℝ)⁻¹) := mul_le_mul_of_nonneg_left h1 (by positivity)
         _=_ := by ring
  have hu: (∑p∈shell t, Real.log (p:ℝ)) ≤ (4*(t+1:ℝ)*16^(t+1))*harm (shell t) := by
    rw [harm,mul_sum]; exact sum_le_sum unit
  have h:=hh.trans hu
  apply le_of_mul_le_mul_left (a:=(2:ℝ)*16^t) _ (by positivity)
  rw [pow_succ] at h
  nlinarith only [h]

lemma disj {i j:ℕ} (hn:i≠j) : Disjoint (shell i) (shell j) := by
  apply disjoint_left.mpr
  intro p pi pj
  obtain ⟨_,a,b⟩:=shell_info pi; obtain ⟨_,c,d⟩:=shell_info pj
  rcases lt_or_gt_of_ne hn with h|h
  · have := Nat.pow_le_pow_right (by decide : 0<16) (Nat.succ_le_iff.mpr h); omega
  · have := Nat.pow_le_pow_right (by decide : 0<16) (Nat.succ_le_iff.mpr h); omega

def shells (lo hi:ℕ) := (Ico lo hi).biUnion shell

theorem shells_mass (lo hi:ℕ) : harm (shells lo hi)=∑ i∈Ico lo hi,harm (shell i) := by
  classical
  unfold harm shells
  rw [sum_biUnion (fun _ _ _ _ hn=>disj hn)]

theorem doubling {s:ℕ} (h:15 ≤ s) : 1 ≤ 64*harm (shells s (2*s)) := by
  rw [shells_mass,mul_sum]
  have s0 : (0:ℝ)<s := by exact_mod_cast (show 0 < s by omega)
  calc (1:ℝ)= ∑ _∈Ico s (2*s),(s:ℝ)⁻¹ := by simp [show 2*s-s = s by omega,s0.ne']
       _≤_ := by
         apply sum_le_sum
         intro i hi
         obtain ⟨h1,h2⟩:=mem_Ico.mp hi
         have hh:=shell_harm i (h.trans h1)
         rw [←one_div, div_le_iff₀ s0]
         have hn : 0≤harm (shell i) := sum_nonneg (fun _ _=>by positivity)
         have hh' : (i:ℝ)+1≤2*s := by exact_mod_cast Nat.succ_le_iff.mpr h2
         nlinarith only [hh,mul_le_mul_of_nonneg_right hh' hn]

/-- Prime reciprocal mass on long unions; one unit per fixed 64 doublings of the exponent. -/
theorem many_doublings (R:ℕ) (s:ℕ) (h:15 ≤ s) (hi:ℕ) (bound:2^R*s≤hi) :
    (R:ℝ) ≤ 64*harm (shells s hi) := by
  induction R generalizing s with
  | zero => rw [Nat.cast_zero]; exact mul_nonneg (by positivity) (sum_nonneg (fun _ _=>by positivity))
  | succ R ih =>
    have b' : 2^R*(2*s)≤hi := by rwa [←Nat.mul_assoc,←pow_succ]
    have b2 : 2*s≤hi := (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)).trans b'
    have h1 := doubling h
    have h2 := ih (2*s) (by omega) b'
    rw [shells_mass,←sum_Ico_consecutive _ (by omega:s≤2*s) b2]
    rw [shells_mass] at h1 h2
    push_cast; linarith

/-- The prime labels, their extremal sizes, and the outer interval height. -/
def tags (a n:ℕ) := shells (n+a).factorial (n+a+1).factorial
def lower (a n:ℕ) := 16^(n+a).factorial
def upper (a n:ℕ) := 16^(n+a+1).factorial
def head (n:ℕ) := 2^(n+16).factorial
def wheel (n:ℕ) := n.factorial

lemma tags_spec {a n p:ℕ} (hp:p∈tags a n) : p.Prime ∧ lower a n < p ∧ p≤upper a n := by
  obtain ⟨j,hj,hp'⟩:=mem_biUnion.mp hp
  obtain ⟨h1,h2⟩:=mem_Ico.mp hj
  obtain ⟨pr,lo,hi⟩:=shell_info hp'
  exact ⟨pr,(Nat.pow_le_pow_right (by decide : 0<16) h1).trans_lt (by omega),hi.trans (Nat.pow_le_pow_right (by decide) (Nat.succ_le_iff.mpr h2))⟩

theorem tags_mass_tendsto (a:ℕ) : Tendsto (fun n=>harm (tags a n)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro z
  obtain ⟨Z,hZ⟩:=exists_nat_ge (64*z)
  filter_upwards [eventually_ge_atTop (max (2^Z) 15)] with n hn
  have h1 : 15≤(n+a).factorial := (by omega:15≤n+a) |>.trans (n+a).self_le_factorial
  have h2 : 2^Z*(n+a).factorial≤(n+a+1).factorial := by
    rw [Nat.factorial_succ]; exact Nat.mul_le_mul_right _ (by omega)
  have h:=many_doublings Z _ h1 _ h2
  change z≤harm (shells (n+a).factorial (n+a+1).factorial)
  linarith

private lemma fact_gap {a b:ℕ} (h:a<b) (K:ℕ) : ∀ᶠ n:ℕ in atTop, K*(n+a).factorial < (n+b).factorial := by
  filter_upwards [eventually_ge_atTop K] with n hn
  calc _ < (n+a+1)*(n+a).factorial := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.factorial_pos _)
       _ ≤ _ := by rw [←Nat.factorial_succ]; exact Nat.factorial_le (by omega)

/-- Any fixed power of an upper shelf bound is eventually below the next lower bound. -/
theorem above {a b:ℕ} (hab:a+1<b) (K:ℕ) : ∀ᶠ n:ℕ in atTop, (upper a n)^K < lower b n := by
  filter_upwards [fact_gap hab K] with n hn
  unfold upper lower; rw [←pow_mul]; apply Nat.pow_lt_pow_right (by decide)
  simpa only [Nat.add_assoc,Nat.mul_comm] using hn

/-- Subpower with respect to the shortest compatible outer interval; uniform throughout it. -/
theorem small_relative {a:ℕ} (ha:a+1<16) (K:ℕ) : ∀ᶠ n:ℕ in atTop, (upper a n)^K < head n := by
  filter_upwards [fact_gap ha (4*K)] with n hn
  unfold upper head; rw [show 16 = 2^4 by decide,←pow_mul,←pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  simpa only [show (2:ℕ)^4=16 by decide,Nat.add_assoc, Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hn

/-- Every fixed exponential in the small-wheel parameter is absorbed by the lower pivot. -/
theorem above_wheel {a:ℕ} (ha:0<a) (K:ℕ) : ∀ᶠ n:ℕ in atTop,(2:ℕ)^(K*wheel n) < lower a n := by
  filter_upwards [fact_gap ha K] with n hn
  unfold wheel lower; rw [show 16 = 2^4 by decide,←pow_mul]
  apply Nat.pow_lt_pow_right (by decide); simp only [Nat.add_zero] at hn; omega

theorem head_tends : Tendsto head atTop atTop := by
  apply tendsto_atTop.mpr; intro m
  filter_upwards [eventually_ge_atTop m] with n hn
  apply hn.trans
  calc n≤(n+16).factorial := (by omega:n≤n+16) |>.trans (n+16).self_le_factorial
       _≤_ := Nat.le_of_lt (Nat.lt_two_pow_self)

def stage (H:ℕ) := Nat.find ((head_tends.eventually_gt_atTop H).exists)

theorem stage_spec (H:ℕ) (h:head 0 ≤ H) : ∃n,stage H=n+1 ∧ head n≤H ∧ H<head (n+1) := by
  have hy : H<head (stage H)  := Nat.find_spec (p:=fun j=>H<head j) (head_tends.eventually_gt_atTop H).exists
  obtain ⟨n,hn⟩:=Nat.exists_eq_succ_of_ne_zero (show stage H≠0 by intro e; rw [e] at hy; omega)
  exact ⟨n,hn,le_of_not_gt (Nat.find_min (p:=fun j=>H<head j) (head_tends.eventually_gt_atTop H).exists (show n<stage H by omega)),by simpa only [hn] using hy⟩

/-- Value for every height, not just a sparse sequence of factorial endpoints. -/
noncomputable def scale (H:ℕ) := stage H-1

theorem scale_covers (H:ℕ) (h:head 0≤H) : head (scale H)≤H ∧ H<head (scale H+1) := by
  obtain ⟨n,hn,h1,h2⟩:=stage_spec H h
  simpa [scale,hn] using And.intro h1 h2

theorem scale_tends : Tendsto scale atTop atTop := by
  apply tendsto_atTop.mpr; intro m
  filter_upwards [eventually_ge_atTop (max (head 0) (head m))] with H hH
  have ⟨_,h⟩:=scale_covers H (by omega)
  by_contra! en
  have e: head (scale H+1)≤head m := Nat.pow_le_pow_right (by decide) (Nat.factorial_le (by omega:scale H+1+16 ≤ m+16))
  omega

private lemma logfact_upper (n c:ℕ) :
    Real.log ((n+c).factorial:ℝ) ≤ Real.log (n.factorial:ℝ)+(c:ℝ)*Real.log ((n+c:ℝ)+1) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [←Nat.add_assoc,Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
    push_cast
    have e : Real.log ((n:ℝ)+c+1) ≤ Real.log ((n:ℝ)+(c+1)+1) := Real.log_le_log (by positivity) (by linarith)
    linarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) c)]

private lemma logfact_lower {n:ℕ} (hn:2≤n) : (n:ℝ)/6 ≤ Real.log (n.factorial:ℝ) := by
  have d : (2:ℕ)^(n-1) ≤ n.factorial := by
    simpa only [Nat.factorial_one,one_mul,show 1+1=2 by decide,show 1+(n-1)=n by omega] using (Nat.factorial_mul_pow_le_factorial (m:=1) (n:=n-1))
  have e := Real.log_le_log (by positivity:0<(2:ℝ)^(n-1)) (by exact_mod_cast d : (2:ℝ)^(n-1)≤(n.factorial:ℝ))
  rw [Real.log_pow,Nat.cast_sub (by omega),Nat.cast_one] at e
  have nn : (2:ℝ)≤n := by exact_mod_cast hn
  nlinarith [mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_gt_d9) (show 0≤(n:ℝ)-1 by linarith)]

private lemma head_ll (n:ℕ) : Real.log (Real.log (head n:ℝ)) = Real.log ((n+16).factorial:ℝ)+Real.log (Real.log 2) := by
  simp only [head,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  rw [Real.log_mul (by positivity) (by positivity)]

private lemma log_sublinear (c:ℕ) {ε:ℝ} (he:0<ε) :
    ∀ᶠn:ℕ in atTop,Real.log ((n:ℝ)+c+1) ≤ ε*(n:ℝ) := by
  have hlim : Tendsto (fun n:ℕ=>(n:ℝ)+c+1) atTop atTop := by
    apply tendsto_atTop_mono (f:=fun n:ℕ=>(n:ℝ)) _ tendsto_natCast_atTop_atTop
    intro n; linarith [Nat.cast_nonneg (α:=ℝ) c]
  filter_upwards [hlim.eventually (Real.isLittleO_log_id_atTop.def (half_pos he)),eventually_ge_atTop (c+1)] with n hn nb
  have pos : 0≤Real.log ((n:ℝ)+c+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) c])
  simp only [Real.norm_eq_abs,abs_of_nonneg pos,id_eq,abs_of_nonneg (by positivity : 0≤(n:ℝ)+c+1)] at hn
  have bb : (c:ℝ)+1≤n := by exact_mod_cast nb
  nlinarith [mul_nonneg he.le (sub_nonneg.mpr bb)]

/-- The factorial partition is coarse in the size parameter, but its wheel has precisely the
right logarithmic price, even between successive endpoints. -/
theorem wheel_price : Tendsto (fun H:ℕ=>Real.log (wheel (scale H):ℝ)/Real.log (Real.log (H:ℝ))) atTop (𝓝 1) := by
  have lim : Tendsto (fun H:ℕ=>Real.log (Real.log (H:ℝ))/Real.log (wheel (scale H):ℝ)) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro e he
    obtain ⟨M,hM⟩ := exists_nat_gt (24*|Real.log (Real.log 2)|/e)
    filter_upwards [eventually_ge_atTop (head 0),scale_tends.eventually_ge_atTop (max 2 M),
      scale_tends.eventually (log_sublinear 17 (show 0<e/(24*17) by positivity))] with H h0 hn hlog
    obtain ⟨h1,h2⟩:=scale_covers H h0
    generalize heq:scale H=n at *
    have head1 : 1 < (head n:ℝ) := by exact_mod_cast (show 1 < head n from Nat.one_lt_pow (Nat.factorial_ne_zero _) (by decide))
    have Llo:=Real.log_le_log (Real.log_pos head1) (Real.log_le_log (zero_lt_one.trans head1) (by exact_mod_cast h1):(Real.log (head n:ℝ)≤Real.log (H:ℝ)))
    have hH : (1:ℝ)<H := head1.trans_le (by exact_mod_cast h1)
    have Lup:=Real.log_le_log (Real.log_pos hH) (Real.log_le_log (zero_lt_one.trans hH) (by exact_mod_cast h2.le):(Real.log (H:ℝ)≤Real.log (head (n+1):ℝ)))
    rw [head_ll] at Llo Lup
    rw [show n+1+16=n+17 by omega] at Lup
    have chi := logfact_upper n 17
    have clo := Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_add_right n 16) : (n.factorial:ℝ)≤( (n+16).factorial:ℝ))
    have n2:2≤n := (le_max_left ..).trans hn
    have ph:=logfact_lower n2
    have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have ph0 : 0<Real.log (n.factorial:ℝ) := by linarith
    have hM' : (M:ℝ)≤n := by exact_mod_cast (le_max_right 2 M).trans hn
    have hbig : 24*|Real.log (Real.log 2)| < (n:ℝ)*e := (div_lt_iff₀ he).mp (hM.trans_le hM')
    change Real.log ((n:ℝ)+17+1) ≤ e/(24*17)*(n:ℝ) at hlog
    change Real.log ((n+17).factorial:ℝ) ≤ Real.log (n.factorial:ℝ)+17*Real.log ((n:ℝ)+17+1) at chi
    rw [Real.dist_eq,abs_lt]
    change -e < Real.log (Real.log (H:ℝ))/Real.log (n.factorial:ℝ) - 1 ∧ _
    have aa:=abs_le.mp (le_refl |Real.log (Real.log 2)|)
    constructor
    · rw [lt_sub_iff_add_lt,lt_div_iff₀ ph0]
      nlinarith only [Llo,clo,hbig,mul_le_mul_of_nonneg_right ph he.le,aa.1,mul_pos np he]
    · change Real.log (Real.log (H:ℝ))/Real.log (n.factorial:ℝ) - 1 < e
      rw [sub_lt_iff_lt_add,div_lt_iff₀ ph0]
      nlinarith only [Lup,chi,hlog,hbig,mul_le_mul_of_nonneg_right ph he.le,aa.2,mul_pos np he]
  simpa only [inv_div,inv_one] using lim.inv₀ one_ne_zero

lemma card_tags (a n:ℕ) : (tags a n).card ≤ upper a n := by
  have h : tags a n ⊆ Icc 1 (upper a n) := fun _ hp=>mem_Icc.mpr ⟨(tags_spec hp).1.one_le,(tags_spec hp).2.2⟩
  simpa using card_le_card h

/-- The low pivot primes exceed each `exp(K w log² w)`, not only `exp(K w)`. -/
theorem cheap_core (K:ℕ) : ∀ᶠn:ℕ in atTop,
    Real.exp (K*(wheel n:ℝ)*(Real.log (wheel n:ℝ))^2) < lower 5 n := by
  filter_upwards [eventually_ge_atTop (max 2 K)] with n hn
  have n2 : 2≤n := (le_max_left ..).trans hn
  have np : 0<n := by omega
  have b:=Nat.factorial_mul_pow_le_factorial (m:=n) (n:=5)
  have l1 : 0≤Real.log (wheel n:ℝ) := Real.log_natCast_nonneg _
  have l2 : Real.log (wheel n:ℝ) ≤ (n+1:ℝ)^2 := by
    calc _≤Real.log ((n:ℝ)^n) := Real.log_le_log (by dsimp [wheel]; positivity) (by exact_mod_cast n.factorial_le_pow)
         _=(n:ℝ)*Real.log n := Real.log_pow ..
         _≤_ := by nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by exact_mod_cast np : 0<(n:ℝ))) (Nat.cast_nonneg (α:=ℝ) n)]
  have lim: K*(wheel n:ℝ)*(Real.log (wheel n:ℝ))^2 ≤ ((n+5).factorial:ℝ) := by
    calc _ ≤ (n+1:ℝ)*(wheel n:ℝ)*((n+1:ℝ)^2)^2 := by
           apply mul_le_mul (mul_le_mul_of_nonneg_right ?_ (by positivity)) (pow_le_pow_left₀ l1 l2 _) (by positivity) (by positivity)
           exact_mod_cast (show K≤n+1 by omega)
         _=(n.factorial:ℝ)*(n+1)^5 := by unfold wheel; ring
         _≤_ := by exact_mod_cast b
  apply (Real.log_lt_log_iff (by positivity) (by unfold lower; positivity)).mp
  rw [Real.log_exp,lower,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  refine lim.trans_lt ((lt_mul_iff_one_lt_right (by positivity)).mpr ?_)
  rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]
  norm_num1; linarith only [Real.log_two_gt_d9]

/-- Even after taking fixed powers, the number of tags and any fixed polynomial in the
actual sieve cutoff `w^C` can be paid below the smallest compatible outer height. -/
theorem component_budget {a:ℕ} (ha:a+1<16) (U C R K:ℕ) : ∀ᶠn:ℕ in atTop,
    (U*((wheel n)^C+1)^R*((tags a n).card+1)^2)^K < head n := by
  filter_upwards [eventually_ge_atTop (max 2 U),small_relative ha ((1+(C+1)*R+4)*K)] with n hn aff
  let V:=upper a n
  have wV : wheel n≤V := by
    calc n.factorial ≤ (n+a+1).factorial := Nat.factorial_le (by omega)
         _ ≤ _ := (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left (by decide:2≤16) _)
  have nV : n≤V := n.self_le_factorial.trans wV
  have v2 : 2≤V := (le_max_left ..).trans (hn.trans nV)
  have hU : U≤V := (le_max_right ..).trans (hn.trans nV)
  have hW : (wheel n)^C+1≤V^(C+1) := by
    rw [pow_succ]
    have pc:=Nat.pow_le_pow_left wV C
    have pp:=Nat.pow_pos (by omega:0<V) (n:=C)
    nlinarith [Nat.mul_le_mul_left (V^C) v2]
  have hT : (tags a n).card+1 ≤ V^2 := by
    have hh : (tags a n).card ≤ V := card_tags ..
    nlinarith
  apply lt_of_le_of_lt _ aff
  calc _ ≤ (V*(V^(C+1))^R*(V^2)^2)^K := by gcongr
       _ = _ := by dsimp [V]; ring

attribute [local irreducible] tags lower upper head wheel stage scale harm shell shells

/-- A complete shelf choice indexed by genuine heights `H→∞`. For both low and high shelves
this gives exactly the divergent mass and natural arm-budget inputs. The ranges are separated
by all fixed powers, including all small-wheel/sampled periods on the lower side. -/
theorem schedule :
    let w := fun H=>wheel (scale H)
    let L := fun H=>tags 5 (scale H)
    let U := fun H=>tags 10 (scale H)
    Tendsto (fun H=>Real.log (w H:ℝ)/Real.log (Real.log (H:ℝ))) atTop (𝓝 1) ∧
    Tendsto (fun H=>harm (L H)) atTop atTop ∧ Tendsto (fun H=>harm (U H)) atTop atTop ∧
    (∀ C:ℕ,∀ᶠH:ℕ in atTop,∀q∈L H,Real.exp (C*(w H:ℝ)*Real.log (w H:ℝ)^2)<q ∧ ∀p∈U H,q^C<p) ∧
    (∀A C R K:ℕ,∀ᶠH in atTop,(A*((w H)^C+1)^R*((L H).card+1)^2)^K≤H ∧
       (A*((w H)^C+1)^R*((U H).card+1)^2)^K≤H) := by
  dsimp only
  constructor
  · exact wheel_price
  constructor
  · exact (tags_mass_tendsto 5).comp scale_tends
  constructor
  · exact (tags_mass_tendsto 10).comp scale_tends
  constructor
  · intro c
    filter_upwards [scale_tends.eventually (cheap_core c),scale_tends.eventually (above (a:=5) (b:=10) (by decide) c)] with H h1 h2
    intro q hq
    refine ⟨h1.trans (by exact_mod_cast (tags_spec hq).2.1),?_⟩
    intro p hp
    exact ((Nat.pow_le_pow_left (tags_spec hq).2.2 c).trans_lt h2).trans (tags_spec hp).2.1
  · intro A C R K
    filter_upwards [scale_tends.eventually (component_budget (a:=5) (by decide) A C R K),
      scale_tends.eventually (component_budget (a:=10) (by decide) A C R K),eventually_ge_atTop (head 0)] with H h1 h2 h3
    exact ⟨h1.le.trans (scale_covers H h3).1,h2.le.trans (scale_covers H h3).1⟩

end
end Erdos970.Meso17
