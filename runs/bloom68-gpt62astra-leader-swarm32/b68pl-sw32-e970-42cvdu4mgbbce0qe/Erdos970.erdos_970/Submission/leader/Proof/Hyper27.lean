import FormalConjecturesUtil
import Submission.Proof.SiegelScalar26

/-! # Hyperbola estimates for an unrestricted factor and bounded oscillating factors

Every long-coordinate tail is estimated by summing the oscillating factor last.
The error is uniform in the individual (possibly different) coefficient functions.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Hyper27
noncomputable section
open ArithmeticFunction Finset
abbrev AF := ArithmeticFunction ℝ
abbrev Z : AF := ArithmeticFunction.zeta

/-- Summatory function on positive natural numbers. -/
def S (f:AF) (N:ℕ) : ℝ := ∑ n∈Ioc 0 N,f n
/-- Finite harmonic sum against a coefficient. -/
def V (f:AF) (N:ℕ) : ℝ := ∑ n∈Ioc 0 N,f n / n
/-- A convenient >= 1 harmonic majorant. -/
def harm (N:ℕ) : ℝ := 1+ ∑ n∈Ioc 0 N,(n:ℝ)⁻¹

theorem harm_one (N:ℕ) : 1≤harm N := by
  apply le_add_of_nonneg_right; positivity

theorem harm_upper (N:ℕ) : harm N≤2+Real.log N := by
  have h:= harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at h
  have hset : Icc 1 N=Ioc 0 N := by ext i; simp; omega
  simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,hset] at h
  dsimp [harm]; linarith

private theorem subharm {n N:ℕ} (h:n≤N) : ∑ j∈Ioc 0 n,(j:ℝ)⁻¹ ≤ harm N := by
  calc _ ≤ ∑ j∈Ioc 0 N,(j:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right h) (by intros; positivity)
       _ ≤ _ := by dsimp [harm]; linarith

@[simp] theorem S_zero (f:AF) : S f 0=0 := by simp [S]

@[simp] theorem S_zeta (n:ℕ) : S Z n=n := by
  change ∑ i∈Ioc 0 n,((ArithmeticFunction.zeta i :ℕ):ℝ)=_
  rw [← Nat.cast_sum,sum_Ioc_zeta]

private lemma zeta_nonneg (n:ℕ) : 0 ≤ Z n := by
  change 0 ≤ ((ArithmeticFunction.zeta n:ℕ):ℝ); positivity

theorem S_mul (f g:AF) (n:ℕ) : S (f*g) n=∑ d∈Ioc 0 n,f d*S g (n/d) := sum_Ioc_mul_eq_sum_sum ..

private theorem real_frac {n k:ℕ} (hk:0<k) : ((n/k:ℕ):ℝ) ≤ (n:ℝ)/k := by
  exact (le_div_iff₀ (Nat.cast_pos.mpr hk)).mpr (by exact_mod_cast Nat.div_mul_le_self n k)

private theorem real_frac_close {n k:ℕ} (hk:0<k) : |((n/k:ℕ):ℝ)-(n:ℝ)/k|≤1 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (real_frac hk))]
  have h : (n:ℝ)/k < ((n/k:ℕ):ℝ)+1 := (div_lt_iff₀ (Nat.cast_pos.mpr hk)).mpr (by
    rw [mul_comm]; exact_mod_cast Nat.lt_mul_div_succ n hk)
  linarith

theorem tuple_count (j N n:ℕ) (hn:n≤N) : S (Z^(j+1)) n ≤ n*(harm N)^j := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',S_mul]
    calc _ ≤ ∑ d∈Ioc 0 n,(n:ℝ) * (harm N)^j * (d:ℝ)⁻¹ := by
           apply sum_le_sum; intro d hd
           have hd0 := (mem_Ioc.mp hd).1
           rw [show Z d=1 by simp [Z,natCoe_apply,zeta_apply_ne hd0.ne'],one_mul]
           have h := ih (n/d) ((Nat.div_le_self ..).trans hn)
           refine h.trans ?_
           calc _ ≤ ((n:ℝ)/d)* (harm N)^j := mul_le_mul_of_nonneg_right (real_frac hd0) (pow_nonneg (le_trans zero_le_one (harm_one _)) _)
                _ = _ := by ring
         _ = (n:ℝ)*(harm N)^j* ∑ d∈Ioc 0 n,(d:ℝ)⁻¹ := by rw [mul_sum]
         _ ≤ _ := by
           rw [pow_succ,mul_assoc]
           exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (subharm hn) (pow_nonneg (le_trans zero_le_one (harm_one _)) _)) (by positivity)

private theorem abs_le_Z {f:AF} (hf:∀i, |f i|≤1) (i:ℕ) : |f i|≤Z i := by
  by_cases hi:i=0
  · simp [hi]
  · simpa [Z,natCoe_apply,zeta_apply_ne hi] using hf i

private theorem major_mul {f g a b:AF} (h:∀i, |f i|≤a i) (h':∀i, |g i|≤b i) (n:ℕ) :
    |(f*g) n|≤(a*b) n := by
  simp only [mul_apply]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun d _ ↦ ?_
  rw [abs_mul]; exact mul_le_mul (h _) (h' _) (abs_nonneg _) ((abs_nonneg _).trans (h _))

private theorem major_list (L:List AF) (h:∀f∈L,∀i,|f i|≤1) (n:ℕ) :
    |(L.prod * Z) n| ≤ (Z^(L.length+1)) n := by
  induction L generalizing n with
  | nil => simp only [List.prod_nil,one_mul,List.length_nil,zero_add,pow_one,abs_of_nonneg (zeta_nonneg n),le_refl]
  | cons f L ih =>
    simp only [List.prod_cons,List.length_cons,mul_assoc,pow_succ' Z (L.length+1)]
    exact major_mul (abs_le_Z (h f (.head _))) (ih (fun g h' ↦ h g (.tail _ h'))) n

/-- Truncation of an arithmetic function at a small-coordinate cutoff. -/
def cut (Y:ℕ) (f:AF) : AF := ⟨fun n ↦ if n≤Y then f n else 0,by simp⟩

private lemma S_cut (Y n:ℕ) (f:AF) : S (cut Y f) n = S f (min n Y) := by
  unfold S; change ∑ d∈Ioc 0 n,(if d≤Y then f d else 0) = _
  rw [←sum_filter]
  have h : (Ioc 0 n).filter (·≤Y) = Ioc 0 (min n Y) := by ext; simp; omega
  rw [h]

private theorem tail_one (Y n N:ℕ) (hY:0<Y) (hn:n≤N) (K:ℝ) (hk:0≤K)
    (f:AF) (hf:∀t,|S f t|≤K) (L:List AF) (hL:∀g∈L,∀i,|g i|≤1) :
    |S ((f-cut Y f)*(L.prod*Z)) n| ≤ 2*K*((n:ℝ)/Y)*(harm N)^L.length := by
  rw [mul_comm, S_mul]
  apply (abs_sum_le_sum_abs ..).trans
  have htail (d:ℕ) : S (f-cut Y f) d = S f d - S f (min d Y) := by
    rw [← S_cut]
    exact sum_sub_distrib ..
  let j := L.length
  have hinner (d:ℕ) : |S (f-cut Y f) (n/d)|≤ 2*K := by
    rw [htail]; exact (abs_sub ..).trans (by linarith [hf (n/d),hf (min (n/d) Y)])
  have hfilter : (Ioc 0 n).filter (·≤n/Y) = Ioc 0 (n/Y) := by
    ext; simp; have := Nat.div_le_self n Y; omega
  calc _ ≤ ∑ d∈Ioc 0 n, if d≤n/Y then 2*K*((Z^(j+1)) d) else 0 := by
           apply sum_le_sum; intro d hd
           rw [abs_mul]; split_ifs with h
           · rw [mul_comm (2*K)]; exact mul_le_mul (major_list L hL d) (hinner d) (abs_nonneg _) ((abs_nonneg _).trans (major_list L hL d))
           · have hd' := (mem_Ioc.mp hd).1
             have h' : n/d≤Y := by
               by_contra! hn'; apply h
               exact (Nat.le_div_iff_mul_le hY).mpr (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd').mp hn'.le)
             simp [htail,min_eq_left h']
       _ = 2*K*S (Z^(j+1)) (n/Y) := by rw [←sum_filter,hfilter,S,mul_sum]
       _ ≤ 2*K*((n/Y:ℕ):ℝ)*(harm N)^j := by
           rw [mul_assoc (2*K)]; exact mul_le_mul_of_nonneg_left (tuple_count j N (n/Y) ((Nat.div_le_self ..).trans hn)) (by positivity)
       _ ≤ _ := by
           apply mul_le_mul_of_nonneg_right _ (pow_nonneg ((zero_le_one.trans (harm_one _))) _)
           exact mul_le_mul_of_nonneg_left (real_frac hY) (by positivity)

private theorem short_one (Y n:ℕ) (f:AF) (G:AF) :
    S ((cut Y f)*G) n = ∑d∈Ioc 0 Y, f d * S G (n/d) := by
  rw [S_mul]
  calc _ = ∑ d∈(Ioc 0 n).filter (·≤Y), f d*S G (n/d) := by
           simp only [sum_filter]; apply sum_congr rfl; intro d _
           change (if d≤Y then f d else 0)*_ = _; split_ifs <;> simp
       _ = ∑ d∈Ioc 0 (min n Y), f d*S G (n/d) := by
           congr 1; ext; simp [and_assoc]
       _ = _ := by
           apply sum_subset (Ioc_subset_Ioc_right (min_le_right _ _)); intro d hy hd
           have h : n<d := by simp_all
           simp [Nat.div_eq_of_lt h]


private theorem frac_sum {k X Y N:ℕ} (hk:0<k) (hY:0<Y) (hN:Y≤N)
    {c:ℝ} (hc:0≤c) :
    (∑d∈Ioc 0 Y,c*((X:ℝ)/(k*d)/Y)) ≤ c*((X:ℝ)/k/Y)*harm N := by
  calc _ = c*((X:ℝ)/k/Y)*(∑d∈Ioc 0 Y,(d:ℝ)⁻¹) := by
           rw [mul_sum]; apply sum_congr rfl; intro d hd; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (subharm hN) (by positivity)

/-- Purely finite hyperbola bound, uniform in `k`. Multiplying the inherited denominator
rather than repeatedly rounding off a real main term leaves only `Y^j` floor error. -/
theorem hyper (L:List AF) (K:ℝ) (hk:0≤K) (hL:∀g∈L,∀i,|g i|≤1)
    (hS:∀g∈L,∀i,|S g i|≤K) (X Y N:ℕ) (hY:0<Y) (hNX:X≤N) (hNY:Y≤N)
    (k:ℕ) (hk':0<k) :
    |S (L.prod*Z) (X/k) - (X:ℝ)/k * (L.map fun f ↦ V f Y).prod| ≤
      (Y:ℝ)^L.length + L.length*(2*K)*((X:ℝ)/k/Y)*(harm N)^L.length := by
  induction L generalizing k with
  | nil => simpa only [List.prod_nil,one_mul,S_zeta,List.map_nil,List.length_nil,pow_zero,Nat.cast_zero,
        zero_mul,add_zero,mul_one] using real_frac_close (n:=X) hk'
  | cons f L ih =>
    have hL' (g:AF) (hg:g∈L) := hL g (List.mem_cons_of_mem _ hg)
    have hS' (g:AF) (hg:g∈L) := hS g (List.mem_cons_of_mem _ hg)
    let j := L.length
    let G := L.prod*Z
    let A := (L.map fun g ↦ V g Y).prod
    let b := harm N
    let n := X/k
    have hb : 1≤b := harm_one _
    have hb0 : 0≤b := zero_le_one.trans hb
    have hf := hL f (.head _)
    have hD := tail_one Y n N hY ((Nat.div_le_self X k).trans hNX) K hk f (hS f (.head _)) L hL'
    let T := S ((f-cut Y f)*G) n
    have htail : |T|≤2*K*((X:ℝ)/k/Y)*b^j := hD.trans (by
      change 2*K*((n:ℝ)/Y)*b^j ≤ _
      gcongr
      exact real_frac hk')
    have hsplit : S (f*G) n = (∑d∈Ioc 0 Y,f d*S G (n/d))+T := by
      rw [←short_one]
      have he : f*G=(cut Y f)*G+(f-cut Y f)*G := by ring
      rw [he]; exact sum_add_distrib ..
    have heq : ((X:ℝ)/k)*(V f Y * A) = ∑d∈Ioc 0 Y,f d*(((X:ℝ)/(k*d))*A) := by
      dsimp [V]; rw [sum_mul,mul_sum]; apply sum_congr rfl; intro d _; ring
    let E (d:ℕ) := S G (n/d) - (X:ℝ)/(k*d)*A
    have hE (d:ℕ) (hd:d∈Ioc 0 Y) : |E d| ≤ (Y:ℝ)^j + j*(2*K)*((X:ℝ)/(k*d)/Y)*b^j := by
      have := ih hL' hS' (k*d) (Nat.mul_pos hk' (mem_Ioc.mp hd).1)
      simpa only [E,G,n,Nat.div_div_eq_div_mul,Nat.cast_mul,A,j,b] using this
    have he : |S (f*G) n -(X:ℝ)/k*(V f Y*A)| = |(∑d∈Ioc 0 Y,f d* E d)+T| := by
      congr 1; rw [hsplit,heq,add_sub_right_comm,←sum_sub_distrib]; congr 1
      apply sum_congr rfl; intro d _; dsimp [E]; ring
    have hp0 : 0≤ j*(2*K)*b^j := by positivity
    have hsum : ∑ d∈Ioc 0 Y, |f d*E d| ≤ (Y:ℝ)^(j+1) + j*(2*K)*b^j*((X:ℝ)/k/Y)*b := by
      calc _ ≤ ∑d∈Ioc 0 Y,((Y:ℝ)^j+j*(2*K)*b^j*((X:ℝ)/(k*d)/Y)) := by
               apply sum_le_sum; intro d hd
               rw [abs_mul]
               refine (mul_le_mul_of_nonneg_right (hf d) (abs_nonneg _)).trans ?_
               simpa only [one_mul,mul_right_comm (j*(2*K))] using hE d hd
           _ = (Y:ℝ)^(j+1) + ∑d∈Ioc 0 Y,j*(2*K)*b^j*((X:ℝ)/(k*d)/Y) := by
               rw [sum_add_distrib]; simp [pow_succ,mul_comm]
           _ ≤ _ := add_le_add_right (frac_sum hk' hY hNY hp0) _
    change |S (f*L.prod*Z) n - (X:ℝ)/k * (V f Y*A)| ≤ _
    rw [mul_assoc]; change |S (f*G) n - (X:ℝ)/k * (V f Y*A)| ≤ _; rw [he]
    refine ((abs_add_le ..).trans (add_le_add (abs_sum_le_sum_abs ..) (le_refl _))).trans ((add_le_add hsum htail).trans ?_)
    change _ ≤ (Y:ℝ)^(j+1)+((j+1:ℕ):ℝ)*(2*K)*((X:ℝ)/k/Y)*b^(j+1)
    push_cast; rw [pow_succ b]
    have ht : 0≤2*K*((X:ℝ)/k/Y)*b^j := by positivity
    nlinarith only [mul_nonneg ht (sub_nonneg.mpr hb)]


/-- Abel's summation bound for the conditionally convergent sum of coefficients over `n`. -/
theorem V_tail (f:AF) {K:ℝ} (_hK:0≤K) (hs:∀n,|S f n|≤K) {u v:ℕ} (h:u≤v) :
    |V f v-V f u| ≤ 2*K/(u+1) := by
  let b (n:ℕ) : ℝ := ((n:ℝ)+1)⁻¹
  let c (n:ℕ) := V f n - S f n * b n
  have hb (n:ℕ) : 0≤b n := by dsimp [b]; positivity
  have dec (n:ℕ) : b (n+1)≤b n := by dsimp [b]; gcongr; exact_mod_cast n.le_succ
  have hc (n:ℕ) : c (n+1)-c n = S f (n+1)*(b n - b (n+1)) := by
    dsimp [c,b,V,S]; rw [sum_Ioc_succ_top (Nat.zero_le n),sum_Ioc_succ_top (Nat.zero_le n)]
    push_cast; ring
  have hcc : |c v-c u| ≤K*(b u-b v) := by
    induction v,h using Nat.le_induction with
    | base => simp
    | succ v _ ih =>
      rw [show c (v+1)-c u=(c (v+1)-c v)+(c v-c u) by ring,hc]
      have h1 := (abs_add_le (S f (v+1)*(b v-b (v+1))) (c v-c u)).trans (add_le_add (le_refl _) ih)
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (dec v))] at h1
      refine h1.trans ?_
      nlinarith only [mul_le_mul_of_nonneg_right (hs (v+1)) (sub_nonneg.mpr (dec v))]
  have hf : V f v-V f u=(c v-c u)+(S f v*b v-S f u*b u) := by dsimp [c]; ring
  rw [hf]; refine ((abs_add_le _ _).trans (add_le_add hcc (abs_sub _ _))).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (hb _),abs_of_nonneg (hb _)]
  have hv := mul_le_mul_of_nonneg_right (hs v) (hb v)
  have hu := mul_le_mul_of_nonneg_right (hs u) (hb u)
  have he : K*(b u-b v)+(K*b v+K*b u)=2*K/(u+1) := by dsimp [b]; ring
  linarith

open Filter Topology

/-- Ordinary (ordered, possibly only conditionally convergent) arithmetic harmonic value. -/
def value (f:AF) := atTop.limUnder (V f)

theorem tendsto_value (f:AF) {K:ℝ} (hK:0≤K) (hs:∀n,|S f n|≤K) :
    Tendsto (V f) atTop (𝓝 (value f)) := by
  apply CauchySeq.tendsto_limUnder
  apply cauchySeq_iff_le_tendsto_0.mpr
  refine ⟨fun N:ℕ ↦ 2*K/((N:ℝ)+1),by intro n; positivity,?_,?_⟩
  · intro a b N hNa hNb
    rw [Real.dist_eq]
    rcases le_total a b with hab|hba
    · rw [abs_sub_comm]; exact (V_tail f hK hs hab).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast Nat.succ_le_succ hNa))
    · exact (V_tail f hK hs hba).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast Nat.succ_le_succ hNb))
  · apply tendsto_const_nhds.div_atTop
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

theorem value_error (f:AF) {K:ℝ} (hK:0≤K) (hs:∀n,|S f n|≤K) (Y:ℕ) :
    |value f - V f Y|≤2*K/(Y+1) := by
  apply le_of_tendsto (((tendsto_value f hK hs).sub_const (V f Y)).abs)
  filter_upwards [eventually_ge_atTop Y] with n hn
  exact V_tail f hK hs hn

theorem abs_value (f:AF) {K:ℝ} (hK:0≤K) (hs:∀n,|S f n|≤K) : |value f|≤ 2*K := by
  simpa [V] using value_error f hK hs 0

private theorem abs_V (f:AF) (hf:∀i,|f i|≤1) (n N:ℕ) (hn:n≤N) : |V f n|≤harm N := by
  apply (abs_sum_le_sum_abs ..).trans
  refine (sum_le_sum ?_).trans (subharm hn)
  intro i _; rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) i)]; simpa only [one_div] using div_le_div_of_nonneg_right (hf i) (Nat.cast_nonneg (α:=ℝ) i)

private lemma abs_list (L:List AF) (z:AF→ℝ) {G:ℝ} (hG:0≤G) (h:∀f∈L, |z f|≤G) :
    |(L.map z).prod|≤G^L.length := by
  induction L with
  | nil => simp
  | cons f L ih =>
    rw [List.map_cons,List.prod_cons,abs_mul,List.length_cons,pow_succ']
    exact mul_le_mul (h f (.head _)) (ih (fun g hg ↦ h g (.tail _ hg))) (abs_nonneg _) hG

private theorem prod_error (L:List AF) (z v:AF→ℝ) {G e:ℝ} (hG:1≤G) (he:0≤e)
    (hz:∀f∈L, |z f|≤G) (hv:∀f∈L, |v f|≤G) (h:∀f∈L, |z f-v f|≤e) :
    |(L.map z).prod-(L.map v).prod| ≤ L.length*e*G^L.length := by
  induction L with
  | nil => simp
  | cons f L ih =>
    let U := (L.map z).prod
    let V' := (L.map v).prod
    have hG' := zero_le_one.trans hG
    have h1 : |U-V'|≤L.length*e*G^L.length := ih (fun g hg ↦ hz g (.tail _ hg))
      (fun g hg ↦ hv g (.tail _ hg)) (fun g hg ↦ h g (.tail _ hg))
    have h2 : |U|≤G^L.length := abs_list L z hG' (fun g hg ↦ hz g (.tail _ hg))
    change |z f*U-v f*V'|≤_
    rw [show z f*U-v f*V'=(z f-v f)*U+v f*(U-V') by ring]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul (h f (.head _)) h2 (abs_nonneg _) he)
      (mul_le_mul (hv f (.head _)) h1 (abs_nonneg _) hG')).trans ?_
    rw [List.length_cons,Nat.cast_add_one,pow_succ]
    nlinarith only [mul_nonneg (mul_nonneg he (pow_nonneg hG' L.length)) (sub_nonneg.mpr hG)]

/-- Quantitative summatory convolution estimate with the *limiting* harmonic values. -/
theorem hyper_value (L:List AF) (K:ℝ) (hk:0≤K) (hL:∀g∈L,∀i,|g i|≤1)
    (hS:∀g∈L,∀i,|S g i|≤K) (X Y:ℕ) (hY:0<Y) (hYX:Y≤X) :
    |S (L.prod*Z) X - X * (L.map value).prod| ≤ (Y:ℝ)^L.length +
      L.length*(2*K)*((X:ℝ)/Y)*(harm X)^L.length +
      X*(L.length*(2*K/(Y+1))*(harm X+2*K)^L.length) := by
  let U := (L.map fun g ↦ V g Y).prod
  have ht := hyper L K hk hL hS X Y X hY le_rfl hYX 1 (by decide)
  simp only [Nat.div_one,Nat.cast_one,div_one] at ht
  let G := harm X+2*K
  have hG : 1≤G := by dsimp [G]; linarith [harm_one X]
  have h2 : |U-(L.map value).prod|≤ L.length*(2*K/(Y+1))*G^L.length := prod_error L _ _ hG (by positivity)
    (fun g hg ↦ (abs_V g (hL g hg) Y X hYX).trans (by dsimp [G]; linarith))
    (fun g hg ↦ (abs_value g hk (hS g hg)).trans (by dsimp [G]; linarith [harm_one X]))
    (fun g hg ↦ by simpa only [abs_sub_comm] using value_error g hk (hS g hg) Y)
  rw [show S (L.prod*Z) X - X * (L.map value).prod=(S (L.prod*Z) X-X*U)+X*(U-(L.map value).prod) by ring]
  refine (abs_add_le _ _).trans (add_le_add ht ?_)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)


/-- From one exact period normalization to a global bound for every summatory function. -/
theorem prefix_period (f:AF) (q:ℕ) (hq:0<q) (ht:∀n,f (q+n)=f n)
    (h0:∑ n∈range q,f n=0) (h:∀n,|f n|≤1) (N:ℕ) : |S f N| ≤ q := by
  have part (t m:ℕ) : (∑n∈range (q*t+m),f n)= ∑n∈range m,f n := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ,show q*t+q+m=q+(q*t+m) by omega,sum_range_add,h0,zero_add]; simpa only [ht] using ih
  let M := N+1
  have hsum : S f N=∑n∈range M,f n := by
    apply sum_subset_zero_on_sdiff (fun i hi ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hi).2))
    · intro i hi
      have h1 := mem_range.mp (mem_sdiff.mp hi).1
      have h2 := (mem_sdiff.mp hi).2
      have hh : i=0 := by simp only [mem_Ioc,not_and_or,not_lt,not_le] at h2; dsimp [M] at h1; omega
      simp [hh]
    · intros; rfl
  have hs : (∑n∈range M,f n)=∑n∈range (M%q),f n := by
    convert part (M/q) (M%q) using 1; rw [Nat.div_add_mod]
  rw [hsum,hs]
  calc _ ≤ ∑n∈range (M%q), |f n| := abs_sum_le_sum_abs ..
       _ ≤ ∑ _∈range (M%q),(1:ℝ) := sum_le_sum fun n _ ↦ h n
       _ ≤ _ := by simpa using (show ((M%q:ℕ):ℝ) ≤ q by exact_mod_cast (Nat.mod_lt _ hq).le)

/-- The one- and three-character cases needed for real exceptional-zero arguments have
an absolute power saving, with a polynomial dependence on the common prefix bound. -/
theorem hyper_power (L:List AF) (hj:L.length≤3) (K:ℝ) (hk:0≤K)
    (hL:∀g∈L,∀i,|g i|≤1) (hS:∀g∈L,∀i,|S g i|≤K) (X:ℕ) (hX:0<X) :
    |S (L.prod*Z) X - X*(L.map value).prod| ≤ (1+24*K*(26+2*K)^3)*(X:ℝ)^(7/8:ℝ) := by
  let x := (X:ℝ)
  let u := x^(1/4:ℝ)
  let Y := ⌊u⌋₊
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1≤X from hX)
  have hx0 : 0<x := zero_lt_one.trans_le hx
  have hu : 1≤u := Real.one_le_rpow hx (by norm_num)
  have hy : 0<Y := Nat.floor_pos.mpr hu
  have hxy : Y≤X := Nat.floor_le_of_le (by change x^_≤x; simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (z:=1) hx (by norm_num : (1/4:ℝ)≤1))
  have hp1 : (Y:ℝ)^L.length ≤ x^(3/4:ℝ) := by
    calc _ ≤ u^L.length := pow_le_pow_left₀ (by positivity) (Nat.floor_le ((zero_le_one.trans hu))) _
         _ ≤ u^3 := pow_le_pow_right₀ hu hj
         _ = _ := by dsimp [u]; rw [← Real.rpow_mul_natCast hx0.le]; norm_num
  have hxsplit : x=x^(3/4:ℝ)*u := by dsimp [u]; rw [← Real.rpow_add hx0]; norm_num
  have hux : u ≤ 2*(Y:ℝ) := by
    have h1 : 1 ≤ (Y:ℝ) := by exact_mod_cast hy
    linarith [Nat.lt_floor_add_one u]
  have hp2 : x/(Y:ℝ) ≤ 2*x^(3/4:ℝ) := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hy)).mpr
    calc x = x^(3/4:ℝ)*u := hxsplit
         _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hux (Real.rpow_nonneg hx0.le (3/4:ℝ))]
  let v := x^(1/24:ℝ)
  let B := 26+2*K
  have hv : 1≤v := Real.one_le_rpow hx (by norm_num)
  have hB : 1≤B := by dsimp [B]; linarith
  have hb0 : 0≤harm X := zero_le_one.trans (harm_one _)
  have hvB : 1≤B*v := one_le_mul_of_one_le_of_one_le hB hv
  have hG : harm X+2*K ≤ B*v := by
    have hlog := Real.log_le_rpow_div hx0.le (show 0 < (1/24:ℝ) by norm_num)
    change Real.log x ≤ v/(1/24:ℝ) at hlog
    have HH : harm X ≤ 2+Real.log x := harm_upper _
    dsimp [B]; nlinarith only [hlog,HH,hv,mul_nonneg hk (sub_nonneg.mpr hv)]
  have powB {s:ℝ} (hs:0 ≤ s) (hl:s≤ B*v) : s^L.length ≤ B^3 * x^(1/8:ℝ) := by
    calc _ ≤ (B*v)^L.length := pow_le_pow_left₀ hs hl _
         _ ≤ (B*v)^3 := pow_le_pow_right₀ hvB hj
         _ = _ := by dsimp [v]; rw [mul_pow,← Real.rpow_mul_natCast hx0.le]; norm_num
  have H := hyper_value L K hk hL hS X Y hy hxy
  have hp3 := powB (add_nonneg hb0 (by positivity : 0≤2*K)) hG
  have hp4 := powB hb0 (le_trans (by linarith) hG)
  let J := (L.length:ℝ)
  have hJ : J≤3 := by dsimp [J]; exact_mod_cast hj
  have hJ0 : 0≤J := Nat.cast_nonneg _
  have hp5 : x/((Y:ℝ)+1) ≤ 2*x^(3/4:ℝ) :=
    (div_le_div_of_nonneg_left hx0.le (Nat.cast_pos.mpr hy) (by linarith)).trans hp2
  have hbase : x^(3/4:ℝ) ≤ x^(7/8:ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hcombine : x^(3/4:ℝ)*x^(1/8:ℝ)=x^(7/8:ℝ) := by rw [← Real.rpow_add hx0]; norm_num
  have fac {p s:ℝ} (hp:0≤p) (hs:0 ≤ s) (hpl:p≤2*x^(3/4:ℝ)) (hsl:s≤B^3*x^(1/8:ℝ)) :
      J*(2*K)*p*s≤12*K*B^3*x^(7/8:ℝ) := by
    calc _ ≤ 3*(2*K)*(2*x^(3/4:ℝ))*(B^3*x^(1/8:ℝ)) := by gcongr
         _ = _ := by rw [← hcombine]; ring
  apply H.trans
  change _+J*(2*K)*(x/Y)*(harm X)^L.length+x*(J*(2*K/(Y+1))*(harm X+2*K)^L.length) ≤ (1+24*K*B^3)*x^(7/8:ℝ)
  rw [show x*(J*(2*K/(Y+1))*(harm X+2*K)^L.length)=J*(2*K)*(x/(Y+1))*(harm X+2*K)^L.length by ring]
  have t1 := fac (show 0≤x/(Y:ℝ) by positivity) (pow_nonneg hb0 _) hp2 hp4
  have t2 := fac (show 0≤x/((Y:ℝ)+1) by positivity) (pow_nonneg (by positivity : 0≤harm X+2*K) _) hp5 hp3
  linarith only [t1,t2,hp1.trans hbase]

end
end Erdos970.Hyper27
#print axioms Erdos970.Hyper27.hyper_power
#print axioms Erdos970.Hyper27.tendsto_value
#print axioms Erdos970.Hyper27.prefix_period
