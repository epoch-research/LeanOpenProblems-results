import FormalConjecturesUtil
import Submission.Proof.Twist11
/-! Uniform elementary truncation estimates on Dirichlet series with periodic coefficients. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Finset Complex Filter MeasureTheory Set
open scoped Asymptotics
namespace Erdos970.Dir7

def cut (K:ℕ) (f:ℕ→ℂ) (n:ℕ) := if K<n then f n else 0

def pref (f:ℕ→ℂ) (n:ℕ) := ∑ i∈Finset.Icc 1 n, f i

private lemma pref_cut (K n : ℕ) (f:ℕ→ℂ) :
    pref (cut K f) n = if K<n then pref f n - pref f K else 0 := by
  classical
  simp only [pref,cut,←sum_filter]
  split_ifs with hn
  · rw [eq_sub_iff_add_eq,←sum_union]
    · congr 1;ext x;simp;omega
    · apply Finset.disjoint_left.mpr;intro x hx hx';simp at *;omega
  · apply sum_eq_zero; intro k hk;simp at hk;omega

lemma truncate {f:ℕ→ℂ} {s:ℂ} (hf:LSeriesSummable f s) (K:ℕ) :
    LSeries f s - LSeries (cut K f) s = ∑ n∈Finset.Icc 1 K,LSeries.term f s n := by
  have hc := hf.congr' s (g:=cut K f) (by filter_upwards [eventually_gt_atTop K] with n hn using by simp [cut,hn])
  rw [← LSeries_sub hf hc, LSeries]
  rw [tsum_eq_sum (s:=Finset.Icc 1 K) (fun n hn => by
    rcases eq_or_ne n 0 with rfl|h0
    · simp
    · have hgt : K<n := by simp [Finset.mem_Icc] at hn;omega
      simp [Pi.sub_apply,cut,hgt,LSeries.term_of_ne_zero h0])]
  refine sum_congr rfl fun n hn=> ?_
  have h0:0<n:=(Finset.mem_Icc.mp hn).1
  simp [LSeries.term_of_ne_zero h0.ne',cut,not_lt.mpr (Finset.mem_Icc.mp hn).2,Pi.sub_apply]

private lemma head_bound {s:ℂ} (hs:1<s.re) {K:ℕ} {f:ℕ→ℂ} (C:ℝ) (hf:∀ n∈Finset.Icc 1 K, ‖f n‖≤C) (hC:0≤C) :
    ‖∑ n∈Finset.Icc 1 K,LSeries.term f s n‖ ≤ C*(1+Real.log K) := by
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ n∈Finset.Icc 1 K,C*(n:ℝ)⁻¹ := sum_le_sum fun n hn=>by
               have h1:1≤n:=(Finset.mem_Icc.mp hn).1
               have hn':0<(n:ℝ):=by exact_mod_cast (lt_of_lt_of_le zero_lt_one h1)
               rw [LSeries.norm_term_eq,if_neg (by omega)]
               rw [←div_eq_mul_inv];gcongr
               · exact hf _ hn
               · simpa using Real.rpow_le_rpow_of_exponent_le (x:=(n:ℝ)) (by exact_mod_cast h1) hs.le
       _ ≤ _ := by
          rw [←mul_sum]; apply mul_le_mul_of_nonneg_left _ hC
          have hh:=harmonic_le_one_add_log K
          simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using hh

private lemma pref_eq_range (f:ℕ→ℂ) (k:ℕ) : pref f k = (∑ i∈range (k+1), f i) - f 0 := by
  dsimp [pref];rw [← Finset.Ico_add_one_right_eq_Icc,sum_Ico_eq_sub _ (by omega)];simp

private lemma full_tail {s:ℂ} (hs:1<s.re) {K:ℕ} (hK:0<K) {f:ℕ→ℂ} (hS:LSeriesSummable f s)
    {A:ℝ} (hA:0≤A) (η:ℂ) (hpre:∀ n,‖pref f n - η*n‖≤A) :
    ‖LSeries (cut K f) s - η*(K:ℂ)^(1-s)/(s-1)‖ ≤ ‖s‖*(2*A+‖η‖)/K := by
  let F:=cut K f
  have hF:LSeriesSummable F s := hS.congr' s (by filter_upwards [eventually_gt_atTop K] with n hn using by simp [F,cut,hn])
  have hpre₂ {n:ℕ} (hn:K≤n) : ‖pref F n - η*((n:ℂ)-K)‖ ≤ 2*A := by
    dsimp only [F];rw [pref_cut];split_ifs with h
    · have he : pref f n-pref f K-η*((n:ℂ)-K)=(pref f n-η*n) - (pref f K-η*K) := by ring
      rw [he];linarith [norm_sub_le (pref f n-η*n) (pref f K-η*K),hpre n,hpre K]
    · have : n=K := by omega
      simp [this,hA]
  have hO : (fun n=>pref F n) =O[atTop] (fun n=>(n:ℝ)^(1:ℝ)) := by
    apply Asymptotics.IsBigO.of_bound (2*A+‖η‖)
    filter_upwards [eventually_ge_atTop K] with n hn
    have h1 : 1≤(n:ℝ):=by exact_mod_cast hK.trans_le hn
    have H := norm_add_le (pref F n - η*((n:ℂ)-K)) (η*((n:ℂ)-K))
    rw [sub_add_cancel,norm_mul,←Complex.ofReal_natCast,←Complex.ofReal_natCast (n:=K),← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hn))] at H
    push_cast at H
    rw [Real.rpow_one, Real.norm_of_nonneg (by positivity)]
    nlinarith [hpre₂ hn,mul_nonneg (norm_nonneg η) (Nat.cast_nonneg (α:=ℝ) K),mul_nonneg hA (sub_nonneg.mpr h1)]
  have hrep:=LSeries_eq_mul_integral F zero_le_one hs hF hO
  let G (t:ℝ):=pref F ⌊t⌋₊ * (t:ℂ)^(-(s+1))
  change LSeries F s = s * ∫ t:ℝ in Set.Ioi 1, G t at hrep
  have heq : G=(Set.Ioi (K:ℝ)).indicator G := by
    ext1 t
    by_cases ht:(K:ℝ)<t
    · exact (Set.indicator_of_mem ht G).symm
    · have hfloor : ⌊t⌋₊≤K := Nat.floor_le_of_le (le_of_not_gt ht)
      rw [Set.indicator_of_notMem (s:=Set.Ioi (K:ℝ)) ht G]
      simp [G,F,pref_cut,Nat.not_lt.mpr hfloor]
  have hsub : Set.Ioi (K:ℝ) ⊆ Set.Ioi 1 := Set.Ioi_subset_Ioi (by exact_mod_cast hK)
  rw [heq, setIntegral_indicator measurableSet_Ioi,inter_eq_self_of_subset_right hsub] at hrep
  have hk : (0:ℝ)<K := by exact_mod_cast hK
  let E (t:ℝ) := (pref F ⌊t⌋₊ - η*((t:ℂ)-K))*(t:ℂ)^(-(s+1))
  let main (t:ℝ):= η*((t:ℂ)^(-s) - K*(t:ℂ)^(-(s+1)))
  have E_bound {t:ℝ} (ht:t∈Set.Ioi (K:ℝ)) : ‖E t‖ ≤ (2*A+‖η‖)*t^(-2:ℝ) := by
    have ht0:=hk.trans ht
    have ht1 : (1:ℝ)≤t := (show 1<t from hsub ht).le
    have hn : K ≤ ⌊t⌋₊ := Nat.le_floor (show (K:ℝ)<t from ht).le
    dsimp only [E]; rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht0, neg_re,add_re,one_re]
    gcongr 1
    · calc
        _ = ‖(pref F ⌊t⌋₊-η*(↑⌊t⌋₊-K)) + η*((⌊t⌋₊:ℂ)-t)‖ := by congr 1;ring
        _ ≤ _ := norm_add_le ..
        _ ≤ _ := by
          rw [norm_mul,←Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real, Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le ht0.le))]
          refine add_le_add (hpre₂ hn) (mul_le_of_le_one_right (norm_nonneg _) (by linarith [Nat.lt_floor_add_one t]))
    · exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have hEmeas : Measurable E := by
    dsimp [E]; fun_prop (disch:=first | exact Measurable.of_discrete | assumption)
  have hle:= (ae_restrict_iff' (μ:=volume) measurableSet_Ioi).mpr
    (Eventually.of_forall (fun t (ht : t∈Set.Ioi (K:ℝ)) => E_bound ht))
  have hint:IntegrableOn E (Set.Ioi (K:ℝ)):= ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) hk).const_mul (2*A+‖η‖)).mono' hEmeas.aestronglyMeasurable hle
  have hm₁:= integrableOn_Ioi_cpow_of_lt (a:=-s) (by simp;linarith) hk
  have hm₂:= integrableOn_Ioi_cpow_of_lt (a:=-(s+1)) (by simp;linarith) hk
  have hm : IntegrableOn main (Set.Ioi (K:ℝ)) := (hm₁.sub (hm₂.const_mul (K:ℂ))).const_mul η
  have H(t:ℝ)(ht:t∈Set.Ioi (K:ℝ)): G t = E t+main t := by
    dsimp [G,E,main];have h0 : (t:ℂ)≠0 := by exact_mod_cast (hk.trans ht).ne'
    have he:(t:ℂ)^(-s)=(t:ℂ)*(t:ℂ)^(-(s+1)) := by
      nth_rw 2 [← cpow_one (t:ℂ)]
      rw [←cpow_add _ _ h0];congr 1;ring
    rw [he];ring
  have hs0 : s ≠ 0 := ne_zero_of_re_pos (zero_lt_one.trans hs)
  have hs1:s≠1:=by rintro rfl;simp at hs
  have hk0 : (K:ℂ)≠0 := by exact_mod_cast hK.ne'
  have hmain : s*(∫t in Set.Ioi (K:ℝ), main t) = η*(K:ℂ)^(1-s)/(s-1) := by
    dsimp [main];rw [integral_const_mul,integral_sub hm₁ (hm₂.const_mul _),integral_const_mul,
      integral_Ioi_cpow_of_lt (by simp;linarith) hk,integral_Ioi_cpow_of_lt (by simp;linarith) hk]
    simp only [Complex.ofReal_natCast,neg_add_rev]
    have he: (K:ℂ)^(1-s)=(K:ℂ)*(K:ℂ)^(-s) := by rw [sub_eq_add_neg,cpow_add _ _ hk0,cpow_one]
    rw [show -s+1=1-s by ring,show -1+ -s+1= -s by ring,he]
    field_simp [hs0,sub_ne_zero.mpr hs1,sub_ne_zero.mpr hs1.symm];ring
  rw [hrep,setIntegral_congr_fun measurableSet_Ioi H,integral_add hint hm,mul_add,hmain,add_sub_cancel_right,norm_mul]
  have HH:=norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) hk).const_mul _) hle
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) hk] at HH
  apply (mul_le_mul_of_nonneg_left HH (norm_nonneg _)).trans_eq
  norm_num [Real.rpow_neg (by positivity : (0:ℝ)≤K)];ring

private lemma periodic_mean {q:ℕ} (hq:0<q) (f:ℕ→ℂ) (hp:∀ k, f (q+k)=f k) (hf:∀ k,‖f k‖≤1)
    (η:ℂ) (hη:‖η‖≤1) (hsum:∑ k∈range q, f k = q*η) (n:ℕ) :
    ‖pref f n-η*n‖ ≤ 2*q := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn:q≤n
    · obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hn
      have h : pref f (q+k) = q*η + pref f k := by
        rw [pref_eq_range,pref_eq_range,Nat.add_assoc,sum_range_add,hsum];simp_rw [hp];ring
      rw [h,Nat.cast_add,show (q:ℂ)*η+pref f k-η*(q+k)=pref f k-η*k by ring]
      exact ih k (Nat.lt_add_of_pos_left hq)
    · apply (norm_sub_le _ _).trans
      rw [norm_mul,Complex.norm_natCast]
      have h2 : ‖pref f n‖≤n := (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _=>1) (fun i _=>hf i)).trans_eq (by simp))
      have hq': (n:ℝ)≤q := by exact_mod_cast (Nat.lt_of_not_ge hn).le
      linarith [mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg (α:=ℝ) n)]

def principalMass (q:ℕ) := (q.totient:ℝ)/q

theorem principal_cut {q:ℕ} [NeZero q] {s:ℂ} (hs:1<s.re) (K:ℕ) (hK:0<K) :
    ‖DirichletCharacter.LFunctionTrivChar q s - (∑ n∈Finset.Icc 1 K,LSeries.term (fun m => (1:DirichletCharacter ℂ q) m) s n)
      -(principalMass q:ℂ)*(K:ℂ)^(1-s)/(s-1)‖ ≤ (4*q+1)*‖s‖/K := by
  let χ:= (1:DirichletCharacter ℂ q)
  let f(n:ℕ):=χ n
  let η:ℂ:=principalMass q
  have hq0:0<(q:ℝ):=by exact_mod_cast NeZero.pos q
  have hη : ‖η‖≤1 := by
    dsimp [η,principalMass]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity),div_le_one hq0]; exact_mod_cast Nat.totient_le q
  have hm : ∑ n∈range q, f n = q*η := by
    have ha (n:ℕ) : f n = if q.Coprime n then 1 else 0 := by
      dsimp [f,χ];split_ifs with h
      · exact MulChar.one_apply ((ZMod.isUnit_iff_coprime ..).mpr h.symm)
      · exact MulChar.map_nonunit 1 (by simpa [ZMod.isUnit_iff_coprime,Nat.coprime_comm] using h)
    simp_rw [ha];rw [sum_boole,←Nat.totient_eq_card_coprime,show η = (q.totient:ℂ)/q by simp [η,principalMass]]
    field_simp [show (q:ℂ)≠0 by exact_mod_cast (NeZero.ne q)]
  have hsum:=periodic_mean (NeZero.pos q) f (fun k=>by simp [f]) (fun k=>χ.norm_le_one k) η hη hm
  have hf:=χ.LSeriesSummable_of_one_lt_re hs
  have hb:=full_tail hs hK hf (by positivity) η hsum
  rw [DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_eq_LSeries _ hs]
  rw [show LSeries (fun m=> (1:DirichletCharacter ℂ q) m) s-(∑ n∈Finset.Icc 1 K,LSeries.term f s n) = LSeries (cut K f) s by
      rw [sub_eq_iff_eq_add.mp (truncate hf K)];abel]
  apply hb.trans
  gcongr 1
  nlinarith [mul_le_mul_of_nonneg_right hη (norm_nonneg s)]

/-- Full uniform principal-character bound all frequencies, with explicit pole price. -/
theorem principal_bound {q:ℕ} [NeZero q] {s:ℂ} (hs:1<s.re) (K:ℕ) (hK:0<K) :
    ‖DirichletCharacter.LFunctionTrivChar q s‖ ≤ 1+Real.log K + ‖s-1‖⁻¹ + (4*q+1)*‖s‖/K := by
  let χ:DirichletCharacter ℂ q:=1
  let A:=∑ n∈Finset.Icc 1 K,LSeries.term (fun m=>χ m) s n
  let Z:= (principalMass q:ℂ)*(K:ℂ)^(1-s)/(s-1)
  let E:=χ.LFunction s-A-Z
  have he := principal_cut (q:=q) hs K hK
  have ha: ‖A‖ ≤ 1+Real.log K := by simpa [A] using head_bound hs (f:=fun m:ℕ=>χ m) 1 (fun i _ => χ.norm_le_one i) zero_le_one (K:=K)
  have hz: ‖Z‖≤ ‖s-1‖⁻¹ := by
    dsimp only [Z];rw [norm_div,norm_mul,div_eq_mul_inv];apply mul_le_of_le_one_left (by positivity)
    apply mul_le_one₀ _ (norm_nonneg _) _
    · rw [Complex.norm_real,Real.norm_of_nonneg (by dsimp [principalMass];positivity),principalMass, div_le_one (by exact_mod_cast NeZero.pos q)]
      exact_mod_cast Nat.totient_le q
    · rw [←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hK),sub_re,one_re]
      apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hK); linarith
  change ‖E‖≤ _ at he
  have h:χ.LFunction s = (A+Z)+E := by dsimp [E];ring
  change ‖χ.LFunction s‖≤ _; rw [h]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ha hz)) he)

theorem principal_compact {q M:ℕ} [NeZero q] (hq:q≤M) {s:ℂ} (hs:1<s.re) (hm:‖s‖≤M) :
    ‖DirichletCharacter.LFunctionTrivChar q s‖ ≤ 6+2*Real.log M + ‖s-1‖⁻¹ := by
  have h1 : 1≤M := (NeZero.pos q).trans_le hq
  have hM : 0<(M:ℝ) := by exact_mod_cast h1
  have hlast: (4*(q:ℝ)+1)*‖s‖/(M:ℝ)^2 ≤ 5 := by
    rw [div_le_iff₀ (by positivity)]
    have hq' : (q:ℝ)≤M:=by exact_mod_cast hq
    have ht:=mul_le_mul (by linarith [show (1:ℝ)≤M by exact_mod_cast h1] : 4*(q:ℝ)+1≤5*M) hm (norm_nonneg _) (by positivity)
    nlinarith
  have h:= principal_bound (q:=q) hs (M^2) (by positivity)
  rw [Nat.cast_pow, Real.log_pow] at h;push_cast at h;linarith

/-- The precise polylogarithmic conductor/height regime, including the pole at `t=0`. -/
theorem principal_eventually (A ε:ℝ) (hA:0≤A) (he:0<ε) :
    ∀ᶠ L:ℝ in atTop, ∀ (q:ℕ) [NeZero q], q≤L^A → ∀ t:ℝ, |t|≤L^A →
    ‖DirichletCharacter.LFunctionTrivChar q (1+1/(L:ℂ)+I*t)‖ ≤
      L^ε*(1+‖1/(L:ℂ)+I*t‖⁻¹) := by
  have hlog := (isLittleO_log_rpow_atTop he).bound (by positivity : 0<(1:ℝ)/(4*(A+1)))
  have hpow:= (tendsto_rpow_atTop he).eventually_ge_atTop (16+4*Real.log 6)
  filter_upwards [eventually_ge_atTop (1:ℝ), hlog,hpow] with L hL hl hpow
  intro q _ hq t ht
  let s:ℂ:=1+1/(L:ℂ)+I*t
  let M:=⌈L^A+3⌉₊
  have hlpos:=zero_lt_one.trans_le hL
  have h1:= Real.one_le_rpow hL hA
  have h2:= Real.one_le_rpow hL he.le
  have hM:L^A+3≤(M:ℝ):=Nat.le_ceil _
  have hm' : (M:ℝ)≤6*L^A := by
    have := Nat.ceil_lt_add_one (show 0≤L^A+3 by positivity);change (M:ℝ)<_ at this;linarith
  have hi: (L:ℝ)⁻¹≤1 := inv_le_one_of_one_le₀ hL
  have hs:1<s.re := by dsimp [s];simp [Complex.mul_re];positivity
  have hm : ‖s‖≤M := by
    dsimp [s];refine (norm_add_le ..).trans ?_;rw [norm_mul,Complex.norm_I,Complex.norm_real, Real.norm_eq_abs,one_mul]
    have := norm_add_le (1:ℂ) (1/(L:ℂ));simp [Complex.norm_real, Real.norm_of_nonneg hlpos.le] at this;rw [one_div];linarith
  have hv:=principal_compact (by exact_mod_cast (hq.trans (by linarith : L^A≤M)) : q≤M) hs hm
  have hx : Real.log M ≤ Real.log 6 + A*Real.log L := by
    convert! Real.log_le_log (show 0<(M:ℝ) by linarith) hm' using 1
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_rpow hlpos]
  have hc:=Real.rpow_nonneg hlpos.le ε
  rw [Real.norm_of_nonneg (Real.log_nonneg hL),Real.norm_of_nonneg hc] at hl
  have hal : 4*(A+1)*Real.log L ≤ L^ε := by
    have hh:=mul_le_mul_of_nonneg_left hl (show 0≤4*(A+1) by positivity)
    field_simp [show A+1≠0 by positivity] at hh ⊢;linarith
  have hlg:=Real.log_nonneg hL
  have hlow : 6+2*Real.log M ≤ L^ε := by
    nlinarith [mul_nonneg hA hlg, Real.log_nonneg (show (1:ℝ)≤6 by norm_num)]
  calc _ ≤ 6+2*Real.log M+‖s-1‖⁻¹ := hv
       _ ≤ L^ε+‖1/(L:ℂ)+I*t‖⁻¹ := by rw [show s-1=1/(L:ℂ)+I*t by dsimp [s];ring];linarith
       _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr (norm_nonneg (1/(L:ℂ)+I*t)))]

#print axioms principal_eventually
end Erdos970.Dir7
