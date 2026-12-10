import FormalConjecturesUtil
import Submission.Proof.Cumul7
/-! Finite Euler-product and Rankin estimates for the Jacobsthal lower construction. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Sharp7
open Finset Filter
open scoped BigOperators

noncomputable def weight (s : ℝ) : ℕ →* ℝ where
  toFun m := (m : ℝ) ^ (-s)
  map_one' := by simp
  map_mul' m n := by simp [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

private theorem sum_weight {A : Finset ℕ} {z : ℕ} (hA : ∀ m ∈ A, m ∈ Nat.smoothNumbers z)
    {s : ℝ} (hs : 0 < s) :
    (∑ m ∈ A, (m : ℝ)^(-s)) ≤ ∏ p ∈ z.primesBelow, (1 - (p:ℝ)^(-s))⁻¹ := by
  classical
  let e : {a // a ∈ A} ↪ Nat.smoothNumbers z :=
    ⟨fun a => ⟨a.val, hA a.val a.property⟩,fun a b h => Subtype.ext (congrArg (fun x : Nat.smoothNumbers z => x.val) h)⟩
  have h := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f:=weight s) (N:=z) (fun {p} hp => by
      change ‖(p:ℝ)^(-s)‖ < 1
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_lt_zero.mpr hs))
  have hh := h.1.of_norm.sum_le_tsum (A.attach.map e)
    (fun m _ => (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have he : (∑' m : Nat.smoothNumbers z, ((m:ℕ):ℝ)^(-s)) = _ := h.2.tsum_eq
  rw [he, Finset.sum_map] at hh
  rw [←sum_attach A (fun m => (m:ℝ)^(-s))]
  exact hh

/-- Rankin's upper estimate using the Dirichlet series of the smooth numbers only. -/
theorem rankin_smooth (N z : ℕ) {s : ℝ} (hs : 0 < s) :
    ((Nat.smoothNumbersUpTo N z).card : ℝ) ≤ (N:ℝ)^s * ∏ p ∈ z.primesBelow, (1 - (p:ℝ)^(-s))⁻¹ := by
  have hc : ((Nat.smoothNumbersUpTo N z).card:ℝ) = ∑ m ∈ Nat.smoothNumbersUpTo N z, (1:ℝ) := by simp
  calc _ = _ := hc
       _ ≤ ∑ m ∈ Nat.smoothNumbersUpTo N z, (N:ℝ)^s * (m:ℝ)^(-s) := by
         apply sum_le_sum
         intro m hm
         rcases Nat.mem_smoothNumbersUpTo.mp hm with ⟨hle,hsm⟩
         have hpos : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers hsm)
         rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hpos _)]
         exact Real.rpow_le_rpow hpos.le (by exact_mod_cast hle) hs.le
       _ ≤ _ := by
          rw [←mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_weight (fun m hm => (Nat.mem_smoothNumbersUpTo.mp hm).2) hs)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private noncomputable def ep (z : ℕ) (s : ℝ) :=
    ∏ p ∈ z.primesBelow, (1 - (p:ℝ)^(-s))⁻¹

private theorem ep_zeta (z : ℕ) {t : ℝ} (ht : 0 < t) : ep z (1+t) ≤ 1 + 1/t := by
  have hw := Real.summable_nat_rpow.mpr (show -(1+t)< -1 by linarith)
  have he := EulerProduct.prod_primesBelow_geometric_eq_tsum_smoothNumbers (f:=weight (1+t)) hw z
  have hi := AntitoneOn.tsum_comp_add_le_integral (f:=fun x => x ^ (-(1+t))) 1
    (fun a ha b _ h => Real.rpow_le_rpow_of_nonpos (show 0<a by simpa using lt_of_lt_of_le (by norm_num : (0:ℝ)<(1:ℕ)) ha) h (by linarith))
    (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num))
    (fun x hx => Real.rpow_nonneg (le_of_lt (lt_trans (by norm_num : (0:ℝ)<(1:ℕ)) hx)) _)
  rw [integral_Ioi_rpow_of_lt (by linarith : -(1+t)< -1) (by norm_num), Nat.cast_one, Real.one_rpow] at hi
  have hn : -(1+t) ≠ 0 := by linarith
  calc ep z (1+t) = ∑' m : Nat.smoothNumbers z, ((m:ℕ):ℝ)^(-(1+t)) := he
       _ ≤ ∑' m : ℕ, (m:ℝ)^(-(1+t)) := hw.tsum_subtype_le _ _ (fun m => Real.rpow_nonneg (Nat.cast_nonneg _) _)
       _ = 1 + ∑' m : ℕ, ((m+1+1 : ℕ):ℝ)^(-(1+t)) := by
         rw [←hw.sum_add_tsum_nat_add 2]
         simp only [Finset.sum_range_succ, sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
           Real.zero_rpow hn, Real.one_rpow]
       _ ≤ _ := by
         grw [hi]; rw [show -(1+t)+1 = -t by ring, neg_div_neg_eq]

private theorem hash_log (z : ℕ) (hz : 0 < z) :
    ∑ p ∈ z.primesBelow, Real.log p / p ≤ 2 * Real.log z := by
  classical
  have hz' : (0:ℝ)< z := by exact_mod_cast hz
  have hf (p : ℕ) (hp : p ∈ z.primesBelow) : (z:ℝ)* (Real.log p/p) ≤
      2 * (z / p : ℕ) * Real.log p := by
    obtain ⟨hpz,hprime⟩ := Nat.mem_primesBelow.mp hp
    have h1 := Nat.one_le_div_iff hprime.pos |>.mpr hpz.le
    have h2 := Nat.lt_mul_div_succ z hprime.pos
    have h3 : z ≤ p * (2 * (z / p)) := h2.le.trans (Nat.mul_le_mul_left _ (by omega))
    have hp' : (0:ℝ) < p := by exact_mod_cast hprime.pos
    have hid : (z:ℝ)/p ≤ 2 * (z/p : ℕ) := (div_le_iff₀ hp').mpr (by exact_mod_cast (Nat.mul_comm _ _ ▸ h3))
    calc (z:ℝ)*(Real.log p/p) = (z/p)*Real.log p := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right hid (Real.log_nonneg (by exact_mod_cast hprime.one_le))
  have hrad (m : ℕ) (hm : m ∈ Ioc 0 z) : ∑ p ∈ z.primesBelow with p∣m, Real.log p ≤ Real.log z := by
    obtain ⟨hm0,hmz⟩ := mem_Ioc.mp hm
    have sub : z.primesBelow.filter (· ∣ m) ⊆ m.primeFactors := by
      intro p hp; exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesBelow (mem_filter.mp hp).1,(mem_filter.mp hp).2,hm0.ne'⟩
    calc _ ≤ ∑ p ∈ m.primeFactors, Real.log p := sum_le_sum_of_subset_of_nonneg sub
                 (fun p hp _ => Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
         _ = Real.log ((∏ p ∈ m.primeFactors,p:ℕ):ℝ) := by
             rw [Nat.cast_prod,Real.log_prod]; exact fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
         _ ≤ Real.log z := Real.log_le_log (by exact_mod_cast (prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)))
             (by exact_mod_cast ((Nat.le_of_dvd hm0 (Nat.prod_primeFactors_dvd m)).trans hmz))
  apply le_of_mul_le_mul_left _ hz'
  calc _ = ∑ p ∈ z.primesBelow, (z:ℝ) * (Real.log p / p) := mul_sum ..
       _ ≤ ∑ p ∈ z.primesBelow, 2 * (z/p : ℕ) * Real.log p := sum_le_sum hf
       _ = 2 * ∑ m ∈ Ioc 0 z, ∑ p ∈ z.primesBelow with p ∣ m, Real.log p := by
         calc _ = 2 * ∑ p ∈ z.primesBelow, ∑ m ∈ Ioc 0 z with p ∣ m, Real.log p := by
                  simp [Nat.Ioc_filter_dvd_card_eq_div,nsmul_eq_mul,mul_sum,mul_assoc]
              _ = _ := by congr 1; simp_rw [sum_filter]; exact sum_comm
       _ ≤ 2 * ∑ _ ∈ Ioc 0 z, Real.log z := by gcongr with m hm; exact hrad m hm
       _ = _ := by simp; ring


private theorem ep_compare_aux {p : ℕ} (hp : p.Prime) {t : ℝ} (ht : 0 ≤ t) (hth : t ≤ 1/2)
    (hlog : t * Real.log p ≤ 1) :
    (1 - (p:ℝ)^(-(1-t)))⁻¹ ≤ (1 - (p:ℝ)^(-(1+t)))⁻¹ * Real.exp (24*t*(Real.log p/p)) := by
  let u := (p:ℝ)^(-(1-t)); let v := (p:ℝ)^(-(1+t))
  let x := t * Real.log p
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ) < p := by linarith
  have hx : 0 ≤ x := mul_nonneg ht (Real.log_nonneg hp'.le)
  have hx' : x ≤ 1 := hlog
  have eu : u = Real.exp x / p := by
    dsimp [u,x]; rw [show -(1-t) = t+(-1) by ring, Real.rpow_add hp0,
      Real.rpow_neg_one, Real.rpow_def_of_pos hp0, mul_comm t]; rfl
  have ev : v = Real.exp (-x) / p := by
    dsimp [v,x]; rw [show -(1+t) = -t+(-1) by ring, Real.rpow_add hp0,
      Real.rpow_neg_one, Real.rpow_def_of_pos hp0, mul_neg, mul_comm t]; rfl
  have hus : u^2 ≤ 1/2 := by
    dsimp [u]
    rw [←Real.rpow_natCast, ←Real.rpow_mul hp0.le]
    calc _ ≤ (p:ℝ)^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le hp'.le (by norm_num; linarith)
         _ ≤ _ := by rw [Real.rpow_neg_one, inv_eq_one_div]; gcongr; exact_mod_cast hp.two_le
  have hu : u ≤ 3/4 := by nlinarith [sq_nonneg (u-3/4)]
  have hv : v < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp' (by linarith)
  have hdiff : u-v ≤ 6*x/p := by
    rw [eu,ev,←sub_div]; gcongr
    have h1 : Real.exp x ≤ 3 := (Real.exp_le_exp.mpr hx').trans (by linarith [Real.exp_one_lt_d9])
    calc Real.exp x - Real.exp (-x) = Real.exp x*(1-Real.exp (-(2*x))) := by
            rw [mul_sub,mul_one,←Real.exp_add,show x+ -(2*x) = -x by ring]
         _ ≤ Real.exp x*(2*x) := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(2*x))])
             (Real.exp_pos _).le
         _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h1 hx]
  have hmain : (1-v)/(1-u) ≤ 1+24*x/p := by
    apply (div_le_iff₀ (by linarith : 0<1-u)).mpr
    have hxpp : 0 ≤ x / p := div_nonneg hx hp0.le
    have hr := mul_le_mul_of_nonneg_right hu hxpp
    rw [show 6*x/p=6*(x/p) by ring] at hdiff
    rw [show 24*x/p=24*(x/p) by ring]
    nlinarith
  change (1-u)⁻¹ ≤ (1-v)⁻¹ * _
  rw [← div_eq_inv_mul, le_div_iff₀ (by linarith), mul_comm, ← div_eq_mul_inv]
  refine hmain.trans ?_
  rw [show 24*t*(Real.log p/p) = 24*x/p by dsimp [x]; ring]
  linarith only [Real.add_one_le_exp (24*x/p)]

private theorem ep_minus {z : ℕ} {t : ℝ} (hz : 0 < z) (ht : 0 < t) (ht' : t ≤ 1/2)
    (hzlog : t * Real.log z ≤ 1) : ep z (1-t) ≤ Real.exp 48 * (1+1/t) := by
  have hcomp := prod_le_prod (f:=fun p : ℕ => (1 - (p:ℝ)^(-(1-t)))⁻¹) (s:=z.primesBelow)
    (fun p hp => inv_nonneg.mpr <| sub_nonneg.mpr (le_of_lt <|
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt) (by linarith)))
    (fun p hp => ep_compare_aux (Nat.prime_of_mem_primesBelow hp) ht.le ht' <| le_trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).pos)
        (by exact_mod_cast (Nat.lt_of_mem_primesBelow hp).le)) ht.le) hzlog)
  rw [prod_mul_distrib,←Real.exp_sum,←mul_sum] at hcomp
  refine hcomp.trans ?_
  rw [mul_comm (Real.exp 48)]
  have he : Real.exp (24*t * ∑ p ∈ z.primesBelow, Real.log p / p) ≤ Real.exp 48 := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left (hash_log z hz) ht.le]
  apply mul_le_mul (ep_zeta z ht) he (Real.exp_pos _).le (by positivity)

private theorem ep_mono (z : ℕ) {s u : ℝ} (hs : 0 < s) (hsu : s ≤ u) : ep z u ≤ ep z s := by
  have hr (p : ℕ) (hp : p ∈ z.primesBelow) (r : ℝ) (hr : 0 < r) : 0 < 1-(p:ℝ)^(-r) :=
    sub_pos.mpr <| Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt) (by linarith)
  apply Finset.prod_le_prod
  · intro p hp; exact inv_nonneg.mpr (hr p hp u (hs.trans_le hsu)).le
  · intro p hp; apply inv_anti₀ (hr p hp s hs)
    simpa only [sub_le_sub_iff_left] using (show (p:ℝ)^(-u) ≤ (p:ℝ)^(-s) from
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_le) (by linarith))

/-- Weak Mertens product estimate with an explicit (nonoptimal) constant. -/
theorem mertens_up (z : ℕ) (hz : 2 ≤ Real.log z) : ep z 1 ≤ Real.exp 48 * (1+Real.log z) := by
  have h0 : 0 < z := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hz; linarith
  have ht : 0 < (1:ℝ)/Real.log z := by positivity
  have ht' : (1:ℝ)/Real.log z ≤ 1/2 := by gcongr
  have h := ep_minus h0 ht ht' (show (1:ℝ)/Real.log z*Real.log z ≤ 1 by field_simp; rfl)
  exact (ep_mono z (s:=1-1/Real.log z) (u:=1) (by linarith) (by linarith)).trans (by simpa using h)


theorem mertens_low (z : ℕ) : Real.log z ≤ ep z 1 := by
  cases z with
  | zero => simp [ep]
  | succ z =>
    have h := sum_weight (A:=Icc 1 z) (z:=z+1)
      (fun m hm => Nat.mem_smoothNumbers_of_lt (mem_Icc.mp hm).1 (Nat.lt_succ_of_le (mem_Icc.mp hm).2))
      (s:=1) (by norm_num)
    refine (log_add_one_le_harmonic z).trans ?_
    rw [harmonic_eq_sum_Icc]
    simpa [ep, Real.rpow_neg_one] using h

theorem volume_band {u z : ℕ} (huz : u ≤ z) (hu : 2 ≤ Real.log u) :
    (∏ p ∈ z.primesBelow \ u.primesBelow, (1-(1:ℝ)/p)) ≤ Real.exp 48*(1+Real.log u)/Real.log z := by
  have hupos : 0 < u := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hu; linarith
  have hlog : Real.log u ≤ Real.log z := Real.log_le_log (by exact_mod_cast hupos) (by exact_mod_cast huz)
  have he : (∏ p ∈ z.primesBelow \ u.primesBelow, (1-(1:ℝ)/p)) * ep z 1 = ep u 1 := by
    unfold ep
    rw [←Finset.prod_sdiff (Nat.primesBelow_mono huz) (f:=fun p:ℕ => (1-(p:ℝ)^(-(1:ℝ)))⁻¹), ←mul_assoc]
    simp_rw [Real.rpow_neg_one, one_div,Finset.prod_inv_distrib]
    rw [mul_inv_cancel₀,one_mul]
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hp' : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesBelow (mem_sdiff.mp hp).1).one_lt
    exact sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ hp').ne'
  apply (le_div_iff₀ (by linarith)).mpr
  refine (mul_le_mul_of_nonneg_left (mertens_low z) ?_).trans (he.le.trans (mertens_up u hu))
  apply Finset.prod_nonneg
  intro p hp; exact sub_nonneg.mpr <| (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
    (by exact_mod_cast (Nat.prime_of_mem_primesBelow (mem_sdiff.mp hp).1).one_le)).trans_eq (by norm_num)

theorem smooth_bound {N z : ℕ} (hN : 0 < N) (hz : 0 < z) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2)
    (hzlog : t * Real.log z ≤ 1) : ((Nat.smoothNumbersUpTo N z).card : ℝ) ≤
      N * Real.exp (-t * Real.log N) * (Real.exp 48 * (1+1/t)) := by
  calc _ ≤ (N:ℝ)^(1-t) * ep z (1-t) := rankin_smooth N z (by linarith)
       _ ≤ (N:ℝ)^(1-t) * _ := mul_le_mul_of_nonneg_left (ep_minus hz ht ht' hzlog) (by positivity)
       _ = _ := by
          rw [sub_eq_add_neg,Real.rpow_add (by exact_mod_cast hN), Real.rpow_one,
            Real.rpow_def_of_pos (by exact_mod_cast hN),mul_comm (Real.log _)]

#print axioms volume_band
#print axioms smooth_bound
end Erdos970.Sharp7
