import Submission.Proof.M23

/-! First moment of the reciprocal-totient sieve mass with an arbitrary omitted-prime set,
and absolute coefficient cost for the masked Selberg square. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Masked23
open Finset Real MeasureTheory
open Erdos970.Harmonic23 (mass)
noncomputable section

/-- The masked cumulative mass, with real cutoffs. -/
def massSum (W : Finset ℕ) (x : ℝ) : ℝ := ∑ d∈Icc 1 ⌊x⌋₊, maskedMass W d

def first (W : Finset ℕ) (x : ℝ) : ℝ := ∑ d∈Icc 1 ⌊x⌋₊, (d:ℝ)*maskedMass W d

private theorem masked_zero (W : Finset ℕ) : maskedMass W 0 = 0 := by
  simp [maskedMass,mass]

private theorem sum_from_one {f : ℕ → ℝ} (hf : f 0=0) (n : ℕ) :
    (∑ d∈Icc 0 n, f d) = ∑ d∈Icc 1 n, f d := by
  rw [Icc_eq_cons_Ioc (Nat.zero_le n),sum_cons,hf,zero_add,←Icc_add_one_left_eq_Ioc]
  rfl

private theorem abel (W : Finset ℕ) {x : ℝ} (hx : 0<x) :
    first W x = x * massSum W x - ∫ t in (0:ℝ)..x, massSum W t := by
  have hh := sum_mul_eq_sub_integral_mul (maskedMass W) (f:=id) hx.le
    (fun _ _ ↦ differentiableAt_id) (by simp)
  simp only [id,deriv_id',one_mul] at hh
  simp only [sum_from_one (masked_zero W), sum_from_one (f:=fun d:ℕ ↦ (d:ℝ)*maskedMass W d) (by simp)] at hh
  simpa only [intervalIntegral.integral_of_le hx.le,first,massSum] using hh

private theorem massSum_int (W : Finset ℕ) {x : ℝ} (hx : 0≤x) :
    IntervalIntegrable (massSum W) volume 0 x := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hx).2
  have hh := integrableOn_mul_sum_Icc (maskedMass W) (m:=1) (b:=x) (a:=0) le_rfl
    (g:=fun _ ↦ (1:ℝ)) (by simp)
  change IntegrableOn (fun t : ℝ ↦ ∑ d∈Icc 1 ⌊t⌋₊, maskedMass W d) (Set.Icc 0 x)
  simpa only [one_mul] using hh

/-- Uniform masked first moment. The explicit drift in `expansion` cancels exactly. -/
theorem first_est : ∃ C > (0:ℝ), ∀ W : Finset ℕ, (∀ p ∈ W, p.Prime) →
    ∀ x δ : ℝ, 0<x → 0<δ → δ ≤ 1/4 →
    |first W x - density W * x| ≤ C/δ * inflation W δ * x^(1-δ) := by
  obtain ⟨c,hc,he⟩ := expansion
  refine ⟨3*c,by positivity,fun W hW x δ hx hδ hδ' ↦ ?_⟩
  let B := constant + ∑ p∈W, log p/p
  let F := fun t : ℝ ↦ density W*(log t+B)
  let E := fun t : ℝ ↦ massSum W t - F t
  let K := c/δ * inflation W δ
  have hK : 0 ≤ K := by dsimp [K,inflation]; positivity
  have herr (t : ℝ) (ht : 0<t) : |E t| ≤ K * t^(-δ) := by
    simpa only [E,massSum,F,B,←add_assoc,K,mul_right_comm] using he W hW t δ ht hδ hδ'
  have hlog : IntervalIntegrable log volume 0 x := intervalIntegral.intervalIntegrable_log'
  have hF : IntervalIntegrable F volume 0 x :=
    (hlog.add intervalIntegrable_const).const_mul _
  have hI : ∫ t in (0:ℝ)..x, F t = density W*(x * log x-x + x*B) := by
    simp only [F,intervalIntegral.integral_const_mul,intervalIntegral.integral_add hlog intervalIntegrable_const,
      integral_log_from_zero_of_pos hx,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  have hEid : first W x - density W * x = x * E x - ∫ t in (0:ℝ)..x, E t := by
    rw [abel W hx,show (∫ t in (0:ℝ)..x, E t) = _ from intervalIntegral.integral_sub (massSum_int W hx.le) hF,hI]
    dsimp [E,F]; ring
  have hr : -1 < -δ := by linarith
  have ha : (|∫ t in (0:ℝ)..x, E t|) ≤ K * (x^(-δ+1)/(-δ+1)) := by
    have hi := intervalIntegral.norm_integral_le_of_norm_le (f:=E) (g:=fun t ↦ K*t^(-δ)) (μ:=volume) hx.le
      (Filter.Eventually.of_forall (fun t (ht : t∈Set.Ioc 0 x) ↦ by simpa using herr t ht.1))
      ((intervalIntegral.intervalIntegrable_rpow' hr).const_mul K)
    simpa only [Real.norm_eq_abs,intervalIntegral.integral_const_mul,integral_rpow (.inl hr),
      zero_rpow (by linarith : -δ+1 ≠ 0), sub_zero] using hi
  have hbx := mul_le_mul_of_nonneg_left (herr x hx) hx.le
  rw [hEid]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_nonneg hx.le]
  have hxpow : x*x^(-δ) = x^(1-δ) := by rw [sub_eq_add_neg,rpow_add hx,rpow_one]
  have hp : 0 ≤ x^(1-δ) := by positivity
  have hh : x^(-δ+1)/(-δ+1) ≤ 2*x^(1-δ) := by
    rw [show -δ+1=1-δ by ring, div_le_iff₀ (by linarith : 0<1-δ)]
    nlinarith [mul_nonneg hp (show 0≤1-2*δ by linarith)]
  have ha' := ha.trans (mul_le_mul_of_nonneg_left hh hK)
  rw [mul_left_comm, hxpow] at hbx
  dsimp only [K] at *
  simp only [div_eq_mul_inv] at hbx ha' ⊢
  linarith only [hbx,ha']

private theorem sq_tot {n : ℕ} (hn : Squarefree n) : n ≤ 2*n.totient^2 := by
  have hpr := Nat.prod_primeFactors_of_squarefree hn
  have ht : n.totient = ∏ p∈n.primeFactors, (p-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul,hpr,Nat.div_self (Nat.pos_of_ne_zero hn.ne_zero),one_mul]
  have h (p : ℕ) (hp : p ∈ n.primeFactors) : p ≤ (if p=2 then 2 else 1)*(p-1)^2 := by
    have h2 := (Nat.prime_of_mem_primeFactors hp).two_le
    split_ifs with hh
    · subst p; simp
    · have h3 : 1 < p-1 := by omega
      rw [one_mul]
      nlinarith [(show p-1+1=p by omega)]
  have hsum := prod_le_prod (f:=id) (fun p (_hp : p ∈ n.primeFactors) ↦ Nat.zero_le p) h
  rw [prod_mul_distrib,prod_pow] at hsum
  simp only [id,hpr,←ht,prod_ite_eq'] at hsum
  split_ifs at hsum <;> omega

private theorem mass_pos (n : ℕ) : 0 ≤ mass n := by unfold mass; split_ifs <;> positivity
private theorem masked_pos (W : Finset ℕ) (n : ℕ) : 0 ≤ maskedMass W n := by
  unfold maskedMass; split_ifs <;> first | exact le_rfl | exact mass_pos _
private theorem masked_le (W : Finset ℕ) (n : ℕ) : maskedMass W n ≤ mass n := by
  unfold maskedMass; split_ifs <;> first | exact le_rfl | exact mass_pos _

private theorem mass_half (n : ℕ) (hn : 1≤n) : mass n ≤ 2*(n:ℝ)^(-(1/2:ℝ)) := by
  by_cases hs : Squarefree n
  · have h0 : 0 < (n:ℝ) := by exact_mod_cast hn
    have ht : 0 < (n.totient:ℝ) := by exact_mod_cast Nat.totient_pos.2 hn
    have hh : (n:ℝ) ≤ 2*(n.totient:ℝ)^2 := by exact_mod_cast sq_tot hs
    have h2 : √(n:ℝ) ≤ 2*(n.totient:ℝ) := Real.sqrt_le_iff.2 ⟨by positivity,by nlinarith [sq_nonneg (n.totient:ℝ)]⟩
    rw [mass,if_pos hs,rpow_neg h0.le,←sqrt_eq_rpow,←div_eq_mul_inv,←one_div]
    exact (div_le_div_iff₀ ht (sqrt_pos.2 h0)).2 (by linarith)
  · rw [mass,if_neg hs]; positivity

private def maj (n : ℕ) := 2 * (n:ℝ)^(-(5/4:ℝ))
private def S : ℝ := ∑' n : ℕ, maj n
private theorem S0 : 0 ≤ S := by unfold S maj; positivity
private theorem maj_sum : Summable maj := (summable_nat_rpow.2 (by norm_num : -(5/4:ℝ)< -1)).mul_left 2

private theorem dir_bound (N : ℕ) {δ : ℝ} (hδ : δ≤1/4) :
    (∑ m∈Icc 1 N, mass m * (m:ℝ)^(δ-1)) ≤ S := by
  refine (sum_le_sum (g:=maj) (fun m hm ↦ ?_)).trans (maj_sum.sum_le_tsum _ (fun n _ ↦ by unfold maj; positivity))
  have hm1 := (mem_Icc.1 hm).1
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have h0 : 0 < (m:ℝ) := by linarith
  calc
    _ ≤ 2*(m:ℝ)^(-(1/2:ℝ)) * (m:ℝ)^(δ-1) := mul_le_mul_of_nonneg_right (mass_half m hm1) (by positivity)
    _ = 2*(m:ℝ)^(δ-3/2) := by rw [mul_assoc,←rpow_add h0]; congr 2; ring
    _ ≤ maj m := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le h1 (by linarith)) zero_le_two

/-- The absolute Selberg numerator. A subfamily of the non-omitted prime moduli can only
reduce each of these nonnegative coefficients. At a squarefree product `d`, the remaining
inner factors are precisely the squarefree integers coprime to `d` and avoiding `W`. -/
def numerator (W : Finset ℕ) (R d : ℕ) : ℝ :=
    ((d:ℝ) * maskedMass W d) * ∑ m ∈ Icc 1 (R/d), maskedMass (W ∪ d.primeFactors) m

private theorem reorder (W : Finset ℕ) (R : ℕ) :
    (∑ d∈Icc 1 R, numerator W R d) ≤ ∑ m∈Icc 1 R, mass m * first W ((R:ℝ)/m) := by
  let a (d : ℕ) := (d:ℝ) * maskedMass W d
  have h0 (d : ℕ) : 0≤a d := mul_nonneg (Nat.cast_nonneg _) (masked_pos _ _)
  have hd (d : ℕ) (hdR : d∈Icc 1 R) :
      numerator W R d ≤ ∑ m∈Icc 1 R, if m*d≤R then mass m*a d else 0 := by
    have h1 : 0 < d := (mem_Icc.1 hdR).1
    have hset : (Icc 1 R).filter (fun m ↦ m*d ≤ R) = Icc 1 (R/d) := by
      ext m; simp only [mem_filter,mem_Icc,←Nat.le_div_iff_mul_le h1]; have := Nat.div_le_self R d; omega
    rw [←sum_filter,hset,←sum_mul,numerator,mul_comm]
    exact mul_le_mul_of_nonneg_right (sum_le_sum fun m _ ↦ masked_le _ m) (h0 _)
  refine (sum_le_sum hd).trans_eq ?_
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  have hm1 : 0 < m := (mem_Icc.1 hm).1
  have hset : (Icc 1 R).filter (fun d ↦ m*d ≤ R) = Icc 1 (R/m) := by
    ext d; simp only [mem_filter,mem_Icc,mul_comm m d,←Nat.le_div_iff_mul_le hm1]; have := Nat.div_le_self R m; omega
  rw [←sum_filter,hset,←mul_sum,first,Nat.floor_div_natCast,Nat.floor_natCast]

/-- Sharp first-order dependence on the omitted-prime density in the absolute coefficient
cost. In the Selberg upper square, the unnormalized CRT remainder costs the square of this
quantity, so when `inflation/δ = o(density * R^δ)` one can take `R=√H`. -/
theorem cost_bound : ∃ C > (0:ℝ), ∀ W : Finset ℕ, (∀ p ∈ W, p.Prime) →
    ∀ (R : ℕ), 1≤R → ∀ (δ : ℝ), 0<δ → δ ≤ 1/4 →
    (∑ d∈Icc 1 R, numerator W R d) ≤ C * (density W * R + inflation W δ / δ * (R:ℝ)^(1-δ)) := by
  obtain ⟨c,hc,he⟩ := first_est
  let C := (1+c)*(1+S)
  have hS := S0
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,fun W hW R hR δ hδ hδ' ↦ ?_⟩
  have hR0 : 0<(R:ℝ) := by exact_mod_cast hR
  have hφ : 0≤density W := prod_nonneg (fun p hp ↦ sub_nonneg.2 (inv_le_one_of_one_le₀ (by exact_mod_cast (hW _ hp).one_lt.le)))
  have hI : 0 ≤ inflation W δ := prod_nonneg (fun p _ ↦ by positivity)
  let X := density W * R
  let Y := inflation W δ / δ * (R:ℝ)^(1-δ)
  have hX : 0≤X := by dsimp [X]; positivity
  have hY : 0≤Y := by dsimp [Y]; positivity
  have hs (m) (hm : m∈Icc 1 R) :
      mass m * first W ((R:ℝ)/m) ≤ X*(mass m*(m:ℝ)^(-(1:ℝ))) + c*Y*(mass m*(m:ℝ)^(δ-1)) := by
    have hm0 : 0 < (m:ℝ) := by exact_mod_cast (mem_Icc.1 hm).1
    have h := (abs_le.1 (he W hW ((R:ℝ)/m) δ (div_pos hR0 hm0) hδ hδ')).2
    rw [div_rpow hR0.le hm0.le] at h
    have hh := mul_le_mul_of_nonneg_left h (mass_pos m)
    rw [rpow_neg_one,show δ-1 = -(1-δ) by ring,rpow_neg hm0.le]
    dsimp [X,Y]; simp only [div_eq_mul_inv] at hh ⊢; linarith only [hh]
  have hm0 := dir_bound R (δ:=0) (by norm_num)
  norm_num only [zero_sub] at hm0
  have hm1 := dir_bound R hδ'
  apply (reorder W R).trans
  refine (sum_le_sum hs).trans ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  dsimp only [C]; change _ ≤ (1+c)*(1+S)*(X+Y)
  have h1 := mul_le_mul_of_nonneg_left hm0 hX
  have h2 := mul_le_mul_of_nonneg_left hm1 (mul_nonneg hc.le hY)
  nlinarith [mul_nonneg (mul_nonneg hc.le hS) hX, mul_nonneg (mul_nonneg hS hY) zero_le_one, mul_nonneg hc.le (add_nonneg hX hY)]

private theorem masked_mul_le (W : Finset ℕ) (d m : ℕ) :
    maskedMass W (m*d) ≤ maskedMass W d * maskedMass (W ∪ d.primeFactors) m := by
  have h0 : 0 ≤ maskedMass W d * maskedMass (W ∪ d.primeFactors) m :=
    mul_nonneg (masked_pos _ _) (masked_pos _ _)
  by_cases hw : ∃ p∈W, p ∣ m*d
  · rwa [maskedMass, if_pos hw]
  by_cases hs : Squarefree (m*d)
  · obtain ⟨hcop,hsm,hsd⟩ := Nat.squarefree_mul_iff.mp hs
    have hwd : ¬ ∃ p∈W, p ∣ d := fun ⟨p,hp,hpd⟩ ↦ hw ⟨p,hp,hpd.trans (dvd_mul_left d m)⟩
    have hwm : ¬ ∃ p∈W ∪ d.primeFactors, p ∣ m := by
      rintro ⟨p,hp,hpm⟩
      rcases mem_union.1 hp with hp|hp
      · exact hw ⟨p,hp,hpm.trans (dvd_mul_right m d)⟩
      · exact (Nat.Prime.coprime_iff_not_dvd (Nat.prime_of_mem_primeFactors hp)).1
          (hcop.symm.of_dvd_left (Nat.dvd_of_mem_primeFactors hp)) hpm
    simp only [maskedMass,if_neg hw,if_neg hwd,if_neg hwm,mass,if_pos hs,if_pos hsm,if_pos hsd,Nat.totient_mul hcop,Nat.cast_mul,mul_inv_rev,le_refl]
  · rwa [maskedMass, if_neg hw, mass, if_neg hs]

/-- Each weighted squarefree divisor-sum is the unsigned coefficient mass of the
Ramanujan product basis. Summing over the cutoff uses precisely `numerator`. -/
theorem divisor_cost (W : Finset ℕ) (R : ℕ) :
    (∑ n∈Icc 1 R, maskedMass W n * (∑ d∈n.divisors, (d:ℝ))) ≤ ∑ d∈Icc 1 R, numerator W R d := by
  have hdiv (n : ℕ) (hn : n∈Icc 1 R) : (Icc 1 R).filter (· ∣ n) = n.divisors := by
    have ⟨hn1,hnR⟩ := mem_Icc.1 hn
    ext d
    simp only [mem_filter,mem_Icc,Nat.mem_divisors]
    constructor
    · exact fun h ↦ ⟨h.2,by omega⟩
    · rintro ⟨hd,hn'⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn1,(Nat.le_of_dvd hn1 hd).trans hnR⟩,hd⟩
  have hrow (n : ℕ) (hn : n∈Icc 1 R) : maskedMass W n * (∑ d ∈ n.divisors, (d:ℝ)) =
      ∑ d ∈ Icc 1 R, if d ∣ n then maskedMass W n * d else 0 := by
    rw [←sum_filter,hdiv n hn,mul_sum]
  rw [sum_congr rfl hrow,sum_comm]
  apply sum_le_sum
  intro d hd
  have ⟨hd1,hdR⟩ := mem_Icc.1 hd
  have himg : ((Icc 1 R).filter (d ∣ ·)) = (Icc 1 (R/d)).image (·*d) := by
    ext n
    constructor
    · intro h
      obtain ⟨⟨hn1,hnR⟩,hnd⟩ := (mem_filter.1 h).imp_left mem_Icc.1
      exact mem_image.2 ⟨n/d,mem_Icc.2 ⟨Nat.div_pos (Nat.le_of_dvd hn1 hnd) hd1, Nat.div_le_div_right hnR⟩, Nat.div_mul_cancel hnd⟩
    · rintro h
      obtain ⟨m,hm,rfl⟩ := mem_image.1 h
      exact mem_filter.2 ⟨mem_Icc.2 ⟨Nat.mul_pos (mem_Icc.1 hm).1 hd1, (Nat.le_div_iff_mul_le hd1).1 (mem_Icc.1 hm).2⟩, dvd_mul_left d m⟩
  rw [←sum_filter,himg,sum_image (mul_left_injective₀ (Nat.ne_of_gt hd1)).injOn,numerator,mul_sum]
  apply sum_le_sum; intro m hm
  simpa only [mul_assoc,mul_comm (d:ℝ)] using mul_le_mul_of_nonneg_right (masked_mul_le W d m) (Nat.cast_nonneg (α:=ℝ) d)

#print axioms first_est
#print axioms cost_bound
#print axioms divisor_cost
end
end Erdos970.Masked23
