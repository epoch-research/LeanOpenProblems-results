import Submission.R970.ChebStirling2

/-! # Positive reciprocal prime mass in every terminal finite-ratio interval

The Chebyshev factorial score uses the period-30 floor filter, not a short-interval PNT.
The factorial divisor identity follows the elementary first-Mertens argument of `Mertens9`.
-/
namespace Erdos970.PrimeTerminal2
open Finset Real Filter
open scoped ArithmeticFunction.vonMangoldt
noncomputable section
private theorem card_divisibles (z p : ℕ) (hp : 0 < p) :
    ((Finset.Ioc 0 z).filter (p ∣ ·)).card = z / p := by
  classical
  have hinj := Finset.card_nbij' (s := (Finset.Ioc 0 z).filter (p ∣ ·))
      (t := Finset.Ioc 0 (z/p)) (fun n => n/p) (fun u => u*p)
  rw [← show (Finset.Ioc 0 (z / p)).card = z / p by simp]
  apply hinj
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn,hpn⟩
    exact Finset.mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Ioc.mp hn).1 hpn) hp,
      Nat.div_le_div_right (mem_Ioc.mp hn).2⟩
  · intro u hu
    rcases Finset.mem_Ioc.mp hu with ⟨hu1,hu2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by positivity,Nat.mul_le_of_le_div _ _ _ hu2⟩,
      dvd_mul_left _ _⟩
  · intro n hn; exact Nat.div_mul_cancel (Finset.mem_filter.mp hn).2
  · intro u _; exact Nat.mul_div_cancel _ hp

private lemma factorial_lambda (N : ℕ) : ∑ d ∈ Ioc 0 N, ↑(N/d)*Λ d = log N.factorial := by
  classical
  calc ∑ d ∈ Ioc 0 N, ↑(N/d)*Λ d = ∑ d ∈ Ioc 0 N, ∑ n ∈ Ioc 0 N, if d∣n then Λ d else 0 := by
          apply sum_congr rfl; intro d hd; rw [← sum_filter]
          simp [card_divisibles N d (mem_Ioc.mp hd).1]
    _ = _ := sum_comm
    _ = ∑ n ∈ Ioc 0 N, log ↑n := by
          apply sum_congr rfl; intro n hn; rw [← sum_filter, ← ArithmeticFunction.vonMangoldt_sum]
          congr 1
          ext d; rw [mem_filter,Nat.mem_divisors,mem_Ioc]
          have hh := mem_Ioc.mp hn
          constructor
          · rintro ⟨_,hd⟩; exact ⟨hd,hh.1.ne'⟩
          · rintro ⟨hd,_⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hh.1,(Nat.le_of_dvd hh.1 hd).trans hh.2⟩,hd⟩
    _ = _ := by
          induction N with
          | zero => simp
          | succ n ih =>
              rw [sum_Ioc_succ_top (by omega),ih,Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity) (by positivity)]
              ring

private lemma log_factorial_ext {m n : ℕ} (hm : m ≤ n) :
    log (m.factorial:ℝ) = ∑ d ∈ Ioc 0 n, ((m/d:ℕ):ℝ)*Λ d := by
  rw [← factorial_lambda]
  apply sum_subset (Ioc_subset_Ioc_right hm)
  intro d hd hp
  have hpos := (mem_Ioc.mp hd).1
  have hmd : m < d := lt_of_not_ge (fun h => hp (mem_Ioc.mpr ⟨hpos,h⟩))
  simp [Nat.div_eq_of_lt hmd]

/-- The finite Chebyshev floor filter; no periodic averaging. -/
theorem facScore_le_psi (n : ℕ) : facScore n ≤ Chebyshev.psi (30*(n:ℝ)) := by
  let M : ℕ := 30*n
  rw [show 30*(n:ℝ) = (M:ℝ) by simp [M],Chebyshev.psi,Nat.floor_natCast,facScore]
  have h {k : ℕ} (hk : k ≤ 30) := log_factorial_ext (m:=k*n) (n:=M) (Nat.mul_le_mul_right n hk)
  rw [h (by decide : 30 ≤ 30),h (by decide : 15 ≤ 30),h (by decide : 10 ≤ 30),
    h (by decide : 6 ≤ 30),log_factorial_ext (m:=n) (n:=M) (by dsimp [M]; omega)]
  simp only [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply sum_le_sum
  intro d _
  have swap (k : ℕ) : (30*n/k)/d=(30*n/d)/k := by rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_comm k d]
  have h15 := swap 2; have h10 := swap 3; have h6 := swap 5; have h1 := swap 30
  rw [show 30*n/2=15*n by omega] at h15
  rw [show 30*n/3=10*n by omega] at h10
  rw [show 30*n/5=6*n by omega] at h6
  rw [show 30*n/30=n by omega] at h1
  let k := 30*n/d
  have hcoef : k + k/30 ≤ 1 + k/2 + k/3 + k/5 := by omega
  have hcoef' : (k:ℝ)+(k/30:ℕ) ≤ 1 + (k/2:ℕ) + (k/3:ℕ) + (k/5:ℕ) := by exact_mod_cast hcoef
  rw [h15,h10,h6,h1,← sub_mul,← sub_mul,← sub_mul,← add_mul,← one_mul (Λ d)]
  -- Keep the multiplier on the right unexpanded while comparing the floor factors.
  nlinarith only [mul_le_mul_of_nonneg_right hcoef' (ArithmeticFunction.vonMangoldt_nonneg (n:=d))]

private lemma psi_lower' : ∀ᶠ x:ℝ in atTop,
    1.24 * log 2 * (x-30) ≤ Chebyshev.psi x := by
  have hf : Tendsto (fun x:ℝ => ⌊x/30⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const (by norm_num))
  filter_upwards [hf.eventually eventually_facScore,eventually_ge_atTop (0:ℝ)] with x hx hx0
  let n : ℕ := ⌊x/30⌋₊
  have h30 : (30:ℝ)*n ≤ x := by linarith [Nat.floor_le (by positivity : 0 ≤ x/30)]
  have h30' : x-30 ≤ (30:ℝ)*n := by linarith [Nat.sub_one_lt_floor (x/30)]
  calc _ ≤ 1.24*log 2*(30*(n:ℝ)) := by gcongr
       _ ≤ facScore n := by convert hx using 2; norm_num [n]
       _ ≤ Chebyshev.psi ((30:ℝ)*n) := facScore_le_psi _
       _ ≤ _ := Chebyshev.psi_mono h30

lemma eventual_theta_margin : ∀ᶠ R:ℝ in atTop,
    (log 2/100)*R ≤ Chebyshev.theta (1.8*R) - Chebyshev.theta (1.1*R) := by
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hδ : 0 < log 2/100 := by positivity
  have hg : ∀ᶠ R:ℝ in atTop, 2*|C| ≤ (log 2/100)*√R :=
    ((Real.tendsto_sqrt_atTop.const_mul_atTop hδ).eventually_ge_atTop _)
  have hlim : Tendsto (fun R:ℝ => 1.8*R) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop (10000:ℝ),hg,hlim.eventually psi_lower'] with R hR hz hl
  have hr : 0 ≤ R := by linarith
  have hr' := sq_sqrt hr
  have hs : √(1.8*R) ≤ 2*√R := by rw [sqrt_le_iff]; exact ⟨by positivity,by nlinarith⟩
  have hsmall : C*√(1.8*R) ≤ log 2/100*R := calc
    _ ≤ |C| *(2*√R) := mul_le_mul (le_abs_self _) hs (by positivity) (abs_nonneg _)
    _ = (2*|C|)*√R := by ring
    _ ≤ (log 2/100*√R)*√R := mul_le_mul_of_nonneg_right hz (sqrt_nonneg R)
    _ = _ := by rw [mul_assoc, Real.mul_self_sqrt hr]
  have hupper := Chebyshev.theta_le_log4_mul_x (x:=1.1*R) (by positivity)
  rw [show (4:ℝ)=2^2 by norm_num,log_pow] at hupper
  norm_num1 at hupper
  nlinarith only [hδ,hC (1.8*R), hl, hsmall, hupper, mul_le_mul_of_nonneg_left hR
    (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

def lane (R : ℝ) : Finset ℕ := ⌊1.8*R⌋₊.primesLE \ ⌊1.1*R⌋₊.primesLE

lemma mem_lane {p : ℕ} {R : ℝ} (hR : 0 ≤ R) : p∈lane R ↔
    p.Prime ∧ 1.1*R < p ∧ (p:ℝ) ≤ 1.8*R := by
  rw [lane, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE,
    Nat.le_floor_iff (by positivity : 0 ≤ 1.8*R),Nat.le_floor_iff (by positivity : 0 ≤ 1.1*R)]
  constructor
  · rintro ⟨⟨h, hp⟩,hl⟩
    exact ⟨hp, lt_of_not_ge (fun h' => hl ⟨h',hp⟩), h⟩
  · rintro ⟨h,hl,hu⟩
    exact ⟨⟨hu,h⟩,fun hz => hl.not_ge hz.1⟩

lemma sum_log_eq {R : ℝ} (hR : 0 ≤ R) : (∑ p ∈ lane R, log p) =
    Chebyshev.theta (1.8*R) - Chebyshev.theta (1.1*R) :=
  (sum_sdiff_eq_sub (f:=fun p:ℕ => log p)
    (Nat.primesLE_mono (Nat.floor_mono (show 1.1*R ≤ 1.8*R by linarith)))).trans
    (by simp [Chebyshev.theta_eq_sum_primesLE])

/-- Uniform unconditional terminal prime fee, on every original interval. -/
theorem sum_inv_lower : ∀ᶠ R:ℝ in atTop,
    (log 2/400)/log R ≤ ∑ p ∈ lane R, (p:ℝ)⁻¹ := by
  filter_upwards [eventually_ge_atTop (2:ℝ),eventual_theta_margin] with R hR hθ
  have hr : 0 < R := by linarith
  have hl : 0 < log R := log_pos (by linarith)
  have hup : log (1.8*R) ≤ 2*log R := by
    rw [log_mul (by norm_num) hr.ne']
    linarith [log_le_log (by norm_num : (0:ℝ) < 1.8) (show 1.8 ≤ R by linarith)]
  rw [← sum_log_eq hr.le] at hθ
  have hs : (∑ p ∈ lane R, log p) ≤ (4*R*log R)*(∑ p ∈ lane R, (p:ℝ)⁻¹) := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨hp',_,hpu⟩ := (mem_lane hr.le).mp hp
    have hpp : 0 < (p:ℝ) := Nat.cast_pos.mpr hp'.pos
    rw [← div_eq_mul_inv,le_div_iff₀ hpp]
    have h₁ := (log_le_log hpp hpu).trans hup
    nlinarith only [mul_le_mul h₁ hpu hpp.le (by positivity : 0 ≤ 2*log R),
      mul_nonneg hr.le hl.le]
  apply (div_le_iff₀ hl).mpr
  apply (mul_le_mul_iff_left₀ hr).mp
  nlinarith only [hθ.trans hs]

lemma lane_sum_le {T : Finset ℕ} {R : ℝ} (hR : 0 ≤ R)
    (hT : ∀ p : ℕ, p.Prime → 1.1*R < p → (p:ℝ) ≤ 1.8*R → p∈T) :
    (∑ p ∈ lane R, (p:ℝ)⁻¹) ≤ ∑ p ∈ T, (p:ℝ)⁻¹ := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨h,h₁,h₂⟩ := (mem_lane hR).mp hp; exact hT _ h h₁ h₂
  · intros; positivity

/-- Macro radius version, simultaneous in all terminal sets of the slab. -/
theorem uniform_window : ∀ᶠ D:ℝ in atTop, ∀ R:ℝ,
    D^(0.37:ℝ) ≤ R → R ≤ D^(0.43:ℝ) → ∀ T : Finset ℕ,
    (∀ p:ℕ, p.Prime → 1.1*R < p → (p:ℝ) ≤ 1.8*R → p∈T) →
      (log 2/400)/log D ≤ ∑ p ∈ T, (p:ℝ)⁻¹ := by
  obtain ⟨x,hx⟩ := eventually_atTop.mp sum_inv_lower
  have ht : Tendsto (fun D:ℝ => D^(0.37:ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop (2:ℝ),ht.eventually_ge_atTop (max 2 x)] with D hD h
  intro R hl hu T hT
  have hR : 2 ≤ R := ((le_max_left _ _).trans h).trans hl
  apply le_trans _ ((hx R (((le_max_right _ _).trans h).trans hl)).trans (lane_sum_le (by linarith) hT))
  apply div_le_div_of_nonneg_left (by positivity) (log_pos (by linarith))
  apply log_le_log (by linarith)
  apply hu.trans
  calc D^(0.43:ℝ) ≤ D^(1:ℝ) := rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
       _ = _ := rpow_one _

theorem uniform_window_nat : ∀ᶠ D:ℕ in atTop, ∀ R:ℝ,
    (D:ℝ)^(0.37:ℝ) ≤ R → R ≤ (D:ℝ)^(0.43:ℝ) → ∀ T : Finset ℕ,
    (∀ p:ℕ, p.Prime → 1.1*R < p → (p:ℝ) ≤ 1.8*R → p∈T) →
      (log 2/400)/log D ≤ ∑ p ∈ T, (p:ℝ)⁻¹ :=
  tendsto_natCast_atTop_atTop.eventually uniform_window

end
end Erdos970.PrimeTerminal2
