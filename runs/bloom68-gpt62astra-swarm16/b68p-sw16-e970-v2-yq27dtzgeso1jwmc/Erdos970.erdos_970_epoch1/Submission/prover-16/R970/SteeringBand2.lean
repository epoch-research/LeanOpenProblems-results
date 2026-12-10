import Mathlib

/-! # Reciprocal mass of a narrow prime-log band

The first Mertens estimate for `∑ p ≤ N, log p / p` is the one from Mertens9.lean
(shared source f-29, lines 7–23 and 46–171). Its declarations are private here so
this file imports only Mathlib and can coexist with `JacobPoly.Mertens`.
-/

namespace Erdos970.Steer2
open Finset Real
noncomputable section

section FirstMertens
open scoped ArithmeticFunction.vonMangoldt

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

private def lambdaMass (N : ℕ) : ℝ := ∑d ∈ Ioc 0 N, Λ d / d

private def logMass (N : ℕ) : ℝ := ∑p ∈ N.primesLE, log p / p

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

private lemma lambda_error (N : ℕ) (hN : 0<N) : |lambdaMass N - log N| ≤ log 4+5 := by
  have hnr : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hround : ∑ d ∈ Ioc 0 N, ↑(N/d)*Λ d ≤ lambdaMass N*N := by
    rw [lambdaMass,Finset.sum_mul]; exact sum_le_sum fun d hd =>
      calc (↑(N/d):ℝ)*Λ d ≤ ((N:ℝ)/d)*Λ d := mul_le_mul_of_nonneg_right Nat.cast_div_le ArithmeticFunction.vonMangoldt_nonneg
        _ = _ := by ring
  have hround' : lambdaMass N*N ≤ (∑ d ∈ Ioc 0 N, ↑(N/d)*Λ d) + Chebyshev.psi N := by
    rw [lambdaMass,Finset.sum_mul,Chebyshev.psi,Nat.floor_natCast,← sum_add_distrib]
    apply sum_le_sum; intro d hd
    have hdp := (mem_Ioc.mp hd).1
    have hh : (N:ℝ)/d < ↑(N/d)+1 := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hdp),mul_comm]
      exact_mod_cast Nat.lt_mul_div_succ N hdp
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [mul_le_mul_of_nonneg_right hh.le (ArithmeticFunction.vonMangoldt_nonneg (n := d))]
  rw [factorial_lambda] at hround hround'
  have hu0 := Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos N)) (Nat.cast_le.mpr (Nat.factorial_le_pow N))
  rw [Nat.cast_pow, Real.log_pow] at hu0
  have hl0 := Stirling.le_log_factorial_stirling hN.ne'
  have hpi : 0 ≤ log (2*π) := log_nonneg (by linarith only [Real.pi_gt_three])
  have hpsi := Chebyshev.psi_le_const_mul_self hnr.le
  have lpos : 0 ≤ log (4:ℝ) := log_nonneg (by norm_num)
  rw [abs_le]
  constructor
  · apply (mul_le_mul_iff_left₀ hnr).mp
    nlinarith only [hl0,hround,hpi,Real.log_natCast_nonneg N,hnr,mul_nonneg hnr.le lpos]
  · apply (mul_le_mul_iff_left₀ hnr).mp
    nlinarith only [hu0,hround',hpsi,hnr]

private def excess (n : ℕ) : ℝ := Λ n - (if n.Prime then log n else 0)
private lemma excess_nonneg (n : ℕ) : 0 ≤ excess n := by
  unfold excess; split_ifs with h
  · simp [ArithmeticFunction.vonMangoldt_apply_prime h]
  · simp
private lemma excess_cum (N : ℕ) : ∑ d∈Ioc 0 N, excess d = Chebyshev.psi N - Chebyshev.theta N := by
  rw [Chebyshev.psi,Nat.floor_natCast,Chebyshev.theta_eq_sum_primesLE_log,Nat.primesLE_eq_filter_Ioc_zero,Finset.sum_filter,← Finset.sum_sub_distrib]
  rfl
private lemma weighted_excess (N : ℕ) : lambdaMass N-logMass N = ∑ d∈Ioc 0 N, excess d /d := by
  unfold lambdaMass logMass excess; rw [Nat.primesLE_eq_filter_Ioc_zero,Finset.sum_filter,← Finset.sum_sub_distrib]
  apply sum_congr rfl; intro n _; split_ifs <;> ring

private lemma weighted_excess_bounded : ∃ C, 0≤C ∧ ∀ N, lambdaMass N - logMass N ≤ C := by
  classical
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let c := max 0 C
  have hc : 0≤c := le_max_left ..
  let r := (√2:ℝ)⁻¹
  have hs : (0:ℝ) < √2 := by positivity
  have hs1 : (1:ℝ) < √2 := by nlinarith only [hs,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have hr : 0≤r := inv_nonneg.mpr hs.le
  have hr1 : r<1 := inv_lt_one_of_one_lt₀ hs1
  have hsum := summable_geometric_of_lt_one hr hr1
  have hblock (i : ℕ) : ∑n ∈ Ioc (2^i) (2^(i+1)), excess n /n ≤ (c*√2)*r^i := by
    let b := 2^i
    have hb : 0 < (b:ℝ) := by dsimp [b];positivity
    calc ∑n ∈ Ioc (2^i) (2^(i+1)), excess n /n ≤ ∑n ∈ Ioc b (2^(i+1)), excess n /b := by
          apply sum_le_sum; intro n hn
          apply div_le_div_of_nonneg_left (excess_nonneg _) hb (Nat.cast_le.mpr (mem_Ioc.mp hn).1.le)
      _ ≤ ∑n ∈ Ioc 0 (2^(i+1)), excess n /b := sum_le_sum_of_subset_of_nonneg
            (fun _ hh => mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp hh).1,(mem_Ioc.mp hh).2⟩)
            (fun n _ _ => div_nonneg (excess_nonneg n) hb.le)
      _ = (Chebyshev.psi (↑(2^(i+1):ℕ)) - Chebyshev.theta (↑(2^(i+1):ℕ)))/b := by rw [← sum_div,excess_cum]
      _ ≤ C * √(↑(2^(i+1):ℕ)) /b := div_le_div_of_nonneg_right (hC _) hb.le
      _ ≤ c * √(↑(2^(i+1):ℕ)) /b := by gcongr; exact le_max_right ..
      _ = _ := by
          dsimp [b,r]; push_cast
          have hh : √((2:ℝ)^(i+1)) = (√2)^i * √2 := by
            rw [pow_succ,Real.sqrt_mul (by positivity)]
            congr 1
            induction i with
            | zero => simp
            | succ i ih => rw [pow_succ, Real.sqrt_mul (by positivity),ih (by positivity),pow_succ]
          have he : (2:ℝ)^i = (√2^i)^2 := by rw [pow_right_comm,Real.sq_sqrt (by norm_num)]
          rw [hh,he,inv_pow]
          field_simp
  let f (n : ℕ) : ℝ := excess n / n
  have hmono : Monotone (fun n : ℕ => ∑ d∈ Ioc 0 n, f d) := by
    intro n m h; exact sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right h)
       (fun d _ _ => div_nonneg (excess_nonneg d) (by positivity))
  have hpre (i : ℕ) : ∑n ∈ Ioc 0 (2^i), f n ≤ c*√2*(∑j∈range i, r^j) := by
    induction i with
    | zero => norm_num [f,excess]
    | succ i ih =>
      rw [← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le (2^i)) (by rw [pow_succ];omega : 2^i ≤ 2^(i+1)),sum_union (by
        apply disjoint_left.mpr; intro n h₁ h₂; exact (mem_Ioc.mp h₂).1.not_ge (mem_Ioc.mp h₁).2),sum_range_succ,mul_add]
      exact add_le_add ih (hblock i)
  use c * √2 * ∑' j:ℕ, r^j
  refine ⟨mul_nonneg (mul_nonneg hc hs.le) (tsum_nonneg fun j => pow_nonneg hr j),?_⟩
  intro N; rw [weighted_excess]
  exact (hmono (Nat.lt_pow_self (by decide : 1<2) (n:=N)).le).trans ((hpre N).trans
       (mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun j _ => pow_nonneg hr j)) (mul_nonneg hc hs.le)))

private theorem log_mass_error : ∃ C : ℝ, 0≤C ∧ ∀N : ℕ, 0<N → |logMass N - log N| ≤ C := by
  obtain ⟨c,hc,he⟩ := weighted_excess_bounded
  refine ⟨log 4+5+c,by linarith only [hc,log_nonneg (by norm_num : (1:ℝ)≤4)],?_⟩
  intro N hn
  have hm := abs_le.mp (lambda_error N hn)
  have hx := he N
  have hnn : 0 ≤ lambdaMass N - logMass N := by
    rw [weighted_excess]; exact sum_nonneg (fun d _ => div_nonneg (excess_nonneg d) (by positivity))
  rw [abs_le]; constructor <;> linarith only [hm.1,hm.2,hc,hx,hnn]

end FirstMertens

private def cutoff (x : ℝ) : ℕ := ⌊exp x⌋₊

/-- Primes in the lower-open, upper-closed log interval `(l,u]`. -/
noncomputable def primes (l u : ℝ) : Finset ℕ :=
  (cutoff u).primesLE \ (cutoff l).primesLE

private lemma mem_cutoff {p : ℕ} {x : ℝ} :
    p ∈ (cutoff x).primesLE ↔ p.Prime ∧ log p ≤ x := by
  rw [Nat.mem_primesLE]
  have hle : p ≤ cutoff x ↔ (p : ℝ) ≤ exp x := Nat.le_floor_iff (exp_pos x).le
  constructor
  · rintro ⟨hle', hp⟩
    exact ⟨hp, (log_le_iff_le_exp (Nat.cast_pos.mpr hp.pos)).mpr (hle.mp hle')⟩
  · rintro ⟨hp, hx⟩
    exact ⟨hle.mpr ((log_le_iff_le_exp (Nat.cast_pos.mpr hp.pos)).mp hx), hp⟩

lemma mem_primes_iff {p : ℕ} {l u : ℝ} :
    p ∈ primes l u ↔ p.Prime ∧ l < log p ∧ log p ≤ u := by
  rw [primes, mem_sdiff, mem_cutoff, mem_cutoff]
  constructor
  · rintro ⟨⟨hp, hu⟩, h⟩
    exact ⟨hp, lt_of_not_ge (fun hle => h ⟨hp, hle⟩), hu⟩
  · rintro ⟨hp, hl, hu⟩
    exact ⟨⟨hp, hu⟩, fun h => hl.not_ge h.2⟩

lemma mem_primes {p : ℕ} {l u : ℝ} (hp : p ∈ primes l u) :
    p.Prime ∧ l < log p ∧ log p ≤ u := mem_primes_iff.mp hp

/-- Rounding `exp x` down costs at most `log 2 ≤ 1` on the log scale. -/
private lemma log_mass_real : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x →
    |logMass (cutoff x) - x| ≤ C := by
  obtain ⟨C, hC, hN⟩ := log_mass_error
  refine ⟨C + 1, by linarith, fun x hx => ?_⟩
  have he : 1 ≤ exp x := one_le_exp_iff.mpr hx
  have hn : 1 ≤ cutoff x := (Nat.one_le_floor_iff _).mpr he
  have hl := log_le_log (div_pos (exp_pos x) (by norm_num : (0 : ℝ) < 2))
    (Nat.div_two_lt_floor he).le
  rw [log_div (exp_pos x).ne' (by norm_num), log_exp] at hl
  change x - log 2 ≤ log (cutoff x) at hl
  have hu : log (cutoff x) ≤ x := (log_le_iff_le_exp (Nat.cast_pos.mpr hn)).mpr
    (Nat.floor_le (exp_pos x).le)
  have hm := abs_le.mp (hN _ hn)
  rw [abs_le]
  constructor <;> linarith only [hm.1, hm.2, hl, hu, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Convert the log-weighted prime mass of the band to the reciprocal mass. -/
private lemma log_mass_diff_le {l u : ℝ} (hlu : l ≤ u) :
    logMass (cutoff u) - logMass (cutoff l) ≤ u * ∑ p ∈ primes l u, (p : ℝ)⁻¹ := by
  have hsub : (cutoff l).primesLE ⊆ (cutoff u).primesLE :=
    Nat.primesLE_mono (Nat.floor_mono (exp_le_exp.mpr hlu))
  calc
    logMass (cutoff u) - logMass (cutoff l) = ∑ p ∈ primes l u, log p / p :=
      (sum_sdiff_eq_sub (f := fun p : ℕ => log p / p) hsub).symm
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (mem_primes hp).2.2 (by positivity)

/-- A threshold independent of `c` for the reciprocal mass in a band of width `Y/1000`. -/
theorem band_floor : ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y → ∀ c : ℝ,
    (1 / 3 : ℝ) ≤ c → c ≤ 4 / 5 →
    (1 / 10000 : ℝ) ≤ ∑ p ∈ primes (c * Y) ((c + 1 / 1000) * Y), (p : ℝ)⁻¹ := by
  obtain ⟨C, hC, hM⟩ := log_mass_real
  refine ⟨10000 * (C + 1), by linarith, ?_⟩
  intro Y hY c hcl hcu
  have hYpos : 0 < Y := by linarith
  have hl : 0 ≤ c * Y := mul_nonneg (by linarith) hYpos.le
  have hlu : c * Y ≤ (c + 1/1000) * Y := mul_le_mul_of_nonneg_right (by linarith) hYpos.le
  have hu : 0 < (c + 1/1000) * Y := mul_pos (by linarith) hYpos
  have hub : (c + 1/1000) * Y ≤ Y := by
    simpa using mul_le_mul_of_nonneg_right (show c + 1/1000 ≤ 1 by linarith) hYpos.le
  have hL := (abs_le.mp (hM _ hl)).2
  have hU := (abs_le.mp (hM _ (hl.trans hlu))).1
  have hband := log_mass_diff_le hlu
  apply (mul_le_mul_iff_right₀ hu).mp
  calc
    _ ≤ Y / 1000 - 2*C := by linarith only [hub, hY, hC]
    _ ≤ _ := by linarith only [hL, hU, hband]

end
end Erdos970.Steer2
