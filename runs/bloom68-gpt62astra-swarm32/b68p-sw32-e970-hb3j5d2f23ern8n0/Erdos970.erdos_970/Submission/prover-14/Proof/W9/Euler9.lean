import FormalConjecturesUtil
import Submission.Proof.W9.LocalBan

/-!
# Euler products for the two sieve densities

The first estimate uses the Euler product for reciprocals on the smooth numbers:
the sum contains every term of the harmonic sum through the cutoff. The second
estimate uses a separate comparison with an absolutely convergent Euler product
just to the right of exponent one. Counting the prime powers in `y!` bounds the
cost of shifting back, giving the uniform first-power lower bound
`exp(-6) / (1 + log y)` for the actual off-center product.
-/

namespace W9

open Finset

/-- Each integer from `1` to `y` is `(y+1)`-smooth. Thus its contribution to
`harmonic y` occurs in the Euler expansion, without any constant loss. -/
theorem harmonic_le_eulerProdInv (y : ℕ) :
    (harmonic y : ℝ) ≤ ∏ p ∈ Nat.primesLE y, (1 - 1 / (p : ℝ))⁻¹ := by
  let f : ℕ →* ℝ := invMonoidHom.comp (Nat.castRingHom ℝ).toMonoidHom
  have hp : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have he := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := f) hp (y + 1)).2
  have hmem (n : ℕ) (hn : n ∈ Icc 1 y) : n ∈ (y + 1).smoothNumbers :=
    Nat.mem_smoothNumbers_of_lt (mem_Icc.mp hn).1 (Nat.lt_succ_of_le (mem_Icc.mp hn).2)
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  rw [← sum_subtype_of_mem (fun n : ℕ => (n : ℝ)⁻¹) hmem]
  exact sum_le_hasSum _ (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)) he

private theorem ordinary_factor_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - 1 / (p : ℝ) := by
  rw [sub_pos, one_div]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

/-- The ordinary finite Euler product is at most `1 / log y` for `y ≥ 2`. -/
theorem prod_primesLE_le (y : ℕ) (hy : 2 ≤ y) :
    (∏ p ∈ Nat.primesLE y, (1 - 1 / (p : ℝ))) ≤ 1 / Real.log y := by
  have hl : 0 < Real.log y := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hH : Real.log y ≤ (harmonic y : ℝ) := by
    simpa only [Nat.floor_natCast] using log_le_harmonic_floor (y : ℝ) (Nat.cast_nonneg _)
  have he := harmonic_le_eulerProdInv y
  rw [prod_inv_distrib] at he
  rw [one_div]
  exact (le_inv_comm₀ (prod_pos fun _ hp => ordinary_factor_pos (Nat.prime_of_mem_primesLE hp)) hl).2
    (hH.trans he)

/-- Omitting the prime factors of `v` costs at most the full totient correction
`v / φ(v)`, including when some of those factors exceed `y`. -/
theorem prodNoV_le (y v : ℕ) (hy : 2 ≤ y) (hv : 0 < v) :
    (∏ p ∈ (Nat.primesLE y).filter (fun p => ¬ p ∣ v), (1 - 1 / (p : ℝ))) ≤
      ((v : ℝ) / (v.totient : ℝ)) / Real.log y := by
  let F (p : ℕ) : ℝ := 1 - 1 / (p : ℝ)
  let P := Nat.primesLE y
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have hφ : (v.totient : ℝ) / v = ∏ p ∈ v.primeFactors, F p := by
    apply (div_eq_iff hv'.ne').mpr
    rw [mul_comm]
    simp only [F, one_div]
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
      Rat.cast_inv] using congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors v)
  have hsub : P.filter (fun p => p ∣ v) ⊆ v.primeFactors := by
    intro p hp
    obtain ⟨hpP, hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hpP, hd, hv.ne'⟩
  have hd : (v.totient : ℝ) / v ≤ ∏ p ∈ P with p ∣ v, F p := by
    rw [hφ]
    exact prod_le_prod_of_subset_of_le_one hsub
      (fun _ hp => (ordinary_factor_pos (Nat.prime_of_mem_primeFactors hp)).le)
      (fun p _ _ => sub_le_self _ (by positivity))
  have hpos : (0 : ℝ) < (v.totient : ℝ) / v := div_pos (by exact_mod_cast Nat.totient_pos.mpr hv) hv'
  calc
    _ ≤ (1 / Real.log y) / ((v.totient : ℝ) / v) := by
      apply (le_div_iff₀ hpos).mpr
      calc
        _ ≤ (∏ p ∈ P with ¬ p ∣ v, F p) * ∏ p ∈ P with p ∣ v, F p :=
          mul_le_mul_of_nonneg_left hd (prod_nonneg fun _ hp =>
            (ordinary_factor_pos (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)).le)
        _ = ∏ p ∈ P, F p := prod_filter_not_mul_prod_filter ..
        _ ≤ _ := prod_primesLE_le y hy
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring

/-- Integral-test bound, with the contribution of `n = 1` kept separate. -/
theorem tsum_nat_rpow_neg_le {s : ℝ} (hs : 1 < s) :
    (∑' n : ℕ, (n : ℝ) ^ (-s)) ≤ 1 + 1 / (s - 1) := by
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-s)) (Set.Ici (1 : ℝ)) :=
    fun _ hx _ _ hxy => Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx) hxy (by linarith)
  have htail := AntitoneOn.tsum_comp_add_le_integral (f := fun x : ℝ => x ^ (-s)) 1
    (by simpa only [Nat.cast_one] using hanti)
    (by simpa only [Nat.cast_one] using integrableOn_Ioi_rpow_of_lt (neg_lt_neg hs) zero_lt_one)
    (fun x hx => Real.rpow_nonneg (le_of_lt (lt_trans (by norm_num) hx)) _)
  simp only [Nat.cast_one, integral_Ioi_rpow_of_lt (neg_lt_neg hs) zero_lt_one, Real.one_rpow] at htail
  have hsum := Real.summable_nat_rpow.mpr (neg_lt_neg hs)
  rw [← hsum.sum_add_tsum_nat_add 2]
  simp only [sum_range_succ, sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Real.zero_rpow (show -s ≠ 0 by linarith), Real.one_rpow, zero_add]
  refine add_le_add le_rfl (htail.trans_eq ?_)
  rw [show -s + 1 = -(s - 1) by ring, neg_div_neg_eq]

/-- A uniform lower bound for a *finite* product shifted to any exponent `s > 1`.
There is no restriction on the size or the number of primes in `T`. -/
theorem prod_shifted_lower (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) {s : ℝ} (hs : 1 < s) :
    1 / (1 + 1 / (s - 1)) ≤ ∏ p ∈ T, (1 - (p : ℝ) ^ (-s)) := by
  let f : ℕ →* ℝ := {
    toFun := fun n => (n : ℝ) ^ (-s)
    map_one' := by simp
    map_mul' := fun a b => by simp only [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] }
  have hsum : Summable f := Real.summable_nat_rpow.mpr (neg_lt_neg hs)
  have hpos : 0 < ∏ p ∈ T, (1 - (p : ℝ) ^ (-s)) :=
    prod_pos fun p hp => sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast (hT p hp).one_lt) (by linarith))
  rw [one_div]
  apply (inv_le_comm₀ (by have := sub_pos.mpr hs; positivity) hpos).2
  calc
    _ = ∏ p ∈ T with p.Prime, (1 - f p)⁻¹ := by
      rw [filter_eq_self.mpr hT, prod_inv_distrib]; rfl
    _ = ∑' n : Nat.factoredNumbers T, f n :=
      EulerProduct.prod_filter_prime_geometric_eq_tsum_factoredNumbers hsum T
    _ ≤ ∑' n : ℕ, f n := hsum.tsum_subtype_le f _ (fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ _ := tsum_nat_rpow_neg_le hs

/-- The contribution of the first power of `p` to Legendre's factorial formula. -/
private theorem div_le_factorial_valuation (y p : ℕ) (hp : p.Prime) :
    y / p ≤ y.factorial.factorization p := by
  let b := Nat.log p y + 2
  rw [Nat.factorization_factorial hp (show Nat.log p y < b by dsimp [b]; omega)]
  simpa only [pow_one] using single_le_sum (f := fun i => y / p ^ i)
    (fun _ _ => Nat.zero_le _) (show 1 ∈ Ico 1 b by simp [b])

/-- A factorial proof of a Chebyshev-type first moment. For `p ≤ y` the real
quotient `y/p` is at most twice `⌊y/p⌋`; summing the valuations of `y!` with
weights `log p` then costs at most `log(y!) ≤ y log y`. -/
theorem sum_log_div_le {y : ℕ} (hy : 0 < y) {T : Finset ℕ} (hT : T ⊆ Nat.primesLE y) :
    ∑ p ∈ T, Real.log p / p ≤ 2 * Real.log y := by
  have hsub : T ⊆ y.factorial.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE (hT hp),
      Nat.dvd_factorial (Nat.prime_of_mem_primesLE (hT hp)).pos (Nat.le_of_mem_primesLE (hT hp)),
      y.factorial_ne_zero⟩
  have hterm (p : ℕ) (hp : p ∈ T) :
      (y : ℝ) * (Real.log p / p) ≤ 2 * ((y.factorial.factorization p : ℝ) * Real.log p) := by
    obtain ⟨hpy, hp'⟩ := Nat.mem_primesLE.mp (hT hp)
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp'.pos
    have hk := Nat.div_pos hpy hp'.pos
    have hfloor : y ≤ 2 * (y / p) * p :=
      ((Nat.div_lt_iff_lt_mul hp'.pos).mp (Nat.lt_succ_self (y / p))).le.trans
        (Nat.mul_le_mul_right _ (by omega))
    have hv : (y : ℝ) / p ≤ 2 * (y.factorial.factorization p : ℝ) := by
      apply (div_le_iff₀ hp0).mpr
      exact_mod_cast hfloor.trans
        (Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 (div_le_factorial_valuation y p hp')))
    linear_combination mul_le_mul_of_nonneg_right hv (Real.log_natCast_nonneg p)
  have hsum : (y : ℝ) * (∑ p ∈ T, Real.log p / p) ≤ 2 * Real.log y.factorial := calc
    _ = ∑ p ∈ T, ((y : ℝ) * (Real.log p / p)) := mul_sum ..
    _ ≤ ∑ p ∈ T, 2 * ((y.factorial.factorization p : ℝ) * Real.log p) := sum_le_sum hterm
    _ = 2 * ∑ p ∈ T, (y.factorial.factorization p : ℝ) * Real.log p := (mul_sum ..).symm
    _ ≤ 2 * ∑ p ∈ y.factorial.primeFactors, (y.factorial.factorization p : ℝ) * Real.log p :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub
        (fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p))) (by norm_num)
    _ = 2 * Real.log y.factorial := by rw [Real.log_nat_eq_sum_factorization y.factorial]; rfl
  have hlog : Real.log y.factorial ≤ (y : ℝ) * Real.log y := by
    simpa only [Nat.cast_pow, Real.log_pow] using Real.log_le_log
      (show 0 < (y.factorial : ℝ) by exact_mod_cast y.factorial_pos)
      (show (y.factorial : ℝ) ≤ (↑(y ^ y) : ℝ) by exact_mod_cast y.factorial_le_pow)
  apply (mul_le_mul_iff_right₀ (show 0 < (y : ℝ) by exact_mod_cast hy)).mp
  linear_combination hsum + 2 * hlog

/-- The off-center excess `1/(p-1) - 1/p` is summable with total at most one,
by comparison with the telescoping sum over all integers from `2` to `y`. -/
theorem sum_pred_gap_le_one {y : ℕ} (hy : 2 ≤ y) {T : Finset ℕ} (hT : T ⊆ Nat.primesLE y) :
    ∑ p ∈ T, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) ≤ 1 := by
  let f (n : ℕ) : ℝ := -(1 / ((n : ℝ) - 1))
  have hsub : T ⊆ Icc 2 y := fun p hp =>
    mem_Icc.mpr ⟨Nat.two_le_of_mem_primesLE (hT hp), Nat.le_of_mem_primesLE (hT hp)⟩
  have hdiff (n : ℕ) : f (n + 1) - f n = 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := by
    simp only [f, Nat.cast_add_one, add_sub_cancel_right]; ring
  calc
    _ ≤ ∑ n ∈ Icc 2 y, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro n hn _
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
    _ = ∑ n ∈ Icc 2 y, (f (n + 1) - f n) := sum_congr rfl fun n _ => (hdiff n).symm
    _ = f (y + 1) - f 2 := sum_Icc_sub hy f
    _ ≤ 1 := by norm_num [f]

/-- The off-center density after the ordinary coprimality tests. -/
noncomputable def V (v : ℕ) (T : Finset ℕ) : ℝ := ∏ p ∈ T, (1 - g v p)

/-- The condition at two is exactly what ensures that no loss exceeds one half. -/
theorem g_nonneg_le_half {v p : ℕ} (hp : p.Prime) (h₂ : p = 2 → 2 ∣ v) :
    0 ≤ g v p ∧ g v p ≤ 1 / 2 := by
  by_cases hd : p ∣ v
  · rw [g, if_pos hd]
    exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp.two_le)⟩
  · have hne : p ≠ 2 := fun h => hd (h ▸ h₂ h)
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
    have hb : (2 : ℝ) ≤ p - 1 := by linarith
    rw [g, if_neg hd]
    exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) hb⟩

private theorem two_dvd_at_two {v p : ℕ} {T : Finset ℕ} (hp : p ∈ T)
    (hpar : (¬ 2 ∣ v) → 2 ∉ T) : p = 2 → 2 ∣ v := by
  rintro rfl
  by_contra h
  exact hpar h hp

/-- The actual finite product lies in `(0,1]`, without a lower bound on `y` or `v`. -/
theorem V_pos_le_one {y v : ℕ} {T : Finset ℕ} (hT : T ⊆ Nat.primesLE y)
    (hpar : (¬ 2 ∣ v) → 2 ∉ T) : 0 < V v T ∧ V v T ≤ 1 := by
  have hb (p : ℕ) (hp : p ∈ T) :=
    g_nonneg_le_half (Nat.prime_of_mem_primesLE (hT hp)) (two_dvd_at_two hp hpar)
  have hpos (p : ℕ) (hp : p ∈ T) : 0 < 1 - g v p := by linarith [(hb p hp).2]
  exact ⟨prod_pos hpos, prod_le_one (fun p hp => (hpos p hp).le) (fun p hp => sub_le_self _ (hb p hp).1)⟩

/-- Linear cost of shifting a prime reciprocal to exponent `1 + δ`, from
`1 - exp(-x) ≤ x`. -/
private theorem recip_sub_shifted_le (p : ℕ) (hp : p.Prime) (δ : ℝ) :
    1 / (p : ℝ) - (p : ℝ) ^ (-(1 + δ)) ≤ δ * (Real.log p / p) := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  rw [neg_add, Real.rpow_add hp0, Real.rpow_neg_one, Real.rpow_def_of_pos hp0]
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Real.log p * -δ))
    (inv_nonneg.mpr hp0.le)
  linear_combination he

private theorem shifted_le_off_mul_exp {v p : ℕ} (hp : p.Prime) (h₂ : p = 2 → 2 ∣ v)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - (p : ℝ) ^ (-(1 + δ)) ≤ (1 - g v p) * Real.exp
      (2 * ((1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) + δ * (Real.log p / p))) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hrec : 1 / (p : ℝ) ≤ 1 / ((p : ℝ) - 1) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have hg : g v p ≤ 1 / ((p : ℝ) - 1) := by rw [g]; split <;> first | exact hrec | rfl
  have hhalf := (g_nonneg_le_half hp h₂).2
  let E := (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) + δ * (Real.log p / p)
  have hE : 0 ≤ E := add_nonneg (sub_nonneg.mpr hrec)
    (mul_nonneg hδ (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)))
  calc
    _ ≤ (1 - g v p) + E := by dsimp [E]; linarith [recip_sub_shifted_le p hp δ]
    _ ≤ (1 - g v p) * (2 * E + 1) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hhalf) hE]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith)

/-- Uniform lower bound for the actual off-center product; both the exponent
and the constant are absolute. Shift to `s = 1 + 1/log y`. The excess in each
local loss is at most `1/(p-1) - 1/p + (log p/p)/log y`. These terms sum to at
most three; since each allowed fraction is at least a half, shifting back costs
at most `exp 6` in the product. No nonzero assumption on `v` is needed. -/
theorem V_lower (y v : ℕ) (T : Finset ℕ) (hy : 2 ≤ y) (hT : T ⊆ Nat.primesLE y)
    (hpar : (¬ 2 ∣ v) → 2 ∉ T) : Real.exp (-6) / (1 + Real.log y) ≤ V v T := by
  have hl : 0 < Real.log y := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  let δ : ℝ := (Real.log y)⁻¹
  have hδ : 0 < δ := inv_pos.mpr hl
  let E (p : ℕ) := (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) + δ * (Real.log p / p)
  have herr : ∑ p ∈ T, E p ≤ 3 := calc
    _ = (∑ p ∈ T, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ))) + δ * ∑ p ∈ T, Real.log p / p := by
      rw [mul_sum, ← sum_add_distrib]
    _ ≤ 1 + δ * (2 * Real.log y) := add_le_add (sum_pred_gap_le_one hy hT)
      (mul_le_mul_of_nonneg_left (sum_log_div_le (by omega) hT) hδ.le)
    _ = 3 := by dsimp [δ]; field_simp; norm_num
  have hprime (p : ℕ) (hp : p ∈ T) : p.Prime := Nat.prime_of_mem_primesLE (hT hp)
  have hcomp : 1 / (1 + Real.log y) ≤ V v T * Real.exp 6 := calc
    _ ≤ ∏ p ∈ T, (1 - (p : ℝ) ^ (-(1 + δ))) := by
      simpa only [add_sub_cancel_left, δ, one_div, inv_inv] using
        prod_shifted_lower T hprime (s := 1 + δ) (by linarith)
    _ ≤ ∏ p ∈ T, ((1 - g v p) * Real.exp (2 * E p)) := prod_le_prod
      (fun p hp => sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast (hprime p hp).one_le) (by linarith)))
      (fun p hp => shifted_le_off_mul_exp (hprime p hp) (two_dvd_at_two hp hpar) hδ.le)
    _ = V v T * Real.exp (∑ p ∈ T, 2 * E p) := by rw [prod_mul_distrib, Real.exp_sum]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by rw [← mul_sum]; linarith))
      (V_pos_le_one hT hpar).1.le
  calc
    _ = (1 / (1 + Real.log y)) / Real.exp 6 := by rw [Real.exp_neg]; ring
    _ ≤ _ := (div_le_iff₀ (Real.exp_pos _)).mpr hcomp

/-- Unshifted-log version, valid uniformly right down to `y = 2`. -/
theorem V_lower_log (y v : ℕ) (T : Finset ℕ) (hy : 2 ≤ y) (hT : T ⊆ Nat.primesLE y)
    (hpar : (¬ 2 ∣ v) → 2 ∉ T) : (Real.exp (-6) / 3) / Real.log y ≤ V v T := by
  have hl : (1 : ℝ) / 2 ≤ Real.log y := calc
    _ ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ _ := Real.log_le_log (by norm_num) (by exact_mod_cast hy)
  calc
    _ = Real.exp (-6) / (3 * Real.log y) := by ring
    _ ≤ Real.exp (-6) / (1 + Real.log y) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (by linarith) (by linarith)
    _ ≤ _ := V_lower y v T hy hT hpar

/-- Existential interface with raw products and natural powers. Explicit witnesses
are `c = exp(-6)` and `D = 1`. -/
theorem exists_V_lower : ∃ c > (0 : ℝ), ∃ D : ℕ, ∀ y : ℕ, 2 ≤ y → ∀ v : ℕ, v ≠ 0 →
    ∀ T : Finset ℕ, T ⊆ Nat.primesLE y → ((¬ 2 ∣ v) → 2 ∉ T) →
      c / (1 + Real.log y) ^ D ≤ ∏ p ∈ T, (1 - g v p) := by
  exact ⟨Real.exp (-6), Real.exp_pos _, 1, fun y hy v _ T hT hpar => by
    simpa only [pow_one, V] using V_lower y v T hy hT hpar⟩

end W9
