import Submission.Unbounded322

/-!
# Logarithmic growth for Erdős 322

For each exponent `k ≥ 3`, there is a positive constant `a` such that
`a * log n < representationCount k n` for infinitely many `n`.

This is an unconditional logarithmic partial result, not the conjectured
positive-power bound.  The only input about representations is the proved
`Unbounded322.one_prime_layer_bound`; neither conjecture is used.
-/

namespace LogGrowth322

/-- The layer multiplier `C` for `k = r + 2` and a prime `p ∣ r + 1`. -/
def layerMultiplier (r p : ℕ) : ℕ :=
  (r + 2) * 2 ^ (r + 2) * p ^ (r + 1) + 1

/-- The exponential upper-bound base `A = k * 2^k * p^(k^2 * C)`. -/
def exponentialBase (r p : ℕ) : ℕ :=
  (r + 2) * 2 ^ (r + 2) * p ^ ((r + 2) ^ 2 * layerMultiplier r p)

/-- The chosen exponential base is strictly greater than one. -/
theorem exponentialBase_gt_one {r p : ℕ} (hp : p.Prime) :
    1 < exponentialBase r p := by
  have hpow : 0 < (2 : ℕ) ^ (r + 2) *
      p ^ ((r + 2) ^ 2 * layerMultiplier r p) :=
    Nat.mul_pos (pow_pos (by omega) _) (pow_pos hp.pos _)
  unfold exponentialBase
  calc
    1 < r + 2 := by omega
    _ ≤ (r + 2) * ((2 : ℕ) ^ (r + 2) *
        p ^ ((r + 2) ^ 2 * layerMultiplier r p)) := Nat.le_mul_of_pos_right _ hpow
    _ = (r + 2) * 2 ^ (r + 2) *
        p ^ ((r + 2) ^ 2 * layerMultiplier r p) := by ring

/-- For each `m ≥ 1`, the one-prime bound gives at least `m` representations
at some `n` between `p^(k*C*m)` and `A^m`.  In particular `m ≤ n`. -/
theorem quantitative_layer_growth {r p m : ℕ} (hp : p.Prime) (hdiv : p ∣ r + 1)
    (hm : 1 ≤ m) :
    ∃ n : ℕ, m ≤ n ∧
      p ^ ((r + 2) * (layerMultiplier r p * m)) ≤ n ∧
      n ≤ (exponentialBase r p) ^ m ∧
      m ≤ Erdos322.representationCount (r + 2) n := by
  have ht : ((r + 2) * 2 ^ (r + 2) * p ^ (r + 1) + 1) * ((m - 1) + 1) ≤
      layerMultiplier r p * m := by
    simp only [layerMultiplier, Nat.sub_add_cancel hm, le_refl]
  obtain ⟨n, hn_lower, hn_upper, hcount⟩ :=
    Unbounded322.one_prime_layer_bound (p := p) (r := r)
      (t := layerMultiplier r p * m) (B := m - 1) hp hdiv ht
  have hC : 1 ≤ layerMultiplier r p := by
    dsimp [layerMultiplier]
    omega
  have hexp : m ≤ (r + 2) * (layerMultiplier r p * m) := by
    calc
      m = 1 * (1 * m) := by simp
      _ ≤ (r + 2) * (layerMultiplier r p * m) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right m hC)
  have hm_pow : m ≤ p ^ ((r + 2) * (layerMultiplier r p * m)) :=
    (Nat.le_of_lt (Nat.lt_pow_self hp.one_lt)).trans (Nat.pow_le_pow_right hp.pos hexp)
  have hexp_eq : ((r + 2) * (layerMultiplier r p * m)) * (r + 2) =
      ((r + 2) ^ 2 * layerMultiplier r p) * m := by ring
  have hfactor : (r + 2) * 2 ^ (r + 2) ≤ ((r + 2) * 2 ^ (r + 2)) ^ m :=
    Nat.le_self_pow (by omega) _
  have hnA : n ≤ (exponentialBase r p) ^ m := by
    calc
      n ≤ (r + 2) * (2 * p ^ ((r + 2) * (layerMultiplier r p * m))) ^ (r + 2) := hn_upper
      _ = ((r + 2) * 2 ^ (r + 2)) *
          (p ^ ((r + 2) ^ 2 * layerMultiplier r p)) ^ m := by
        rw [mul_pow, ← pow_mul, hexp_eq, pow_mul]
        ring
      _ ≤ ((r + 2) * 2 ^ (r + 2)) ^ m *
          (p ^ ((r + 2) ^ 2 * layerMultiplier r p)) ^ m :=
        Nat.mul_le_mul_right _ hfactor
      _ = (exponentialBase r p) ^ m := by simp only [exponentialBase, mul_pow]
  exact ⟨n, hm_pow.trans hn_lower, hn_lower, hnA, by omega⟩

/-- An explicit positive coefficient works beyond every prescribed `N`.
Here `A` is `exponentialBase r p` and the coefficient is `1 / (2 * log A)`. -/
theorem logarithmic_growth_at_prime {r p : ℕ} (hp : p.Prime) (hdiv : p ∣ r + 1) :
    0 < 1 / (2 * Real.log (exponentialBase r p : ℝ)) ∧
      ∀ N : ℕ, ∃ n : ℕ, N < n ∧
        (1 / (2 * Real.log (exponentialBase r p : ℝ))) * Real.log (n : ℝ) <
          (Erdos322.representationCount (r + 2) n : ℝ) := by
  have hA : 1 < (exponentialBase r p : ℝ) := by
    exact_mod_cast exponentialBase_gt_one (r := r) hp
  have hlogA : 0 < Real.log (exponentialBase r p : ℝ) := Real.log_pos hA
  have ha : 0 < 1 / (2 * Real.log (exponentialBase r p : ℝ)) := by positivity
  refine ⟨ha, ?_⟩
  intro N
  let m := N + 1
  have hm : 1 ≤ m := by dsimp [m]; omega
  obtain ⟨n, hmn, _, hnA, hcount⟩ := quantitative_layer_growth hp hdiv hm
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hnA_real : (n : ℝ) ≤ (exponentialBase r p : ℝ) ^ m := by
    exact_mod_cast hnA
  have hlog : Real.log (n : ℝ) ≤ (m : ℝ) * Real.log (exponentialBase r p : ℝ) :=
    (Real.log_le_log hn_pos hnA_real).trans_eq (Real.log_pow _ _)
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast hm
  have hcount_real : (m : ℝ) ≤ (Erdos322.representationCount (r + 2) n : ℝ) := by
    exact_mod_cast hcount
  have hbound : (1 / (2 * Real.log (exponentialBase r p : ℝ))) * Real.log (n : ℝ) ≤
      (m : ℝ) / 2 := by
    calc
      _ ≤ (1 / (2 * Real.log (exponentialBase r p : ℝ))) *
          ((m : ℝ) * Real.log (exponentialBase r p : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog ha.le
      _ = (m : ℝ) / 2 := by
        field_simp [ne_of_gt hlogA]
  have hhalf : (m : ℝ) / 2 < (m : ℝ) := by linarith
  refine ⟨n, ?_, hbound.trans_lt (hhalf.trans_le hcount_real)⟩
  dsimp [m] at hmn
  omega

/-- For every fixed exponent `k ≥ 3`, the representation count exceeds a
positive multiple of `log n` for infinitely many `n`. -/
theorem logarithmic_growth (k : ℕ) (hk : 3 ≤ k) :
    ∃ a : ℝ, 0 < a ∧
      {n : ℕ | a * Real.log (n : ℝ) < (Erdos322.representationCount k n : ℝ)}.Infinite := by
  let r := k - 2
  have hkr : k = r + 2 := by dsimp [r]; omega
  have hr : 1 ≤ r := by dsimp [r]; omega
  obtain ⟨p, hp, hdiv⟩ := Nat.exists_prime_and_dvd (n := r + 1) (by omega)
  obtain ⟨ha, hwitness⟩ := logarithmic_growth_at_prime hp hdiv
  let a : ℝ := 1 / (2 * Real.log (exponentialBase r p : ℝ))
  refine ⟨a, ha, ?_⟩
  intro hfin
  obtain ⟨N, hN⟩ := Set.Finite.bddAbove hfin
  obtain ⟨n, hn, hc⟩ := hwitness N
  have hc' : a * Real.log (n : ℝ) < (Erdos322.representationCount k n : ℝ) := by
    simpa only [a, hkr] using hc
  exact (not_lt_of_ge (hN hc')) hn

/-- Fully quantified form of the logarithmic all-exponents partial result. -/
theorem all_exponents_logarithmic_growth :
    ∀ k : ℕ, 3 ≤ k → ∃ a > (0 : ℝ),
      {n : ℕ | a * Real.log (n : ℝ) < (Erdos322.representationCount k n : ℝ)}.Infinite :=
  fun k hk ↦ logarithmic_growth k hk

end LogGrowth322

