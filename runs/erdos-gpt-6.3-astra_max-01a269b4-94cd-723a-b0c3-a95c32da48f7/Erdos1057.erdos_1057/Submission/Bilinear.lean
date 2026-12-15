import Submission.WeightCount
import Submission.Vaughan

/-! # A bilinear sufficient criterion

Use a shifted weight normalized to have expected value one. Neither the
Type I nor the Type II estimate contains a primality restriction on the
product variable. The exponents are chosen for the Vaughan decomposition
at `U = X^(1/5)`.
-/

namespace Erdos1057
open Finset Filter ArithmeticFunction Chebyshev
open scoped Topology

/-- A test of the error of a weight on a multiplicative convolution. -/
noncomputable def convError (X : ℕ) (w : ℕ → ℝ) (a b : ArithmeticFunction ℝ) : ℝ :=
  ∑ z ∈ Ioc (X / 4) X, (w z - 1) * (a*b) z

/-- Three uniform estimates on the same weight. -/
def BilinearEstimates (U X : ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ a : ArithmeticFunction ℝ, (∀ i, |a i| ≤ 1 + Real.log i) →
    (∀ i, U^2 < i → a i = 0) →
    1000 * |convError X w a ArithmeticFunction.log| ≤ (X : ℝ) ∧
    1000 * |convError X w a ArithmeticFunction.zeta| ≤ (X : ℝ)) ∧
  ∀ c d : ArithmeticFunction ℝ,
    (∀ i : ℕ, |c i| ≤ (i.divisors.card : ℝ)) →
    (∀ i, |d i| ≤ Real.log i) → (∀ i, i ≤ U → c i = 0) → (∀ i, i ≤ U → d i = 0) →
    1000 * |convError X w c d| ≤ (X : ℝ)

theorem bilinear_to_mangoldt {U X : ℕ} (hUX : U ≤ X / 4) {w : ℕ → ℝ}
    (h : BilinearEstimates U X w) :
    1000 * |∑ z ∈ Ioc (X / 4) X, (w z - 1) * vonMangoldt z| ≤ 3 * (X : ℝ) := by
  obtain ⟨a, b, c, d, ha, hb, ha', hb', hc, hd, hc', hd', hv⟩ := vaughan_split U
  have he : (∑ z ∈ Ioc (X / 4) X, (w z - 1) * vonMangoldt z) =
      convError X w a ArithmeticFunction.log - convError X w b ArithmeticFunction.zeta +
        convError X w c d := by
    unfold convError
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun z hz => ?_
    rw [hv z (hUX.trans_lt (mem_Ioc.mp hz).1), mul_add, mul_sub]
  rw [he]
  have := h.2 c d hc hd hc' hd'
  linarith only [this, (h.1 a ha ha').1, (h.1 b hb hb').2,
    abs_add_le (convError X w a ArithmeticFunction.log - convError X w b ArithmeticFunction.zeta)
      (convError X w c d),
    abs_sub (convError X w a ArithmeticFunction.log) (convError X w b ArithmeticFunction.zeta)]

theorem mangoldt_quarter : ∀ᶠ X : ℕ in atTop,
    (X : ℝ) ≤ 32 * ∑ z ∈ Ioc (X / 4) X, vonMangoldt z := by
  filter_upwards [eventually_theta_gap] with X h
  specialize h (X / 4) (by omega)
  rw [theta_eq_sum_primesLE_log, theta_eq_sum_primesLE_log,
    ← sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.div_le_self X 4))] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hp (p : ℕ) (h : p ∈ X.primesLE \ (X/4).primesLE) :
      p.Prime ∧ p ∈ Ioc (X / 4) X := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp h
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp h₁
    exact ⟨hp, mem_Ioc.mpr ⟨lt_of_not_ge fun h' => h₂ (Nat.mem_primesLE.mpr ⟨h',hp⟩), hle⟩⟩
  refine le_trans (sum_congr (s₂ := X.primesLE \ (X/4).primesLE) rfl
    (fun p h => (vonMangoldt_apply_prime (hp p h).1).symm)).le ?_
  exact sum_le_sum_of_subset_of_nonneg (fun p h => (hp p h).2)
    (fun _ _ _ => vonMangoldt_nonneg)

/-- Weight hypotheses at an integer scale `n^u`. -/
def HasSieveWeightAt (a l u n : ℕ) : Prop :=
  let X := n^u
  ∃ w : ℕ → ℝ,
    (∀ z ∈ Ioc (X / 4) X, 10000 * w z * Real.log X ≤ (n:ℝ)) ∧
    (∀ z ∈ Ioc (X / 4) X, 0 < w z → ∀ q ∈ (z-1).primeFactors, q ≤ n^a) ∧
    BilinearEstimates (n^l) X w

theorem smooth_of_sieve_weight_at {a l u : ℕ} (hu : 4 ≤ u) (hl : l < u) :
    ∀ᶠ n in atTop, HasSieveWeightAt a l u n → SmoothShifts a (u) n := by
  filter_upwards [smooth_of_weight (a := a) (u := u) (by omega),
    (tendsto_pow_atTop (by omega : u ≠ 0)).eventually mangoldt_quarter,
    eventually_ge_atTop 4] with n hw hm hn
  rintro ⟨w, hsize, hs, hI⟩
  apply hw w hsize (fun z hz _ => hs z hz)
  have hlu : n^l ≤ n^u / 4 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    exact (Nat.mul_le_mul_left _ hn).trans (by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega))
  have h := bilinear_to_mangoldt hlu hI
  have hr := (abs_le.mp (show |∑ z ∈ Ioc (n^u/4) (n^u),
      (w z - 1) * vonMangoldt z| ≤ 3 * (n^u : ℕ) / 1000 by linarith only [h])).1
  simp only [sub_mul, one_mul, sum_sub_distrib] at hr
  rw [← Nat.cast_pow]
  linarith only [hr, hm, Nat.cast_nonneg (α := ℝ) (n^u)]

abbrev HasSieveWeight (a l n : ℕ) := HasSieveWeightAt a l (5*l) n

theorem smooth_of_sieve_weight {a l : ℕ} (hl : 1 ≤ l) :
    ∀ᶠ n in atTop, HasSieveWeight a l n → SmoothShifts a (5*l) n :=
  smooth_of_sieve_weight_at (by omega) (by omega)

theorem carmichael_of_bilinear {a : ℕ} (ha : 1000000 ≤ a)
    (h : ∀ M : ℕ, ∃ l : ℕ, M ≤ l ∧ ∀ᶠ n in atTop, HasSieveWeight a l n) :
    Tendsto (fun x : ℝ =>
      Real.log (({z : ℕ | IsCarmichael z ∧ (z : ℝ) ≤ x}.ncard : ℝ)) / Real.log x)
      atTop (𝓝 1) := by
  apply carmichael_of_smooth_shifts ha
  intro M
  obtain ⟨l, hl, hw⟩ := h (M + 1)
  exact ⟨5*l, by omega, hw.mp (smooth_of_sieve_weight (by omega))⟩

end Erdos1057
