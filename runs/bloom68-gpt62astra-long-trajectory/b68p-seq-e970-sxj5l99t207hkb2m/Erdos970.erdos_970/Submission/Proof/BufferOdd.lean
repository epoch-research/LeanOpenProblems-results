import Submission.Proof.BufferOddMoment
import Submission.Proof.BufferOddPowers
import Submission.Proof.BufferModel

/-! # Full odd prime mass and the buffered strict sieve

Use the tangent minorant to `1 / log q`, not the right endpoint of the
window as a substitute for `log q`. The nonnegative quadratic remainder
is what permits a **lower** bound without any curvature loss. The cutoff
`log p + H ≤ log t` is used only to transfer the full bound to the sieve.
-/
namespace Erdos970.Research.Brun.Edge.Buffer
open Finset Real Parity Tower
open scoped ArithmeticFunction
noncomputable section

private theorem tangent_sum (j : ℕ) {h : ℝ} (hh : 0 < h) (c : ℝ) :
    2*c*sample (fun n => Λ n) j h c - sample (fun n => log n * Λ n) j h c ≤
      c^2 * (∑ q ∈ (Parity.upTo (c+radius j h)).filter Nat.Prime, spline j h (log q-c)/(q:ℝ)) +
      2*c * ∑ n ∈ (Parity.upTo (c+radius j h)).filter (fun n => ¬n.Prime),
        Λ n / (n:ℝ) * spline j h (log n-c) := by
  simp only [sample, sum_filter, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  have hs := spline_nonneg j hh (log n-c)
  by_cases hp : n.Prime
  · simp only [hp, if_true, not_true_eq_false, if_false, mul_zero, add_zero,
      ArithmeticFunction.vonMangoldt_apply_prime hp]
    have he : 2*c*log n - log n*log n ≤ c^2 := by nlinarith only [sq_nonneg (log n-c)]
    convert mul_le_mul_of_nonneg_right he (div_nonneg hs n.cast_nonneg) using 1; ring
  · simp only [hp, if_false, not_false_eq_true, if_true, mul_zero, zero_add]
    exact sub_le_self _ (mul_nonneg (div_nonneg (mul_nonneg (log_natCast_nonneg n)
      ArithmeticFunction.vonMangoldt_nonneg) n.cast_nonneg) hs)

/-- Log-scale full prime estimate *before* absorbing `c / h^(j+1)`.
Here `c²` multiplies the reciprocal prime sum, not a Mangoldt sample. -/
theorem prime_log_lower_budget (j : ℕ) : ∃ K > (0:ℝ), ∀ {h c : ℝ}, 1 ≤ h → 2*radius j h ≤ c →
    c - K*(1 + c/h^(j+1)) ≤ c^2 *
      ∑ q ∈ (Parity.upTo (c+radius j h)).filter Nat.Prime, spline j h (log q-c)/(q:ℝ) := by
  obtain ⟨A,hA⟩ := mangoldt_sample j
  obtain ⟨B,hB⟩ := mangoldt_centered_log_le j
  obtain ⟨D,hD,hpow⟩ := nonprime_sample_le j
  let K := |A| + |B| + 32*D + 1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,fun {h c} hh hw => ?_⟩
  have hh' := zero_lt_one.trans_le hh
  have hH : 0 ≤ radius j h := by unfold radius; positivity
  have hc : 0 ≤ c := by linarith only [hw,hH]
  have hfull : radius j h ≤ c := by linarith only [hw,hH]
  have hm := mul_le_mul_of_nonneg_left (abs_le.mp (hA h c hh' hfull)).1 hc
  have hb := hB hh hfull
  have hp := hpow hh hw
  have he : c/exp (c/16) ≤ 16 := (div_le_iff₀ (exp_pos _)).mpr (by linarith only [add_one_le_exp (c/16)])
  have hn : c * (∑ n ∈ (Parity.upTo (c+radius j h)).filter (fun n => ¬n.Prime),
      Λ n / (n:ℝ) * spline j h (log n-c)) ≤ 16*D := calc
    _ ≤ c*(D * exp (-(c/16))) := mul_le_mul_of_nonneg_left hp hc
    _ = D*(c/exp (c/16)) := by rw [exp_neg]; ring
    _ ≤ 16*D := (mul_le_mul_of_nonneg_left he hD).trans_eq (mul_comm ..)
  have h₁ : A ≤ K := by dsimp [K]; linarith only [le_abs_self A, abs_nonneg B, hD]
  have h₂ : B+32*D ≤ K := by dsimp [K]; linarith only [le_abs_self B, abs_nonneg A]
  have h₃ := mul_le_mul_of_nonneg_right h₁ (div_nonneg hc (pow_pos hh' (j+1)).le)
  rw [show c * -(A/h^(j+1)) = -(A*(c/h^(j+1))) by ring] at hm
  calc
    _ ≤ c - A*(c/h^(j+1)) - B - 32*D := by linarith only [h₂,h₃]
    _ ≤ c*sample (fun n => Λ n) j h c - B - 32*D := by linarith only [hm]
    _ ≤ 2*c*sample (fun n => Λ n) j h c - sample (fun n => log n * Λ n) j h c - 32*D := by
      linarith only [hb]
    _ ≤ _ := by linarith only [tangent_sum j hh' c,hn]

/-- A single positive constant for the full odd lower bound and every strict
sieve that leaves its supporting primes in place. -/
def oddConst (j : ℕ) : ℝ := 4 * Classical.choose (prime_log_lower_budget j)

theorem oddConst_pos (j : ℕ) : 0 < oddConst j :=
  mul_pos (by norm_num) (Classical.choose_spec (prime_log_lower_budget j)).1

/-- Uniform full odd prime contribution in physical units. A global schedule
`log t ≤ L ≤ h^(j+1)` can be used by transitivity. -/
theorem odd_prime_lower (j : ℕ) {t h : ℝ} (ht : 1 < t) (hh : 1 ≤ h)
    (hw : 2*radius j h ≤ log t) (hscale : log t ≤ h^(j+1)) :
    2*primaryUnit t - oddConst j*secondaryUnit t ≤ 2*t *
      ∑ q ∈ (Ioc 0 (supportEnd j h t)).filter Nat.Prime, spline j h (log q-log t)/(q:ℝ) := by
  let K := Classical.choose (prime_log_lower_budget j)
  have hK : 0 < K := (Classical.choose_spec (prime_log_lower_budget j)).1
  have he := (Classical.choose_spec (prime_log_lower_budget j)).2 hh hw
  rw [upTo_eq (zero_lt_one.trans ht) j h] at he
  have hrat := (div_le_one (pow_pos (zero_lt_one.trans_le hh) (j+1))).mpr hscale
  have hl : log t-2*K ≤ (log t)^2 * ∑ q ∈ (Ioc 0 (supportEnd j h t)).filter Nat.Prime,
      spline j h (log q-log t)/(q:ℝ) := by
    refine le_trans ?_ he
    nlinarith only [mul_le_mul_of_nonneg_left hrat hK.le]
  have hc := log_pos ht
  calc
    _ = (2*t/(log t)^2) * (log t-2*K) := by
      unfold oddConst primaryUnit secondaryUnit; dsimp only [K]; field_simp [hc.ne']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*t/(log t)^2)
    _ = _ := by field_simp [hc.ne']

/-- All nonzero atoms of a buffered window are at or above the strict cut.
This includes equality at the lower knot. -/
theorem cut_le_of_spline_ne_zero {j p q : ℕ} {h c : ℝ} (hh : 0 < h) (hp : 0 < p) (hq : 0 < q)
    (hcut : log p + radius j h ≤ c) (hw : spline j h (log q-c) ≠ 0) : p ≤ q := by
  have hx := (support_spline j hh (show log q-c ∈ Function.support (spline j h) from hw)).1
  exact Nat.cast_le.mp ((log_le_log_iff (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hq)).mp (by linarith only [hcut,hx]))

/-- The full prime contribution survives `primesBelow p`. The other sites
have nonnegative weight; they need not themselves be primes. -/
theorem odd_prime_le_sifted (j : ℕ) {p : ℕ} {h t : ℝ} (hp : p.Prime) (hh : 0 < h) (ht : 0 < t)
    (hcut : log p + radius j h ≤ log t) :
    2*t * (∑ q ∈ (Ioc 0 (supportEnd j h t)).filter Nat.Prime, spline j h (log q-log t)/(q:ℝ)) ≤
      sifted j (-1) h t (Nat.primesBelow p) := by
  let S := (Ioc 0 (supportEnd j h t)).filter Nat.Prime
  let W := S.filter (p ≤ ·)
  have hweight (q : ℕ) (hq : q ∈ S) : rowWeight j (-1) h 0 t q = 2*t*(spline j h (log q-log t)/(q:ℝ)) := by
    have hpr := (mem_filter.mp hq).2
    rw [rowWeight, lam_prime hpr, sub_zero, log_div ht.ne' (Nat.cast_ne_zero.mpr hpr.ne_zero), neg_sub]; ring
  have hsub : W ⊆ Model.sites (Nat.primesBelow p) 1 (supportEnd j h t) := by
    intro q hq
    obtain ⟨hS,hpq⟩ := mem_filter.mp hq
    obtain ⟨hi,hpr⟩ := mem_filter.mp hS
    refine mem_filter.mpr ⟨hi,one_dvd _,fun r hr hd => ?_⟩
    obtain ⟨hrp,hr'⟩ := Nat.mem_primesBelow.mp hr
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hr' hpr).mp hd
    exact hrp.not_ge hpq
  calc
    _ = ∑ q ∈ S, rowWeight j (-1) h 0 t q := by
      rw [mul_sum]; exact sum_congr rfl fun q hq => (hweight q hq).symm
    _ = ∑ q ∈ W, rowWeight j (-1) h 0 t q := by
      conv_rhs => rw [sum_filter]
      refine sum_congr rfl fun q hq => ?_
      by_cases hpq : p ≤ q
      · rw [if_pos hpq]
      · have hz : spline j h (log q-log t) = 0 := by
          by_contra hne
          exact hpq (cut_le_of_spline_ne_zero hh hp.pos (mem_filter.mp hq).2.pos hcut hne)
        rw [if_neg hpq, hweight q hq, hz, zero_div, mul_zero]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => rowWeight_nonneg j (by norm_num) hh ht.le 0 n)

/-- Odd lower bound on a strict buffered child, with exactly the same constant
as in the full-window prime estimate. -/
theorem odd_sifted_lower (j : ℕ) {t h : ℝ} {p : ℕ} (ht : 1 < t) (hh : 1 ≤ h)
    (hw : 2*radius j h ≤ log t) (hscale : log t ≤ h^(j+1)) (hp : p.Prime)
    (hcut : log p + radius j h ≤ log t) :
    2*primaryUnit t - oddConst j*secondaryUnit t ≤ sifted j (-1) h t (Nat.primesBelow p) :=
  (odd_prime_lower j ht hh hw hscale).trans
    (odd_prime_le_sifted j hp (zero_lt_one.trans_le hh) (zero_lt_one.trans ht) hcut)

/-- Existential interface: the budget precedes every width, scale and sieve. -/
theorem full_odd_lower (j : ℕ) : ∃ C > (0:ℝ), ∀ {t h : ℝ}, 1 < t → 1 ≤ h →
    2*radius j h ≤ log t → log t ≤ h^(j+1) →
      (2*primaryUnit t - C*secondaryUnit t ≤ 2*t *
        ∑ q ∈ (Ioc 0 (supportEnd j h t)).filter Nat.Prime, spline j h (log q-log t)/(q:ℝ)) ∧
      ∀ {p : ℕ}, p.Prime → log p + radius j h ≤ log t →
        2*primaryUnit t - C*secondaryUnit t ≤ sifted j (-1) h t (Nat.primesBelow p) :=
  ⟨oddConst j, oddConst_pos j, fun ht hh hw hs =>
    ⟨odd_prime_lower j ht hh hw hs, fun hp hcut => odd_sifted_lower j ht hh hw hs hp hcut⟩⟩

end
end Erdos970.Research.Brun.Edge.Buffer
