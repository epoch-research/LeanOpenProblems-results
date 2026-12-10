import Mathlib

/-!
# General analytic obstructions to a positive pure-power asymptotic

These are scratch analytic helpers for work related to Erdős 713. They do not
establish the required hypotheses for the arithmetic function in that problem,
and do not resolve the conjecture.

All powers below are real powers, including for arbitrary real exponents.
-/

open Filter Asymptotics
open scoped Topology

namespace BoundaryCriterionAnalytic

/-- A real power of a natural number is eventually strictly positive. -/
theorem eventually_nat_rpow_pos (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ a := by
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) a

/-- Increasing a real exponent gives a Big-O upper bound along the naturals. -/
theorem isBigO_nat_rpow_of_le {a b : ℝ} (hab : a ≤ b) :
    (fun n : ℕ => (n : ℝ) ^ a) =O[atTop] (fun n => (n : ℝ) ^ b) := by
  apply Filter.Eventually.isBigO
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) a)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hab

/-- If `f = o(n^β)` but `f` is not `O(n^a)` for any `a < β`, then `f`
cannot be asymptotic to a positive constant times any real power. No sign
hypothesis on `f`, or restriction on `β`, is required. -/
theorem not_isEquivalent_of_littleO_and_not_isBigO
    {f : ℕ → ℝ} {β : ℝ}
    (hsmall : f =o[atTop] (fun n : ℕ => (n : ℝ) ^ β))
    (hsharp : ∀ a < β, ¬ f =O[atTop] (fun n : ℕ => (n : ℝ) ^ a)) :
    ¬ ∃ α c : ℝ, 0 < c ∧
      Asymptotics.IsEquivalent atTop f (fun n : ℕ => c * (n : ℝ) ^ α) := by
  rintro ⟨α, c, hc, hequiv⟩
  by_cases hlt : α < β
  · exact hsharp α hlt hequiv.isBigO.of_const_mul_right
  · have hpow : (fun n : ℕ => (n : ℝ) ^ α) =o[atTop]
        (fun n : ℕ => (n : ℝ) ^ β) :=
      (isLittleO_const_mul_left_iff hc.ne').mp (hequiv.symm.trans_isLittleO hsmall)
    have hnz : ∃ᶠ n : ℕ in atTop, (n : ℝ) ^ α ≠ 0 :=
      ((eventually_nat_rpow_pos α).mono fun _ hn => ne_of_gt hn).frequently
    exact isLittleO_irrefl hnz
      (hpow.trans_isBigO (isBigO_nat_rpow_of_le (le_of_not_gt hlt)))

/-- The ratio of two natural real-power sequences tends to zero if the
numerator has strictly smaller exponent. -/
theorem tendsto_nat_rpow_div_of_lt {a b : ℝ} (hab : a < b) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ a / (n : ℝ) ^ b) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (a - b)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_sub] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact Real.rpow_sub (Nat.cast_pos.mpr hn) a b

/-- Strictly increasing a real exponent gives a little-o bound. -/
theorem isLittleO_nat_rpow_of_lt {a b : ℝ} (hab : a < b) :
    (fun n : ℕ => (n : ℝ) ^ a) =o[atTop] (fun n => (n : ℝ) ^ b) := by
  apply isLittleO_of_tendsto' _ (tendsto_nat_rpow_div_of_lt hab)
  filter_upwards [eventually_nat_rpow_pos b] with n hn
  exact fun hz => (hn.ne' hz).elim

/-- An equivalent pure power determines the limit of the normalized function.
This helper even allows a zero or negative leading constant. -/
theorem tendsto_div_nat_rpow_of_isEquivalent
    {f : ℕ → ℝ} {α c : ℝ}
    (hequiv : Asymptotics.IsEquivalent atTop f
      (fun n : ℕ => c * (n : ℝ) ^ α)) :
    Tendsto (fun n : ℕ => f n / (n : ℝ) ^ α) atTop (𝓝 c) := by
  obtain ⟨φ, hφ, heq⟩ := hequiv.exists_eq_mul
  have hlim : Tendsto (fun n => φ n * c) atTop (𝓝 c) := by
    simpa only [one_mul] using hφ.mul_const c
  apply hlim.congr'
  filter_upwards [heq, eventually_nat_rpow_pos α] with n hn hp
  change f n = φ n * (c * (n : ℝ) ^ α) at hn
  rw [hn, ← mul_assoc, mul_div_cancel_right₀ _ hp.ne']

/-- One positive lower bound along a cofinal sequence and one finite upper
bound along another cofinal sequence force any positive pure-power equivalent
to have exponent `β` and leading constant in `[A, B]`.

There is no global Theta assumption, no sign assumption on `f`, and no
positivity assumption on `B`. Neither sequence needs to be monotone. -/
theorem parameters_of_isEquivalent_of_subseq_bounds
    {f : ℕ → ℝ} {α β c A B : ℝ} {N M : ℕ → ℕ}
    (hA : 0 < A)
    (hN : Tendsto N atTop atTop) (hM : Tendsto M atTop atTop)
    (hlower : ∀ᶠ k : ℕ in atTop, A * (N k : ℝ) ^ β ≤ f (N k))
    (hupper : ∀ᶠ k : ℕ in atTop, f (M k) ≤ B * (M k : ℝ) ^ β)
    (hc : 0 < c)
    (hequiv : Asymptotics.IsEquivalent atTop f
      (fun n : ℕ => c * (n : ℝ) ^ α)) :
    α = β ∧ A ≤ c ∧ c ≤ B := by
  have hlim := tendsto_div_nat_rpow_of_isEquivalent hequiv
  have hbig : f =O[atTop] (fun n : ℕ => (n : ℝ) ^ α) :=
    hequiv.isBigO.of_const_mul_right
  have hβα : β ≤ α := by
    by_contra! hlt
    have hzero := (hbig.trans_isLittleO (isLittleO_nat_rpow_of_lt hlt)).tendsto_div_nhds_zero
    have hA0 : A ≤ 0 := by
      apply ge_of_tendsto (hzero.comp hN)
      filter_upwards [hlower, hN.eventually (eventually_nat_rpow_pos β)] with k hk hp
      exact (le_div_iff₀ hp).mpr hk
    exact hA.not_ge hA0
  have hαβ : α ≤ β := by
    by_contra! hlt
    have hzero : Tendsto (fun k : ℕ =>
        B * ((M k : ℝ) ^ β / (M k : ℝ) ^ α)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using
        ((tendsto_nat_rpow_div_of_lt hlt).comp hM).const_mul B
    have hc0 : c ≤ 0 := by
      apply le_of_tendsto_of_tendsto (hlim.comp hM) hzero
      filter_upwards [hupper, hM.eventually (eventually_nat_rpow_pos α)] with k hk hp
      change f (M k) / (M k : ℝ) ^ α ≤ B * ((M k : ℝ) ^ β / (M k : ℝ) ^ α)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hk hp.le
    exact hc.not_ge hc0
  have hab : α = β := le_antisymm hαβ hβα
  rw [hab] at hlim
  refine ⟨hab, ?_, ?_⟩
  · apply ge_of_tendsto (hlim.comp hN)
    filter_upwards [hlower, hN.eventually (eventually_nat_rpow_pos β)] with k hk hp
    exact (le_div_iff₀ hp).mpr hk
  · apply le_of_tendsto (hlim.comp hM)
    filter_upwards [hupper, hM.eventually (eventually_nat_rpow_pos β)] with k hk hp
    exact (div_le_iff₀ hp).mpr hk

/-- A strict gap between cofinal lower and upper leading coefficients rules
out every positive pure-power equivalent. The assumptions `0 < A` and `B < A`
are weaker than `A > B > 0`; no global Theta or nonnegativity assumption on
`f` is needed. -/
theorem not_isEquivalent_of_subseq_leading_gap
    {f : ℕ → ℝ} {β A B : ℝ} {N M : ℕ → ℕ}
    (hA : 0 < A) (hgap : B < A)
    (hN : Tendsto N atTop atTop) (hM : Tendsto M atTop atTop)
    (hlower : ∀ᶠ k : ℕ in atTop, A * (N k : ℝ) ^ β ≤ f (N k))
    (hupper : ∀ᶠ k : ℕ in atTop, f (M k) ≤ B * (M k : ℝ) ^ β) :
    ¬ ∃ α c : ℝ, 0 < c ∧
      Asymptotics.IsEquivalent atTop f (fun n : ℕ => c * (n : ℝ) ^ α) := by
  rintro ⟨α, c, hc, hequiv⟩
  obtain ⟨_, hAc, hcB⟩ :=
    parameters_of_isEquivalent_of_subseq_bounds hA hN hM hlower hupper hc hequiv
  exact hgap.not_ge (hAc.trans hcB)

end BoundaryCriterionAnalytic

