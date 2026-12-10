import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Scalar loss allowances for the two rectangle branches

`logScale` dominates both logs used by clients. `eventually_certificate` spends an
initial fixed or polylogarithmic loss `Q₀` inside `A = n^0.000001`. For a larger
prescribed power of `A`, `eventually_adjustable` chooses a smaller exponent before
choosing the order threshold. None of the bounds depends on the record density `K`.
-/

noncomputable section
open Filter Real

namespace Erdos713.WireRect.Allowance

/-- One real upper bound for the shifted natural logarithm and the actual dyadic count. -/
def logScale (n : ℕ) : ℝ := max (1 + log n) ((n.log2 + 1 : ℕ) : ℝ)

theorem one_le_logScale (n : ℕ) : 1 ≤ logScale n :=
  (le_add_of_nonneg_right (log_natCast_nonneg n)).trans (le_max_left ..)

/-- A fixed multiple of any fixed (shifted) natural log power costs less than
any positive real exponent, with a real rather than a natural base. -/
theorem eventually_real_polylog (M : ℝ) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, M * (1 + log x)^j ≤ x^ε := by
  have h := ((isLittleO_log_rpow_rpow_atTop (j : ℝ) hε).const_mul_left (|M| * 2^j)).bound
    (c := 1) zero_lt_one
  filter_upwards [h, tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop (0 : ℝ)]
    with x hx hlog hx₀
  have h₀ : 0 ≤ 1 + log x := by linarith
  calc M * (1 + log x)^j ≤ |M| * (2 * log x)^j :=
         mul_le_mul (le_abs_self _) (pow_le_pow_left₀ h₀ (by linarith) _) (pow_nonneg h₀ _) (abs_nonneg _)
       _ = (|M| * 2^j) * log x ^ j := by rw [mul_pow, mul_assoc]
       _ ≤ _ := (Real.le_norm_self _).trans (by
         simpa only [rpow_natCast, one_mul, norm_of_nonneg (rpow_nonneg hx₀ ε)] using hx)

/-- Pointwise conversion to a shifted natural logarithm, also valid at `n = 0`. -/
theorem logScale_le (n : ℕ) : logScale n ≤ (1 + (log 2)⁻¹) * (1 + log n) := by
  have h := Real.log2_le_logb n
  rw [logb, div_eq_mul_inv] at h
  have h₂ : 0 ≤ (log 2)⁻¹ := inv_nonneg.mpr (log_nonneg (by norm_num))
  have hn := log_natCast_nonneg n
  apply max_le
  · nlinarith only [h₂, mul_nonneg h₂ hn]
  · push_cast
    linarith only [h, h₂, hn]

/-- Simultaneous domination for the two logarithms, with no sign condition on `M`. -/
theorem eventually_polylog (M : ℝ) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, M * logScale n ^ j ≤ (n : ℝ)^ε := by
  let b : ℝ := 1 + (log 2)⁻¹
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_real_polylog (|M| * b^j) j hε)] with n hn
  have h₀ := zero_le_one.trans (one_le_logScale n)
  calc M * logScale n ^ j ≤ |M| * (b * (1 + log n))^j :=
         mul_le_mul (le_abs_self _) (pow_le_pow_left₀ h₀ (logScale_le n) _) (pow_nonneg h₀ _) (abs_nonneg _)
       _ = (|M| * b^j) * (1 + log n)^j := by rw [mul_pow, mul_assoc]
       _ ≤ _ := hn

/-- In particular, the dyadic entropy uses exactly `Nat.log2 + 1`, including the cast. -/
theorem eventually_dyadic (M : ℝ) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, M * ((n.log2 + 1 : ℕ) : ℝ)^j ≤ (n : ℝ)^ε := by
  filter_upwards [eventually_polylog |M| j hε] with n hn
  exact (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right ..) j)
    (by positivity) (abs_nonneg _)).trans hn

/-- A strict exponent gap pays for any fixed power and any further polylog.
No positivity assumption on `ε` is needed for this upper bound. -/
theorem eventually_enlarged (M : ℝ) (p k : ℕ) {ε δ : ℝ} (gap : ε * p < δ) :
    ∀ᶠ n : ℕ in atTop, M * ((n : ℝ)^ε)^p * logScale n ^ k ≤ (n : ℝ)^δ := by
  filter_upwards [eventually_polylog M k (sub_pos.mpr gap), eventually_gt_atTop (0 : ℕ)] with n h hn
  calc _ = (M * logScale n ^ k) * ((n : ℝ)^ε)^p := by ring
       _ ≤ (n : ℝ)^(δ - ε*p) * ((n : ℝ)^ε)^p := mul_le_mul_of_nonneg_right h (by positivity)
       _ = _ := by rw [← rpow_mul_natCast (Nat.cast_nonneg n), ← rpow_add (Nat.cast_pos.mpr hn), sub_add_cancel]

/-- The initial *constant* can include a trimming constant `H`, as well as `8*C^3`
for global mass. It is independent of the order and of the eventual `K ≥ c`. -/
def baseLoss (c C D H : ℝ) : ℝ := max 16 (max C (max (1/c) (max (8*C^3) (max D H))))

theorem baseLoss_le_iff {c C D H Q : ℝ} : baseLoss c C D H ≤ Q ↔
    16 ≤ Q ∧ C ≤ Q ∧ 1/c ≤ Q ∧ 8*C^3 ≤ Q ∧ max D H ≤ Q := by
  simp only [baseLoss, max_le_iff]

theorem baseLoss_le_poly (c C D H : ℝ) (j n : ℕ) :
    baseLoss c C D H ≤ baseLoss c C D H * logScale n ^ j :=
  le_mul_of_one_le_right (le_trans (by norm_num : (0 : ℝ) ≤ 16) (le_max_left ..))
    (one_le_pow₀ (one_le_logScale n))

/-- Common lower bounds; `density` works for *every* enlargement, uniformly in `K`.
The single `room` inequality pays all combinations `B*l^k` with
`B ≤ 100*Q₀^10`, `0 ≤ l ≤ logScale n`, `k ≤ j+1` (see `Costs.spend`). -/
structure Costs (c C D H : ℝ) (j n : ℕ) (Q₀ A : ℝ) : Prop where
  base : 1 < (n : ℝ)
  flex : 16 ≤ (n : ℝ)^(0.001 : ℝ)
  large : 16 ≤ Q₀
  coeff : C ≤ Q₀
  reciprocal : 1/c ≤ Q₀
  mass : 8*C^3 ≤ Q₀
  trim : max D H ≤ Q₀
  init_le : Q₀ ≤ A
  room : 100 * Q₀^10 * logScale n ^ (j+1) ≤ A
  density : ∀ {K Q : ℝ}, c ≤ K → Q₀ ≤ Q → 1 ≤ Q*K

/-- All initial losses in the interval work at the *same* order threshold. Use
its left endpoint for constant `Q₀`, its right endpoint if `Q₀` itself must
already pay the original polylog. In both cases use the very same `A`. -/
theorem eventually_costs {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (C D H : ℝ) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ Q₀ : ℝ, baseLoss c C D H ≤ Q₀ →
      Q₀ ≤ baseLoss c C D H * logScale n ^ j → Costs c C D H j n Q₀ ((n : ℝ)^ε) := by
  let q := baseLoss c C D H
  have hq : 16 ≤ q := le_max_left ..
  have hq₀ : 0 ≤ q := (by norm_num : (0 : ℝ) ≤ 16).trans hq
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hflex := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.001)).comp hnat).eventually_ge_atTop 16
  filter_upwards [eventually_polylog q j hε, eventually_polylog (100*q^10) (j*10+(j+1)) hε,
      hnat.eventually_gt_atTop 1, hflex] with n hsmall hroom hn hf
  intro Q₀ hlo hhi
  obtain ⟨h16, hC, hi, hm, ht⟩ := baseLoss_le_iff.mp hlo
  have hQ : 0 ≤ Q₀ := hq₀.trans hlo
  refine ⟨hn, hf, h16, hC, hi, hm, ht, hhi.trans hsmall, ?_, ?_⟩
  · calc 100 * Q₀^10 * logScale n ^ (j+1) ≤ 100 * (q * logScale n ^ j)^10 * logScale n ^ (j+1) := by
           have hL := zero_le_one.trans (one_le_logScale n)
           gcongr
         _ = (100*q^10) * logScale n ^ (j*10+(j+1)) := by
           rw [mul_pow, pow_add (logScale n) (j*10) (j+1), pow_mul]; ring
         _ ≤ _ := hroom
  · intro K Q hK hQ'
    exact ((div_le_iff₀ hc).mp (hi.trans hQ')).trans (mul_le_mul_of_nonneg_left hK (hQ.trans hQ'))

namespace Costs

variable {c C D H Q₀ A : ℝ} {j n : ℕ} (h : Costs c C D H j n Q₀ A)
include h

theorem one_le_init : 1 ≤ Q₀ := (by norm_num : (1 : ℝ) ≤ 16).trans h.large
theorem init_pos : 0 < Q₀ := zero_lt_one.trans_le h.one_le_init
theorem allow_pos : 0 < A := h.init_pos.trans_le h.init_le
theorem reciprocal_le : 1/c ≤ A := h.reciprocal.trans h.init_le
theorem two_le_flex : 2 ≤ (n : ℝ)^(0.001 : ℝ) := (by norm_num : (2 : ℝ) ≤ 16).trans h.flex

/-- Spend any smaller coefficient, log, and exponent, without a new threshold. -/
theorem spend {B l : ℝ} {k : ℕ} (hB : B ≤ 100*Q₀^10) (hl₀ : 0 ≤ l)
    (hl : l ≤ logScale n) (hk : k ≤ j+1) : B * l^k ≤ A := by
  have hQ := h.init_pos.le
  exact (mul_le_mul hB ((pow_le_pow_left₀ hl₀ hl k).trans (pow_le_pow_right₀ (one_le_logScale n) hk))
    (pow_nonneg hl₀ k) (by positivity)).trans h.room

theorem coeff_pow {B : ℝ} {i : ℕ} (hB : B ≤ 100) (hi : i ≤ 10) : B*Q₀^i ≤ 100*Q₀^10 :=
  mul_le_mul hB (pow_le_pow_right₀ h.one_le_init hi) (pow_nonneg h.init_pos.le i) (by norm_num)

/-- Pays `max D H` times either requested log power (or any smaller nonnegative log). -/
theorem polylog {l : ℝ} (hl₀ : 0 ≤ l) (hl : l ≤ logScale n) : max D H * l^j ≤ A := by
  have h₁ : Q₀ ≤ 100*Q₀^10 := by simpa using h.coeff_pow (B := 1) (i := 1) (by norm_num) (by decide)
  exact h.spend (h.trim.trans h₁) hl₀ hl (Nat.le_succ j)

theorem dyadic_polylog : max D H * ((n.log2 + 1 : ℕ) : ℝ)^j ≤ A :=
  h.polylog (Nat.cast_nonneg _) (le_max_right ..)

theorem real_polylog : max D H * (1 + log n)^j ≤ A :=
  h.polylog (by positivity) (le_max_left ..)

/-- Any constant up to 100 times any initial power up to 10, times one log. -/
theorem multiple {B l : ℝ} {i : ℕ} (hB : B ≤ 100) (hi : i ≤ 10) (hl₀ : 0 ≤ l)
    (hl : l ≤ logScale n) : B * Q₀^i * l ≤ A := by
  simpa only [pow_one] using h.spend (h.coeff_pow hB hi) hl₀ hl (Nat.succ_le_succ (Nat.zero_le j))

/-- Literal payment used in a paid dyadic band. -/
theorem paid : 8*Q₀^4*((n.log2 + 1 : ℕ) : ℝ) ≤ A :=
  h.multiple (by norm_num) (by decide) (Nat.cast_nonneg _) (le_max_right ..)

/-- With `reserve := A`, the maximum in the rectangle client is exactly `A`.
This scalar equality needs no definition from the graph or numerical modules. -/
theorem local_max_eq : max (max 16 A) (max C (8*Q₀^4*((n.log2 + 1 : ℕ) : ℝ))) = A := by
  rw [max_eq_right (h.large.trans h.init_le), max_eq_left (max_le (h.coeff.trans h.init_le) h.paid)]

theorem paid_fifth : 100*Q₀^5*((n.log2 + 1 : ℕ) : ℝ) ≤ A :=
  h.multiple (by norm_num) (by decide) (Nat.cast_nonneg _) (le_max_right ..)

theorem log_tenth : 100*Q₀^10*(1 + log n) ≤ A :=
  h.multiple le_rfl le_rfl (by positivity) (le_max_left ..)

theorem le_cubic : A ≤ 4*A^3 := by
  have ha := h.allow_pos.le
  calc A ≤ A^3 := le_self_pow₀ (h.one_le_init.trans h.init_le) (by decide)
       _ ≤ _ := by nlinarith only [pow_nonneg ha 3]

/-- One common enlarged loss covers global mass, local payment and trimming. -/
theorem cubic_reserve : max (8*Q₀^3) (max D H * logScale n ^ j) ≤ 4*A^3 := by
  have h₈ : 8*Q₀^3 ≤ A := by
    simpa only [mul_one] using h.multiple (B := 8) (i := 3) (by norm_num) (by decide)
      zero_le_one (one_le_logScale n)
  exact (max_le h₈ (h.polylog (zero_le_one.trans (one_le_logScale n)) le_rfl)).trans h.le_cubic

end Costs

/-- The concrete common-loss certificate. The cap for `4*A^3` is at the
*global* exponent, not just the looser local exponent `0.001`. -/
structure Certificate (c C D H : ℝ) (j n : ℕ) (A : ℝ) : Prop where
  costs : ∀ Q₀ : ℝ, baseLoss c C D H ≤ Q₀ → Q₀ ≤ baseLoss c C D H * logScale n ^ j →
    Costs c C D H j n Q₀ A
  cap : 100*A^10 ≤ (n : ℝ)^(0.00005 : ℝ)

namespace Certificate

variable {c C D H A : ℝ} {j n : ℕ} (s : Certificate c C D H j n A)
include s

/-- Fixed initial loss, independent of `n`. -/
theorem fixed : Costs c C D H j n (baseLoss c C D H) A := s.costs _ le_rfl (baseLoss_le_poly ..)

/-- Alternative when *both* `Q₀` and `A` must already cover the input polylog. -/
theorem growing : Costs c C D H j n (baseLoss c C D H * logScale n ^ j) A := s.costs _ (baseLoss_le_poly ..) le_rfl

/-- Fixed enlargements through degree ten fit at exactly the same threshold. -/
theorem pow_bound {B : ℝ} {i : ℕ} (hB : B ≤ 100) (hi : i ≤ 10) : B*A^i ≤ (n : ℝ)^(0.00005 : ℝ) := by
  have hA := s.fixed.one_le_init.trans s.fixed.init_le
  exact (mul_le_mul hB (pow_le_pow_right₀ hA hi) (pow_nonneg (zero_le_one.trans hA) i) (by norm_num)).trans s.cap

theorem loss : A ≤ (n : ℝ)^(0.00005 : ℝ) := by
  simpa only [one_mul, pow_one] using s.pow_bound (B := 1) (i := 1) (by norm_num) (by decide)

theorem cubic : 4*A^3 ≤ (n : ℝ)^(0.00005 : ℝ) := s.pow_bound (by norm_num) (by decide)
theorem fourth : 100*A^4 ≤ (n : ℝ)^(0.00005 : ℝ) := s.pow_bound le_rfl (by decide)
theorem tenth : A^10 ≤ (n : ℝ)^(0.00005 : ℝ) := by
  simpa only [one_mul] using s.pow_bound (B := 1) (by norm_num) (i := 10) le_rfl

end Certificate

/-- One order threshold for both branches, all densities `K ≥ c`, and either choice of `Q₀`. -/
theorem eventually_certificate {c : ℝ} (hc : 0 < c) (C D H : ℝ) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, Certificate c C D H j n ((n : ℝ)^(0.000001 : ℝ)) := by
  have hcst := eventually_costs hc (by norm_num : (0 : ℝ) < 0.000001) C D H j
  have hbig := eventually_enlarged 100 10 0 (by norm_num : (0.000001 : ℝ) * (10 : ℕ) < 0.00005)
  filter_upwards [hcst, hbig] with n h hb
  exact ⟨h, by simpa only [pow_zero, mul_one] using hb⟩

/-- Threshold form with explicit witnesses; no `K`, graph, or later order-dependent
choice occurs in the parameters of `N`. -/
theorem exists_threshold {c : ℝ} (hc : 0 < c) (C D H : ℝ) (j : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, Certificate c C D H j n ((n : ℝ)^(0.000001 : ℝ)) :=
  eventually_atTop.mp (eventually_certificate hc C D H j)

/-- Literal existential form when even the initial loss must dominate the polylog.
Here `t.init_le`, `t.init_pos`, `t.allow_pos`, `t.paid`, and `t.density` on the
returned `t : Costs ...` give the intermediate inequalities. -/
theorem exists_common_losses {c : ℝ} (hc : 0 < c) (C D H : ℝ) (j : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ Q₀ A : ℝ, A = (n : ℝ)^(0.000001 : ℝ) ∧
      max (baseLoss c C D H) (max D H * (1 + log n)^j) ≤ Q₀ ∧ Costs c C D H j n Q₀ A ∧
      4*A^3 ≤ (n : ℝ)^(0.00005 : ℝ) ∧ 100*A^4 ≤ (n : ℝ)^(0.00005 : ℝ) ∧ A^10 ≤ (n : ℝ)^(0.00005 : ℝ) := by
  obtain ⟨N, hN⟩ := exists_threshold hc C D H j
  refine ⟨N, fun n hn ↦ ?_⟩
  have s := hN n hn
  have t := s.fixed
  refine ⟨_, _, rfl, max_le (baseLoss_le_poly ..) ?_, s.growing, s.cubic, s.fourth, s.tenth⟩
  exact mul_le_mul t.trim (pow_le_pow_left₀ (by positivity) (le_max_left ..) j) (by positivity) t.init_pos.le

/-- For arbitrary prescribed powers, set `ε = δ/(p+4)` *before* choosing `N`.
Then both the mandatory cubic loss and the requested `M*A^p*logScale(n)^k`
fit at exponent `δ`, with the same initial-loss choices and lower bounds. -/
theorem eventually_adjustable {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (C D H M : ℝ) (j p k : ℕ) :
    ∀ᶠ n : ℕ in atTop, let A := (n : ℝ)^(δ / ((p : ℝ)+4))
      (∀ Q₀ : ℝ, baseLoss c C D H ≤ Q₀ → Q₀ ≤ baseLoss c C D H * logScale n ^ j →
        Costs c C D H j n Q₀ A) ∧ max (4*A^3) (M*A^p*logScale n^k) ≤ (n : ℝ)^δ := by
  have hd : 0 < (p : ℝ)+4 := by positivity
  have gap (i : ℕ) (hi : (i : ℝ) < p+4) : δ / ((p : ℝ)+4) * i < δ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hd]
    exact mul_lt_mul_of_pos_left hi hδ
  filter_upwards [eventually_costs hc (div_pos hδ hd) C D H j,
      eventually_enlarged 4 3 0 (gap 3 (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) p])),
      eventually_enlarged M p k (gap p (by linarith))] with n h hcub hp
  exact ⟨h, max_le (by simpa only [pow_zero, mul_one] using hcub) hp⟩

end Erdos713.WireRect.Allowance
