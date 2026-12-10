import Mathlib

/-!
# A conditional two-sequence obstruction to power-law asymptotics

For an arbitrary real exponent `β`, a lower bound `a * n ^ β` along one
sequence tending to infinity and an upper bound `b * n ^ β` along another,
with `0 < b < a`, rule out every asymptotic `c * n ^ α` with `c > 0`.
No global lower or upper bound, monotonicity, or sign assumption on the
function is required. The sequences need not be strictly increasing.

The final theorem specializes this criterion to extremal numbers and negates
the exact universal statement of Erdős problem 713, written out independently.
It is conditional infrastructure: no graph satisfying the bounds is asserted
to exist. Only Mathlib is imported.
-/

namespace Erdos713

open Filter SimpleGraph
open scoped Topology

/-- Normalize a positive-coefficient power asymptotic by its power. In fact,
a nonzero coefficient is enough for this ratio limit. -/
theorem tendsto_div_rpow_of_power_asymptotic {f : ℕ → ℝ} {α c : ℝ}
    (hc : c ≠ 0)
    (h : Asymptotics.IsEquivalent atTop f (fun n : ℕ => c * (n : ℝ) ^ α)) :
    Tendsto (fun n : ℕ => f n / (n : ℝ) ^ α) atTop (𝓝 c) := by
  have hnz : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ α ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact mul_ne_zero hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) α).ne'
  have hratio := (Asymptotics.isEquivalent_iff_tendsto_one hnz).mp h
  simpa only [Pi.div_apply, mul_comm c, ← div_div, div_mul_cancel₀ _ hc, one_mul]
    using hratio.mul_const c

/-- A smaller real power divided by a larger one tends to zero on the naturals.
The eventual positivity of the base avoids any issue at `n = 0`. -/
private theorem tendsto_natCast_rpow_ratio_zero {α β : ℝ} (hαβ : α < β) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ α / (n : ℝ) ^ β) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(β - α))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hαβ)).comp tendsto_natCast_atTop_atTop
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [neg_sub, Real.rpow_sub (Nat.cast_pos.mpr hn)]

/-- A positive lower bound along just one sequence tending to infinity forces
the exponent of any power asymptotic to be at least the lower-bound exponent. -/
theorem power_asymptotic_exponent_ge_of_subsequence_lower
    {f : ℕ → ℝ} {α β c a : ℝ} {u : ℕ → ℕ}
    (hc : c ≠ 0)
    (h : Asymptotics.IsEquivalent atTop f (fun n : ℕ => c * (n : ℝ) ^ α))
    (hu : Tendsto u atTop atTop) (ha : 0 < a)
    (hlower : ∀ᶠ k : ℕ in atTop, a * (u k : ℝ) ^ β ≤ f (u k)) :
    β ≤ α := by
  have hratio := tendsto_div_rpow_of_power_asymptotic hc h
  by_contra! hαβ
  have hzero : Tendsto (fun k : ℕ => f (u k) / (u k : ℝ) ^ β) atTop (𝓝 0) := by
    have hprod := (hratio.comp hu).mul ((tendsto_natCast_rpow_ratio_zero hαβ).comp hu)
    rw [mul_zero] at hprod
    apply hprod.congr'
    filter_upwards [hu.eventually (eventually_gt_atTop (0 : ℕ))] with k hk
    exact div_mul_div_cancel₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) α).ne'
  have ha0 : a ≤ 0 := ge_of_tendsto hzero (by
    filter_upwards [hlower, hu.eventually (eventually_gt_atTop (0 : ℕ))] with k hk hkpos
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hkpos) β)).mpr hk)
  exact (not_le_of_gt ha) ha0

/-- An upper bound along just one sequence tending to infinity forces the
exponent of any positive-coefficient power asymptotic to be at most the
upper-bound exponent. No positivity assumption on the upper constant is needed. -/
theorem power_asymptotic_exponent_le_of_subsequence_upper
    {f : ℕ → ℝ} {α β c b : ℝ} {v : ℕ → ℕ}
    (hc : 0 < c)
    (h : Asymptotics.IsEquivalent atTop f (fun n : ℕ => c * (n : ℝ) ^ α))
    (hv : Tendsto v atTop atTop)
    (hupper : ∀ᶠ k : ℕ in atTop, f (v k) ≤ b * (v k : ℝ) ^ β) :
    α ≤ β := by
  have hratio := tendsto_div_rpow_of_power_asymptotic hc.ne' h
  by_contra! hβα
  have hzero : Tendsto (fun k : ℕ => b * ((v k : ℝ) ^ β / (v k : ℝ) ^ α))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_natCast_rpow_ratio_zero hβα).comp hv).const_mul b
  have hc0 : c ≤ 0 := le_of_tendsto_of_tendsto (hratio.comp hv) hzero (by
    filter_upwards [hupper, hv.eventually (eventually_gt_atTop (0 : ℕ))] with k hk hkpos
    change f (v k) / (v k : ℝ) ^ α ≤ b * ((v k : ℝ) ^ β / (v k : ℝ) ^ α)
    rw [← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hkpos) α)).mpr hk)
  exact (not_le_of_gt hc) hc0

/-- Two separated bounds along sequences tending to infinity obstruct every
positive-coefficient power asymptotic. The reference exponent `β` is any real
number; no global bounds or global nonnegativity of `f` are assumed. -/
theorem not_exists_power_asymptotic_of_subsequence_bounds
    {f : ℕ → ℝ} {β a b : ℝ} {u v : ℕ → ℕ}
    (hu : Tendsto u atTop atTop) (hv : Tendsto v atTop atTop)
    (hb : 0 < b) (hba : b < a)
    (hlower : ∀ᶠ k : ℕ in atTop, a * (u k : ℝ) ^ β ≤ f (u k))
    (hupper : ∀ᶠ k : ℕ in atTop, f (v k) ≤ b * (v k : ℝ) ^ β) :
    ¬ ∃ α c : ℝ, 0 < c ∧
      Asymptotics.IsEquivalent atTop f (fun n : ℕ => c * (n : ℝ) ^ α) := by
  rintro ⟨α, c, hc, h⟩
  have hge : β ≤ α :=
    power_asymptotic_exponent_ge_of_subsequence_lower hc.ne' h hu (hb.trans hba) hlower
  have hle : α ≤ β :=
    power_asymptotic_exponent_le_of_subsequence_upper hc h hv hupper
  have hα : α = β := le_antisymm hle hge
  subst α
  have hratio := tendsto_div_rpow_of_power_asymptotic hc.ne' h
  have hac : a ≤ c := ge_of_tendsto (hratio.comp hu) (by
    filter_upwards [hlower, hu.eventually (eventually_gt_atTop (0 : ℕ))] with k hk hkpos
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hkpos) β)).mpr hk)
  have hcb : c ≤ b := le_of_tendsto (hratio.comp hv) (by
    filter_upwards [hupper, hv.eventually (eventually_gt_atTop (0 : ℕ))] with k hk hkpos
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hkpos) β)).mpr hk)
  exact (not_le_of_gt hba) (hac.trans hcb)

open scoped Classical in
/-- Conditional certificate against the exact universal power-law statement
for finite bipartite graphs with at least two edges. This theorem does not
assert the existence of a graph or sequences satisfying its hypotheses. -/
theorem not_erdos_713_of_subsequence_bounds
    {q : ℕ} (G : SimpleGraph (Fin q)) (hG : G.IsBipartite)
    (hedges : 2 ≤ G.edgeFinset.card)
    {β a b : ℝ} {u v : ℕ → ℕ}
    (hu : Tendsto u atTop atTop) (hv : Tendsto v atTop atTop)
    (hb : 0 < b) (hba : b < a)
    (hlower : ∀ᶠ k : ℕ in atTop,
      a * (u k : ℝ) ^ β ≤ (extremalNumber (u k) G : ℝ))
    (hupper : ∀ᶠ k : ℕ in atTop,
      (extremalNumber (v k) G : ℝ) ≤ b * (v k : ℝ) ^ β) :
    ¬ (∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
      ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
        Asymptotics.IsEquivalent atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => c * (n : ℝ) ^ α)) := by
  intro hall
  obtain ⟨α, c, _, hc, h⟩ := hall q G hG hedges
  exact not_exists_power_asymptotic_of_subsequence_bounds hu hv hb hba hlower hupper
    ⟨α, c, hc, h⟩

/-- Orders of the investigated characteristic-two polarity doubles grow without bound. -/
theorem tendsto_polarity_double_orders :
    Tendsto (fun k : ℕ => 2 * ((2 ^ k) ^ 2 + 2 ^ k + 1)) atTop atTop := by
  apply tendsto_atTop_mono (f := fun k : ℕ => k) _ tendsto_id
  intro k
  have hk := Nat.lt_two_pow_self (n := k)
  omega

/-- The midpoint orders between consecutive proposed peaks also grow without bound. -/
theorem tendsto_dyadic_midpoint_orders :
    Tendsto (fun k : ℕ => 4 * 4 ^ k) atTop atTop := by
  apply tendsto_atTop_mono (f := fun k : ℕ => 4 ^ k) _
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (4 : ℕ)))
  intro k
  omega

open scoped Classical in
/-- An explicit conditional certificate using the investigated peak and midpoint
orders. Neither of the two extremal-number bounds is asserted to hold. -/
theorem not_erdos_713_of_dyadic_subsequence_bounds
    {q : ℕ} (G : SimpleGraph (Fin q)) (hG : G.IsBipartite)
    (hedges : 2 ≤ G.edgeFinset.card) {a b : ℝ} (hb : 0 < b) (hba : b < a)
    (hlower : ∀ᶠ k : ℕ in atTop,
      a * ((2 * ((2 ^ k) ^ 2 + 2 ^ k + 1) : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤
        (extremalNumber (2 * ((2 ^ k) ^ 2 + 2 ^ k + 1)) G : ℝ))
    (hupper : ∀ᶠ k : ℕ in atTop,
      (extremalNumber (4 * 4 ^ k) G : ℝ) ≤
        b * ((4 * 4 ^ k : ℕ) : ℝ) ^ (3 / 2 : ℝ)) :
    ¬ (∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
      ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
        Asymptotics.IsEquivalent atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => c * (n : ℝ) ^ α)) := by
  exact not_erdos_713_of_subsequence_bounds G hG hedges
    tendsto_polarity_double_orders tendsto_dyadic_midpoint_orders hb hba hlower hupper

end Erdos713
