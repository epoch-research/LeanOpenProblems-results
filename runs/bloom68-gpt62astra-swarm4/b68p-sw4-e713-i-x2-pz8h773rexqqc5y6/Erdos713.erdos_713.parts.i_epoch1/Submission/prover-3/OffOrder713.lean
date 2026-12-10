import FormalConjecturesUtil

/-!
# Finite off-dyadic obstruction and transfer of power bounds

These are numerical and analytic lemmas only. The two exponents `j,k` in the
finite lemmas are natural numbers; exponents `α,β` in the transfer lemmas are real.
-/

namespace Erdos713.OffOrder

/-- If `m²` lies in `[1.9 Q², 2.1 Q²]` for `Q = 2^j`, even the closed window
`[.85 m, 1.2 m]` misses every power of two. The scale `m` may be real. -/
theorem not_dyadic_of_sq {j k : ℕ} {m : ℝ}
    (hlo : (19 / 10 : ℝ) * ((2 : ℝ) ^ j) ^ 2 ≤ m ^ 2)
    (hhi : m ^ 2 ≤ (21 / 10 : ℝ) * ((2 : ℝ) ^ j) ^ 2) :
    ¬ (0.85 * m ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ 1.2 * m) := by
  rintro ⟨hl, hu⟩
  have hq : 0 < (2 : ℝ) ^ j := by positivity
  have hm : 0 ≤ m := by linarith only [hu, pow_pos (show (0 : ℝ) < 2 by norm_num) k]
  have hq2 := sq_pos_of_pos hq
  have hleft : (2 : ℝ) ^ j < 0.85 * m := by
    apply (sq_lt_sq₀ hq.le (by positivity)).mp
    nlinarith only [hlo, hq2]
  have hright : 1.2 * m < (2 : ℝ) ^ (j + 1) := by
    rw [pow_succ]
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    nlinarith only [hhi, hq2]
  rcases le_or_gt k j with h | h
  · exact (hleft.trans_le hl).not_ge (pow_le_pow_right₀ (by norm_num) h)
  · exact (hu.trans_lt hright).not_ge (pow_le_pow_right₀ (by norm_num) h)

private theorem one_percent {x y : ℝ} (hy : 0 < y) (h : |x / y - 1| ≤ 0.01) :
    0.99 * y ≤ x ∧ x ≤ 1.01 * y := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  exact ⟨(le_div_iff₀ hy).mp (by linarith), (div_le_iff₀ hy).mp (by linarith)⟩

/-- Composing one-percent errors in the quotient order `M` and in the scale
`m ≈ √M` keeps `m²` inside the direct square window. No positivity hypotheses
on `M` or `m` are needed. -/
theorem sq_bounds_of_relative {j : ℕ} {M m : ℝ}
    (hM : |M / (2 * (2 : ℝ) ^ (2 * j)) - 1| ≤ 0.01)
    (hm : |m / Real.sqrt M - 1| ≤ 0.01) :
    (19 / 10 : ℝ) * ((2 : ℝ) ^ j) ^ 2 ≤ m ^ 2 ∧
      m ^ 2 ≤ (21 / 10 : ℝ) * ((2 : ℝ) ^ j) ^ 2 := by
  rw [Nat.mul_comm 2 j, pow_mul] at hM
  obtain ⟨hMl, hMu⟩ := one_percent (by positivity) hM
  have hMp : 0 < M := lt_of_lt_of_le (by positivity) hMl
  obtain ⟨hml, hmu⟩ := one_percent (Real.sqrt_pos.2 hMp) hm
  have hm0 : 0 ≤ m := le_trans (by positivity) hml
  have hl := (sq_le_sq₀ (by positivity) hm0).2 hml
  have hu := (sq_le_sq₀ hm0 (by positivity)).2 hmu
  rw [mul_pow, Real.sq_sqrt hMp.le] at hl hu
  have hq2 := sq_nonneg ((2 : ℝ) ^ j)
  constructor
  · linarith only [hl, hMl, hq2]
  · linarith only [hu, hMu, hq2]

/-- Wide-window exclusion using only the two relative-error measurements. -/
theorem not_dyadic_of_relative {j k : ℕ} {M m : ℝ}
    (hM : |M / (2 * (2 : ℝ) ^ (2 * j)) - 1| ≤ 0.01)
    (hm : |m / Real.sqrt M - 1| ≤ 0.01) :
    ¬ (0.85 * m ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ 1.2 * m) :=
  let h := sq_bounds_of_relative hM hm
  not_dyadic_of_sq h.1 h.2

/-- Natural-size interface for the narrower output of dyadic rounding. -/
theorem not_dyadic_rounding {j k M m : ℕ}
    (hM : |(M : ℝ) / (2 * (2 : ℝ) ^ (2 * j)) - 1| ≤ 0.01)
    (hm : |(m : ℝ) / Real.sqrt M - 1| ≤ 0.01) :
    ¬ (0.999 * (m : ℝ) ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ 1.1 * (m : ℝ)) := by
  rintro ⟨hl, hu⟩
  have hm0 : 0 ≤ (m : ℝ) := by positivity
  exact not_dyadic_of_relative hM hm (k := k) ⟨by linarith only [hl, hm0], by linarith only [hu, hm0]⟩

open Filter
open scoped Topology

/-- Normalizing a pure-power equivalent by `n^β` gives exactly the three
possible limits: zero, the leading coefficient, or positive infinity. -/
theorem ratio_trichotomy {f : ℕ → ℝ} {α β c : ℝ} (hc : 0 < c)
    (hf : Asymptotics.IsEquivalent atTop f (fun n : ℕ => c * (n : ℝ) ^ α)) :
    (α < β ∧ Tendsto (fun n : ℕ => f n / (n : ℝ) ^ β) atTop (𝓝 0)) ∨
    (α = β ∧ Tendsto (fun n : ℕ => f n / (n : ℝ) ^ β) atTop (𝓝 c)) ∨
    (β < α ∧ Tendsto (fun n : ℕ => f n / (n : ℝ) ^ β) atTop atTop) := by
  have he : Asymptotics.IsEquivalent atTop (fun n : ℕ => f n / (n : ℝ) ^ β)
      (fun n : ℕ => c * (n : ℝ) ^ (α - β)) := by
    apply (hf.div (Asymptotics.IsEquivalent.refl (u := fun n : ℕ => (n : ℝ) ^ β))).congr_right
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change c * (n : ℝ) ^ α / (n : ℝ) ^ β = c * (n : ℝ) ^ (α - β)
    rw [Real.rpow_sub (by exact_mod_cast hn), mul_div_assoc]
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  rcases lt_trichotomy α β with h | rfl | h
  · refine Or.inl ⟨h, he.tendsto_nhds_iff.2 ?_⟩
    simpa only [Function.comp_def, neg_sub, mul_zero] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr h)).comp hn).const_mul c
  · refine Or.inr (Or.inl ⟨rfl, he.tendsto_nhds_iff.2 ?_⟩)
    simp only [sub_self, Real.rpow_zero, mul_one, tendsto_const_nhds]
  · exact Or.inr (Or.inr ⟨h, he.tendsto_atTop_iff.2
      (((tendsto_rpow_atTop (sub_pos.mpr h)).comp hn).const_mul_atTop hc)⟩)

/-- Transfer a cofinal lower bound to all sufficiently large orders. A separate
subsequence may witness each `t < b`; no sign assumption on `b` is necessary.
Strict slack `t < b` is essential even for a convergent normalized sequence. -/
theorem power_lower_transfer {f : ℕ → ℝ} {α β c b : ℝ} (hc : 0 < c)
    (hf : Asymptotics.IsEquivalent atTop f (fun n : ℕ => c * (n : ℝ) ^ α))
    (hfreq : ∀ t < b, ∃ᶠ n : ℕ in atTop, t * (n : ℝ) ^ β ≤ f n) :
    ∀ t < b, ∀ᶠ n : ℕ in atTop, t * (n : ℝ) ^ β ≤ f n := by
  intro t ht
  let R (n : ℕ) := f n / (n : ℝ) ^ β
  have hp : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ β := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  obtain ⟨s, hts, hsb⟩ := exists_between ht
  have hsf : ∃ᶠ n in atTop, s ≤ R n :=
    ((hfreq s hsb).and_eventually hp).mono fun _ ⟨h, hpos⟩ => (le_div_iff₀ hpos).2 h
  have hfin {x : ℝ} (hx : Tendsto R atTop (𝓝 x)) : ∀ᶠ n in atTop, t ≤ R n :=
    (hx.eventually_const_lt (hts.trans_le (ge_of_tendsto_of_frequently hx hsf))).mono fun _ h => h.le
  have hR : ∀ᶠ n in atTop, t ≤ R n := by
    obtain ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ := ratio_trichotomy (β := β) hc hf
    · exact hfin h
    · exact hfin h
    · exact h.eventually (eventually_ge_atTop t)
  filter_upwards [hR, hp] with n hn hpos
  exact (le_div_iff₀ hpos).1 hn

/-- Subsequence version with the usual threshold formulation of a liminf
lower bound on `f(s i)/(s i)^β`. The indices only need to tend to infinity. -/
theorem power_lower_transfer_subseq {f : ℕ → ℝ} {α β c b : ℝ} (hc : 0 < c)
    (hf : Asymptotics.IsEquivalent atTop f (fun n : ℕ => c * (n : ℝ) ^ α))
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (hsub : ∀ t < b, ∀ᶠ i : ℕ in atTop, t ≤ f (s i) / (s i : ℝ) ^ β) :
    ∀ t < b, ∀ᶠ n : ℕ in atTop, t * (n : ℝ) ^ β ≤ f n := by
  apply power_lower_transfer hc hf
  intro t ht
  apply hs.frequently
  apply Eventually.frequently
  filter_upwards [hs.eventually (eventually_gt_atTop (0 : ℕ)), hsub t ht] with i hi h
  exact (le_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast hi : 0 < (s i : ℝ)) β)).1 h

end Erdos713.OffOrder
