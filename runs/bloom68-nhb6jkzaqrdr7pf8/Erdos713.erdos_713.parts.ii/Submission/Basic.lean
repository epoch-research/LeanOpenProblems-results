import FormalConjecturesUtil

/-!
# Basic Asymptotic and Monomial Rationality Lemmas for Erdős Problem 713
-/

open Filter SimpleGraph Asymptotics Topology

namespace Erdos713

/-- If `α = 1`, then `α` is rational. -/
lemma alpha_eq_one_mem_range_rat {α : ℝ} (h : α = 1) :
    α ∈ Set.range ((↑) : ℚ → ℝ) := by
  refine ⟨1, ?_⟩
  simp [h]

/-- If `(P, Q) ∈ ℤ × ℤ` with `(P, Q) ≠ (0, 0)` satisfies `Q + P * (α - 1) = 0`,
then `α` is in the range of `ℚ → ℝ`. -/
lemma monomial_balance_rat {α : ℝ} {P Q : ℤ} (hPQ : P ≠ 0 ∨ Q ≠ 0)
    (h_eq : (Q : ℝ) + (P : ℝ) * (α - 1) = 0) :
    α ∈ Set.range ((↑) : ℚ → ℝ) := by
  rcases eq_or_ne P 0 with rfl | hP
  · rcases hPQ with hP | hQ
    · contradiction
    · simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_eq_zero] at h_eq
      exact absurd h_eq hQ
  · have hP_real : (P : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hP
    refine ⟨(P - Q : ℚ) / (P : ℚ), ?_⟩
    push_cast
    rw [div_eq_iff hP_real]
    linarith

/-- If `Q + P * (α - 1) = 0` fails for `(P, Q) ≠ (0, 0)`, then `|Q + P * (α - 1)| > 0`. -/
lemma monomial_exponent_pos_of_not_rat {α : ℝ} (hα : α ∉ Set.range ((↑) : ℚ → ℝ))
    {P Q : ℤ} (hPQ : P ≠ 0 ∨ Q ≠ 0) :
    0 < |(Q : ℝ) + (P : ℝ) * (α - 1)| := by
  rw [abs_pos]
  intro h_eq
  exact hα (monomial_balance_rat hPQ h_eq)

/-- From `Asymptotics.IsEquivalent atTop f g`, for any `ε > 0`, eventually
`(1 - ε) * g n ≤ f n ≤ (1 + ε) * g n` whenever `0 ≤ g n`. -/
lemma eventually_sandwich_of_isEquivalent {f g : ℕ → ℝ}
    (h_equiv : IsEquivalent atTop f g) (hg : ∀ᶠ n in atTop, 0 ≤ g n)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (1 - ε) * g n ≤ f n ∧ f n ≤ (1 + ε) * g n := by
  have h_o : (f - g) =o[atTop] g := h_equiv
  have h_bound := h_o.bound hε
  filter_upwards [h_bound, hg] with n hn hgn
  simp only [Pi.sub_apply, Real.norm_eq_abs] at hn
  rw [abs_of_nonneg hgn] at hn
  have h1 := (abs_le.mp hn).1
  have h2 := (abs_le.mp hn).2
  constructor <;> linarith

/-- Explicit `N₀` extraction for `extremalNumber n G` from `IsEquivalent`. -/
lemma exists_nat_extremalNumber_sandwich {V : Type*} {G : SimpleGraph V}
    {α c : ℝ} (hc : 0 < c)
    (h_equiv : IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ α))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (1 - ε) * (c * (n : ℝ) ^ α) ≤ (extremalNumber n G : ℝ) ∧
      (extremalNumber n G : ℝ) ≤ (1 + ε) * (c * (n : ℝ) ^ α) := by
  have hg : ∀ᶠ n : ℕ in atTop, 0 ≤ c * (n : ℝ) ^ α := by
    refine Filter.Eventually.of_forall (fun n => ?_)
    positivity
  have h_ev := eventually_sandwich_of_isEquivalent h_equiv hg hε
  rw [Filter.eventually_atTop] at h_ev
  exact h_ev

/-- If a real exponent `γ = Q + P * (α - 1)` has `m ^ γ` bounded between positive constants
for arbitrarily large `m`, then `γ = 0`, so `α` is rational whenever `(P, Q) ≠ (0, 0)`. -/
lemma rpow_exponent_eq_zero_of_frequently_bounded {γ C₁ C₂ : ℝ}
    (hC₁ : 0 < C₁)
    (h_freq : ∃ᶠ m : ℕ in atTop, C₁ ≤ (m : ℝ) ^ γ ∧ (m : ℝ) ^ γ ≤ C₂) :
    γ = 0 := by
  by_contra hγ
  have h_nat : Tendsto ((↑) : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  rcases lt_or_gt_of_ne hγ with h_neg | h_pos
  · have h_neg_pos : 0 < -γ := neg_pos.mpr h_neg
    have h_tendsto' : Tendsto (fun x : ℝ => x ^ (- -γ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop h_neg_pos
    simp only [neg_neg] at h_tendsto'
    have h_tendsto : Tendsto (fun m : ℕ => (m : ℝ) ^ γ) atTop (𝓝 0) :=
      h_tendsto'.comp h_nat
    have h_ev : ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ γ < C₁ :=
      h_tendsto.eventually (gt_mem_nhds hC₁)
    rcases (h_freq.and_eventually h_ev).exists with ⟨m, ⟨hm1, _⟩, hm2⟩
    linarith
  · have h_tendsto : Tendsto (fun m : ℕ => (m : ℝ) ^ γ) atTop atTop :=
      (tendsto_rpow_atTop h_pos).comp h_nat
    have h_ev : ∀ᶠ m : ℕ in atTop, C₂ < (m : ℝ) ^ γ :=
      h_tendsto.eventually (eventually_gt_atTop C₂)
    rcases (h_freq.and_eventually h_ev).exists with ⟨m, ⟨_, hm1⟩, hm2⟩
    linarith

lemma rat_of_frequently_monomial_bounded {α C₁ C₂ : ℝ} {P Q : ℤ}
    (hPQ : P ≠ 0 ∨ Q ≠ 0) (hC₁ : 0 < C₁)
    (h_freq : ∃ᶠ m : ℕ in atTop,
      C₁ ≤ (m : ℝ) ^ ((Q : ℝ) + (P : ℝ) * (α - 1)) ∧
      (m : ℝ) ^ ((Q : ℝ) + (P : ℝ) * (α - 1)) ≤ C₂) :
    α ∈ Set.range ((↑) : ℚ → ℝ) := by
  have h_zero := rpow_exponent_eq_zero_of_frequently_bounded hC₁ h_freq
  exact monomial_balance_rat hPQ h_zero

/-- Uniform irrationality gap over any bounded integer box `[-B, B]² \ {(0, 0)}`. -/
lemma exists_irrational_monomial_gap {α : ℝ} (hα : α ∉ Set.range ((↑) : ℚ → ℝ)) (B : ℕ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ P Q : ℤ, |P| ≤ (B : ℤ) → |Q| ≤ (B : ℤ) → (P ≠ 0 ∨ Q ≠ 0) →
      δ₀ ≤ |(Q : ℝ) + (P : ℝ) * (α - 1)| := by
  let S : Finset (ℤ × ℤ) :=
    ((Finset.Icc (-(B : ℤ)) (B : ℤ)) ×ˢ (Finset.Icc (-(B : ℤ)) (B : ℤ))).filter
      (fun pq => pq.1 ≠ 0 ∨ pq.2 ≠ 0)
  by_cases hS : S.Nonempty
  · let f : ℤ × ℤ → ℝ := fun pq => |(pq.2 : ℝ) + (pq.1 : ℝ) * (α - 1)|
    obtain ⟨pq₀, hpq₀, hmin⟩ := S.exists_min_image f hS
    have hpq₀_mem : pq₀.1 ≠ 0 ∨ pq₀.2 ≠ 0 := (Finset.mem_filter.mp hpq₀).2
    refine ⟨f pq₀, monomial_exponent_pos_of_not_rat hα hpq₀_mem, ?_⟩
    intro P Q hP hQ hPQ
    apply hmin (P, Q)
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨abs_le.mp hP, abs_le.mp hQ⟩, hPQ⟩
  · refine ⟨1, zero_lt_one, ?_⟩
    intro P Q hP hQ hPQ
    exfalso
    apply hS
    refine ⟨(P, Q), ?_⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨abs_le.mp hP, abs_le.mp hQ⟩, hPQ⟩

end Erdos713
