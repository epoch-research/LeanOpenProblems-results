import Submission.Maynard.QuantitativeSupport
import Submission.Maynard.SparsePintz

/-!
# Uniform normalization for moving consecutive-prime endpoints

For any cofinal sequence of scales, two shifts whose ratios to `log X`
converge, and any dyadic bases producing globally consecutive prime
endpoints, the corresponding gaps converge in the exact `log index`
normalization.  A diagonal extraction makes this convergence uniform over
all qualifying bases at each sufficiently large scale.  This bridge is
independent of the sieve and preserves multiplicities for later counting.
-/

open Filter Finset Set Real
open scoped BigOperators Topology

namespace Maynard.QuantitativeBridge

open Maynard.MovingGaps

/-- A dyadic base with two specified globally consecutive prime shifts. -/
def ConsecutiveEndpoints (X s₁ s₂ n : ℕ) : Prop :=
  X ≤ n ∧ n ≤ 2 * X ∧ s₁ < s₂ ∧ (n + s₁).Prime ∧ (n + s₂).Prime ∧
    ∀ r : ℕ, n + s₁ < r → r < n + s₂ → ¬ r.Prime

/-- Actual convergence of the exact normalized gaps along arbitrary moving
endpoint families satisfying the dyadic and consecutiveness conditions. -/
theorem tendsto_normalizedGap_of_endpoints
    {X s₁ s₂ n : ℕ → ℕ} {α β : ℝ}
    (hX : Tendsto X atTop atTop)
    (h₁ : Tendsto (fun t : ℕ => (s₁ t : ℝ) / Real.log (X t : ℝ)) atTop (𝓝 α))
    (h₂ : Tendsto (fun t : ℕ => (s₂ t : ℝ) / Real.log (X t : ℝ)) atTop (𝓝 β))
    (hsize : ∀ᶠ t : ℕ in atTop, s₁ t ≤ X t)
    (hprop : ∀ᶠ t : ℕ in atTop, ConsecutiveEndpoints (X t) (s₁ t) (s₂ t) (n t)) :
    Tendsto (fun t : ℕ => Erdos5.normalizedGap (Nat.count Nat.Prime (n t + s₁ t)))
      atTop (𝓝 (β - α)) := by
  let p : ℕ → ℕ := fun t => n t + s₁ t
  let m : ℕ → ℕ := fun t => Nat.count Nat.Prime (p t)
  have hpnth : ∀ᶠ t : ℕ in atTop, Nat.nth Nat.Prime (m t) = p t := by
    filter_upwards [hprop] with t ht
    exact Nat.nth_count ht.2.2.2.1
  have hgap : ∀ᶠ t : ℕ in atTop, primeGap (m t) = s₂ t - s₁ t := by
    filter_upwards [hprop] with t ht
    have h := consecutive_gap_at_count ht.2.2.2.1 ht.2.2.2.2.1
      (Nat.add_lt_add_left ht.2.2.1 _) ht.2.2.2.2.2
    change primeGap (m t) = (n t + s₂ t) - p t at h
    have he : (n t + s₂ t) - p t = s₂ t - s₁ t := by dsimp [p]; omega
    exact h.trans he
  have hm : Tendsto m atTop atTop := by
    apply tendsto_atTop.2
    intro M
    filter_upwards [hX.eventually_ge_atTop (Nat.nth Nat.Prime M), hprop, hpnth] with t ht hp hnth
    have hnlow : X t ≤ n t := hp.1
    have hle : Nat.nth Nat.Prime M ≤ p t := by dsimp [p]; omega
    exact (Nat.nth_le_nth (p := Nat.Prime) Nat.infinite_setOfPred_prime).1 (by
      rw [hnth]
      exact hle)
  have hpbound : ∀ᶠ t : ℕ in atTop, X t ≤ p t ∧ p t ≤ 3 * X t := by
    filter_upwards [hsize, hprop] with t hs ht
    have hnlow : X t ≤ n t := ht.1
    have hnhigh : n t ≤ 2 * X t := ht.2.1
    dsimp [p]
    omega
  have hlogs := log_ratio_of_dyadic_bounds X p hX hpbound
  have hdiff : Tendsto (fun t : ℕ => (s₂ t : ℝ) / Real.log (X t : ℝ) -
      (s₁ t : ℝ) / Real.log (X t : ℝ)) atTop (𝓝 (β - α)) := h₂.sub h₁
  have hgapX : Tendsto (fun t : ℕ => (primeGap (m t) : ℝ) / Real.log (X t : ℝ))
      atTop (𝓝 (β - α)) := by
    apply hdiff.congr'
    filter_upwards [hgap, hprop] with t hg ht
    rw [hg, Nat.cast_sub ht.2.2.1.le, sub_div]
  have hgapP : Tendsto (fun t : ℕ => (primeGap (m t) : ℝ) / Real.log (p t : ℝ))
      atTop (𝓝 (β - α)) := by
    have h := hgapX.div hlogs (by norm_num : (1 : ℝ) ≠ 0)
    simp only [div_one] at h
    apply h.congr'
    filter_upwards [hX.eventually_ge_atTop 2, hprop] with t ht hp
    have hlogX : Real.log (X t : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < X t by omega))).ne'
    have hpR : (1 : ℝ) < p t := by
      exact_mod_cast hp.2.2.2.1.one_lt
    have hlogp : Real.log (p t : ℝ) ≠ 0 := (Real.log_pos hpR).ne'
    change ((primeGap (m t) : ℝ) / Real.log (X t : ℝ)) /
      (Real.log (p t : ℝ) / Real.log (X t : ℝ)) = _
    field_simp
  have hlogIndex := Erdos5BoundsLogNorm.log_prime_over_log_index.comp hm
  have htarget : Tendsto (fun t => Erdos5.normalizedGap (m t)) atTop (𝓝 (β - α)) := by
    have h := hgapP.mul hlogIndex
    simp only [mul_one] at h
    apply h.congr'
    filter_upwards [hpnth, hprop] with t hnth hp
    have hpR : (1 : ℝ) < p t := by exact_mod_cast hp.2.2.2.1.one_lt
    have hlogp : Real.log (p t : ℝ) ≠ 0 := (Real.log_pos hpR).ne'
    change (primeGap (m t) : ℝ) / Real.log (p t : ℝ) *
      (Real.log (Nat.nth Nat.Prime (m t) : ℝ) / Real.log (m t : ℝ)) = _
    rw [hnth]
    dsimp [Erdos5.normalizedGap]
    field_simp
  exact htarget

/-- Uniformity over every qualifying dyadic base.  The choice of scale may
be arbitrary and is not assumed to range over all natural numbers. -/
theorem eventually_all_endpoints_close
    {X s₁ s₂ : ℕ → ℕ} {α β : ℝ}
    (hX : Tendsto X atTop atTop)
    (h₁ : Tendsto (fun t : ℕ => (s₁ t : ℝ) / Real.log (X t : ℝ)) atTop (𝓝 α))
    (h₂ : Tendsto (fun t : ℕ => (s₂ t : ℝ) / Real.log (X t : ℝ)) atTop (𝓝 β))
    (hsize : ∀ᶠ t : ℕ in atTop, s₁ t ≤ X t) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ n : ℕ,
      ConsecutiveEndpoints (X t) (s₁ t) (s₂ t) n →
      |Erdos5.normalizedGap (Nat.count Nat.Prime (n + s₁ t)) - (β - α)| < ε := by
  classical
  by_contra hnot
  have hfreq : ∃ᶠ t : ℕ in atTop, ∃ n : ℕ,
      ConsecutiveEndpoints (X t) (s₁ t) (s₂ t) n ∧
      ε ≤ |Erdos5.normalizedGap (Nat.count Nat.Prime (n + s₁ t)) - (β - α)| := by
    have hh := Filter.not_eventually.mp hnot
    apply hh.mono
    intro t ht
    push Not at ht
    exact ht
  obtain ⟨J, hJ, hJprop⟩ := Filter.extraction_of_frequently_atTop hfreq
  choose n hn hbad using hJprop
  have hJtop : Tendsto J atTop atTop := hJ.tendsto_atTop
  have hXJ : Tendsto (fun t => X (J t)) atTop atTop := hX.comp hJtop
  have h₁J : Tendsto (fun t : ℕ => (s₁ (J t) : ℝ) / Real.log (X (J t) : ℝ))
      atTop (𝓝 α) := h₁.comp hJtop
  have h₂J : Tendsto (fun t : ℕ => (s₂ (J t) : ℝ) / Real.log (X (J t) : ℝ))
      atTop (𝓝 β) := h₂.comp hJtop
  have hsizeJ : ∀ᶠ t : ℕ in atTop, s₁ (J t) ≤ X (J t) := hJtop.eventually hsize
  have hpropJ : ∀ᶠ t : ℕ in atTop,
      ConsecutiveEndpoints (X (J t)) (s₁ (J t)) (s₂ (J t)) (n t) :=
    Filter.Eventually.of_forall hn
  have hlim := tendsto_normalizedGap_of_endpoints hXJ h₁J h₂J hsizeJ hpropJ
  have hnear := hlim.eventually (Metric.ball_mem_nhds (β - α) hε)
  obtain ⟨t, ht⟩ := hnear.exists
  have ht' : |Erdos5.normalizedGap (Nat.count Nat.Prime (n t + s₁ (J t))) -
      (β - α)| < ε := by simpa only [Metric.mem_ball, Real.dist_eq] using ht
  exact (not_lt_of_ge (hbad t)) ht'

#print axioms tendsto_normalizedGap_of_endpoints
#print axioms eventually_all_endpoints_close

end Maynard.QuantitativeBridge
