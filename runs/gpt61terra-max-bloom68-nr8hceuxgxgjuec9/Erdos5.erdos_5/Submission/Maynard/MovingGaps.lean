import Submission.GPY.MomentComponents

/-!
# Moving consecutive prime endpoints and the exact gap normalization

This is an unconditional bridge.  It says that, if two selected shifts have
limits `α` and `β` after division by `log X` and are consecutive-prime
endpoints at cofinally many dyadic scales, then `β-α` belongs to the exact
finite gap-limit set in `Submission.Spec`.  The base may vary arbitrarily
between `X` and `2X`; no uniform choice, primality distribution, or admitted
specification theorem is assumed.
-/

open Filter Real Finset Set
open scoped Topology

namespace Maynard.MovingGaps

/-- Two prime endpoints with no prime between them are consecutive in
Mathlib's zero-based enumeration. -/
theorem consecutive_gap_at_count {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hvoid : ∀ r : ℕ, p < r → r < q → ¬ r.Prime) :
    primeGap (Nat.count Nat.Prime p) = q - p := by
  let n := Nat.count Nat.Prime p
  have hn : Nat.nth Nat.Prime n = p := Nat.nth_count hp
  have hnextprime : (Nat.nth Nat.Prime (n + 1)).Prime := Nat.prime_nth_prime _
  have hnext : p < Nat.nth Nat.Prime (n + 1) := by
    rw [← hn]
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  have heq : Nat.nth Nat.Prime (n + 1) = q := by
    apply Nat.le_antisymm
    · by_contra h
      have hlt : q < Nat.nth Nat.Prime (n + 1) := by omega
      have hle := Nat.le_nth_of_lt_nth_succ hlt hq
      rw [hn] at hle
      omega
    · by_contra h
      have hlt : Nat.nth Nat.Prime (n + 1) < q := by omega
      exact hvoid _ hnext hlt hnextprime
  change Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n = q - p
  rw [hn, heq]

/-- A dyadic base does not change the asymptotic logarithmic scale. -/
theorem log_ratio_of_dyadic_bounds (X p : ℕ → ℕ)
    (hX : Tendsto X atTop atTop)
    (hbound : ∀ᶠ i : ℕ in atTop, X i ≤ p i ∧ p i ≤ 3 * X i) :
    Tendsto (fun i => Real.log (p i : ℝ) / Real.log (X i : ℝ)) atTop (𝓝 1) := by
  have hupper := GPY.MomentComponents.tendsto_log_three_ratio.comp hX
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · filter_upwards [hbound, hX.eventually_ge_atTop 2] with i hb h2
    have hx0 : (0 : ℝ) < X i := by exact_mod_cast (show 0 < X i by omega)
    have hlog : 0 < Real.log (X i : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < X i by omega))
    have hmono : Real.log (X i : ℝ) ≤ Real.log (p i : ℝ) :=
      Real.log_le_log hx0 (by exact_mod_cast hb.1)
    exact (le_div_iff₀ hlog).2 (by simpa using hmono)
  · filter_upwards [hbound, hX.eventually_ge_atTop 2] with i hb h2
    have hp0 : (0 : ℝ) < p i := by exact_mod_cast (show 0 < p i by omega)
    have hlog : 0 < Real.log (X i : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < X i by omega))
    apply div_le_div_of_nonneg_right _ hlog.le
    apply Real.log_le_log hp0
    have hp : (p i : ℝ) ≤ ((3 * X i : ℕ) : ℝ) := by exact_mod_cast hb.2
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hp

/-- The exact limit of moving consecutive endpoints.  The prime-count index
is merely cofinal; it need not be monotone because `MapClusterPt` allows a
subsequent extraction. -/
theorem cluster_of_moving_endpoints {s₁ s₂ : ℕ → ℕ} {α β : ℝ}
    (h₁ : Tendsto (fun X : ℕ => (s₁ X : ℝ) / Real.log (X : ℝ)) atTop (𝓝 α))
    (h₂ : Tendsto (fun X : ℕ => (s₂ X : ℝ) / Real.log (X : ℝ)) atTop (𝓝 β))
    (hsize : ∀ᶠ X : ℕ in atTop, s₁ X ≤ X)
    (hfreq : ∃ᶠ X : ℕ in atTop, ∃ n : ℕ,
      X ≤ n ∧ n ≤ 2 * X ∧ s₁ X < s₂ X ∧
      (n + s₁ X).Prime ∧ (n + s₂ X).Prime ∧
      ∀ r : ℕ, n + s₁ X < r → r < n + s₂ X → ¬ r.Prime) :
    β - α ∈ Erdos5.limitPointSet := by
  classical
  obtain ⟨X, hXmono, hXprop⟩ := Filter.extraction_of_frequently_atTop hfreq
  choose n hnlow hnhigh hshift hp hq hvoid using hXprop
  let p : ℕ → ℕ := fun i => n i + s₁ (X i)
  let q : ℕ → ℕ := fun i => n i + s₂ (X i)
  let m : ℕ → ℕ := fun i => Nat.count Nat.Prime (p i)
  have hX : Tendsto X atTop atTop := hXmono.tendsto_atTop
  have hpnth (i : ℕ) : Nat.nth Nat.Prime (m i) = p i := Nat.nth_count (hp i)
  have hgap (i : ℕ) : primeGap (m i) = s₂ (X i) - s₁ (X i) := by
    have h := consecutive_gap_at_count (hp i) (hq i)
      (show n i + s₁ (X i) < n i + s₂ (X i) by have := hshift i; omega) (hvoid i)
    change primeGap (m i) = q i - p i at h
    have he : q i - p i = s₂ (X i) - s₁ (X i) := by dsimp [p, q]; omega
    exact h.trans he
  have hm : Tendsto m atTop atTop := by
    apply tendsto_atTop.2
    intro M
    filter_upwards [hX.eventually_ge_atTop (Nat.nth Nat.Prime M)] with i hi
    change Nat.nth Nat.Prime M ≤ X i at hi
    have hle : Nat.nth Nat.Prime M ≤ p i := by
      have := hnlow i
      dsimp [p]
      omega
    exact (Nat.nth_le_nth (p := Nat.Prime) Nat.infinite_setOfPred_prime).1 (by
      rw [hpnth i]
      exact hle)
  have hpbound : ∀ᶠ i : ℕ in atTop, X i ≤ p i ∧ p i ≤ 3 * X i := by
    filter_upwards [hX.eventually hsize] with i hs
    dsimp [p]
    have := hnlow i
    have := hnhigh i
    constructor <;> omega
  have hlogs := log_ratio_of_dyadic_bounds X p hX hpbound
  have hdiff : Tendsto (fun i => (s₂ (X i) : ℝ) / Real.log (X i : ℝ) -
      (s₁ (X i) : ℝ) / Real.log (X i : ℝ)) atTop (𝓝 (β - α)) :=
    (h₂.sub h₁).comp hX
  have hgapX : Tendsto (fun i => (primeGap (m i) : ℝ) / Real.log (X i : ℝ))
      atTop (𝓝 (β - α)) := by
    apply hdiff.congr'
    filter_upwards [] with i
    rw [hgap i, Nat.cast_sub (hshift i).le, sub_div]
  have hgapP : Tendsto (fun i => (primeGap (m i) : ℝ) / Real.log (p i : ℝ))
      atTop (𝓝 (β - α)) := by
    have h := hgapX.div hlogs (by norm_num : (1 : ℝ) ≠ 0)
    simp only [div_one] at h
    apply h.congr'
    filter_upwards [hX.eventually_ge_atTop 2] with i hi
    have hlogX : Real.log (X i : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < X i by omega))).ne'
    have hpR : (1 : ℝ) < p i := by exact_mod_cast (hp i).one_lt
    have hlogp : Real.log (p i : ℝ) ≠ 0 := (Real.log_pos hpR).ne'
    change ((primeGap (m i) : ℝ) / Real.log (X i : ℝ)) /
      (Real.log (p i : ℝ) / Real.log (X i : ℝ)) = _
    field_simp
  have hlogIndex := Erdos5BoundsLogNorm.log_prime_over_log_index.comp hm
  have htarget : Tendsto (fun i => Erdos5.normalizedGap (m i))
      atTop (𝓝 (β - α)) := by
    have h := hgapP.mul hlogIndex
    simp only [mul_one] at h
    apply h.congr'
    filter_upwards [] with i
    have hpR : (1 : ℝ) < p i := by exact_mod_cast (hp i).one_lt
    have hlogp : Real.log (p i : ℝ) ≠ 0 := (Real.log_pos hpR).ne'
    change (primeGap (m i) : ℝ) / Real.log (p i : ℝ) *
      (Real.log (Nat.nth Nat.Prime (m i) : ℝ) / Real.log (m i : ℝ)) = _
    rw [hpnth i]
    dsimp [Erdos5.normalizedGap]
    field_simp
  change MapClusterPt (β - α) atTop Erdos5.normalizedGap
  apply MapClusterPt.of_comp hm
  simpa only [Function.comp_def] using htarget.mapClusterPt

#print axioms consecutive_gap_at_count
#print axioms log_ratio_of_dyadic_bounds
#print axioms cluster_of_moving_endpoints

end Maynard.MovingGaps
