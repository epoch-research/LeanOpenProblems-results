import Submission.OrbitAgeComponents

/-!
# Maxima, sharp component asymptotics, and forced switching

These results are independent of `Submission.Spec`. Copies are ordinary
(non-induced) graph embeddings.  The graph result treats an arbitrary pair of
finite graphs, with the necessary no-isolate hypothesis only on the graph that
is padded in the upper bound.  The analytic lemmas explain what can and cannot
be extracted from a sharp maximum.
-/

open SimpleGraph Filter Asymptotics Topology

namespace Decomposition713

universe u v

open scoped Classical in
/-- For a disjoint sum the sharp positive superlinear power is equivalent to
    that of the pointwise maximum of the two constituent extremal numbers.
    This does **not** say that either constituent has a sharp equivalent. -/
theorem disjoint_sum_power_iff_max {U : Type u} {W : Type v}
    [Fintype U] [Fintype W] (F : SimpleGraph U) (J : SimpleGraph W)
    (hneigh : ∀ a, ∃ b, J.Adj a b) {a c : ℝ} (ha : 1 < a) (hc : 0 < c) :
    IsEquivalent atTop (fun n : ℕ => (extremalNumber n (F ⊕g J) : ℝ))
        (fun n => c * (n : ℝ) ^ a) ↔
    IsEquivalent atTop
        (fun n : ℕ => ((max (extremalNumber n F) (extremalNumber n J) : ℕ) : ℝ))
        (fun n => c * (n : ℝ) ^ a) := by
  apply OrbitAgeComponents.power_iff_of_linear_gap
    (fun n => max (extremalNumber n F) (extremalNumber n J))
    (fun n => extremalNumber n (F ⊕g J)) (Fintype.card U) ?_ ha hc
  intro n
  exact ⟨OrbitAgeComponents.extremal_sum_lower F J n,
    OrbitAgeComponents.extremal_sum_upper_unshifted F J hneigh n⟩

/-- If a sequence lies below a convergent envelope but fails to converge to
    the same limit, it falls a fixed positive distance below the limit
    infinitely often.  No monotonicity or positivity is assumed. -/
theorem falls_below_of_not_tendsto (f m : ℕ → ℝ) (c : ℝ)
    (hm : Tendsto m atTop (𝓝 c)) (hfm : ∀ n, f n ≤ m n)
    (hf : ¬ Tendsto f atTop (𝓝 c)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ N, f n ≤ c - δ := by
  by_contra hbad
  push Not at hbad
  apply hf
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨N, hN⟩ := hbad (c - x) (by linarith)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' := hN n hn
    linarith
  · intro x hx
    have he := (tendsto_order.mp hm).2 x hx
    filter_upwards [he] with n hn
    exact lt_of_le_of_lt (hfm n) hn

/-- If `max f g` tends to `c` but `g` does not, then `f` must uniquely supply
    the limiting maximum along arbitrarily late indices: `g` is uniformly
    below `c` there, while `f` is arbitrarily close to `c`.

    For a finite collection, take `g` to be the maximum of all components
    except one; thus this is the analytic switching lemma for each component
    whose deletion destroys the sharp equivalent. -/
theorem indispensable_component_switches (f g : ℕ → ℝ) (c : ℝ)
    (hm : Tendsto (fun n => max (f n) (g n)) atTop (𝓝 c))
    (hg : ¬ Tendsto g atTop (𝓝 c)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (N : ℕ) (ε : ℝ), 0 < ε →
      ∃ n ≥ N, g n ≤ c - δ ∧ |f n - c| < ε := by
  obtain ⟨δ, hδ, hfreq⟩ :=
    falls_below_of_not_tendsto g (fun n => max (f n) (g n)) c hm
      (fun n => le_max_right _ _) hg
  refine ⟨δ, hδ, ?_⟩
  intro N ε hε
  let η : ℝ := min ε (δ / 2)
  have hη : 0 < η := lt_min hε (by linarith)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hm η hη
  obtain ⟨n, hn, hgsmall⟩ := hfreq (max N K)
  have hnN : N ≤ n := (le_max_left N K).trans hn
  have hnK : K ≤ n := (le_max_right N K).trans hn
  have hclose : |max (f n) (g n) - c| < η := by
    simpa [Real.dist_eq] using hK n hnK
  have hηδ : η ≤ δ / 2 := min_le_right _ _
  have hηε : η ≤ ε := min_le_left _ _
  have hmaxlower : c - η < max (f n) (g n) := by
    have := (abs_lt.mp hclose).1
    linarith
  have hlt : g n < max (f n) (g n) := by linarith
  have hmax : max (f n) (g n) = f n := by
    rcases le_total (f n) (g n) with hfg | hgf
    · rw [max_eq_right hfg] at hlt
      exact (lt_irrefl _ hlt).elim
    · exact max_eq_left hgf
  refine ⟨n, hnN, hgsmall, ?_⟩
  rw [hmax] at hclose
  exact lt_of_lt_of_le hclose hηε

/-- A strictly subthreshold second term cannot hide the sharp limit of the
    first term in a maximum.  The other term may oscillate arbitrarily. -/
theorem max_tendsto_left_of_eventual_gap (f g : ℕ → ℝ) (c δ : ℝ)
    (hδ : 0 < δ) (hm : Tendsto (fun n => max (f n) (g n)) atTop (𝓝 c))
    (hg : ∀ᶠ n in atTop, g n ≤ c - δ) : Tendsto f atTop (𝓝 c) := by
  have hmlo := (tendsto_order.mp hm).1 (c - δ / 2) (by linarith)
  have heq : ∀ᶠ n in atTop, max (f n) (g n) = f n := by
    filter_upwards [hg, hmlo] with n hg' hm'
    have hlt : g n < max (f n) (g n) := by linarith
    rcases le_total (f n) (g n) with hfg | hgf
    · rw [max_eq_right hfg] at hlt
      exact (lt_irrefl _ hlt).elim
    · exact max_eq_left hgf
  exact hm.congr' heq

/-- An extremal number normalized by a power; values at small `n` are
    irrelevant to the asymptotics. -/
noncomputable def normalizedExtremal {U : Type u} [Fintype U]
    (F : SimpleGraph U) (a : ℝ) (n : ℕ) : ℝ :=
  (extremalNumber n F : ℝ) / (n : ℝ) ^ a

open scoped Classical in
/-- A sharp superlinear law for a disjoint sum forces its component maximum,
    normalized by the same power, to converge to the same coefficient. -/
theorem disjoint_sum_normalized_max_tendsto {U : Type u} {W : Type v}
    [Fintype U] [Fintype W] (F : SimpleGraph U) (J : SimpleGraph W)
    (hneigh : ∀ a, ∃ b, J.Adj a b) {a c : ℝ} (ha : 1 < a) (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n (F ⊕g J) : ℝ))
      (fun n => c * (n : ℝ) ^ a)) :
    Tendsto (fun n => max (normalizedExtremal F a n) (normalizedExtremal J a n))
      atTop (𝓝 c) := by
  have hmax := (disjoint_sum_power_iff_max F J hneigh ha hc).mp heq
  have hden : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ a ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact ne_of_gt (mul_pos hc (Real.rpow_pos_of_pos hnpos a))
  have hratio := (isEquivalent_iff_tendsto_one hden).mp hmax
  have hmul : Tendsto (fun n : ℕ => c *
      (((max (extremalNumber n F) (extremalNumber n J) : ℕ) : ℝ) /
        (c * (n : ℝ) ^ a))) atTop (𝓝 c) := by
    simpa using hratio.const_mul c
  apply hmul.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpow : 0 < (n : ℝ) ^ a := Real.rpow_pos_of_pos hnpos a
  rw [normalizedExtremal, normalizedExtremal,
    max_div_div_right hpow.le, ← Nat.cast_max]
  field_simp

open scoped Classical in
/-- If deleting one component destroys the normalized sharp limit, the other
    component is forced to win by a fixed gap along arbitrarily large orders. -/
theorem disjoint_sum_component_switches {U : Type u} {W : Type v}
    [Fintype U] [Fintype W] (F : SimpleGraph U) (J : SimpleGraph W)
    (hneigh : ∀ a, ∃ b, J.Adj a b) {a c : ℝ} (ha : 1 < a) (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n (F ⊕g J) : ℝ))
      (fun n => c * (n : ℝ) ^ a))
    (hJ : ¬ Tendsto (normalizedExtremal J a) atTop (𝓝 c)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (N : ℕ) (ε : ℝ), 0 < ε →
      ∃ n ≥ N, normalizedExtremal J a n ≤ c - δ ∧
        |normalizedExtremal F a n - c| < ε := by
  exact indispensable_component_switches _ _ c
    (disjoint_sum_normalized_max_tendsto F J hneigh ha hc heq) hJ

end Decomposition713

#print axioms Decomposition713.disjoint_sum_power_iff_max
#print axioms Decomposition713.falls_below_of_not_tendsto
#print axioms Decomposition713.indispensable_component_switches
#print axioms Decomposition713.max_tendsto_left_of_eventual_gap
#print axioms Decomposition713.disjoint_sum_normalized_max_tendsto
#print axioms Decomposition713.disjoint_sum_component_switches
