/-
Copyright 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FormalConjecturesUtil

/-!
# Positivity and asymptotic reductions for minimal distinct distances

These lemmas establish positivity and equivalent formulations of a proposed power-law
asymptotic. They do not establish any particular asymptotic for minimal distinct distances.
All equalities and bounds on sequences are eventual, so the indices `0` and `1` cause no
logarithm-domain problems. The Euclidean corollaries use the exponent `2 / d`.
-/

open Filter Asymptotics
open scoped Topology

namespace AsymptoticReduction

/-- A finite set with at least two points determines at least one distance. -/
theorem distinctDistances_pos_of_two_le_card {X : Type*} [MetricSpace X]
    (s : Finset X) (hs : 2 ≤ s.card) : 0 < distinctDistances s := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
  apply Finset.card_pos.mpr
  exact ⟨dist x y, Finset.mem_image.mpr
    ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩⟩

/-- In an infinite metric space, the defining infimum is attained and is positive for `n ≥ 2`. -/
theorem minimalDistinctDistances_pos (X : Type*) [MetricSpace X] [Infinite X]
    {n : ℕ} (hn : 2 ≤ n) : 0 < minimalDistinctDistances X n := by
  have hne : {m : ℕ | ∃ s : Finset X,
      s.card = n ∧ distinctDistances s = m}.Nonempty := by
    obtain ⟨s, hs⟩ := Finset.exists_card_eq (α := X) n
    exact ⟨distinctDistances s, s, hs, rfl⟩
  obtain ⟨s, hs, hds⟩ : ∃ s : Finset X,
      s.card = n ∧ distinctDistances s = minimalDistinctDistances X n := Nat.sInf_mem hne
  rw [← hds]
  exact distinctDistances_pos_of_two_le_card s (by simpa only [hs] using hn)

/-- Real-valued minimal distinct distances are eventually positive. -/
theorem minimalDistinctDistances_eventually_pos (X : Type*) [MetricSpace X] [Infinite X] :
    ∀ᶠ n : ℕ in atTop, (0 : ℝ) < (minimalDistinctDistances X n : ℝ) := by
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  exact Nat.cast_pos.mpr (minimalDistinctDistances_pos X hn)

private theorem eventually_one_lt_natCast :
    ∀ᶠ n : ℕ in atTop, (1 : ℝ) < (n : ℝ) := by
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  exact_mod_cast (show 1 < n by omega)

/-- For an eventually positive sequence, an eventual representation as `n ^ (a - o(n))`
with `o(n) = o(1)` is equivalent to convergence of its logarithmic exponent to `a`. -/
theorem exists_isLittleO_rpow_iff_tendsto_log {f : ℕ → ℝ} {a : ℝ}
    (hf : ∀ᶠ n : ℕ in atTop, 0 < f n) :
    (∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop, f n = (n : ℝ) ^ (a - o n)) ↔
    Tendsto (fun n : ℕ => Real.log (f n) / Real.log (n : ℝ)) atTop (𝓝 a) := by
  constructor
  · rintro ⟨o, ho, hfo⟩
    have ht : Tendsto (fun n => a - o n) atTop (𝓝 a) := by
      simpa using tendsto_const_nhds.sub ((isLittleO_one_iff ℝ).mp ho)
    apply ht.congr'
    filter_upwards [hfo, eventually_one_lt_natCast] with n hn hn₁
    rw [hn, Real.log_rpow (zero_lt_one.trans hn₁),
      mul_div_cancel_right₀ _ (Real.log_pos hn₁).ne']
  · intro ht
    refine ⟨fun n => a - Real.log (f n) / Real.log (n : ℝ),
      (isLittleO_one_iff ℝ).mpr ?_, ?_⟩
    · simpa only [sub_self] using (tendsto_const_nhds (x := a)).sub ht
    · filter_upwards [hf, eventually_one_lt_natCast] with n hfn hn₁
      rw [sub_sub_cancel]
      exact (Real.rpow_logb (zero_lt_one.trans hn₁) hn₁.ne' hfn).symm

/-- Convergence of the logarithmic exponent is exactly the eventual two-sided power bound
for every positive error in the exponent. -/
theorem tendsto_log_iff_power_bounds {f : ℕ → ℝ} {a : ℝ}
    (hf : ∀ᶠ n : ℕ in atTop, 0 < f n) :
    Tendsto (fun n : ℕ => Real.log (f n) / Real.log (n : ℝ)) atTop (𝓝 a) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (a - ε) ≤ f n ∧ f n ≤ (n : ℝ) ^ (a + ε) := by
  constructor
  · intro ht ε hε
    have hl := (tendsto_order.mp ht).1 (a - ε) (sub_lt_self a hε)
    have hu := (tendsto_order.mp ht).2 (a + ε) (lt_add_of_pos_right a hε)
    filter_upwards [hf, eventually_one_lt_natCast, hl, hu] with n hfn hn₁ hln hun
    exact ⟨(Real.le_logb_iff_rpow_le hn₁ hfn).mp hln.le,
      (Real.logb_le_iff_le_rpow hn₁ hfn).mp hun.le⟩
  · intro hb
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hf, eventually_one_lt_natCast, hb (ε / 2) (half_pos hε)]
      with n hfn hn₁ hbn
    have hl : a - ε / 2 ≤ Real.log (f n) / Real.log (n : ℝ) :=
      (Real.le_logb_iff_rpow_le hn₁ hfn).mpr hbn.1
    have hu : Real.log (f n) / Real.log (n : ℝ) ≤ a + ε / 2 :=
      (Real.logb_le_iff_le_rpow hn₁ hfn).mpr hbn.2
    rw [Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- The power bounds themselves imply eventual positivity; it need not be assumed separately
when using the bounds as a sufficient condition. -/
theorem eventually_pos_of_power_bounds {f : ℕ → ℝ} {a : ℝ}
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (a - ε) ≤ f n ∧ f n ≤ (n : ℝ) ^ (a + ε)) :
    ∀ᶠ n : ℕ in atTop, 0 < f n := by
  filter_upwards [eventually_one_lt_natCast, hb 1 zero_lt_one] with n hn₁ hbn
  exact (Real.rpow_pos_of_pos (zero_lt_one.trans hn₁) (a - 1)).trans_le hbn.1

/-- The little-o representation and the two-sided power bounds are equivalent even without
an explicit positivity hypothesis: either condition implies eventual positivity. -/
theorem exists_isLittleO_rpow_iff_power_bounds {f : ℕ → ℝ} {a : ℝ} :
    (∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop, f n = (n : ℝ) ^ (a - o n)) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (a - ε) ≤ f n ∧ f n ≤ (n : ℝ) ^ (a + ε) := by
  constructor
  · intro h
    have hf : ∀ᶠ n : ℕ in atTop, 0 < f n := by
      obtain ⟨o, _, hfo⟩ := h
      filter_upwards [hfo, eventually_one_lt_natCast] with n hn hn₁
      rw [hn]
      exact Real.rpow_pos_of_pos (zero_lt_one.trans hn₁) _
    exact (tendsto_log_iff_power_bounds hf).mp
      ((exists_isLittleO_rpow_iff_tendsto_log hf).mp h)
  · intro hb
    have hf := eventually_pos_of_power_bounds hb
    exact (exists_isLittleO_rpow_iff_tendsto_log hf).mpr
      ((tendsto_log_iff_power_bounds hf).mpr hb)

/-- Logarithmic reduction for minimal distinct distances in any infinite metric space. -/
theorem minimalDistinctDistances_asymptotic_iff_log
    (X : Type*) [MetricSpace X] [Infinite X] (a : ℝ) :
    (∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop, (minimalDistinctDistances X n : ℝ) = (n : ℝ) ^ (a - o n)) ↔
    Tendsto (fun n : ℕ => Real.log (minimalDistinctDistances X n : ℝ) /
      Real.log (n : ℝ)) atTop (𝓝 a) :=
  exists_isLittleO_rpow_iff_tendsto_log (minimalDistinctDistances_eventually_pos X)

/-- Positivity for Euclidean minimal distinct distances in dimensions at least three. -/
theorem euclidean_minimalDistinctDistances_pos {d n : ℕ} (hd : 3 ≤ d) (hn : 2 ≤ n) :
    0 < minimalDistinctDistances (EuclideanSpace ℝ (Fin d)) n := by
  let : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  exact minimalDistinctDistances_pos (EuclideanSpace ℝ (Fin d)) hn

/-- Eventual real-valued positivity in the Euclidean specialization. -/
theorem euclidean_minimalDistinctDistances_eventually_pos {d : ℕ} (hd : 3 ≤ d) :
    ∀ᶠ n : ℕ in atTop,
      (0 : ℝ) < (minimalDistinctDistances (EuclideanSpace ℝ (Fin d)) n : ℝ) := by
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  exact Nat.cast_pos.mpr (euclidean_minimalDistinctDistances_pos hd hn)

/-- At exponent `2 / d`, the Euclidean little-o statement is equivalent to a logarithmic
limit. Neither side of this equivalence is asserted here. -/
theorem euclidean_minimalDistinctDistances_asymptotic_iff_log {d : ℕ} (hd : 3 ≤ d) :
    (∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop, (minimalDistinctDistances (EuclideanSpace ℝ (Fin d)) n : ℝ) =
        (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - o n)) ↔
    Tendsto (fun n : ℕ => Real.log
      (minimalDistinctDistances (EuclideanSpace ℝ (Fin d)) n : ℝ) /
        Real.log (n : ℝ)) atTop (𝓝 ((2 : ℝ) / (d : ℝ))) :=
  exists_isLittleO_rpow_iff_tendsto_log (euclidean_minimalDistinctDistances_eventually_pos hd)

/-- The Euclidean logarithmic limit is exactly the family of eventual power bounds. -/
theorem euclidean_minimalDistinctDistances_log_iff_power_bounds {d : ℕ} (hd : 3 ≤ d) :
    Tendsto (fun n : ℕ => Real.log
      (minimalDistinctDistances (EuclideanSpace ℝ (Fin d)) n : ℝ) /
        Real.log (n : ℝ)) atTop (𝓝 ((2 : ℝ) / (d : ℝ))) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - ε) ≤
          (minimalDistinctDistances (EuclideanSpace ℝ (Fin d)) n : ℝ) ∧
      (minimalDistinctDistances (EuclideanSpace ℝ (Fin d)) n : ℝ) ≤
          (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) + ε) :=
  tendsto_log_iff_power_bounds (euclidean_minimalDistinctDistances_eventually_pos hd)

/-- Exact power-bound criterion for the Euclidean little-o statement. -/
theorem euclidean_minimalDistinctDistances_asymptotic_iff_power_bounds
    {d : ℕ} (hd : 3 ≤ d) :
    (∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop, (minimalDistinctDistances (EuclideanSpace ℝ (Fin d)) n : ℝ) =
        (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - o n)) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - ε) ≤
          (minimalDistinctDistances (EuclideanSpace ℝ (Fin d)) n : ℝ) ∧
      (minimalDistinctDistances (EuclideanSpace ℝ (Fin d)) n : ℝ) ≤
          (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) + ε) :=
  (euclidean_minimalDistinctDistances_asymptotic_iff_log hd).trans
    (euclidean_minimalDistinctDistances_log_iff_power_bounds hd)

end AsymptoticReduction
