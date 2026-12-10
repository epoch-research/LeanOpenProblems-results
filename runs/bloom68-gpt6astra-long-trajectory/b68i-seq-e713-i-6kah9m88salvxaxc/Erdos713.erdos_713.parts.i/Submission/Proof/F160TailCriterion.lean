import Submission.Proof.F160TailOffOrder
import Submission.Proof.F160TailExactPeaks
import Submission.Proof.F160Upper
import Submission.Proof.F160Facts

/-! Conditional intermediate endpoint only. The shared NearCriticalModels
premise remains explicit and is not proved here. The universal assertion below
is independently stated verbatim in mathematical content, not imported from an
original problem module or obtained from an unfinished theorem value. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
noncomputable section
namespace F160.Tail
open SimpleGraph Filter Asymptotics BoundaryCriterionAnalytic
open scoped Classical Topology

/-- The actual full116 all-order upper and actual F160-free binary peaks force
any positive pure-power equivalent (arbitrary real exponent) to have exponent
3/2 and coefficient at least sqrt(3)/2. No model hypothesis is used here. -/
theorem power_parameters {α c : ℝ} (hc : 0 < c)
    (hequiv : Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n F160.graph : ℝ))
      (fun n : ℕ => c * (n : ℝ)^α)) :
    α = 3/2 ∧ Real.sqrt 3 / 2 ≤ c ∧ c ≤ 116 := by
  have hs : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hlower := extremal_peak_lower_eventually
    (show Real.sqrt 3 / 4 < Real.sqrt 3 / 2 by linarith)
  have hupper : ∀ᶠ n : ℕ in atTop,
      (extremalNumber n F160.graph : ℝ) ≤ 116 * (n : ℝ)^(3/2 : ℝ) :=
    Filter.Eventually.of_forall F160.Upper.extremalNumber_le_116
  obtain ⟨hα, _, hC⟩ := parameters_of_isEquivalent_of_subseq_bounds
    (show 0 < Real.sqrt 3 / 4 by positivity) peakOrder_tendsto
    (tendsto_id : Tendsto (fun n : ℕ => n) atTop atTop) hlower hupper hc hequiv
  have hlim := tendsto_div_nat_rpow_of_isEquivalent hequiv
  rw [hα] at hlim
  have hpk : ∀ᶠ k : ℕ in atTop, peakLowerRatio k ≤
      (extremalNumber (peakOrder k) F160.graph : ℝ) /
        (peakOrder k : ℝ)^(3/2 : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    exact peakLowerRatio_le_extremal k hk
  exact ⟨hα, le_of_tendsto_of_tendsto peakLowerRatio_tendsto
    (hlim.comp peakOrder_tendsto) hpk, hC⟩

/-- A cofinal off-order upper controls the coefficient of an equivalent
three-halves power. This uses actual orders, not an assumed density limit. -/
theorem coefficient_le_off_order {c C : ℝ}
    (hequiv : Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n F160.graph : ℝ))
      (fun n : ℕ => c * (n : ℝ)^(3/2 : ℝ)))
    (hupper : ∀ᶠ j : ℕ in atTop,
      (extremalNumber (offOrder j) F160.graph : ℝ) ≤
        C * (offOrder j : ℝ)^(3/2 : ℝ)) : c ≤ C := by
  apply le_of_tendsto ((tendsto_div_nat_rpow_of_isEquivalent hequiv).comp offOrder_tendsto)
  filter_upwards [hupper] with j hj
  exact (div_le_iff₀ (Real.rpow_pos_of_pos
    (Nat.cast_pos.mpr (offOrder_pos j)) _)).mpr hj

/-- The explicit model hypothesis excludes every real exponent with positive
coefficient; in particular it excludes the [1,2) range in the assertion below. -/
theorem no_positive_power (hmodels : F160Bridge.NearCriticalModels) :
    ¬ ∃ α c : ℝ, 0 < c ∧ Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n F160.graph : ℝ))
      (fun n : ℕ => c * (n : ℝ)^α) := by
  rintro ⟨α, c, hc, hequiv⟩
  obtain ⟨hα, hpeak, _⟩ := power_parameters hc hequiv
  obtain ⟨δ, hδ, hgap⟩ := off_order_strict_gap hmodels
  rw [hα] at hequiv
  have hoff := coefficient_le_off_order hequiv (hgap.mono (fun _ h => h.le))
  linarith

/-- EXACT independently restated negation, CONDITIONAL on the shared explicit
NearCriticalModels proposition. No claim is made here that the premise holds. -/
theorem not_all_bipartite_positive_power (hmodels : F160Bridge.NearCriticalModels) :
    ¬ (∀ (q : ℕ) (G : SimpleGraph (Fin q)),
      G.IsBipartite → 2 ≤ G.edgeFinset.card →
        ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
          Asymptotics.IsEquivalent Filter.atTop
            (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
            (fun n : ℕ => c * (n : ℝ)^α)) := by
  intro hAll
  have htwo : 2 ≤ Nat.card F160.graph.edgeSet := by
    simpa only [edgeFinset_card, ← Nat.card_eq_fintype_card] using
      F160.source_two_le_edgecard
  obtain ⟨α, c, _, hc, hequiv⟩ := hAll 160 F160.graph F160.source_bipartite
    (by simpa only [edgeFinset_card, ← Nat.card_eq_fintype_card] using htwo)
  exact no_positive_power hmodels ⟨α, c, hc, hequiv⟩

end F160.Tail
