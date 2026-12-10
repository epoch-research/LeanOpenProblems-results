import Submission.NonFano.Peaks

/-! # The one-sided valley criterion

The peaks alone imply a cofinal one-sided lower bound at the scale n^{3/2}
under any power-law fit.  Thus the analytic contradiction does not require a
prior matching upper bound, nor a separate proof that the exponent is 3/2.
-/

namespace NonFano.AffinePeakAnalysis
open Filter Asymptotics Topology FinalAnalysis

lemma peakMinorant_tendsto :
    Tendsto (fun j : ℕ => 3 / 2 - (3 / 2) / (2 : ℝ)^j) atTop (𝓝 (3 / 2)) := by
  have h : Tendsto (fun j : ℕ => (3 / 2) / (2 : ℝ)^j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  simpa only [sub_zero] using h.const_sub (3 / 2)

/-- The lower bounds on the peaks cannot be followed by smaller values on any
other cofinal sequence if the extremal function admits a positive power fit. -/
theorem eventually_lower_of_peak_of_equiv {f : ℕ → ℕ} (hl : AffinePeakLower f)
    {α c : ℝ} (hc : 0 < c)
    (heq : (fun n => (f n : ℝ)) ~[atTop] (fun n => c * (n : ℝ) ^ α)) :
    ∀ a : ℝ, a < 3 / 2 → ∀ᶠ n in atTop, a < powerRatio f (3 / 2) n := by
  have hfit := (isEquivalent_power_iff hc.ne').1 heq
  have hl' : ∀ᶠ j in atTop, 3 / 2 - (3 / 2) / (2 : ℝ)^j ≤
      powerRatio f (3 / 2) (affinePeakOrder j) :=
    (eventually_ge_atTop (1 : ℕ)).mono fun j hj => powerRatio_affinePeak_lower (hl j hj)
  rcases lt_trichotomy α (3/2) with h | rfl | h
  · have hzero := (tendsto_div_rpow_zero_of_lt tendsto_natCast_atTop_atTop h hfit).comp
      tendsto_affinePeakOrder
    have hfalse := le_of_tendsto_of_tendsto peakMinorant_tendsto hzero hl'
    norm_num at hfalse
  · have hge : 3/2 ≤ c := le_of_tendsto_of_tendsto peakMinorant_tendsto
        (hfit.comp tendsto_affinePeakOrder) hl'
    exact fun a ha => hfit.eventually (lt_mem_nhds (ha.trans_le hge))
  · have hpow := (tendsto_rpow_atTop (sub_pos.mpr h)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
    have htop : Tendsto (powerRatio f (3 / 2)) atTop atTop := by
      apply (hfit.pos_mul_atTop hc hpow).congr'
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
      change ((f n : ℝ) / (n : ℝ) ^ α) * (n : ℝ) ^ (α - 3 / 2) =
        (f n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)
      rw [Real.rpow_sub hn', div_mul_div_comm, mul_comm ((n : ℝ)^α),
          mul_div_mul_right _ _ (Real.rpow_pos_of_pos hn' _).ne']
    exact fun a _ => htop.eventually_gt_atTop a

/-- Pointwise lower bound in the doubled-edge normalization used by the valley
sampling theorem. -/
theorem valleyLower_of_peak_of_equiv {f : ℕ → ℕ} (hl : AffinePeakLower f)
    {α c : ℝ} (hc : 0 < c)
    (heq : (fun n => (f n : ℝ)) ~[atTop] (fun n => c * (n : ℝ) ^ α)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop,
      (3 - ε) * ((18 * 4 ^ j : ℕ) * Real.sqrt (18 * 4 ^ j : ℕ)) ≤
        2 * (f (18 * 4 ^ j) : ℝ) := by
  intro ε hε
  have hv : Tendsto (fun j : ℕ => 18 * 4 ^ j) atTop atTop :=
    tendsto_valleyOrder (k := 9) (by decide)
  filter_upwards [hv.eventually (eventually_lower_of_peak_of_equiv hl hc heq
    ((3 - ε)/2) (by linarith))] with j hj
  let n := 18 * 4 ^ j
  have hn : 0 < n := by dsimp [n]; positivity
  change (3 - ε) * ((n : ℝ) * Real.sqrt n) ≤ 2 * (f n : ℝ)
  change (3 - ε)/2 < (f n : ℝ) / (n : ℝ)^(3/2 : ℝ) at hj
  have h := (lt_div_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)).mp hj
  rw [rpow_three_halves_eq_mul_sqrt] at h
  linarith only [h]

theorem no_equiv_of_not_valleyLower {f : ℕ → ℕ} (hp : AffinePeakLower f)
    (hno : ¬(∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop,
      (3 - ε) * ((18 * 4 ^ j : ℕ) * Real.sqrt (18 * 4 ^ j : ℕ)) ≤
        2 * (f (18 * 4 ^ j) : ℝ))) :
    ¬∃ α c : ℝ, 0 < c ∧ (fun n => (f n : ℝ)) ~[atTop] (fun n => c*(n : ℝ)^α) := by
  rintro ⟨α,c,hc,heq⟩
  exact hno (valleyLower_of_peak_of_equiv hp hc heq)

end NonFano.AffinePeakAnalysis

namespace NonFano.Gadget
open Filter SimpleGraph

open scoped Classical in
theorem refute_of_not_valleyLower (hno : ¬(∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop,
      (3 - ε) * ((18 * 4 ^ j : ℕ) * Real.sqrt (18 * 4 ^ j : ℕ)) ≤
        2 * (extremalNumber (18 * 4 ^ j) graph : ℝ))) :
     ¬∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
       ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
         Asymptotics.IsEquivalent atTop
           (fun n : ℕ => (extremalNumber n G : ℝ)) (fun n : ℕ => c * (n : ℝ)^α) :=
  no_universal_of_counterexample graph graph_isBipartite two_le_card_edges
    (AffinePeakAnalysis.no_equiv_of_not_valleyLower (f := fun n => extremalNumber n graph)
      nine_clone_peaks hno)

end NonFano.Gadget
