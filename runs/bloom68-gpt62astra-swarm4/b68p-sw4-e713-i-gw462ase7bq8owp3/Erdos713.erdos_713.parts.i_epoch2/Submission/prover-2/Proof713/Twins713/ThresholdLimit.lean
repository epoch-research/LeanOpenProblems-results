import Submission.Proof713.Twins713.ThresholdCount

/-!
# Fixed-tolerance threshold estimates

The full codegree mass is bounded below by Cauchy--Schwarz on the degrees.
Together with the excess bound this forces almost every pair to be ordinary.
The degree cap is used separately: its normalized slack tends to zero, so the
wedge weight of the low vertices is negligible for each fixed tolerance.
-/

namespace Erdos713.Twins
open Filter Finset SimpleGraph Threshold
open scoped Classical Topology
noncomputable section

namespace Threshold

private theorem nonordinary_ratio_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < (n : ℝ)) :
    (#(nonordinary G) : ℝ) / (n : ℝ)^2 ≤
      2 + (#(flags G) : ℝ) / (n : ℝ)^2 + 2 * ((excess G 2 : ℝ) / (n : ℝ)^2) -
        ((#(flags G) : ℝ) / ((n : ℝ) * √n))^2 := by
  let Q := ∑ p : Fin n × Fin n, cg G p.1 p.2
  have hs := flags_sq_le G
  have hm := nonordinary_add_mass_le G
  rw [Fintype.card_fin] at hs hm
  have hs' : (#(flags G) : ℝ)^2 ≤ (n : ℝ) * Q := by exact_mod_cast hs
  have hm' : (#(nonordinary G) : ℝ) + Q ≤ 2 * (n : ℝ)^2 + #(flags G) + 2 * (excess G 2 : ℝ) := by
    exact_mod_cast hm
  have hlo : ((#(flags G) : ℝ) / ((n : ℝ) * √n))^2 ≤ (Q : ℝ) / (n : ℝ)^2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hn.le, ← div_div, div_le_div_iff₀ hn (sq_pos_of_pos hn),
      div_mul_cancel₀ _ (sq_pos_of_pos hn).ne']
    linarith only [hs']
  have hup := div_le_div_of_nonneg_right hm' (sq_nonneg (n : ℝ))
  simp only [add_div, mul_div_assoc, div_self (sq_pos_of_pos hn).ne', mul_one] at hup
  linarith only [hup, hlo]

/-- This bound needs no positivity assumption on the graph order. -/
theorem good_ratio_le_one {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ) :
    (#(goodPairs G t) : ℝ) / (n : ℝ)^2 ≤ 1 := by
  have h : #(goodPairs G t) ≤ n^2 := by simpa [sq] using (goodPairs G t).card_le_univ
  exact div_le_one_of_le₀ (by exact_mod_cast h) (sq_nonneg _)

end Threshold

variable {n : ℕ → ℕ}

/-- Sequence input for the threshold theorem. The cap need only hold eventually;
`loose_lim` is a pointwise-in-`δ` assumption, with no uniform rate required. -/
structure ThresholdHypotheses (G : (k : ℕ) → SimpleGraph (Fin (n k)))
    [∀ k, DecidableRel (G k).Adj] (D : ℕ → ℕ) : Prop where
  grows : Tendsto n atTop atTop
  flags_lim : Tendsto (fun k ↦ (#(flags (G k)) : ℝ) / ((n k : ℝ) * √(n k))) atTop (𝓝 (√2))
  excess_lim : Tendsto (fun k ↦ (excess (G k) 2 : ℝ) / (n k : ℝ)^2) atTop (𝓝 0)
  cap_lim : Tendsto (fun k ↦ (D k : ℝ) / √(n k)) atTop (𝓝 (√2))
  degree_le : ∀ᶠ k in atTop, ∀ x, (G k).degree x ≤ D k
  loose_lim : ∀ δ : ℝ, 0 < δ → Tendsto (fun k ↦ (looseCount (G k) δ : ℝ) / (n k : ℝ)^2) atTop (𝓝 0)

namespace ThresholdHypotheses
variable {G : (k : ℕ) → SimpleGraph (Fin (n k))} [∀ k, DecidableRel (G k).Adj]
variable {D : ℕ → ℕ} (H : ThresholdHypotheses G D)
include H

private theorem grows_real : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp H.grows

theorem eventually_order_pos : ∀ᶠ k in atTop, 0 < (n k : ℝ) := H.grows_real.eventually_gt_atTop 0

/-- Density of all nonordinary pairs, counting even the diagonal, tends to zero. -/
theorem nonordinary_lim :
    Tendsto (fun k ↦ (#(nonordinary (G k)) : ℝ) / (n k : ℝ)^2) atTop (𝓝 0) := by
  have hsmall : Tendsto (fun k ↦ (#(flags (G k)) : ℝ) / (n k : ℝ)^2) atTop (𝓝 0) := by
    apply (H.flags_lim.div_atTop (Real.tendsto_sqrt_atTop.comp H.grows_real)).congr'
    filter_upwards [H.eventually_order_pos] with k hn
    simp only [Function.comp_apply]
    rw [div_div, mul_assoc, Real.mul_self_sqrt hn.le, sq]
  apply squeeze_zero' (.of_forall fun _ ↦ by positivity)
    (H.eventually_order_pos.mono fun k hn ↦ Threshold.nonordinary_ratio_le (G k) hn)
  simpa only [add_zero, mul_zero, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sub_self] using
    (((hsmall.const_add 2).add (H.excess_lim.const_mul 2)).sub (H.flags_lim.pow 2))

/-- Fixed positive fractions of `√n` of unused capacity are rare among vertices. -/
theorem low_lim (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun k ↦ (#(low (G k) (D k) δ) : ℝ) / n k) atTop (𝓝 0) := by
  have hup : Tendsto (fun k ↦ ((D k : ℝ) / √(n k) -
      (#(flags (G k)) : ℝ) / ((n k : ℝ) * √(n k))) / δ) atTop (𝓝 0) := by
    simpa only [sub_self, zero_div] using (H.cap_lim.sub H.flags_lim).div_const δ
  apply (tendsto_const_nhds (x := (0 : ℝ))).squeeze' hup (.of_forall fun _ ↦ by positivity)
  filter_upwards [H.degree_le, H.eventually_order_pos] with k hd hn
  have h := low_gap (G k) (D k) δ hd
  rw [Fintype.card_fin] at h
  have hs := Real.sqrt_pos.mpr hn
  rw [le_div_iff₀ hδ]
  calc
    _ = ((#(low (G k) (D k) δ) : ℝ) * (δ * √(n k))) / ((n k : ℝ) * √(n k)) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by field_simp

/-- For each fixed tolerance the corresponding integral candidate retains
asymptotic density one of all ordered pairs. -/
theorem fixed_tolerance (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun k ↦ (#(goodPairs (G k) (candidate (n k) (D k) δ)) : ℝ) / (n k : ℝ)^2)
      atTop (𝓝 1) := by
  have hD₂ : Tendsto (fun k ↦ (D k : ℝ)^2 / n k) atTop (𝓝 2) := by
    simpa only [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      using H.cap_lim.pow 2
  have hweight : Tendsto (fun k ↦ (#(low (G k) (D k) δ) : ℝ) * (D k : ℝ)^2 / (n k : ℝ)^2)
      atTop (𝓝 0) := by
    simpa only [div_mul_div_comm, ← sq, zero_mul] using (H.low_lim δ hδ).mul hD₂
  have hl := (tendsto_const_nhds (x := (1 : ℝ))).sub ((H.nonordinary_lim.add (H.loose_lim δ hδ)).add hweight)
  simp only [add_zero, sub_zero] at hl
  apply hl.squeeze' tendsto_const_nhds _ (.of_forall fun k ↦ good_ratio_le_one (G k) _)
  filter_upwards [H.eventually_order_pos, H.degree_le] with k hn hd
  have h := cover (G k) (D k) δ hd
  rw [Fintype.card_fin] at h
  have hr := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at hr
  have hs := div_le_div_of_nonneg_right hr (sq_nonneg (n k : ℝ))
  simp only [add_div, div_self (sq_pos_of_pos hn).ne'] at hs
  linarith only [hs]

end ThresholdHypotheses
end
end Erdos713.Twins
