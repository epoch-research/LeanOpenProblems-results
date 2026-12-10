import Submission.Proof713.Twins713.Matching
import Submission.Proof713.Twins713.Quotient

/-!
# Size and error estimates for the canonical twin matching

`QuotientSeqHypotheses` records the upstairs limits. The main estimate here is
`QuotientSeqHypotheses.fixed_ratio`: both classes in `twinMatching_fixed_split`
have size `o(n)`. Natural-number subtractions in the finite estimates are kept
truncated; in particular we do not need to assume `t ≤ D`.
-/

namespace Erdos713.Twins
open Filter Finset SimpleGraph
open scoped Classical Topology
noncomputable section

variable {n : ℕ → ℕ}

/-- The isolated-twin-edge involutions, with no choices at the sequence level. -/
abbrev seqMatching (G : (k : ℕ) → SimpleGraph (Fin (n k))) (t : ℕ → ℕ) (k : ℕ) :=
  twinMatching (G k) (t k)

/-- The canonical full-block quotient at each index. -/
abbrev seqQuotient (G : (k : ℕ) → SimpleGraph (Fin (n k))) (t : ℕ → ℕ) (k : ℕ) :=
  quotientGraph (G k) (seqMatching G t k)

/-- Number of nontrivial orbits, not counting fixed points. -/
abbrev seqQuotientOrder (G : (k : ℕ) → SimpleGraph (Fin (n k))) (t : ℕ → ℕ) (k : ℕ) : ℕ :=
  Fintype.card (Rep (seqMatching G t k))

/-- All normalizations are real. The cap is required only eventually. -/
structure QuotientSeqHypotheses (G : (k : ℕ) → SimpleGraph (Fin (n k)))
    [∀ k, DecidableRel (G k).Adj] (D t : ℕ → ℕ) : Prop where
  grows : Tendsto n atTop atTop
  flags_lim : Tendsto (fun k ↦ (#(flags (G k)) : ℝ) / ((n k : ℝ) * √(n k))) atTop (𝓝 (√2))
  excess_lim : Tendsto (fun k ↦ (excess (G k) 2 : ℝ) / (n k : ℝ)^2) atTop (𝓝 0)
  cap_lim : Tendsto (fun k ↦ (D k : ℝ) / √(n k)) atTop (𝓝 (√2))
  threshold_lim : Tendsto (fun k ↦ (t k : ℝ) / √(n k)) atTop (𝓝 (√2))
  degree_le : ∀ᶠ k in atTop, ∀ v, (G k).degree v ≤ D k
  goodPairs_lim : Tendsto (fun k ↦ (#(goodPairs (G k) (t k)) : ℝ) / (n k : ℝ)^2) atTop (𝓝 1)

/-- Positive-part subtraction commutes with normalization by a nonnegative scale. -/
private theorem cast_sub_div (a b : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ((a - b : ℕ) : ℝ) / s = max ((a : ℝ) / s - b / s) 0 := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h, sub_div, max_eq_left]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast h) hs)
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_div, max_eq_right]
    exact sub_nonpos.mpr (div_le_div_of_nonneg_right (by exact_mod_cast h) hs)

private theorem tendsto_tsub_ratio {a b : ℕ → ℕ} {x y : ℝ}
    (ha : Tendsto (fun k ↦ (a k : ℝ) / √(n k)) atTop (𝓝 x))
    (hb : Tendsto (fun k ↦ (b k : ℝ) / √(n k)) atTop (𝓝 y)) :
    Tendsto (fun k ↦ ((a k - b k : ℕ) : ℝ) / √(n k)) atTop (𝓝 (max (x-y) 0)) := by
  simpa only [cast_sub_div _ _ (Real.sqrt_nonneg _)] using (ha.sub hb).max (tendsto_const_nhds (x := 0))

/-- Remove a weight tending to a positive constant from a vanishing upper bound. -/
private theorem zero_of_weighted_le {a w u : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hw : Tendsto w atTop (𝓝 c)) (hu : Tendsto u atTop (𝓝 0))
    (ha : ∀ k, 0 ≤ a k) (hle : ∀ᶠ k in atTop, a k * w k ≤ u k) :
    Tendsto a atTop (𝓝 0) := by
  have hdiv : Tendsto (fun k ↦ u k / w k) atTop (𝓝 0) := by
    simpa only [Pi.div_def, zero_div] using hu.div hw hc.ne'
  apply (tendsto_const_nhds (x := (0 : ℝ))).squeeze' hdiv (.of_forall ha)
  filter_upwards [hw.eventually_const_lt hc, hle] with k hk h
  exact (le_div_iff₀ hk).mpr h

namespace QuotientSeqHypotheses
variable {G : (k : ℕ) → SimpleGraph (Fin (n k))} [∀ k, DecidableRel (G k).Adj]
variable {D t : ℕ → ℕ} (H : QuotientSeqHypotheses G D t)
include H

theorem grows_real : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp H.grows

theorem eventually_order_pos : ∀ᶠ k in atTop, 0 < (n k : ℝ) := H.grows_real.eventually_gt_atTop 0

/-- Error per row from the threshold being below the cap. -/
theorem threshold_gap : Tendsto (fun k ↦ ((D k - t k : ℕ) : ℝ) / √(n k)) atTop (𝓝 0) := by
  simpa only [sub_self, max_self] using tendsto_tsub_ratio H.cap_lim H.threshold_lim

private theorem isolated_ratio :
    Tendsto (fun k ↦ (#(isolatedCenters (G k) (t k)) : ℝ) / n k) atTop (𝓝 0) := by
  have hw : Tendsto (fun k ↦ (D k : ℝ)^2 / n k) atTop (𝓝 2) := by
    simpa only [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      using H.cap_lim.pow 2
  have hu : Tendsto (fun k ↦ (D k : ℝ)^2 / n k - 2 * ((#(goodPairs (G k) (t k)) : ℝ) / (n k : ℝ)^2))
      atTop (𝓝 0) := by simpa using hw.sub (H.goodPairs_lim.const_mul 2)
  apply zero_of_weighted_le (by norm_num) hw hu (fun k ↦ by positivity)
  filter_upwards [H.degree_le, H.eventually_order_pos] with k hd hn
  have h := isolatedCenters_bound (G k) (t k) (D k) hd
  rw [Fintype.card_fin] at h
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at h'
  calc
    _ = ((#(isolatedCenters (G k) (t k)) : ℝ) * (D k : ℝ)^2) / (n k : ℝ)^2 := by ring
    _ ≤ ((n k : ℝ) * (D k : ℝ)^2 - 2 * #(goodPairs (G k) (t k))) / (n k : ℝ)^2 :=
      div_le_div_of_nonneg_right (by linarith only [h']) (sq_nonneg _)
    _ = _ := by field_simp

private theorem nonisolated_ratio :
    Tendsto (fun k ↦ (#(nonisolatedFixed (G k) (t k)) : ℝ) / n k) atTop (𝓝 0) := by
  let r (k : ℕ) := 2 * t k - D k
  have h₂t : Tendsto (fun k ↦ ((2 * t k : ℕ) : ℝ) / √(n k)) atTop (𝓝 (2 * √2)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using H.threshold_lim.const_mul 2
  have hr : Tendsto (fun k ↦ (r k : ℝ) / √(n k)) atTop (𝓝 (√2)) := by
    simpa only [r, two_mul, add_sub_cancel_right, max_eq_left (Real.sqrt_nonneg _)]
      using tendsto_tsub_ratio h₂t H.cap_lim
  have hone : Tendsto (fun k ↦ ((1 : ℕ) : ℝ) / √(n k)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp H.grows_real).const_div_atTop _
  have hr' : Tendsto (fun k ↦ ((r k - 1 : ℕ) : ℝ) / √(n k)) atTop (𝓝 (√2)) := by
    simpa only [sub_zero, max_eq_left (Real.sqrt_nonneg _)] using tendsto_tsub_ratio hr hone
  have hw : Tendsto (fun k ↦ ((r k : ℝ) * ((r k - 1 : ℕ) : ℝ)) / n k) atTop (𝓝 2) := by
    simpa only [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using hr.mul hr'
  have hu : Tendsto (fun k ↦ 3 * ((excess (G k) 2 : ℝ) / (n k : ℝ)^2)) atTop (𝓝 0) := by
    simpa using H.excess_lim.const_mul 3
  apply zero_of_weighted_le (by norm_num) hw hu (fun k ↦ by positivity)
  filter_upwards [H.degree_le] with k hd
  have h : #(nonisolatedFixed (G k) (t k)) * r k * (r k - 1) ≤ 3 * excess (G k) 2 :=
    (nonisolatedFixed_bound (G k) (t k) (D k) hd).trans (heavyMass_le_excess_mul (G k) 2)
  calc
    _ = ((#(nonisolatedFixed (G k) (t k)) : ℝ) * r k * ((r k - 1 : ℕ) : ℝ)) / (n k : ℝ)^2 := by ring
    _ ≤ (3 * (excess (G k) 2 : ℝ)) / (n k : ℝ)^2 :=
      div_le_div_of_nonneg_right (by exact_mod_cast h) (sq_nonneg _)
    _ = _ := by ring

/-- The canonical involution fixes a vanishing fraction of the vertices. -/
theorem fixed_ratio :
    Tendsto (fun k ↦ (#(fixedPoints (seqMatching G t k)) : ℝ) / n k) atTop (𝓝 0) := by
  simpa only [seqMatching, twinMatching_fixed_split, Nat.cast_add, add_div, zero_add]
    using H.isolated_ratio.add H.nonisolated_ratio

/-- Twice the number of representatives, normalized by the original order. -/
theorem twice_order_ratio :
    Tendsto (fun k ↦ 2 * (seqQuotientOrder G t k : ℝ) / n k) atTop (𝓝 1) := by
  have h : Tendsto (fun k ↦ 1 - (#(fixedPoints (seqMatching G t k)) : ℝ) / n k) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub H.fixed_ratio
  apply h.congr'
  filter_upwards [H.eventually_order_pos] with k hn
  have he := card_eq_twice_card_rep_add_fixed (seqMatching G t k) (twinMatching_involutive _ _)
  rw [Fintype.card_fin] at he
  have he' : (n k : ℝ) = 2 * (seqQuotientOrder G t k : ℝ) + #(fixedPoints (seqMatching G t k)) := by
    exact_mod_cast he
  field_simp
  linarith only [he']

/-- The explicit finite quotient error, in units of the original `n √n`. -/
theorem flag_error_ratio : Tendsto (fun k ↦
    (2 * ((#(fixedPoints (seqMatching G t k)) : ℝ) * D k) + 3 * ((n k : ℝ) * ((D k - t k : ℕ) : ℝ))) /
      ((n k : ℝ) * √(n k))) atTop (𝓝 0) := by
  have h := ((H.fixed_ratio.mul H.cap_lim).const_mul 2).add (H.threshold_gap.const_mul 3)
  simp only [zero_mul, mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [H.eventually_order_pos] with k hn
  have hs := Real.sqrt_pos.mpr hn
  field_simp

end QuotientSeqHypotheses
end
end Erdos713.Twins
