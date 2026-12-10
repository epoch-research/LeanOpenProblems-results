import Submission.Research.FamilyProfile

/-!
# Conditional obstruction to a pure power for the two-pattern family

The normalized profile at square sizes tends to one along the dyadic orders.
Consequently any positive pure power asymptotic would have to have exponent
`3/2` and leading coefficient `1`, making the normalized profile converge to one
along *all* orders. A fixed deficit on the lacunary sequence contradicts this.
The deficit itself is a hypothesis here; no statement about a single forbidden
graph is made.
-/

namespace Erdos713.FamilyProfile

open Filter Asymptotics
open scoped Topology

/-- Normalize the extremal incidence count on two parts of size `q²` by `q³`. -/
noncomputable def squareProfile (q : ℕ) : ℝ := (z (q ^ 2) : ℝ) / (q : ℝ) ^ 3

theorem squareProfile_le {q : ℕ} (hq : 0 < q) : squareProfile q ≤ 1 + 1 / (q : ℝ) := by
  have hpos : (0 : ℝ) < q := by exact_mod_cast hq
  calc
    squareProfile q ≤ ((q : ℝ) ^ 3 + (q : ℝ) ^ 2) / (q : ℝ) ^ 3 :=
      div_le_div_of_nonneg_right (by exact_mod_cast z_square_upper q) (by positivity)
    _ = _ := by field_simp

/-- The dyadic lower and square upper bounds squeeze the normalized profile. -/
theorem tendsto_squareProfile_dyadic :
    Tendsto (fun k : ℕ ↦ squareProfile (2 ^ k)) atTop (𝓝 1) := by
  have hd : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hu : Tendsto (fun k : ℕ ↦ 1 + 1 / (2 : ℝ) ^ k) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add (hd.const_div_atTop 1)
  apply tendsto_const_nhds.squeeze' hu
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    change 1 ≤ (z ((2 ^ k) ^ 2) : ℝ) / ((2 ^ k : ℕ) : ℝ) ^ 3
    rw [le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast z_dyadic_lower k hk
  · exact .of_forall fun k ↦ by simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (squareProfile_le (q := 2 ^ k) (by positivity))

/-- Restrict a candidate power asymptotic to square sizes and normalize. -/
theorem squareProfile_equiv_of_power {a c : ℝ}
    (h : (fun n : ℕ ↦ (z n : ℝ)) ~[atTop] (fun n ↦ c * (n : ℝ) ^ a)) :
    squareProfile ~[atTop] (fun q : ℕ ↦ c * (q : ℝ) ^ (2 * a - 3)) := by
  have hs := h.comp_tendsto (tendsto_pow_atTop (α := ℕ) (by decide : 2 ≠ 0))
  have hd := hs.div (IsEquivalent.refl (u := fun q : ℕ ↦ (q : ℝ) ^ 3))
  apply hd.congr_right
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with q hq
  change c * ((q ^ 2 : ℕ) : ℝ) ^ a / (q : ℝ) ^ 3 = _
  rw [Nat.cast_pow, Real.rpow_sub (by exact_mod_cast hq), Real.rpow_mul (Nat.cast_nonneg q)]
  simp only [Real.rpow_ofNat]
  ring

/-- A single nonzero constant limit on the dyadic sequence already fixes both power parameters. -/
theorem power_parameters {a c : ℝ} (hc : 0 < c)
    (h : (fun n : ℕ ↦ (z n : ℝ)) ~[atTop] (fun n ↦ c * (n : ℝ) ^ a)) :
    a = 3 / 2 ∧ c = 1 := by
  have hd : Tendsto (fun k : ℕ ↦ (2 : ℕ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hdr : Tendsto (fun k : ℕ ↦ ((2 ^ k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hd
  have hlim : Tendsto (fun k : ℕ ↦ c * ((2 ^ k : ℕ) : ℝ) ^ (2 * a - 3)) atTop (𝓝 1) :=
    ((squareProfile_equiv_of_power h).comp_tendsto hd).tendsto_nhds tendsto_squareProfile_dyadic
  have hexp : 2 * a - 3 = 0 := by
    rcases lt_trichotomy (2 * a - 3) 0 with hn | hz | hp
    · have hzero := ((tendsto_rpow_neg_atTop (neg_pos.mpr hn)).comp hdr).const_mul c
      simp only [Function.comp_apply, neg_neg, mul_zero] at hzero
      exact False.elim (one_ne_zero (tendsto_nhds_unique hlim hzero))
    · exact hz
    · exact False.elim (not_tendsto_nhds_of_tendsto_atTop
        (Tendsto.const_mul_atTop hc ((tendsto_rpow_atTop hp).comp hdr)) 1 hlim)
  have hc' : Tendsto (fun _ : ℕ ↦ c) atTop (𝓝 1) := by
    simpa only [hexp, Real.rpow_zero, mul_one] using hlim
  exact ⟨by linarith only [hexp], tendsto_nhds_unique tendsto_const_nhds hc'⟩

theorem tendsto_squareProfile_of_power {a c : ℝ} (hc : 0 < c)
    (h : (fun n : ℕ ↦ (z n : ℝ)) ~[atTop] (fun n ↦ c * (n : ℝ) ^ a)) :
    Tendsto squareProfile atTop (𝓝 1) := by
  obtain ⟨ha, hc'⟩ := power_parameters hc h
  apply (squareProfile_equiv_of_power h).symm.tendsto_nhds
  have hz : 2 * a - 3 = 0 := by rw [ha]; norm_num
  simpa only [hz, hc', Real.rpow_zero, mul_one] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1))

/-- An eventual strict loss along any diverging subsequence, *uniformly bounded
away* from one, precludes every positive pure power. -/
theorem not_exists_power_of_subsequence {Q : ℕ → ℕ} (hQ : Tendsto Q atTop atTop)
    {b : ℝ} (hb : b < 1) (hgap : ∀ᶠ k in atTop, squareProfile (Q k) ≤ b) :
    ¬ ∃ a c : ℝ, 0 < c ∧ (fun n : ℕ ↦ (z n : ℝ)) ~[atTop] (fun n ↦ c * (n : ℝ) ^ a) := by
  rintro ⟨a, c, hc, h⟩
  exact hb.not_ge (le_of_tendsto ((tendsto_squareProfile_of_power hc h).comp hQ) hgap)

/-- Conditional endgame for the specified lacunary bound on `z`. -/
theorem not_exists_power_of_lacunary_upper (gap : ∀ k : ℕ, let q := 3 * 2 ^ (k + 200)
    (z (q ^ 2) : ℝ) < (1 - 1 / (2 : ℝ) ^ 200) * (q : ℝ) ^ 3) :
    ¬ ∃ a c : ℝ, 0 < c ∧ (fun n : ℕ ↦ (z n : ℝ)) ~[atTop] (fun n ↦ c * (n : ℝ) ^ a) := by
  let Q (k : ℕ) := 3 * 2 ^ (k + 200)
  have hpow : Tendsto (fun k : ℕ ↦ (2 : ℕ) ^ (k + 200)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)).comp (tendsto_add_atTop_nat 200)
  have hQ : Tendsto Q atTop atTop := tendsto_atTop_mono (fun k ↦ by dsimp [Q]; omega) hpow
  apply not_exists_power_of_subsequence hQ (b := 1 - 1 / (2 : ℝ) ^ 200) (by norm_num)
  refine .of_forall fun k ↦ (div_le_iff₀ ?_).mpr (gap k).le
  dsimp [Q]
  positivity

/-- Cap-to-obstruction interface, with no degree hypotheses on the original system. -/
theorem not_exists_power_of_lacunary_system_bound (gap : ∀ k : ℕ, let q := 3 * 2 ^ (k + 200)
    ∀ I : Fin (q ^ 2) → Fin (q ^ 2) → Prop, Trim.NoC4 I → AntiFree I →
      (Trim.incidences I : ℝ) < (1 - 1 / (2 : ℝ) ^ 200) * (q : ℝ) ^ 3) :
    ¬ ∃ a c : ℝ, 0 < c ∧ (fun n : ℕ ↦ (z n : ℝ)) ~[atTop] (fun n ↦ c * (n : ℝ) ^ a) :=
  not_exists_power_of_lacunary_upper fun k ↦ z_lacunary_upper k (gap k)

end Erdos713.FamilyProfile
