import Submission.Maynard.OutsiderBV

/-!
# Reduction of the outsider estimate to an averaged local form

The already verified BV theorem gives an arbitrarily small *summed* error for
outside-prime moments over logarithmic windows.  An elementary comparison
then shows that a single upper estimate for the averaged outside local main
form would imply the weighted outsider input and hence Pintz's initial
interval.  The local-form bound is stated as a proposition here, not assumed
as an axiom.  Its required sparse instance is subsequently proved in
`Maynard.PintzInterval`, yielding the unconditional initial interval.
-/

open Filter Finset Set Real
open scoped BigOperators Topology

set_option maxRecDepth 32768

namespace Maynard.OutsiderReduction

open Maynard.MultiSieve Maynard.CoefficientSupport Maynard.Presieve
open Maynard.PresieveMassLimit Maynard.GrowingWheel Maynard.SampledRemainders
open Maynard.MovingDetector Maynard.SmoothDilates Maynard.PrimeDifferenceLimits
open Maynard.WeightedSupply Maynard.WeightedRemoval Maynard.WeightedPintz
open Maynard.OutsiderBV GPY.Bridge GPY.ScaleBounds

/-- Outside positions in the convex hull of a tuple of natural shifts. -/
noncomputable def outsideShifts {k : ℕ} (h : Fin k → ℕ) : Finset ℕ :=
  Finset.range (tupleWidth h + 1) \ Finset.univ.image h

/-- The sum of the actual outside prime-log moments for the fixed test. -/
noncomputable def sampledOutsideTheta (X v : ℕ) (h : Fin 10000 → ℕ) : ℝ :=
  ∑ s ∈ outsideShifts h,
    outsiderTheta X (wheel X) v (validVectors 10000 (level (1 / 200 : ℝ) X) (wheel X))
      (sampledCoefficient (level (1 / 200 : ℝ) X) (wheel X) detectorProfile) h s

/-- The corresponding sum of exact finite local prime main terms. -/
noncomputable def sampledOutsideMain (X v : ℕ) (h : Fin 10000 → ℕ) : ℝ :=
  ∑ s ∈ outsideShifts h,
    outsiderMain X (wheel X) v (validVectors 10000 (level (1 / 200 : ℝ) X) (wheel X))
      (sampledCoefficient (level (1 / 200 : ℝ) X) (wheel X) detectorProfile) h s

/-- Every outside prime contributes at least `log X` to its prime-log
moment, since all bases lie in `(X,2X]`. -/
theorem outsideWeight_mul_log_le_theta {k X W v : ℕ}
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ)
    (h : Fin k → ℕ) (L : ℕ) (hX : 2 ≤ X) :
    Real.log (X : ℝ) *
      outsideWeight ((Finset.Ioc X (2 * X)).filter (fun n => n ≡ v [MOD W])) L D coeff h ≤
      ∑ s ∈ Finset.range (L + 1) \ Finset.univ.image h,
        outsiderTheta X W v D coeff h s := by
  classical
  let A := (Finset.Ioc X (2 * X)).filter (fun n => n ≡ v [MOD W])
  let B := Finset.range (L + 1) \ Finset.univ.image h
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  unfold outsideWeight
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s hs
  unfold outsiderTheta
  change Real.log (X : ℝ) * (∑ n ∈ A.filter (fun n => (n + s).Prime),
      sieveWeight D coeff h n) ≤ ∑ n ∈ A, GPY.Detector.theta (n + s) * sieveWeight D coeff h n
  rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hnX : X ≤ n := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1.le
  have hw := sieveWeight_nonneg D coeff h n
  by_cases hp : (n + s).Prime
  · have hle : (X : ℝ) ≤ (n + s : ℕ) := by exact_mod_cast (show X ≤ n + s by omega)
    have hlog := Real.log_le_log hXpos hle
    simp only [if_pos hp, GPY.Detector.theta]
    exact mul_le_mul_of_nonneg_right hlog hw
  · simp [hp, GPY.Detector.theta]

/-- The sampled outside weight is bounded by its outside prime-log sum. -/
theorem sampledOutsideWeight_mul_log_le_theta {X v : ℕ}
    (h : Fin 10000 → ℕ) (hX : 2 ≤ X) :
    Real.log (X : ℝ) * sampledOutsideWeight X v h ≤ sampledOutsideTheta X v h := by
  exact outsideWeight_mul_log_le_theta _ _ h (tupleWidth h) hX

/-- A logarithmic window has at most its length plus one outside positions. -/
theorem outsideShifts_card_le {k : ℕ} (h : Fin k → ℕ) :
    (outsideShifts h).card ≤ tupleWidth h + 1 := by
  unfold outsideShifts
  have h := Finset.card_le_card (Finset.sdiff_subset :
    Finset.range (tupleWidth h + 1) \ Finset.univ.image h ⊆ Finset.range (tupleWidth h + 1))
  simpa using h

/-- For any moving tuple with a logarithmic-width bound, the sum of the
outside BV remainders is `o(massScale * log X)`, uniformly in the residue
class. -/
theorem eventually_sampled_outside_error_small
    (h : ℕ → Fin 10000 → ℕ) (v : ℕ → ℕ) (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε)
    (hwidth : ∀ᶠ X : ℕ in atTop,
      ((tupleWidth (h X) + 1 : ℕ) : ℝ) ≤ C * logScale X)
    (hshift : ∀ᶠ X : ℕ in atTop, tupleWidth (h X) ≤ X) :
    ∀ᶠ X : ℕ in atTop,
      |sampledOutsideTheta X (v X) (h X) - sampledOutsideMain X (v X) (h X)| <
        ε * massScale (1 / 200 : ℝ) 10000 X * Real.log (X : ℝ) := by
  have hbv := eventually_sum_sampled_outsiderTheta_error_le (1 / 200 : ℝ)
    (by norm_num) (by norm_num) 10000 (10000 + 3) 1 detectorProfile detectorProfile_spec.1
  have hsmall : Tendsto (fun X : ℕ => (4 * C) / logScale X) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp Maynard.GrowingWheel.tendsto_logScale).const_mul (4 * C)
    simpa only [one_div, div_eq_mul_inv, Function.comp_def, mul_zero] using h
  have hsmall' := hsmall.eventually (Iio_mem_nhds hε)
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hbv, hwidth, hshift, hsmall', hlog.eventually_ge_atTop 1,
    eventually_ge_atTop 1] with X hBV hwidthX hshiftX hs hlogX hX
  let L : ℝ := logScale X
  let S : ℝ := massScale (1 / 200 : ℝ) 10000 X
  let B := outsideShifts (h X)
  have hL : 1 ≤ L := logScale_ge_one X
  have hLp : 0 < L := by linarith
  have hS : 0 < S := massScale_pos (by omega)
  have hB : (B.card : ℝ) ≤ C * L := by
    have hc : (B.card : ℝ) ≤ ((tupleWidth (h X) + 1 : ℕ) : ℝ) := by
      exact_mod_cast outsideShifts_card_le (h X)
    exact hc.trans hwidthX
  have hBshift : ∀ s ∈ B, s ≤ X := by
    intro s hsB
    have hsrange := (Finset.mem_sdiff.mp hsB).1
    have hswidth : s ≤ tupleWidth (h X) := by
      have := Finset.mem_range.mp hsrange
      omega
    exact hswidth.trans hshiftX
  have hW := wheel_properties X
  have hWsize : (wheel X : ℝ) ≤ logScale X ^ (1 : ℕ) := by simpa using hW.2.2
  have he := hBV (wheel X) (v X) (h X) B hW.1 hW.2.1 hWsize hBshift
  change |sampledOutsideTheta X (v X) (h X) - sampledOutsideMain X (v X) (h X)| ≤
    (B.card : ℝ) * (4 * (X : ℝ) / L ^ (10000 + 3)) at he
  have hfactor : 0 ≤ 4 * (X : ℝ) / L ^ (10000 + 3) := by positivity
  have hbound := mul_le_mul_of_nonneg_right hB hfactor
  have heq : (C * L) * (4 * (X : ℝ) / L ^ (10000 + 3)) =
      (4 * C) * ((X : ℝ) / L ^ (10000 + 2)) := by
    have hp : L ^ (10000 + 3) = L ^ (10000 + 2) * L := by
      rw [show 10000 + 3 = (10000 + 2) + 1 by omega, pow_succ]
    rw [hp]
    field_simp
  have hrem := mass_remainder_div_scale_le (δ := (1 / 200 : ℝ)) (k := 10000) (X := X) (by omega)
  change (((X : ℝ) / L ^ (10000 + 2)) / S) ≤ 1 / L at hrem
  have hrem' : (X : ℝ) / L ^ (10000 + 2) ≤ S / L := by
    have h := (div_le_iff₀ hS).mp hrem
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using h
  have herr : |sampledOutsideTheta X (v X) (h X) - sampledOutsideMain X (v X) (h X)| ≤
      (4 * C) * (S / L) := by
    calc
      _ ≤ (B.card : ℝ) * (4 * (X : ℝ) / L ^ (10000 + 3)) := he
      _ ≤ (C * L) * (4 * (X : ℝ) / L ^ (10000 + 3)) := hbound
      _ = (4 * C) * ((X : ℝ) / L ^ (10000 + 2)) := heq
      _ ≤ (4 * C) * (S / L) := mul_le_mul_of_nonneg_left hrem' (mul_nonneg (by norm_num) hC)
  have hs' : (4 * C) / L < ε := hs
  have hprod := mul_lt_mul_of_pos_right hs' hS
  have hlogmul : ε * S ≤ ε * S * Real.log (X : ℝ) := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hlogX (mul_nonneg hε.le hS.le)
  calc
    _ ≤ (4 * C) * (S / L) := herr
    _ = ((4 * C) / L) * S := by ring
    _ < ε * S := hprod
    _ ≤ ε * S * Real.log (X : ℝ) := hlogmul

/-- Every fixed power-of-two dilate family has logarithmic width and is
bounded by the ambient scale. -/
theorem eventually_dilated_width_bounds (b : ℕ) (a : Fin 10000 → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ᶠ X : ℕ in atTop,
        ((tupleWidth (dilatedTuple b a X) + 1 : ℕ) : ℝ) ≤ C * logScale X) ∧
      (∀ᶠ X : ℕ in atTop, tupleWidth (dilatedTuple b a X) ≤ X) := by
  let H := (Finset.univ : Finset (Fin 10000)).sup a
  let C : ℝ := (H : ℝ) * (Real.log 2)⁻¹ + 1
  have hlog2 : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_nonneg (by norm_num))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsize := eventually_twoDilate_size b
  have hshift := eventually_dilates_le_scale a (twoDilate b) (Real.log 2)⁻¹ hlog2 hsize
  refine ⟨C, hC, ?_, ?_⟩
  · filter_upwards [hsize] with X hq
    have hwidth : tupleWidth (dilatedTuple b a X) ≤ H * twoDilate b X := by
      apply Finset.sup_le
      intro i hi
      exact Nat.mul_le_mul_right _ (Finset.le_sup hi)
    have hwidthR : (tupleWidth (dilatedTuple b a X) : ℝ) ≤
        (H : ℝ) * (twoDilate b X : ℝ) := by exact_mod_cast hwidth
    have hm := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg H : (0 : ℝ) ≤ H)
    have hL := logScale_ge_one X
    calc
      ((tupleWidth (dilatedTuple b a X) + 1 : ℕ) : ℝ) =
          (tupleWidth (dilatedTuple b a X) : ℝ) + 1 := by push_cast; rfl
      _ ≤ (H : ℝ) * (twoDilate b X : ℝ) + 1 := add_le_add_left hwidthR 1
      _ ≤ (H : ℝ) * ((Real.log 2)⁻¹ * logScale X) + 1 := add_le_add_left hm 1
      _ ≤ (H : ℝ) * ((Real.log 2)⁻¹ * logScale X) + logScale X :=
        add_le_add_right hL _
      _ = C * logScale X := by dsimp [C]; ring
  · filter_upwards [hshift] with X hs
    apply Finset.sup_le
    intro i hi
    exact hs i

/-- The BV error is negligible on the precise sparse smooth-dilate families. -/
theorem eventually_sparse_outside_error_small (b : ℕ) (a : Fin 10000 → ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop,
      |sampledOutsideTheta (tower t) (movingResidue (dilatedTuple b a) (tower t))
          (dilatedTuple b a (tower t)) -
       sampledOutsideMain (tower t) (movingResidue (dilatedTuple b a) (tower t))
          (dilatedTuple b a (tower t))| <
        ε * massScale (1 / 200 : ℝ) 10000 (tower t) * Real.log (tower t : ℝ) := by
  obtain ⟨C, hC, hwidth, hshift⟩ := eventually_dilated_width_bounds b a
  have h := eventually_sampled_outside_error_small (dilatedTuple b a)
    (movingResidue (dilatedTuple b a)) C ε hC hε hwidth hshift
  exact tendsto_tower.eventually h

/-- The remaining local-form estimate.  Its statement contains no BV error
and no outside-prime count: it bounds only the finite, explicitly defined
averaged local quadratic form.  This proposition is proved for all positive
window lengths and an explicit constant in `Maynard.PintzInterval`. -/
def SparseOutsideMainBound (η B : ℝ) : Prop :=
  ∀ᶠ b : ℕ in atTop, ∀ a : Fin 10000 → ℕ,
    StrictMono a → (∀ i, Nat.factorial 10000 ∣ a i) →
    (∀ i, (a i : ℝ) * gridStep b ≤ η) →
    ∃ᶠ t : ℕ in atTop,
      sampledOutsideMain (tower t) (movingResidue (dilatedTuple b a) (tower t))
        (dilatedTuple b a (tower t)) ≤
          B * η * massScale (1 / 200 : ℝ) 10000 (tower t) * Real.log (tower t : ℝ)

/-- Any strict increase in the proposed local-form constant absorbs the
unconditional summed BV error and yields the weighted outsider estimate. -/
theorem sparse_weighted_outsiders_of_main {η B B' : ℝ}
    (hη : 0 < η) (hBB' : B < B') (hmain : SparseOutsideMainBound η B) :
    SparseWeightedOutsiders η B' := by
  filter_upwards [hmain] with b hb
  intro a hmono hmul hbound
  let h := dilatedTuple b a
  let ε : ℝ := (B' - B) * η
  have hε : 0 < ε := mul_pos (sub_pos.mpr hBB') hη
  have herr := eventually_sparse_outside_error_small b a ε hε
  have hfreq := (hb a hmono hmul hbound).and_eventually
    (herr.and (tendsto_tower.eventually_ge_atTop 2))
  apply hfreq.mono
  intro t ht
  obtain ⟨hmain_t, herr_t, hX⟩ := ht
  let X := tower t
  let v := movingResidue h X
  let S := massScale (1 / 200 : ℝ) 10000 X
  let T := sampledOutsideTheta X v (h X)
  let M := sampledOutsideMain X v (h X)
  have hlog : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  change M ≤ B * η * S * Real.log (X : ℝ) at hmain_t
  change |T - M| < ε * S * Real.log (X : ℝ) at herr_t
  have hupper : T < M + ε * S * Real.log (X : ℝ) := by
    have h := (abs_lt.mp herr_t).2
    linarith
  have htheta : T < (B' * η * S) * Real.log (X : ℝ) := by
    calc
      _ < M + ε * S * Real.log (X : ℝ) := hupper
      _ ≤ B * η * S * Real.log (X : ℝ) + ε * S * Real.log (X : ℝ) :=
        add_le_add_left hmain_t _
      _ = _ := by dsimp [ε]; ring
  have hweight : sampledOutsideWeight X v (h X) * Real.log (X : ℝ) ≤ T := by
    simpa only [mul_comm] using sampledOutsideWeight_mul_log_le_theta (h X) hX
  have hresult : sampledOutsideWeight X v (h X) < B' * η * S :=
    (mul_lt_mul_iff_of_pos_right hlog).mp (hweight.trans_lt htheta)
  exact hresult.le

/-- Exact-gap initial interval conditional on the one explicit local-form
bound.  The required instance is established later in `Maynard.PintzInterval`. -/
theorem initial_subsequences_of_sparse_outside_main {η B : ℝ}
    (hη : 0 < η) (hmargin : B * η < pairFraction)
    (hmain : SparseOutsideMainBound η B) :
    ∃ c : ℝ, 0 < c ∧ ∀ C : ℝ, 0 ≤ C → C ≤ c →
      ∃ n : ℕ → ℕ, StrictMono n ∧
        Tendsto (fun i => Erdos5.normalizedGap (n i)) atTop (𝓝 C) := by
  let B' : ℝ := B + (pairFraction - B * η) / (2 * η)
  have hBB' : B < B' := by
    dsimp [B']
    have h : 0 < (pairFraction - B * η) / (2 * η) :=
      div_pos (sub_pos.mpr hmargin) (by positivity)
    linarith
  have hmargin' : B' * η < pairFraction := by
    dsimp [B']
    have hηne : η ≠ 0 := ne_of_gt hη
    field_simp
    linarith
  exact initial_subsequences_of_sparse_weighted_outsiders hη hmargin'
    (sparse_weighted_outsiders_of_main hη hBB' hmain)

#print axioms outsideWeight_mul_log_le_theta
#print axioms sampledOutsideWeight_mul_log_le_theta
#print axioms outsideShifts_card_le
#print axioms eventually_sampled_outside_error_small
#print axioms eventually_dilated_width_bounds
#print axioms eventually_sparse_outside_error_small
#print axioms sparse_weighted_outsiders_of_main
#print axioms initial_subsequences_of_sparse_outside_main

end Maynard.OutsiderReduction
