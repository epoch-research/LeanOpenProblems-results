import Submission.Maynard.QuantitativePair
import Submission.Maynard.SixthSupport
import Submission.Maynard.SixthQuantitative
import Submission.Maynard.GeneralShortGeometry

/-!
# Quantitatively frequent differences on Pintz's factorial grids

The uniform quantitative 395-tuple theorem gives many translations on each
large tower scale.  A finite ordered-pair pigeonhole selects one pair on a
cofinal set of tower scales.  The uniform normalization bridge and the
injective translation-to-index map then put that pair's grid difference in
the closed quantitative support.  All prime pairs are globally consecutive.
-/

open Filter Finset Set Real
open scoped BigOperators Topology

set_option maxRecDepth 32768

namespace Maynard.SixthGrid

open Maynard.GrowingWheel Maynard.SeparatedLocal Maynard.WeightedPintz
open Maynard.SmoothDilates Maynard.PrimeDifferenceLimits Maynard.GridGeometry
open Maynard.GeneralShortGeometry Maynard.QuantitativeBridge Maynard.QuantitativePair
open Maynard.QuantitativeRemoval Maynard.SixthSupport Maynard.QuantitativeCount
open Maynard.SixthConsecutive Maynard.SixthQuantitative
open GPY.ScaleBounds GPY.SelbergBridge

/-- The universal support coefficient fits beneath the loss from selecting
one of `395²` ordered pairs and changing from scale `X` to `3X`. -/
theorem supportConstant_budget :
    3 * supportConstant ≤ countConstant / (395 : ℝ) ^ 2 := by
  have hn : (3 : ℝ) / (8 * 395 * 1411) ≤ 1 / (395 : ℝ) ^ 2 := by norm_num
  have hh := mul_le_mul_of_nonneg_left hn countConstant_pos.le
  dsimp [supportConstant]
  calc
    _ = countConstant * ((3 : ℝ) / (8 * 395 * 1411)) := by ring
    _ ≤ countConstant * (1 / (395 : ℝ) ^ 2) := hh
    _ = _ := by ring

/-- Every fixed admissible factorial grid in the certified window has a
quantitative consecutive-entry count on all sufficiently large tower scales. -/
theorem eventually_grid_translation_count (b : ℕ) (a : Fin 395 → ℕ)
    (hmono : StrictMono a) (hmul : ∀ i, Nat.factorial 395 ∣ a i)
    (hgrid : ∀ i, (a i : ℝ) * gridStep b ≤ sixthWindow) :
    ∀ᶠ t : ℕ in atTop,
      countConstant * (tower t : ℝ) / logScale (3 * tower t) ^ countExponent 395 ≤
        ((consecutiveBases (Finset.Ioc (tower t) (2 * tower t))
          (fun i => a i * twoDilate b (tower t))).card : ℝ) := by
  let h : ℕ → Fin 395 → ℕ := fun X i => a i * twoDilate b X
  have hsep : ∀ᶠ X : ℕ in atTop, SeparatesDifferences (h X) (wheel X) :=
    eventually_separates_dilates a hmono.injective (twoDilate b)
      (eventually_twoDilate_support b)
  have hu := tendsto_tower.eventually eventually_uniform_short_count
  have hs := tendsto_tower.eventually hsep
  filter_upwards [hu, hs, eventually_ge_atTop b,
    tendsto_tower.eventually_ge_atTop 2] with t huX hsX ht hX
  have hinj : Function.Injective (h (tower t)) := by
    intro i j hij
    apply hmono.injective
    exact Nat.mul_right_cancel (twoDilate_pos b (tower t)) hij
  have hadm : Admissible (Finset.univ.image (h (tower t))) :=
    dilates_admissible a hmono.injective hmul (twoDilate_pos b (tower t))
  have hw := tower_dilated_width_le (by norm_num : 0 < 395) b t a sixthWindow ht hX hgrid
  exact huX (h (tower t)) hsX hinj hadm hw

/-- For each factorial-grid tuple, some fixed pair of coordinates carries a
quantitative share of the translations on a cofinal set of tower scales. -/
theorem exists_grid_pair_frequent (b : ℕ) (a : Fin 395 → ℕ)
    (hmono : StrictMono a) (hmul : ∀ i, Nat.factorial 395 ∣ a i)
    (hgrid : ∀ i, (a i : ℝ) * gridStep b ≤ sixthWindow) :
    ∃ ij : Fin 395 × Fin 395, ij.1 < ij.2 ∧
      ∃ᶠ t : ℕ in atTop,
        (countConstant / (395 : ℝ) ^ 2) * (tower t : ℝ) /
            logScale (3 * tower t) ^ countExponent 395 ≤
          ((pairBases (tower t) (fun i => a i * twoDilate b (tower t))
            ij.1 ij.2).card : ℝ) := by
  have ht := eventually_grid_translation_count b a hmono hmul hgrid
  have hevent : ∀ᶠ t : ℕ in atTop,
      ∃ ij : Fin 395 × Fin 395, ij.1 < ij.2 ∧
        (countConstant / (395 : ℝ) ^ 2) * (tower t : ℝ) /
            logScale (3 * tower t) ^ countExponent 395 ≤
          ((pairBases (tower t) (fun i => a i * twoDilate b (tower t))
            ij.1 ij.2).card : ℝ) := by
    filter_upwards [ht, tendsto_tower.eventually_ge_atTop 2] with t ht' hX
    let A : Fin 395 → ℕ := fun i => a i * twoDilate b (tower t)
    obtain ⟨ij, hij⟩ := exists_pair_card_ge (by norm_num : 0 < 395) (tower t) A
    have hreal : ((consecutiveBases (Finset.Ioc (tower t) (2 * tower t)) A).card : ℝ) ≤
        (395 : ℝ) ^ 2 * ((pairBases (tower t) A ij.1 ij.2).card : ℝ) := by
      exact_mod_cast hij
    have hbig := ht'.trans hreal
    have he : (countConstant / (395 : ℝ) ^ 2) * (tower t : ℝ) /
        logScale (3 * tower t) ^ countExponent 395 =
          (countConstant * (tower t : ℝ) /
            logScale (3 * tower t) ^ countExponent 395) / (395 : ℝ) ^ 2 := by ring
    have hpair : (countConstant / (395 : ℝ) ^ 2) * (tower t : ℝ) /
        logScale (3 * tower t) ^ countExponent 395 ≤
          ((pairBases (tower t) A ij.1 ij.2).card : ℝ) := by
      rw [he]
      have hc : (0 : ℝ) < (395 : ℝ) ^ 2 := by norm_num
      exact (div_le_iff₀ hc).2 (by nlinarith)
    have hL : 0 < logScale (3 * tower t) := by
      have := logScale_ge_one (3 * tower t)
      linarith
    have hXr : (0 : ℝ) < tower t := by exact_mod_cast (show 0 < tower t by omega)
    have hpairpos : (0 : ℝ) < ((pairBases (tower t) A ij.1 ij.2).card : ℝ) :=
      (div_pos (mul_pos (div_pos countConstant_pos (by norm_num)) hXr)
        (pow_pos hL _)).trans_le hpair
    have hpairposNat : 0 < (pairBases (tower t) A ij.1 ij.2).card := by exact_mod_cast hpairpos
    obtain ⟨n, hn⟩ := Finset.card_pos.mp hpairposNat
    have hendpoint : ConsecutiveEndpoints (tower t) (A ij.1) (A ij.2) n := by
      have hn' : n ∈ Finset.Ioc (tower t) (2 * tower t) ∧
          ConsecutiveEndpoints (tower t) (A ij.1) (A ij.2) n := by
        simpa only [pairBases, Finset.mem_filter] using hn
      exact hn'.2
    have hcoeff : a ij.1 < a ij.2 :=
      (Nat.mul_lt_mul_right (twoDilate_pos b (tower t))).mp hendpoint.2.2.1
    have hindex : ij.1 < ij.2 := (hmono.lt_iff_lt).1 hcoeff
    exact ⟨ij, hindex, hpair⟩
  obtain ⟨ij, hfreq⟩ := Filter.frequently_exists.1 hevent.frequently
  obtain ⟨t, ht'⟩ := hfreq.exists
  exact ⟨ij, ht'.1, hfreq.mono (fun t ht => ht.2)⟩

/-- Every factorial-grid tuple in the certified window has a difference in
the quantitative support of the actual consecutive normalized gaps. -/
theorem grid_difference_mem_quantitativeGapSet (b : ℕ) (a : Fin 395 → ℕ)
    (hmono : StrictMono a) (hmul : ∀ i, Nat.factorial 395 ∣ a i)
    (hgrid : ∀ i, (a i : ℝ) * gridStep b ≤ sixthWindow) :
    ∃ i j : Fin 395, i < j ∧
      ((a j : ℝ) - (a i : ℝ)) * gridStep b ∈ quantitativeGapSet := by
  obtain ⟨ij, hij, hfreq⟩ := exists_grid_pair_frequent b a hmono hmul hgrid
  have hratio (i : Fin 395) : Tendsto (fun t : ℕ =>
      ((a i * twoDilate b (tower t) : ℕ) : ℝ) / Real.log (tower t : ℝ))
      atTop (𝓝 ((a i : ℝ) * gridStep b)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop b] with t ht
    rw [Nat.cast_mul, mul_div_assoc, twoDilate_tower_ratio ht]
  have hsize : ∀ᶠ t : ℕ in atTop, a ij.1 * twoDilate b (tower t) ≤ tower t := by
    have hh := eventually_dilates_le_scale a (twoDilate b) ((Real.log 2)⁻¹)
      (inv_nonneg.mpr (Real.log_nonneg (by norm_num))) (eventually_twoDilate_size b)
    exact (tendsto_tower.eventually hh).mono (fun t ht => ht ij.1)
  let C : ℝ := (a ij.2 : ℝ) * gridStep b - (a ij.1 : ℝ) * gridStep b
  have hC : C ∈ quantitativeGapSet := by
    intro ε hε
    have hclose := eventually_all_endpoints_close tendsto_tower (hratio ij.1)
      (hratio ij.2) hsize ε hε
    have hgood := (hfreq.and_eventually (hsize.and hclose))
    apply Filter.frequently_atTop.mpr
    intro M
    have hlarge : ∀ᶠ t : ℕ in atTop, M ≤ 3 * tower t := by
      filter_upwards [tendsto_tower.eventually_ge_atTop M] with t ht
      omega
    obtain ⟨t, ⟨⟨hpair, ⟨hsizeT, hcloseT⟩⟩, hMt⟩⟩ :=
      (hgood.and_eventually hlarge).exists
    let X := tower t
    let A : Fin 395 → ℕ := fun i => a i * twoDilate b X
    have hpairle := pairBases_card_le_neighborhoodHits X A ij.1 ij.2 C ε hsizeT hcloseT
    have hcard : ((pairBases X A ij.1 ij.2).card : ℝ) ≤
        ((neighborhoodHits (3 * X) C ε).card : ℝ) := by exact_mod_cast hpairle
    have hbudget := supportConstant_budget
    have hratio0 : 0 ≤ (X : ℝ) / logScale (3 * X) ^ countExponent 395 := by
      exact div_nonneg (Nat.cast_nonneg X) (pow_nonneg (by have := logScale_ge_one (3 * X); linarith) _)
    have hcoef := mul_le_mul_of_nonneg_right hbudget hratio0
    have hsmall : supportConstant * ((3 * X : ℕ) : ℝ) /
        logScale (3 * X) ^ countExponent 395 ≤
          (countConstant / (395 : ℝ) ^ 2) * (X : ℝ) /
            logScale (3 * X) ^ countExponent 395 := by
      calc
        _ = (3 * supportConstant) *
            ((X : ℝ) / logScale (3 * X) ^ countExponent 395) := by
          push_cast
          ring
        _ ≤ (countConstant / (395 : ℝ) ^ 2) *
            ((X : ℝ) / logScale (3 * X) ^ countExponent 395) := hcoef
        _ = _ := by ring
    refine ⟨3 * X, hMt, ?_⟩
    exact hsmall.trans (hpair.trans hcard)
  refine ⟨ij.1, ij.2, hij, ?_⟩
  simpa only [sub_mul] using hC

/-- The unconditional quantitative support has Pintz's factorial-grid
finite-difference property throughout the certified short window. -/
theorem quantitative_gap_grid_property :
    GridDifferenceProperty quantitativeGapSet 395 sixthWindow := by
  apply Filter.Eventually.of_forall
  intro b a hmono hmul hgrid
  exact grid_difference_mem_quantitativeGapSet b a hmono hmul hgrid

#print axioms supportConstant_budget
#print axioms eventually_grid_translation_count
#print axioms exists_grid_pair_frequent
#print axioms grid_difference_mem_quantitativeGapSet
#print axioms quantitative_gap_grid_property

end Maynard.SixthGrid
