import Submission.Proof.ModelApi
import Submission.Proof.F160Binary
import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionDepBinaryPolarityDegree
import Submission.Proof.BoundaryCriterionAnalytic

/-! Actual F160 binary peaks. Generic count and limit proofs adapted from R99
Transfer713Counts; ALL old-source imports/freeness/graph constants removed.
The construction is the ordinary loop-deleted polarity graph, full-three blown up. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace F160.Tail
open Finite713 SimpleGraph BinaryPolarity Filter Asymptotics
open scoped Topology
attribute [local instance] Classical.propDecidable

/-- Exactly `3((2^k)^2+2^k+1)` vertices. -/
def peakOrder (k : ℕ) : ℕ := 3 * ((2^k)^2 + 2^k + 1)

lemma peakOrder_pos (k : ℕ) : 0 < peakOrder k := by
  unfold peakOrder
  positivity

/-- The actual characteristic-two polarity blow-up, before relabelling. -/
def binaryThreeGraph (k : ℕ) := blowup (polarity (GaloisField 2 k)) 3

local instance binaryFintype (k : ℕ) : Fintype (GaloisField 2 k) := Fintype.ofFinite _

lemma binary_field_card (k : ℕ) (hk : 0 < k) :
    Fintype.card (GaloisField 2 k) = 2^k := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card (p := 2) (n := k) (Nat.ne_of_gt hk)]

/-- Vertex identity for the actual field construction, not a postulated graph. -/
theorem binaryThree_vertexcard (k : ℕ) (hk : 0 < k) :
    Fintype.card (Point (GaloisField 2 k) × Fin 3) = peakOrder k := by
  rw [blowup_vertexcard, card_point, binary_field_card k hk]
  simp only [peakOrder, Nat.mul_comm]

/-- Exact blow-up edge multiplicity for the actual polarity graph. -/
theorem binaryThree_edgecard (k : ℕ) :
    (binaryThreeGraph k).edgeFinset.card = 9 * (polarity (GaloisField 2 k)).edgeFinset.card := by
  rw [binaryThreeGraph, blowup_edgecard]
  norm_num
  congr 1
  ext e
  simp only [SimpleGraph.mem_edgeFinset]

/-- A checked finite edge lower count, sufficient for the sharp peak coefficient. -/
theorem binaryThree_edge_lower (k : ℕ) (hk : 0 < k) :
    3 * peakOrder k * 2^k ≤ 2 * (binaryThreeGraph k).edgeFinset.card := by
  have h := polarity_edge_lower (GaloisField 2 k)
  rw [binary_field_card k hk] at h
  rw [binaryThree_edgecard]
  unfold peakOrder
  nlinarith

/-- Freeness is the actual F160 private-lock decoder theorem, not a legacy-source result. -/
theorem binaryThree_free (k : ℕ) : F160.graph.Free (binaryThreeGraph k) := F160.free_GF2k k

/-- The actual Mathlib singleton extremal number along the explicit peak orders. -/
theorem extremal_peak_lower (k : ℕ) (hk : 0 < k) :
    3 * peakOrder k * 2^k ≤ 2 * extremalNumber (peakOrder k) F160.graph := by
  have h := card_edgeFinset_le_extremalNumber (binaryThree_free k)
  rw [binaryThree_vertexcard k hk] at h
  exact (binaryThree_edge_lower k hk).trans (Nat.mul_le_mul_left 2 h)

lemma peakOrder_tendsto : Tendsto peakOrder atTop atTop := by
  apply tendsto_atTop_mono (f := fun k : ℕ => k) _ tendsto_id
  intro k
  have hp := (Nat.lt_two_pow_self (n := k)).le
  unfold peakOrder
  omega

/-- Exact real-power normalization; `3/2` is a real exponent throughout. -/
lemma nat_three_halves (n : ℕ) :
    (n : ℝ)^(3/2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
  rw [show (3/2 : ℝ) = 1 + (1/2 : ℝ) by norm_num,
    Real.rpow_add_of_nonneg (Nat.cast_nonneg n) (by norm_num) (by norm_num),
    Real.rpow_one, Real.sqrt_eq_rpow]

/-- The normalized explicit lower bound on the actual extremal number. -/
def peakLowerRatio (k : ℕ) : ℝ :=
  (3 * (peakOrder k : ℝ) * (2 : ℝ)^k / 2) / (peakOrder k : ℝ)^(3/2 : ℝ)

lemma peakOrder_cast (k : ℕ) :
    (peakOrder k : ℝ) = 3 * (((2 : ℝ)^k)^2 + (2 : ℝ)^k + 1) := by
  simp only [peakOrder, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one]

lemma peakLowerRatio_eq (k : ℕ) :
    peakLowerRatio k = (3/2 : ℝ) *
      (Real.sqrt ((peakOrder k : ℝ) / ((2 : ℝ)^k)^2))⁻¹ := by
  have hn : (0 : ℝ) < peakOrder k := Nat.cast_pos.mpr (peakOrder_pos k)
  have hq : (0 : ℝ) < (2 : ℝ)^k := by positivity
  have hr : 0 < Real.sqrt (peakOrder k : ℝ) := Real.sqrt_pos.mpr hn
  rw [peakLowerRatio, nat_three_halves, Real.sqrt_div hn.le, Real.sqrt_sq hq.le]
  field_simp

/-- The lower leading coefficient tends to exactly `sqrt(3)/2`. -/
theorem peakLowerRatio_tendsto :
    Tendsto peakLowerRatio atTop (𝓝 (Real.sqrt 3 / 2)) := by
  have hq : Tendsto (fun k : ℕ => (2 : ℝ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hi : Tendsto (fun k : ℕ => ((2 : ℝ)^k)⁻¹) atTop (𝓝 0) := hq.inv_tendsto_atTop
  have hbase : Tendsto (fun k : ℕ => (peakOrder k : ℝ) / ((2 : ℝ)^k)^2)
      atTop (𝓝 3) := by
    have hh : Tendsto (fun k : ℕ => 3 * (1 + ((2 : ℝ)^k)⁻¹ + (((2 : ℝ)^k)⁻¹)^2))
        atTop (𝓝 3) := by
      simpa using (((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add hi).add (hi.pow 2)).const_mul 3
    apply hh.congr
    intro k
    rw [peakOrder_cast]
    have hq0 : (2 : ℝ)^k ≠ 0 := by positivity
    field_simp
  have hs : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have he : (3/2 : ℝ) * (Real.sqrt 3)⁻¹ = Real.sqrt 3 / 2 := by
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    field_simp
    nlinarith
  have hlim := (hbase.sqrt.inv₀ hs.ne').const_mul (3/2 : ℝ)
  simpa only [he, ← peakLowerRatio_eq] using hlim

lemma peakLowerRatio_le_extremal (k : ℕ) (hk : 0 < k) :
    peakLowerRatio k ≤ (extremalNumber (peakOrder k) F160.graph : ℝ) /
      (peakOrder k : ℝ)^(3/2 : ℝ) := by
  have hb : 3 * (peakOrder k : ℝ) * (2 : ℝ)^k ≤
      2 * (extremalNumber (peakOrder k) F160.graph : ℝ) := by
    exact_mod_cast extremal_peak_lower k hk
  exact div_le_div_of_nonneg_right (by linarith)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Every coefficient below `sqrt(3)/2` is eventually an actual extremal lower bound. -/
theorem extremal_peak_lower_eventually {A : ℝ} (hA : A < Real.sqrt 3 / 2) :
    ∀ᶠ k : ℕ in atTop, A * (peakOrder k : ℝ)^(3/2 : ℝ) ≤
      (extremalNumber (peakOrder k) F160.graph : ℝ) := by
  filter_upwards [peakLowerRatio_tendsto.eventually_const_lt hA,
    eventually_gt_atTop (0 : ℕ)] with k hratio hk
  have hp := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (peakOrder_pos k)) (3/2 : ℝ)
  exact (le_div_iff₀ hp).mp (hratio.le.trans (peakLowerRatio_le_extremal k hk))

end F160.Tail
