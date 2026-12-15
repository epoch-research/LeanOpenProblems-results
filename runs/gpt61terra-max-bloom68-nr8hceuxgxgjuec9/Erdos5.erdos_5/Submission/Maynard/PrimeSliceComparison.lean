import Submission.Maynard.PrimeSliceBox

/-!
# Removing the product restrictions in the principal prime slice

On a squarefree mixed box sample, the two inserted tuples inherit the
required squarefree and wheel-coprime conditions.  The support of the test
forces both product cutoffs.  Thus the actual principal prime diagonal and
its independent mixed box model differ by at most the nonsquarefree mixed
box mass.  The latter is negligible for the explicit growing wheel.
-/

open Filter Finset Set Real Classical
open scoped BigOperators Topology BoundedContinuousFunction

namespace Maynard.PrimeSliceComparison

open Maynard.CoefficientSupport Maynard.PrimeSliceDiagonal Maynard.PrimeSliceReindex
open Maynard.PrimeSliceBox Maynard.PrimeEffectiveWeight Maynard.CollisionBudget
open Maynard.MixedWheelProductLimit Maynard.MixedCollisions Maynard.MassDiagonalEvaluation
open Maynard.SimplexScale Maynard.GrowingWheel
open GPY.DivisorHarmonic GPY.Bridge GPY.ScaleBounds GPY.LocalUniformInput

/-- A nonzero mixed scalar weight forces the same squarefree and
wheel-coprimality conditions for either weight. -/
theorem mixedWeight_conditions_of_ne_zero {k W : ℕ} (kind : Fin k → Bool)
    (i : Fin k) (n : ℕ) (h : mixedWeight kind W i n ≠ 0) :
    Squarefree n ∧ Nat.Coprime W n := by
  by_contra hn
  apply h
  unfold mixedWeight
  cases hi : kind i <;> simp [hi, harmonicWeight, effectiveWeight, hn]

/-- A positive sampled vector whose product divides a squarefree,
wheel-coprime integer is valid if the test sample is nonzero. -/
theorem valid_of_good_divisor_sample {k R W N : ℕ} (hR : 2 ≤ R)
    (F : (Fin k → ℝ) → ℝ) (hsupp : Function.support F ⊆ simplex k)
    (u : Fin k → ℕ) (hpos : ∀ j, 0 < u j)
    (hdiv : (∏ j, u j) ∣ N) (hsq : Squarefree N) (hcop : Nat.Coprime W N)
    (hsample : sampledY R F u ≠ 0) : u ∈ validVectors k R W := by
  have hx : (fun j => Real.log (u j : ℝ) / Real.log (R : ℝ)) ∈ simplex k := by
    apply hsupp
    exact Function.mem_support.mpr hsample
  exact mem_validVectors_iff.mpr ⟨hpos, product_le_of_log_simplex hR u hpos hx,
    Squarefree.squarefree_of_dvd hdiv hsq, Nat.Coprime.of_dvd_right hdiv hcop⟩

/-- A nonzero mixed box weight makes the full coordinate product coprime
to the wheel. -/
theorem coprime_product_of_mixedWeight_ne_zero {k W : ℕ}
    (kind : Fin k → Bool) (z : Fin k → ℕ) (h : vectorMixedWeight kind W z ≠ 0) :
    Nat.Coprime W (∏ j, z j) := by
  apply Nat.Coprime.prod_right
  intro j hj
  have hn : mixedWeight kind W j (z j) ≠ 0 := by
    intro hz
    apply h
    unfold vectorMixedWeight
    exact Finset.prod_eq_zero (Finset.mem_univ j) hz
  exact (mixedWeight_conditions_of_ne_zero kind j (z j) hn).2

/-- The two inserted products divide the complete mixed box product. -/
theorem inserted_product_dvd_box_product {m : ℕ} (i : Fin (m + 1))
    (a b : ℕ) (v : Fin m → ℕ) :
    (∏ j, (i.insertNth a v : Fin (m + 1) → ℕ) j) ∣
        (∏ j, (Fin.cons a (Fin.cons b v) : Fin (m + 2) → ℕ) j) ∧
      (∏ j, (i.insertNth b v : Fin (m + 1) → ℕ) j) ∣
        (∏ j, (Fin.cons a (Fin.cons b v) : Fin (m + 2) → ℕ) j) := by
  have hp : (∏ j, (Fin.cons a (Fin.cons b v) : Fin (m + 2) → ℕ) j) =
      a * b * ∏ j, v j := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp [mul_assoc]
  rw [hp, Fin.prod_insertNth, Fin.prod_insertNth]
  constructor
  · refine ⟨b, ?_⟩
    ring
  · refine ⟨a, ?_⟩
    ring

/-- A good nonzero box sample satisfies both of the actual slice support
conditions. -/
theorem sliceCompatible_of_good {m R W : ℕ} (hR : 2 ≤ R) (i : Fin (m + 1))
    (F : (Fin (m + 1) → ℝ) → ℝ) (hsupp : Function.support F ⊆ simplex (m + 1))
    {z : Fin (m + 2) → ℕ} (hz : z ∈ boxTuples (m + 2) R)
    (hw : vectorMixedWeight (sliceKind m) W z ≠ 0)
    (hf : sampledY R (sliceTest i F) z ≠ 0)
    (hsq : Squarefree (∏ j, z j)) : sliceCompatible R W i z := by
  let a := z 0
  let b := (Fin.tail z) 0
  let v := Fin.tail (Fin.tail z)
  have hzrep : Fin.cons a (Fin.cons b v) = z := by
    dsimp [a, b, v]
    rw [Fin.cons_self_tail, Fin.cons_self_tail]
  have ha : 0 < a := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hz 0)).1
  have hb : 0 < b := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hz (Fin.succ 0))).1
  have hv (j : Fin m) : 0 < v j :=
    (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hz (Fin.succ (Fin.succ j)))).1
  have hpos (n : ℕ) (hn : 0 < n) : ∀ j, 0 < (i.insertNth n v : Fin (m + 1) → ℕ) j := by
    rw [Fin.forall_iff_succAbove i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    exact ⟨hn, hv⟩
  have hcop := coprime_product_of_mixedWeight_ne_zero (sliceKind m) z hw
  have hdiv := inserted_product_dvd_box_product i a b v
  rw [hzrep] at hdiv
  have hsample := sampledY_sliceTest_cons_cons (R := R) i F a b v
  rw [hzrep] at hsample
  rw [hsample] at hf
  have hfa : sampledY R F (i.insertNth a v) ≠ 0 := (mul_ne_zero_iff.mp hf).1
  have hfb : sampledY R F (i.insertNth b v) ≠ 0 := (mul_ne_zero_iff.mp hf).2
  exact ⟨valid_of_good_divisor_sample hR F hsupp _ (hpos a ha) hdiv.1 hsq hcop hfa,
    valid_of_good_divisor_sample hR F hsupp _ (hpos b hb) hdiv.2 hsq hcop hfb⟩

/-- The missing support term at any box point is bounded by its
nonsquarefree mixed weight. -/
theorem invalid_slice_sample_le_bad {m R W : ℕ} (hR : 2 ≤ R) (i : Fin (m + 1))
    (F : (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hsupp : Function.support F ⊆ simplex (m + 1))
    {z : Fin (m + 2) → ℕ} (hz : z ∈ boxTuples (m + 2) R) :
    (if sliceCompatible R W i z then 0 else
      vectorMixedWeight (sliceKind m) W z * sampledY R (sliceTest i F) z) ≤
    (if Squarefree (∏ j, z j) then 0 else vectorMixedWeight (sliceKind m) W z) := by
  have hw0 := vectorMixedWeight_nonneg (sliceKind m) W z
  have hf := sliceTest_bounds i F hF (fun j => Real.log (z j : ℝ) / Real.log (R : ℝ))
  change 0 ≤ sampledY R (sliceTest i F) z ∧ sampledY R (sliceTest i F) z ≤ 1 at hf
  by_cases hc : sliceCompatible R W i z
  · simp only [hc, if_true]
    split_ifs <;> simp [hw0]
  · simp only [hc, if_false]
    by_cases hs : Squarefree (∏ j, z j)
    · simp only [hs, if_true]
      by_cases hw : vectorMixedWeight (sliceKind m) W z = 0
      · simp [hw]
      · by_cases hsample : sampledY R (sliceTest i F) z = 0
        · simp [hsample]
        · exact (hc (sliceCompatible_of_good hR i F hsupp hz hw hsample hs)).elim
    · simp only [hs, if_false]
      nlinarith

/-- The independent mixed box sum dominates the true principal diagonal,
and their difference is at most the bad mixed squarefree mass. -/
theorem mixedBox_sub_principal_le {m R W : ℕ} (hR : 2 ≤ R) (i : Fin (m + 1))
    (F : (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hsupp : Function.support F ⊆ simplex (m + 1)) :
    0 ≤ mixedBoxSum (m + 2) R W (sliceKind m) (sliceTest i F) -
        principalPrimeDiagonal R W (validVectors (m + 1) R W) (sampledY R F) i ∧
    mixedBoxSum (m + 2) R W (sliceKind m) (sliceTest i F) -
        principalPrimeDiagonal R W (validVectors (m + 1) R W) (sampledY R F) i ≤
      badMixedMass (m + 2) W R (sliceKind m) := by
  rw [principalPrimeDiagonal_eq_restrictedBox]
  have heq : mixedBoxSum (m + 2) R W (sliceKind m) (sliceTest i F) -
      restrictedSliceBoxSum R W i F =
    ∑ z ∈ boxTuples (m + 2) R, if sliceCompatible R W i z then 0 else
      vectorMixedWeight (sliceKind m) W z * sampledY R (sliceTest i F) z := by
    unfold mixedBoxSum restrictedSliceBoxSum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z hz
    change vectorMixedWeight (sliceKind m) W z * sampledY R (sliceTest i F) z -
      (if sliceCompatible R W i z then
        vectorMixedWeight (sliceKind m) W z * sampledY R (sliceTest i F) z else 0) = _
    by_cases hc : sliceCompatible R W i z <;> simp [hc]
  rw [heq]
  constructor
  · apply Finset.sum_nonneg
    intro z hz
    split_ifs
    · norm_num
    · exact mul_nonneg (vectorMixedWeight_nonneg (sliceKind m) W z) (sliceTest_bounds i F hF _).1
  · unfold badMixedMass
    exact Finset.sum_le_sum (fun z hz => invalid_slice_sample_le_bad hR i F hF hsupp hz)

/-- The actual principal prime diagonal converges to the mixed box integral
on the natural growing-wheel scale.  Identification of that integral with
the squared coordinate-slice functional is a separate Fubini step. -/
theorem tendsto_principalPrimeDiagonal_boxIntegral (m : ℕ) (δ : ℝ) (hδ : δ < 1 / 4)
    (i : Fin (m + 1)) (F : (Fin (m + 1) → ℝ) →ᵇ ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hsupp : Function.support F ⊆ simplex (m + 1)) :
    Tendsto (fun X : ℕ =>
      principalPrimeDiagonal (level δ X) (wheel X)
        (validVectors (m + 1) (level δ X) (wheel X)) (sampledY (level δ X) F) i /
      ((((wheel X).totient : ℝ) / (wheel X : ℝ)) ^ (m + 2) *
        logScale (level δ X) ^ (m + 2))) atTop
      (𝓝 (∫ z in cube (m + 2), sliceTest i F z)) := by
  have hbox := tendsto_mixedBox_density_normalized (m + 2) (sliceKind m) δ hδ (sliceTestBCF i F)
  have hbox' : Tendsto (fun X : ℕ => mixedBoxSum (m + 2) (level δ X) (wheel X)
      (sliceKind m) (sliceTest i F) /
      ((((wheel X).totient : ℝ) / (wheel X : ℝ)) ^ (m + 2) *
        logScale (level δ X) ^ (m + 2))) atTop
      (𝓝 (∫ z in cube (m + 2), sliceTest i F z)) := by
    have hco : (⇑(sliceTestBCF i F) : (Fin (m + 2) → ℝ) → ℝ) = sliceTest i F := by
      funext z
      rfl
    rw [hco] at hbox
    exact hbox
  have hbad := tendsto_badMixedMass_relative (m + 2) (sliceKind m) δ hδ
  have herr : Tendsto (fun X : ℕ =>
      (mixedBoxSum (m + 2) (level δ X) (wheel X) (sliceKind m) (sliceTest i F) -
        principalPrimeDiagonal (level δ X) (wheel X)
          (validVectors (m + 1) (level δ X) (wheel X)) (sampledY (level δ X) F) i) /
      ((((wheel X).totient : ℝ) / (wheel X : ℝ)) ^ (m + 2) *
        logScale (level δ X) ^ (m + 2))) atTop (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ hbad
    · filter_upwards [(tendsto_level_atTop δ hδ).eventually_ge_atTop 2] with X hX
      have hdiff := mixedBox_sub_principal_le (W := wheel X) hX i F hF hsupp
      exact div_nonneg hdiff.1 (mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg (by
        have := logScale_ge_one (level δ X); linarith) _))
    · filter_upwards [(tendsto_level_atTop δ hδ).eventually_ge_atTop 2] with X hX
      have hdiff := mixedBox_sub_principal_le (W := wheel X) hX i F hF hsupp
      exact div_le_div_of_nonneg_right hdiff.2 (mul_nonneg (pow_nonneg (by positivity) _)
        (pow_nonneg (by have := logScale_ge_one (level δ X); linarith) _))
  have hlim := hbox'.sub herr
  have hlim' : Tendsto (fun X : ℕ =>
      mixedBoxSum (m + 2) (level δ X) (wheel X) (sliceKind m) (sliceTest i F) /
          ((((wheel X).totient : ℝ) / (wheel X : ℝ)) ^ (m + 2) * logScale (level δ X) ^ (m + 2)) -
        (mixedBoxSum (m + 2) (level δ X) (wheel X) (sliceKind m) (sliceTest i F) -
          principalPrimeDiagonal (level δ X) (wheel X)
            (validVectors (m + 1) (level δ X) (wheel X)) (sampledY (level δ X) F) i) /
          ((((wheel X).totient : ℝ) / (wheel X : ℝ)) ^ (m + 2) * logScale (level δ X) ^ (m + 2)))
      atTop (𝓝 (∫ z in cube (m + 2), sliceTest i F z)) := by simpa using hlim
  apply hlim'.congr'
  filter_upwards [] with X
  rw [← sub_div]
  congr 1
  ring

#print axioms mixedWeight_conditions_of_ne_zero
#print axioms valid_of_good_divisor_sample
#print axioms inserted_product_dvd_box_product
#print axioms sliceCompatible_of_good
#print axioms mixedBox_sub_principal_le
#print axioms tendsto_principalPrimeDiagonal_boxIntegral

end Maynard.PrimeSliceComparison
