import Submission.Maynard.MultiMultiplicity
import Submission.GPY.ScaleBounds

/-!
# Elementary multidimensional mass error

The product cutoff `∏ dᵢ ≤ R` gives at most `R(1+log R)^k` retained
vectors.  This controls the elementary dyadic residue error in the
multidimensional mass moment.  At the fixed-power level `R = X^(1/4-δ)`,
the resulting remainder is uniformly `O(X/(1+log X)^t)` for every fixed
`t`, with arbitrary logarithmically bounded coefficients.

Only the error term is treated here; the local mass main sum remains to be
evaluated for a concrete Maynard coefficient family.
-/

open Filter Finset Real
open scoped Topology BigOperators

namespace Maynard.MultiMass

open Maynard.MultiSieve Maynard.MultiProgressions GPY.DivisorHarmonic
open GPY.ScaleBounds GPY.Bridge

/-- A positive vector with product at most `R` lies in the coordinate box
`[1,R]^k`. -/
theorem support_subset_box {k R : ℕ} (D : Finset (Fin k → ℕ))
    (hpos : ∀ d ∈ D, ∀ i, 0 < d i) (hR : ∀ d ∈ D, (∏ i, d i) ≤ R) :
    D ⊆ boxTuples k R := by
  classical
  intro d hd
  apply Fintype.mem_piFinset.mpr
  intro i
  have hp : 0 < ∏ j, d j := Finset.prod_pos (fun j hj => hpos d hd j)
  have hdi : d i ≤ ∏ j, d j :=
    Nat.le_of_dvd hp (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
  exact Finset.mem_Icc.mpr ⟨hpos d hd i, hdi.trans (hR d hd)⟩

/-- Product-cutoff cardinal bound, valid also in the empty and zero-dimensional
cases. -/
theorem card_product_support_le {k R : ℕ} (D : Finset (Fin k → ℕ))
    (hpos : ∀ d ∈ D, ∀ i, 0 < d i) (hR : ∀ d ∈ D, (∏ i, d i) ≤ R) :
    (D.card : ℝ) ≤ (R : ℝ) * (1 + Real.log (R : ℝ)) ^ k := by
  classical
  let P : (Fin k → ℕ) → ℕ := tupleProduct
  have hsub := support_subset_box D hpos hR
  have hterm : ∀ d ∈ D, (1 : ℝ) ≤ (R : ℝ) * (1 / (P d : ℝ)) := by
    intro d hd
    have hp : 0 < P d := Finset.prod_pos (fun j hj => hpos d hd j)
    have hpR : (0 : ℝ) < P d := by exact_mod_cast hp
    have hle : (P d : ℝ) ≤ R := by exact_mod_cast hR d hd
    have hdiv : (1 : ℝ) ≤ (R : ℝ) / P d := (one_le_div₀ hpR).mpr hle
    simpa only [mul_one_div] using hdiv
  have hsum : (∑ d ∈ D, (1 : ℝ) / (P d : ℝ)) ≤
      ∑ d ∈ boxTuples k R, (1 : ℝ) / (P d : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro d hd hn
    exact div_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hharm : (∑ n ∈ Finset.Icc 1 R, (1 : ℝ) / n) ≤
      1 + Real.log (R : ℝ) := by
    have heq : (∑ n ∈ Finset.Icc 1 R, (1 : ℝ) / n) = (harmonic R : ℝ) := by
      simp [harmonic_eq_sum_Icc, one_div]
    rw [heq]
    exact harmonic_le_one_add_log R
  have hnonneg : 0 ≤ ∑ n ∈ Finset.Icc 1 R, (1 : ℝ) / n :=
    Finset.sum_nonneg (fun n hn => div_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hpows := pow_le_pow_left₀ hnonneg hharm k
  calc
    _ = ∑ _d ∈ D, (1 : ℝ) := by simp
    _ ≤ ∑ d ∈ D, (R : ℝ) * (1 / (P d : ℝ)) := Finset.sum_le_sum hterm
    _ = (R : ℝ) * ∑ d ∈ D, (1 : ℝ) / (P d : ℝ) := by rw [Finset.mul_sum]
    _ ≤ (R : ℝ) * ∑ d ∈ boxTuples k R, (1 : ℝ) / (P d : ℝ) :=
      mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
    _ = (R : ℝ) * (∑ n ∈ Finset.Icc 1 R, (1 : ℝ) / n) ^ k := by
      rw [sum_box_reciprocal_product]
    _ ≤ _ := mul_le_mul_of_nonneg_left hpows (Nat.cast_nonneg _)

/-- Explicit finite mass error in terms of the product level and the
coefficient supremum. -/
theorem mass_error_product_cutoff {k R X : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (B : ℝ)
    (hpos : ∀ d ∈ D, ∀ i, 0 < d i) (hR : ∀ d ∈ D, (∏ i, d i) ≤ R)
    (hB : 0 ≤ B) (hcoeff : ∀ d ∈ D, |coeff d| ≤ B) :
    |mass (Finset.Ioc X (2 * X)) D coeff h - massMain X D coeff h| ≤
      2 * (B * (R : ℝ) * (1 + Real.log (R : ℝ)) ^ k) ^ 2 := by
  have hcard := card_product_support_le D hpos hR
  have hsum : (∑ d ∈ D, |coeff d|) ≤ B * (R : ℝ) * (1 + Real.log (R : ℝ)) ^ k := by
    calc
      _ ≤ ∑ _d ∈ D, B := Finset.sum_le_sum hcoeff
      _ = B * (D.card : ℝ) := by simp [mul_comm]
      _ ≤ B * ((R : ℝ) * (1 + Real.log (R : ℝ)) ^ k) :=
        mul_le_mul_of_nonneg_left hcard hB
      _ = _ := by ring
  have hsum0 : 0 ≤ ∑ d ∈ D, |coeff d| := Finset.sum_nonneg (fun d hd => abs_nonneg _)
  exact (mass_error_le X D coeff h hpos).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsum0 hsum 2) (by norm_num))

/-- Unconditional and uniform `O(X/logScale(X)^t)` mass remainder at the
fixed GPY/Maynard product level. -/
theorem eventually_mass_error_le (δ : ℝ) (hδ : 0 ≤ δ) (k b t : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ (D : Finset (Fin k → ℕ))
      (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ),
      (∀ d ∈ D, ∀ j, 0 < d j) →
      (∀ d ∈ D, (∏ j, d j) ≤ level δ X) →
      (∀ d ∈ D, |coeff d| ≤ logScale X ^ b) →
      |mass (Finset.Ioc X (2 * X)) D coeff h -
        massMain X D coeff h| ≤ (X : ℝ) / logScale X ^ t := by
  let m : ℕ := 2 * b + 2 * k + t
  have hsmall : ∀ᶠ X : ℕ in atTop,
      logScale X ^ m / Real.sqrt (X : ℝ) < 1 / 2 :=
    (tendsto_logScale_pow_div_sqrt m).eventually (eventually_lt_nhds (by norm_num))
  filter_upwards [eventually_ge_atTop 2, hsmall] with X hX hsmallX
  intro D coeff h hpos hR hcoeff
  let L := logScale X
  let R := level δ X
  have hLp : 0 < L := by have := logScale_ge_one X; dsimp [L]; linarith
  have hXp : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hroot : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hXp
  have hRle : (R : ℝ) ≤ X := by
    have hRnat : R ≤ X := (Nat.le_self_pow (by norm_num : 2 ≠ 0) R).trans
      (level_sq_le_X δ hδ X (by omega))
    exact_mod_cast hRnat
  have hlogRle : 1 + Real.log (R : ℝ) ≤ L := by
    by_cases hR0 : R = 0
    · simp [hR0]
      exact logScale_ge_one X
    · have hRp : (0 : ℝ) < R := by exact_mod_cast Nat.pos_of_ne_zero hR0
      have hlog := Real.log_le_log hRp hRle
      dsimp [L, logScale]
      linarith
  have hlogR0 : 0 ≤ 1 + Real.log (R : ℝ) := by
    have := Real.log_natCast_nonneg R
    linarith
  have hbound := mass_error_product_cutoff (X := X) D coeff h (L ^ b) hpos hR
    (pow_nonneg hLp.le _) hcoeff
  have hsimple : |mass (Finset.Ioc X (2 * X)) D coeff h - massMain X D coeff h| ≤
      2 * Real.sqrt (X : ℝ) * L ^ (2 * b + 2 * k) := by
    calc
      _ ≤ 2 * ((L ^ b) * (R : ℝ) * (1 + Real.log (R : ℝ)) ^ k) ^ 2 := hbound
      _ ≤ 2 * ((L ^ b) * (R : ℝ) * L ^ k) ^ 2 := by gcongr
      _ = 2 * (R : ℝ) ^ 2 * L ^ (2 * b + 2 * k) := by
        rw [pow_add]
        ring_nf
      _ ≤ 2 * Real.sqrt (X : ℝ) * L ^ (2 * b + 2 * k) := by
        have hlevel := level_sq_le_sqrt δ hδ X (by omega)
        gcongr
  have hsmall' : 2 * L ^ m ≤ Real.sqrt (X : ℝ) := by
    have hh := (div_lt_iff₀ hroot).mp hsmallX
    nlinarith
  have hm : L ^ m = L ^ (2 * b + 2 * k) * L ^ t := by
    dsimp [m]
    rw [pow_add]
  rw [hm] at hsmall'
  have hsq : Real.sqrt (X : ℝ) ^ 2 = X := Real.sq_sqrt (Nat.cast_nonneg X)
  have hprod := mul_le_mul_of_nonneg_left hsmall' (Real.sqrt_nonneg (X : ℝ))
  have hpow : 0 < L ^ t := pow_pos hLp _
  apply hsimple.trans
  apply (le_div_iff₀ hpow).2
  nlinarith

#print axioms support_subset_box
#print axioms card_product_support_le
#print axioms mass_error_product_cutoff
#print axioms eventually_mass_error_le

end Maynard.MultiMass
