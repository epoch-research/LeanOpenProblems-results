import Submission.Erdos213EquilateralArithmetic

/-!
# Power-of-two equilateral triangles cannot be extended

The proof constructs the scale-free arithmetic certificate from actual planar
points. It requires no bound on coordinates or diameter, and no circle
hypothesis. This is an obstruction under an additional edge-length hypothesis,
not a disproof of the unrestricted Erdős conjecture.
-/
namespace Erdos213EquilateralNonextension
open EuclideanGeometry Erdos213ParityResearch Erdos213CharacteristicGap
  Erdos213EquilateralGeometry Erdos213EquilateralArithmetic
open scoped EuclideanGeometry

/-- Every equilateral integral-distance quadruple in semi-general position
induces the abstract arithmetic certificate. -/
theorem equilateral_distance_data {S : Set ℝ²}
    (h : DistanceIntegral S) (htri : NonTrilinear S)
    {a b c p : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hp : p ∈ S)
    (hab : a ≠ b) (hpa : p ≠ a) (hpb : p ≠ b) (hpc : p ≠ c)
    (heq1 : dist a b = dist a c) (heq2 : dist a b = dist b c) :
    ∃ D : Fin 3 → ℤ, EquilateralData (intDist a b) D := by
  let V : Fin 3 → ℝ² := ![a,b,c]
  let D : Fin 3 → ℤ := fun i => intDist (V i) p
  have hposside : 0 < dist a b := dist_pos.mpr hab
  have hac : a ≠ c := by
    intro hh
    have hz : dist a c = 0 := by rw [hh,dist_self]
    linarith
  have hbc : b ≠ c := by
    intro hh
    have hz : dist b c = 0 := by rw [hh,dist_self]
    linarith
  have hVmem (i : Fin 3) : V i ∈ S := by
    fin_cases i <;> simp [V,ha,hb,hc]
  have hVinj : Function.Injective V := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [V]
  have hpV (i : Fin 3) : p ≠ V i := by
    fin_cases i
    · simpa [V] using hpa
    · simpa [V] using hpb
    · simpa [V] using hpc
  have hVdist (i j : Fin 3) (hij : i ≠ j) : dist (V i) (V j) = dist a b := by
    fin_cases i <;> fin_cases j <;> simp_all [V, dist_comm]
  have hVint (i j : Fin 3) (hij : i ≠ j) : intDist (V i) (V j) = intDist a b := by
    apply Int.cast_injective (α := ℝ)
    rw [intDist_cast h (hVmem i) (hVmem j), hVdist i j hij]
    rw [intDist_cast h ha hb]
  have hdneq (i j : Fin 3) (hij : i ≠ j) : D i ≠ D j := by
    intro he
    obtain ⟨l,hil,hjl⟩ := fin_three_other i j hij
    have hEq : dist (V i) p = dist (V j) p := by
      have hh := congrArg (fun z : ℤ => (z : ℝ)) he
      simpa only [D, intDist_cast h (hVmem i) hp, intDist_cast h (hVmem j) hp] using hh
    have hside1 : dist (V i) (V j) = dist (V i) (V l) :=
      (hVdist i j hij).trans (hVdist i l hil).symm
    have hside2 : dist (V i) (V j) = dist (V j) (V l) :=
      (hVdist i j hij).trans (hVdist j l hjl).symm
    have hvertex := equilateral_equal_distances_force_vertex h
      (hVmem i) (hVmem j) (hVmem l) hp
      (fun hh => hij (hVinj hh)) hside1 hside2 hEq
    exact (hpV l) hvertex
  have hDpos (i : Fin 3) : 0 < D i := by
    have hh : (0 : ℝ) < (D i : ℝ) := by
      dsimp [D]
      rw [intDist_cast h (hVmem i) hp]
      exact dist_pos.mpr (Ne.symm (hpV i))
    exact_mod_cast hh
  have hdiff (i j : Fin 3) (hij : i ≠ j) : D i < intDist a b+D j := by
    have hncol := htri (hVmem i) (hVmem j) hp (fun he => hij (hVinj he))
      (Ne.symm (hpV j)) (Ne.symm (hpV i))
    have hs : dist (V i) p < dist (V i) (V j) + dist (V j) p := by
      apply dist_lt_dist_add_dist_iff.mpr
      intro hh
      exact hncol hh.collinear
    have haR : ((intDist a b) : ℝ) = dist (V i) (V j) := by
      calc
        _ = (intDist (V i) (V j) : ℝ) := by rw [hVint i j hij]
        _ = _ := intDist_cast h (hVmem i) (hVmem j)
    have hs' : (D i : ℝ) < (intDist a b : ℝ) + (D j : ℝ) := by
      simpa only [D, intDist_cast h (hVmem i) hp,
        intDist_cast h (hVmem j) hp, haR] using hs
    exact_mod_cast hs'
  have hsum (i j : Fin 3) (hij : i ≠ j) : intDist a b < D i+D j := by
    have hncol := htri (hVmem i) hp (hVmem j) (Ne.symm (hpV i))
      (hpV j) (fun he => hij (hVinj he))
    have hs : dist (V i) (V j) < dist (V i) p + dist p (V j) := by
      apply dist_lt_dist_add_dist_iff.mpr
      intro hh
      exact hncol hh.collinear
    have haR : ((intDist a b) : ℝ) = dist (V i) (V j) := by
      calc
        _ = (intDist (V i) (V j) : ℝ) := by rw [hVint i j hij]
        _ = _ := intDist_cast h (hVmem i) (hVmem j)
    have hs' : (intDist a b : ℝ) < (D i : ℝ)+(D j : ℝ) := by
      simpa only [D, intDist_cast h (hVmem i) hp,
        intDist_cast h (hVmem j) hp, haR, dist_comm p (V j)] using hs
    exact_mod_cast hs'
  have hchar (i j : Fin 3) (hij : i ≠ j) : ∃ w : ℤ,
      3*heronSq ((intDist a b)^2) (D i^2) (D j^2) = w^2 := by
    obtain ⟨w,hw⟩ := equilateral_common_characteristic_three h ha hb hc
      (hVmem i) (hVmem j) hp hab heq1 heq2
    rw [hVint i j hij] at hw
    exact ⟨w,hw⟩
  have hgram : reducedGram ((intDist a b)^2) ((intDist a b)^2) (D 0^2)
      ((intDist a b)^2) (D 1^2) (D 2^2) = 0 := by
    have hh := intDist_reducedGram h ha hb hc hp
    have hacInt : intDist a c = intDist a b := by
      simpa [V] using hVint 0 2 (by decide)
    have hbcInt : intDist b c = intDist a b := by
      simpa [V] using hVint 1 2 (by decide)
    rw [hacInt,hbcInt] at hh
    simpa [D,V] using hh
  have H : EquilateralData (intDist a b) D :=
    ⟨hDpos, fun i j he => by by_contra hn; exact hdneq i j hn he,
      hdiff,hsum,hchar,hgram⟩
  exact ⟨D,H⟩

/-- A noncollinear integral-distance quadruple cannot contain an equilateral
triangle of power-of-two side length. -/
theorem power_two_equilateral_no_fourth {S : Set ℝ²}
    (h : DistanceIntegral S) (htri : NonTrilinear S)
    {a b c p : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hp : p ∈ S)
    (hab : a ≠ b) (hpa : p ≠ a) (hpb : p ≠ b) (hpc : p ≠ c)
    (heq1 : dist a b = dist a c) (heq2 : dist a b = dist b c)
    (k : ℕ) (hpow : intDist a b = (2 : ℤ)^k) : False := by
  obtain ⟨D,H⟩ := equilateral_distance_data h htri ha hb hc hp hab hpa hpb hpc heq1 heq2
  rw [hpow] at H
  exact power_two_equilateral_arithmetic_impossible k D H

/-- If such a triangle occurs, the entire semi-general-position integral
set has at most three points. -/
theorem power_two_equilateral_card_le_three {S : Set ℝ²}
    (h : DistanceIntegral S) (htri : NonTrilinear S)
    {a b c : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (heq1 : dist a b = dist a c) (heq2 : dist a b = dist b c)
    (k : ℕ) (hpow : intDist a b = (2 : ℤ)^k) : S.ncard ≤ 3 := by
  have hsub : S ⊆ ({a,b,c} : Set ℝ²) := by
    intro p hp
    by_contra hn
    have hpne : p ≠ a ∧ p ≠ b ∧ p ≠ c := by simpa using hn
    exact power_two_equilateral_no_fourth h htri ha hb hc hp hab hpne.1 hpne.2.1 hpne.2.2
      heq1 heq2 k hpow
  calc
    S.ncard ≤ ({a,b,c} : Set ℝ²).ncard := Set.ncard_le_ncard hsub (by simp)
    _ ≤ 3 := by
      have h1 := Set.ncard_insert_le a ({b,c} : Set ℝ²)
      have h2 := Set.ncard_insert_le b ({c} : Set ℝ²)
      simp at h2
      omega

#print axioms equilateral_distance_data
#print axioms power_two_equilateral_no_fourth
#print axioms power_two_equilateral_card_le_three
end Erdos213EquilateralNonextension
