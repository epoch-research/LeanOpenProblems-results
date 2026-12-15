import Submission.MultiscaleSieve970

/-!
# Multiblock sieve with unequal truncation orders

Each block has its own odd lower Bonferroni order.  The relative errors of
its even correction layer are controlled by a summable family of budgets.
All estimates in this file are finite; the blocks need only be disjoint
finite sets of primes.
-/

open Finset
open scoped BigOperators
open Erdos970 Erdos970Audit Erdos970Kanold Erdos970Quasi Erdos970Multiscale

namespace Erdos970Variable

/-- Subsets retained from each block, with an independently chosen even order. -/
def choices {ι : Type*} (blocks : ι → Finset ℕ) (q : ι → ℕ) :
    ι → Finset (Finset ℕ) := fun i ↦ smallSubsets (blocks i) (q i + 1)

/-- The coefficient of a corner term: an exact layer in one block and
alternating coefficients in all other blocks. -/
def corner {ι : Type*} [DecidableEq ι] (q : ι → ℕ) (i j : ι)
    (S : Finset ℕ) : ℝ :=
  if j = i then (if S.card = q i + 1 then 1 else 0) else (-1 : ℝ)^S.card

/-- The variable-order multiblock lower polynomial at a point. -/
noncomputable def sievePoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (blocks : ι → Finset ℕ) (q : ι → ℕ) (x : ℕ) : ℝ :=
  (∏ i, blockPoint (blocks i) (q i+1) x) -
    ∑ i, layerPoint (blocks i) (q i+1) x *
      ∏ j ∈ Finset.univ.erase i, blockPoint (blocks j) (q j+1) x

/-- Expected value of the variable-order lower polynomial. -/
noncomputable def sieveDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (blocks : ι → Finset ℕ) (q : ι → ℕ) : ℝ :=
  (∏ i, truncatedDensity (blocks i) (q i+1)) -
    ∑ i, layerDensity (blocks i) (q i+1) *
      ∏ j ∈ Finset.univ.erase i, truncatedDensity (blocks j) (q j+1)

/-- Pointwise lower bound for the indicator that all blocks are avoided. -/
theorem sievePoint_le_indicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (blocks : ι → Finset ℕ) (hprime : ∀ i p, p ∈ blocks i → p.Prime)
    (q : ι → ℕ) (x : ℕ) (hq : ∀ i, Odd (q i)) :
    sievePoint blocks q x ≤ if ∀ i p, p ∈ blocks i → ¬p ∣ x then 1 else 0 := by
  classical
  have hu (i : ι) : 0 ≤ blockPoint (blocks i) (q i+1) x :=
    blockPoint_nonneg _ (hprime i) _ _ (hq i).add_one
  have he (i : ι) : 0 ≤ layerPoint (blocks i) (q i+1) x := layerPoint_nonneg _ _ _
  by_cases hno : ∀ i p, p ∈ blocks i → ¬p ∣ x
  · simp only [if_pos hno]
    have hs (i : ι) := blockPoint_nohit (blocks i) (hprime i) (q i+1) x (by omega) (hno i)
    unfold sievePoint
    simp only [fun i ↦ (hs i).1, fun i ↦ (hs i).2, Finset.prod_const_one,
      zero_mul, Finset.sum_const_zero, sub_zero, le_refl]
  · simp only [if_neg hno]
    push Not at hno
    obtain ⟨i, p, hp, hd⟩ := hno
    have hi : blockPoint (blocks i) (q i+1) x ≤ layerPoint (blocks i) (q i+1) x :=
      blockPoint_le_layer_of_hit _ (hprime i) (q i) x (hq i) ⟨p, hp, hd⟩
    have hprod0 : 0 ≤ ∏ j ∈ Finset.univ.erase i, blockPoint (blocks j) (q j+1) x :=
      Finset.prod_nonneg (by intro j hj; exact hu j)
    have hle := mul_le_mul_of_nonneg_right hi hprod0
    have hsum : layerPoint (blocks i) (q i+1) x *
        (∏ j ∈ Finset.univ.erase i, blockPoint (blocks j) (q j+1) x) ≤
        ∑ i, layerPoint (blocks i) (q i+1) x *
          ∏ j ∈ Finset.univ.erase i, blockPoint (blocks j) (q j+1) x := by
      apply Finset.single_le_sum (s := Finset.univ) _ (Finset.mem_univ i)
      intro j hj
      exact mul_nonneg (he j) (Finset.prod_nonneg (by intro t ht; exact hu t))
    have hident := Finset.mul_prod_erase Finset.univ
      (fun j ↦ blockPoint (blocks j) (q j+1) x) (Finset.mem_univ i)
    unfold sievePoint
    linarith

lemma correlationPoint_upper {ι : Type*} [Fintype ι] [DecidableEq ι]
    (blocks : ι → Finset ℕ) (q : ι → ℕ) (x : ℕ) :
    correlationPoint (choices blocks q) upperCoeff x =
      ∏ i, blockPoint (blocks i) (q i+1) x := rfl

lemma correlationDensity_upper {ι : Type*} [Fintype ι] [DecidableEq ι]
    (blocks : ι → Finset ℕ) (q : ι → ℕ) :
    correlationDensity (choices blocks q) upperCoeff =
      ∏ i, truncatedDensity (blocks i) (q i+1) := by
  unfold correlationDensity truncatedDensity choices upperCoeff
  simp only [inv_subproduct]

lemma correlationPoint_corner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (blocks : ι → Finset ℕ) (q : ι → ℕ) (x : ℕ) (i : ι) :
    correlationPoint (choices blocks q) (corner q i) x =
      layerPoint (blocks i) (q i+1) x *
        ∏ j ∈ Finset.univ.erase i, blockPoint (blocks j) (q j+1) x := by
  classical
  unfold correlationPoint
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  · simpa [corner, choices] using (layerPoint_eq_choices (blocks i) (q i+1) x).symm
  · apply Finset.prod_congr rfl
    intro j hj
    have hjne : j ≠ i := (Finset.mem_erase.mp hj).1
    simp only [corner, if_neg hjne, choices, blockPoint]

lemma correlationDensity_corner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (blocks : ι → Finset ℕ) (q : ι → ℕ) (i : ι) :
    correlationDensity (choices blocks q) (corner q i) =
      layerDensity (blocks i) (q i+1) *
        ∏ j ∈ Finset.univ.erase i, truncatedDensity (blocks j) (q j+1) := by
  classical
  unfold correlationDensity
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  · simpa [corner, choices] using (layerDensity_eq_choices (blocks i) (q i+1)).symm
  · apply Finset.prod_congr rfl
    intro j hj
    have hjne : j ≠ i := (Finset.mem_erase.mp hj).1
    simp only [corner, if_neg hjne, choices, truncatedDensity, inv_subproduct]

lemma corner_abs {ι : Type*} [DecidableEq ι] (q : ι → ℕ) (i j : ι) (S : Finset ℕ) :
    |corner q i j S| ≤ 1 := by
  unfold corner
  split_ifs <;> simp

/-- Under a complete prime cover, the density main term is bounded by the
product-discrepancy cost. -/
theorem cover_inequality {ι : Type*} [Fintype ι] [DecidableEq ι]
    (blocks : ι → Finset ℕ) (hprime : ∀ i p, p ∈ blocks i → p.Prime)
    (hdisj : Pairwise (fun i j ↦ Disjoint (blocks i) (blocks j)))
    (q : ι → ℕ) (a N : ℕ) (hq : ∀ i, Odd (q i))
    (hcover : ∀ x ∈ Ico a (a+N), ∃ i p, p ∈ blocks i ∧ p ∣ x) :
    (N : ℝ) * sieveDensity blocks q ≤
      ((Fintype.card ι : ℝ) + 1) * ((Fintype.piFinset (choices blocks q)).card : ℝ) := by
  classical
  let T := choices blocks q
  let K : ℝ := (Fintype.piFinset T).card
  have hT : ∀ i S, S ∈ T i → S ⊆ blocks i := by
    intro i S hS
    exact Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hupper := correlation_discrepancy blocks hprime hdisj T hT upperCoeff
    (fun i S _ ↦ upperCoeff_abs i S) a N
  dsimp only [T] at hupper
  simp_rw [correlationPoint_upper, correlationDensity_upper] at hupper
  have hcorner (i : ι) := correlation_discrepancy blocks hprime hdisj T hT
    (corner q i) (fun j S _ ↦ corner_abs _ _ _ _) a N
  have hcorner' (i : ι) :
      (∑ x ∈ Ico a (a+N), layerPoint (blocks i) (q i+1) x *
        ∏ j ∈ Finset.univ.erase i, blockPoint (blocks j) (q j+1) x) ≤
      (N : ℝ) * (layerDensity (blocks i) (q i+1) *
        ∏ j ∈ Finset.univ.erase i, truncatedDensity (blocks j) (q j+1)) + K := by
    have hh := hcorner i
    dsimp only [T] at hh
    simp_rw [correlationPoint_corner, correlationDensity_corner] at hh
    have hh' := (abs_le.mp hh).2
    linarith
  have hcorners := Finset.sum_le_sum (s := (Finset.univ : Finset ι))
    (fun i _ ↦ hcorner' i)
  have hpointsum : (∑ x ∈ Ico a (a+N), sievePoint blocks q x) ≤ 0 := by
    apply Finset.sum_nonpos
    intro x hx
    obtain ⟨i, p, hp, hd⟩ := hcover x hx
    have hno : ¬ (∀ i p, p ∈ blocks i → ¬p ∣ x) := by
      intro h
      exact h i p hp hd
    have h := sievePoint_le_indicator blocks hprime q x hq
    simpa [hno] using h
  have hsum : (∑ x ∈ Ico a (a+N), sievePoint blocks q x) =
      (∑ x ∈ Ico a (a+N), ∏ i, blockPoint (blocks i) (q i+1) x) -
        ∑ i, ∑ x ∈ Ico a (a+N), layerPoint (blocks i) (q i+1) x *
          ∏ j ∈ Finset.univ.erase i, blockPoint (blocks j) (q j+1) x := by
    simp only [sievePoint, Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_comm
  rw [hsum] at hpointsum
  have hupper' := (abs_le.mp hupper).1
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum] at hcorners
  unfold sieveDensity
  rw [mul_sub]
  nlinarith

/-- A summable relative-error budget gives a positive density.  Here `D` is
an arbitrary positive denominator and `t i / D` is the relative error budget
of block `i`; the total budget is at most one half. -/
theorem sieveDensity_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (blocks : ι → Finset ℕ) (hprime : ∀ i p, p ∈ blocks i → p.Prime)
    (q : ι → ℕ) (hq : ∀ i, Odd (q i)) (E D : ℝ) (hE : 0 < E) (hD : 0 < D)
    (t : ι → ℝ) (ht0 : ∀ i, 0 ≤ t i) (htsum : 2 * (∑ i, t i) ≤ D)
    (hweight : ∀ i, weightedProduct (blocks i) ≤ E)
    (hpow : ∀ i, 2 * E^2 * D ≤ (2 : ℝ)^(q i+1) * t i) :
    1 ≤ 2 * (2*E)^(Fintype.card ι) * sieveDensity blocks q := by
  classical
  let U : ι → ℝ := fun i ↦ truncatedDensity (blocks i) (q i+1)
  let V : ι → ℝ := fun i ↦ layerDensity (blocks i) (q i+1)
  have htsum0 : 0 ≤ ∑ i, t i := Finset.sum_nonneg (fun i _ ↦ ht0 i)
  have htD (i : ι) : t i ≤ D := by
    have hti : t i ≤ ∑ j, t j :=
      Finset.single_le_sum (fun j _ ↦ ht0 j) (Finset.mem_univ i)
    linarith
  have hbase (i : ι) : 2 * E^2 ≤ (2 : ℝ)^(q i+1) := by
    have hh := (hpow i).trans (mul_le_mul_of_nonneg_left (htD i)
      (show (0 : ℝ) ≤ (2 : ℝ)^(q i+1) by positivity))
    exact le_of_mul_le_mul_right hh hD
  have hmain (i : ι) : 1 ≤ 2 * E * U i := by
    have h := truncatedDensity_lower (blocks i) (hprime i) (q i) E hE (hweight i)
      (hbase i)
    have hl := layerDensity_nonneg (blocks i) (q i+1)
    dsimp [U]
    rw [truncatedDensity_succ (blocks i) (q i) (hq i)]
    nlinarith
  have hU0 (i : ι) : 0 ≤ U i := by
    have h := hmain i
    nlinarith
  have hV0 (i : ι) : 0 ≤ V i := layerDensity_nonneg _ _
  have hratio (i : ι) : D * V i ≤ t i * U i := by
    have hgeo : (2 : ℝ)^(q i+1) * V i ≤ E :=
      (layerDensity_geometric (blocks i) (q i)).trans (hweight i)
    have hEV : E * (2 * E * D * V i) ≤ E * t i := by
      calc
        E * (2 * E * D * V i) = (2 * E^2 * D) * V i := by ring
        _ ≤ ((2 : ℝ)^(q i+1) * t i) * V i :=
          mul_le_mul_of_nonneg_right (hpow i) (hV0 i)
        _ = t i * ((2 : ℝ)^(q i+1) * V i) := by ring
        _ ≤ t i * E := mul_le_mul_of_nonneg_left hgeo (ht0 i)
        _ = E * t i := by ring
    have hDV : 2 * E * D * V i ≤ t i := le_of_mul_le_mul_left hEV hE
    have hUM := mul_le_mul_of_nonneg_left (hmain i) (ht0 i)
    have hh : (2 * E) * (D * V i) ≤ (2 * E) * (t i * U i) := by nlinarith
    exact le_of_mul_le_mul_left hh (by positivity)
  let Prod : ℝ := ∏ i, U i
  let Err : ℝ := ∑ i, V i * ∏ j ∈ Finset.univ.erase i, U j
  have hProd0 : 0 ≤ Prod := Finset.prod_nonneg (by intro i hi; exact hU0 i)
  have hErr0 : 0 ≤ Err := Finset.sum_nonneg (by
    intro i hi
    exact mul_nonneg (hV0 i) (Finset.prod_nonneg (by intro j hj; exact hU0 j)))
  have hsingle (i : ι) :
      D * (V i * ∏ j ∈ Finset.univ.erase i, U j) ≤ t i * Prod := by
    have hu := mul_le_mul_of_nonneg_right (hratio i)
      (Finset.prod_nonneg (s := Finset.univ.erase i) (by intro j hj; exact hU0 j))
    have hp := Finset.mul_prod_erase Finset.univ U (Finset.mem_univ i)
    calc
      D * (V i * ∏ j ∈ Finset.univ.erase i, U j) =
          (D * V i) * ∏ j ∈ Finset.univ.erase i, U j := by ring
      _ ≤ (t i * U i) * ∏ j ∈ Finset.univ.erase i, U j := hu
      _ = t i * (U i * ∏ j ∈ Finset.univ.erase i, U j) := by ring
      _ = t i * Prod := by rw [hp]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun i _ ↦ hsingle i)
  have hErr : 2 * Err ≤ Prod := by
    have hh : D * Err ≤ (∑ i, t i) * Prod := by
      simpa only [← Finset.mul_sum, ← Finset.sum_mul, Err] using hsum
    have hh' : D * (2 * Err) ≤ D * Prod := by
      have hm := mul_le_mul_of_nonneg_right htsum hProd0
      nlinarith
    exact le_of_mul_le_mul_left hh' hD
  have hprod : 1 ≤ (2*E)^(Fintype.card ι) * Prod := by
    have hh : (1 : ℝ) ≤ ∏ i, (2*E * U i) := by
      apply Finset.one_le_prod
      intro i hi
      exact hmain i
    rw [Finset.prod_mul_distrib] at hh
    simpa only [Finset.prod_const, Finset.card_univ] using hh
  have hD0 : 0 ≤ (2*E)^(Fintype.card ι) := by positivity
  have hmd : sieveDensity blocks q = Prod - Err := rfl
  rw [hmd]
  calc
    1 ≤ (2*E)^(Fintype.card ι) * Prod := hprod
    _ ≤ (2*E)^(Fintype.card ι) * (2 * (Prod - Err)) := by
      apply mul_le_mul_of_nonneg_left _ hD0
      linarith
    _ = 2 * (2*E)^(Fintype.card ι) * (Prod - Err) := by ring

/-- Finite variable-order multiblock criterion, with integer budgets. -/
theorem isBound_of_variable_blocks (k m E D H : ℕ) (q t : Fin m → ℕ)
    (hE : 0 < E) (hD : 0 < D) (hq : ∀ i, Odd (q i))
    (htsum : 2 * (∑ i, t i) ≤ D)
    (hpow : ∀ i, 2 * E^2 * D ≤ 2^(q i+1) * t i)
    (hpartition : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → P.card ≤ k →
      ∃ blocks : Fin m → Finset ℕ,
        (∀ i p, p ∈ blocks i → p.Prime) ∧
        Pairwise (fun i j ↦ Disjoint (blocks i) (blocks j)) ∧
        P ⊆ Finset.univ.biUnion blocks ∧
        (∀ i, weightedProduct (blocks i) ≤ (E : ℝ)) ∧
        (Fintype.piFinset (choices blocks q)).card ≤ H) :
    IsJacobsthalBound k (2 * (2*E)^m * ((m+1)*H + 1)) := by
  classical
  let N := 2 * (2*E)^m * ((m+1)*H + 1)
  apply (int_iff_nat_starts k N).mpr
  intro n hn hncard a
  by_contra hno
  let P := n.primeFactors
  have hP : ∀ p ∈ P, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  obtain ⟨blocks, hprime, hdisj, hsub, hweight, hchoices⟩ := hpartition P hP hncard
  have hcov : ∀ x ∈ Ico a (a+N), ∃ i p, p ∈ blocks i ∧ p ∣ x := by
    intro x hx
    obtain ⟨p, hp, hd⟩ := interval_prime_cover n a N hn hno x hx
    obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp (hsub hp)
    exact ⟨i, p, hpi, hd⟩
  have hpowR (i : Fin m) : 2 * (E : ℝ)^2 * D ≤ (2 : ℝ)^(q i+1) * t i := by
    exact_mod_cast hpow i
  have hsumR : 2 * (∑ i, (t i : ℝ)) ≤ D := by exact_mod_cast htsum
  have hER : (0 : ℝ) < E := by exact_mod_cast hE
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hMD := sieveDensity_lower blocks hprime q hq E D hER hDR
    (fun i ↦ (t i : ℝ)) (fun i ↦ Nat.cast_nonneg (t i)) hsumR hweight hpowR
  simp only [Fintype.card_fin] at hMD
  have hcover := cover_inequality blocks hprime hdisj q a N hq hcov
  simp only [Fintype.card_fin] at hcover
  have hchoiceR : ((Fintype.piFinset (choices blocks q)).card : ℝ) ≤ H := by
    exact_mod_cast hchoices
  have hcover' : (N : ℝ) * sieveDensity blocks q ≤ ((m : ℝ) + 1) * H := by
    have hm := mul_le_mul_of_nonneg_left hchoiceR (show (0 : ℝ) ≤ (m : ℝ)+1 by positivity)
    linarith
  let X : ℝ := ((m : ℝ)+1) * H + 1
  let F : ℝ := 2 * (2 * (E : ℝ))^m
  have hX0 : 0 ≤ X := by dsimp [X]; positivity
  have hF : 1 ≤ F * sieveDensity blocks q := by simpa only [F] using hMD
  have hNX : (N : ℝ) = F * X := by
    simp only [N, F, X, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hNX' : X ≤ (N : ℝ) * sieveDensity blocks q := by
    calc
      X ≤ X * (F * sieveDensity blocks q) := le_mul_of_one_le_right hX0 hF
      _ = (N : ℝ) * sieveDensity blocks q := by rw [hNX]; ring
  dsimp [X] at hNX'
  linarith

end Erdos970Variable
