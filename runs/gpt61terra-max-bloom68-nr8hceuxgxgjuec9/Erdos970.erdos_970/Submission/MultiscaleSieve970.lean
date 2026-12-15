import Submission.MultiscaleCorrelation970

/-!
# A finite multiblock Bonferroni sieve

A nonnegative even upper polynomial is corrected by one even layer per block.
The interval discrepancy is controlled by the product of the block subset
counts, independent of the positions or sizes of the primes.
-/

open Finset
open scoped BigOperators
open Erdos970 Erdos970Audit Erdos970Kanold Erdos970Quasi

namespace Erdos970Multiscale

/-- The reciprocal mass of one exact subset-size layer. -/
noncomputable def layerDensity (P : Finset ℕ) (r : ℕ) : ℝ :=
  ∑ S ∈ P.powersetCard r, ∏ p ∈ S, (p : ℝ)⁻¹

/-- All small subset choices for each block. -/
def blockChoices {ι : Type*} (blocks : ι → Finset ℕ) (r : ℕ) :
    ι → Finset (Finset ℕ) := fun i ↦ smallSubsets (blocks i) r

/-- Alternating inclusion-exclusion coefficients. -/
def upperCoeff {ι : Type*} (_i : ι) (S : Finset ℕ) : ℝ := (-1 : ℝ)^S.card

/-- The exact-layer coefficient in one distinguished block, and upper
coefficients in every other block. -/
def cornerCoeff {ι : Type*} [DecidableEq ι] (r : ℕ) (i j : ι) (S : Finset ℕ) : ℝ :=
  if j = i then (if S.card = r then 1 else 0) else (-1 : ℝ)^S.card

lemma inv_subproduct (S : Finset ℕ) : ((subproduct S : ℕ) : ℝ)⁻¹ =
    ∏ p ∈ S, (p : ℝ)⁻¹ := by
  simp only [Finset.prod_inv_distrib, subproduct, Nat.cast_prod]

lemma layerPoint_eq_choices (P : Finset ℕ) (r x : ℕ) :
    layerPoint P r x = ∑ S ∈ smallSubsets P r,
      (if S.card = r then (1 : ℝ) else 0) *
        (if subproduct S ∣ x then 1 else 0) := by
  classical
  unfold layerPoint
  simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  congr 1
  ext S
  simp only [Finset.mem_powersetCard, Finset.mem_filter, smallSubsets,
    Finset.mem_powerset]
  constructor
  · rintro ⟨⟨hs, hc⟩, hd⟩
    exact ⟨⟨⟨hs, by omega⟩, hc⟩, hd⟩
  · rintro ⟨⟨⟨hs, _⟩, hc⟩, hd⟩
    exact ⟨⟨hs, hc⟩, hd⟩

lemma layerDensity_eq_choices (P : Finset ℕ) (r : ℕ) :
    layerDensity P r = ∑ S ∈ smallSubsets P r,
      (if S.card = r then (1 : ℝ) else 0) * ((subproduct S : ℝ)⁻¹) := by
  classical
  unfold layerDensity
  simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, inv_subproduct]
  congr 1
  ext S
  simp only [Finset.mem_powersetCard, Finset.mem_filter, smallSubsets,
    Finset.mem_powerset]
  constructor
  · rintro ⟨hs, hc⟩
    exact ⟨⟨hs, by omega⟩, hc⟩
  · rintro ⟨⟨hs, _⟩, hc⟩
    exact ⟨hs, hc⟩

lemma correlationPoint_upper {ι : Type*} [Fintype ι] [DecidableEq ι]
    (blocks : ι → Finset ℕ) (r x : ℕ) :
    correlationPoint (blockChoices blocks r) upperCoeff x =
      ∏ i, blockPoint (blocks i) r x := rfl

lemma correlationDensity_upper {ι : Type*} [Fintype ι] [DecidableEq ι]
    (blocks : ι → Finset ℕ) (r : ℕ) :
    correlationDensity (blockChoices blocks r) upperCoeff =
      ∏ i, truncatedDensity (blocks i) r := by
  unfold correlationDensity truncatedDensity blockChoices upperCoeff
  simp only [inv_subproduct]

lemma correlationPoint_corner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (blocks : ι → Finset ℕ) (r x : ℕ) (i : ι) :
    correlationPoint (blockChoices blocks r) (cornerCoeff r i) x =
      layerPoint (blocks i) r x *
        ∏ j ∈ Finset.univ.erase i, blockPoint (blocks j) r x := by
  classical
  unfold correlationPoint
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  · simpa [cornerCoeff, blockChoices] using (layerPoint_eq_choices (blocks i) r x).symm
  · apply Finset.prod_congr rfl
    intro j hj
    have hjne : j ≠ i := (Finset.mem_erase.mp hj).1
    simp only [cornerCoeff, if_neg hjne, blockChoices, blockPoint]

lemma correlationDensity_corner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (blocks : ι → Finset ℕ) (r : ℕ) (i : ι) :
    correlationDensity (blockChoices blocks r) (cornerCoeff r i) =
      layerDensity (blocks i) r *
        ∏ j ∈ Finset.univ.erase i, truncatedDensity (blocks j) r := by
  classical
  unfold correlationDensity
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  · simpa [cornerCoeff, blockChoices] using (layerDensity_eq_choices (blocks i) r).symm
  · apply Finset.prod_congr rfl
    intro j hj
    have hjne : j ≠ i := (Finset.mem_erase.mp hj).1
    simp only [cornerCoeff, if_neg hjne, blockChoices, truncatedDensity, inv_subproduct]

lemma upperCoeff_abs {ι : Type*} (i : ι) (S : Finset ℕ) : |upperCoeff i S| ≤ 1 := by
  simp [upperCoeff]

lemma cornerCoeff_abs {ι : Type*} [DecidableEq ι] (r : ℕ) (i j : ι) (S : Finset ℕ) :
    |cornerCoeff r i j S| ≤ 1 := by
  unfold cornerCoeff
  split_ifs <;> simp

/-- The expected value of the pointwise multiblock lower polynomial. -/
noncomputable def multiDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (blocks : ι → Finset ℕ) (r : ℕ) : ℝ :=
  (∏ i, truncatedDensity (blocks i) r) -
    ∑ i, layerDensity (blocks i) r *
      ∏ j ∈ Finset.univ.erase i, truncatedDensity (blocks j) r

/-- Under a complete prime cover, the lower main term is at most the total
correlation discrepancy. -/
theorem multi_cover_inequality {ι : Type*} [Fintype ι] [DecidableEq ι]
    (blocks : ι → Finset ℕ) (hprime : ∀ i p, p ∈ blocks i → p.Prime)
    (hdisj : Pairwise (fun i j ↦ Disjoint (blocks i) (blocks j)))
    (q a N : ℕ) (hq : Odd q)
    (hcover : ∀ x ∈ Ico a (a+N), ∃ i p, p ∈ blocks i ∧ p ∣ x) :
    (N : ℝ) * multiDensity blocks (q+1) ≤
      ((Fintype.card ι : ℝ) + 1) *
        ((Fintype.piFinset (blockChoices blocks (q+1))).card : ℝ) := by
  classical
  let T := blockChoices blocks (q+1)
  let K : ℝ := (Fintype.piFinset T).card
  have hT : ∀ i S, S ∈ T i → S ⊆ blocks i := by
    intro i S hS
    exact Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hupper := correlation_discrepancy blocks hprime hdisj T hT upperCoeff
    (fun i S _ ↦ upperCoeff_abs i S) a N
  dsimp only [T] at hupper
  simp_rw [correlationPoint_upper, correlationDensity_upper] at hupper
  have hcorner (i : ι) := correlation_discrepancy blocks hprime hdisj T hT
    (cornerCoeff (q+1) i) (fun j S _ ↦ cornerCoeff_abs _ _ _ _) a N
  have hcorner' (i : ι) :
      (∑ x ∈ Ico a (a+N), layerPoint (blocks i) (q+1) x *
        ∏ j ∈ Finset.univ.erase i, blockPoint (blocks j) (q+1) x) ≤
      (N : ℝ) * (layerDensity (blocks i) (q+1) *
        ∏ j ∈ Finset.univ.erase i, truncatedDensity (blocks j) (q+1)) + K := by
    have hh := hcorner i
    dsimp only [T] at hh
    simp_rw [correlationPoint_corner, correlationDensity_corner] at hh
    have hh' := (abs_le.mp hh).2
    linarith
  have hcorners := Finset.sum_le_sum (s := (Finset.univ : Finset ι))
    (fun i _ ↦ hcorner' i)
  have hpointsum : (∑ x ∈ Ico a (a+N), multiPoint blocks q x) ≤ 0 := by
    apply Finset.sum_nonpos
    intro x hx
    obtain ⟨i, p, hp, hd⟩ := hcover x hx
    have hno : ¬ (∀ i p, p ∈ blocks i → ¬p ∣ x) := by
      intro h
      exact h i p hp hd
    have h := multiPoint_le_indicator blocks hprime q x hq
    simpa [hno] using h
  have hsum : (∑ x ∈ Ico a (a+N), multiPoint blocks q x) =
      (∑ x ∈ Ico a (a+N), ∏ i, blockPoint (blocks i) (q+1) x) -
        ∑ i, ∑ x ∈ Ico a (a+N), layerPoint (blocks i) (q+1) x *
          ∏ j ∈ Finset.univ.erase i, blockPoint (blocks j) (q+1) x := by
    simp only [multiPoint, Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_comm
  rw [hsum] at hpointsum
  have hupper' := (abs_le.mp hupper).1
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum] at hcorners
  unfold multiDensity
  rw [mul_sub]
  nlinarith

lemma layerDensity_nonneg (P : Finset ℕ) (r : ℕ) : 0 ≤ layerDensity P r := by
  unfold layerDensity
  apply Finset.sum_nonneg
  intro S hS
  exact Finset.prod_nonneg (by intro p hp; positivity)

lemma layerDensity_le_omitted (P : Finset ℕ) (q : ℕ) :
    layerDensity P (q+1) ≤ omittedMass P q := by
  unfold layerDensity omittedMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro S hS
    have hs := Finset.mem_powersetCard.mp hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs.1, by omega⟩
  · intro S hS hn
    exact Finset.prod_nonneg (by intro p hp; positivity)

lemma layerDensity_geometric (P : Finset ℕ) (q : ℕ) :
    (2 : ℝ)^(q+1) * layerDensity P (q+1) ≤ weightedProduct P := by
  have h := mul_le_mul_of_nonneg_left (layerDensity_le_omitted P q)
    (show (0 : ℝ) ≤ (2 : ℝ)^(q+1) by positivity)
  exact h.trans (omittedMass_geometric P q)

lemma truncatedDensity_succ (P : Finset ℕ) (q : ℕ) (hq : Odd q) :
    truncatedDensity P (q+1) = truncatedDensity P q + layerDensity P (q+1) := by
  classical
  have hunion : smallSubsets P (q+1) = smallSubsets P q ∪ P.powersetCard (q+1) := by
    ext S
    simp only [smallSubsets, Finset.mem_filter, Finset.mem_powerset,
      Finset.mem_union, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hsub, hle⟩
      by_cases hc : S.card ≤ q
      · exact Or.inl ⟨hsub, hc⟩
      · exact Or.inr ⟨hsub, by omega⟩
    · rintro (⟨hsub, hle⟩ | ⟨hsub, heq⟩)
      · exact ⟨hsub, by omega⟩
      · exact ⟨hsub, by omega⟩
  have hdisj : Disjoint (smallSubsets P q) (P.powersetCard (q+1)) := by
    apply Finset.disjoint_left.mpr
    intro S hs ht
    have hle := (Finset.mem_filter.mp hs).2
    have heq := (Finset.mem_powersetCard.mp ht).2
    omega
  unfold truncatedDensity layerDensity
  rw [hunion, Finset.sum_union hdisj]
  congr 1
  apply Finset.sum_congr rfl
  intro S hs
  rw [(Finset.mem_powersetCard.mp hs).2, hq.add_one.neg_one_pow]
  simp

/-- Uniform lower bound for the multiblock main term. -/
theorem multiDensity_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (blocks : ι → Finset ℕ) (hprime : ∀ i p, p ∈ blocks i → p.Prime)
    (q : ℕ) (hq : Odd q) (E : ℝ) (hE : 0 < E)
    (hweight : ∀ i, weightedProduct (blocks i) ≤ E)
    (hpow : 4 * ((Fintype.card ι : ℝ) + 1) * E^2 ≤ (2 : ℝ)^(q+1)) :
    1 ≤ 2 * (2*E)^(Fintype.card ι) * multiDensity blocks (q+1) := by
  classical
  let C : ℝ := Fintype.card ι
  let U : ι → ℝ := fun i ↦ truncatedDensity (blocks i) (q+1)
  let V : ι → ℝ := fun i ↦ layerDensity (blocks i) (q+1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbase : 2 * E^2 ≤ (2 : ℝ)^(q+1) := by
    have hp := mul_nonneg hC (sq_nonneg E)
    nlinarith
  have hmain (i : ι) : 1 ≤ 2 * E * U i := by
    have h := truncatedDensity_lower (blocks i) (hprime i) q E hE (hweight i) hbase
    have hl := layerDensity_nonneg (blocks i) (q+1)
    dsimp [U]
    rw [truncatedDensity_succ (blocks i) q hq]
    nlinarith
  have hU0 (i : ι) : 0 ≤ U i := by
    have h := hmain i
    nlinarith
  have hV0 (i : ι) : 0 ≤ V i := layerDensity_nonneg _ _
  have hratio (i : ι) : 2 * (C+1) * V i ≤ U i := by
    have hgeo := layerDensity_geometric (blocks i) q
    have hmul := mul_le_mul_of_nonneg_right hpow (hV0 i)
    have h1 : E * (4 * (C+1) * E * V i) ≤ E * 1 := by
      dsimp [V] at hmul ⊢
      nlinarith [hweight i]
    have h2 : 4 * (C+1) * E * V i ≤ 1 := le_of_mul_le_mul_left h1 hE
    have h3 : (2 * E) * (2 * (C+1) * V i) ≤ (2 * E) * U i := by
      nlinarith [hmain i]
    exact le_of_mul_le_mul_left h3 (by positivity)
  let Prod : ℝ := ∏ i, U i
  let Err : ℝ := ∑ i, V i * ∏ j ∈ Finset.univ.erase i, U j
  have hProd0 : 0 ≤ Prod := Finset.prod_nonneg (by intro i hi; exact hU0 i)
  have hErr0 : 0 ≤ Err := Finset.sum_nonneg (by
    intro i hi
    exact mul_nonneg (hV0 i) (Finset.prod_nonneg (by intro j hj; exact hU0 j)))
  have hsingle (i : ι) :
      2 * (C+1) * (V i * ∏ j ∈ Finset.univ.erase i, U j) ≤ Prod := by
    have hu := mul_le_mul_of_nonneg_right (hratio i)
      (Finset.prod_nonneg (s := Finset.univ.erase i) (by intro j hj; exact hU0 j))
    have hp := Finset.mul_prod_erase Finset.univ U (Finset.mem_univ i)
    dsimp [Prod]
    nlinarith
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun i _ ↦ hsingle i)
  have hErr : 2 * Err ≤ Prod := by
    have hh : 2 * (C+1) * Err ≤ C * Prod := by
      simpa only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C, Err]
        using hsum
    have hh' : (C+1) * (2 * Err) ≤ (C+1) * Prod := by
      nlinarith
    exact le_of_mul_le_mul_left hh' (by positivity)
  have hprod : 1 ≤ (2*E)^(Fintype.card ι) * Prod := by
    have hh : (1 : ℝ) ≤ ∏ i, (2*E * U i) := by
      apply Finset.one_le_prod
      intro i hi
      exact hmain i
    rw [Finset.prod_mul_distrib] at hh
    simpa only [Finset.prod_const, Finset.card_univ] using hh
  have hD0 : 0 ≤ (2*E)^(Fintype.card ι) := by positivity
  have hmd : multiDensity blocks (q+1) = Prod - Err := rfl
  rw [hmd]
  calc
    1 ≤ (2*E)^(Fintype.card ι) * Prod := hprod
    _ ≤ (2*E)^(Fintype.card ι) * (2 * (Prod - Err)) := by
      apply mul_le_mul_of_nonneg_left _ hD0
      linarith
    _ = 2 * (2*E)^(Fintype.card ι) * (Prod - Err) := by ring

/-- An abstract finite multiscale criterion.  `H` is a uniform bound on the
number of tuples of retained subsets across all blocks. -/
theorem isBound_of_multiblock (k m E q H : ℕ) (hE : 0 < E) (hq : Odd q)
    (hpow : 4 * (m+1) * E^2 ≤ 2^(q+1))
    (hpartition : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → P.card ≤ k →
      ∃ blocks : Fin m → Finset ℕ,
        (∀ i p, p ∈ blocks i → p.Prime) ∧
        Pairwise (fun i j ↦ Disjoint (blocks i) (blocks j)) ∧
        P ⊆ Finset.univ.biUnion blocks ∧
        (∀ i, weightedProduct (blocks i) ≤ (E : ℝ)) ∧
        (Fintype.piFinset (blockChoices blocks (q+1))).card ≤ H) :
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
  have hpowR : 4 * ((Fintype.card (Fin m) : ℝ) + 1) * (E : ℝ)^2 ≤
      (2 : ℝ)^(q+1) := by
    simp only [Fintype.card_fin]
    exact_mod_cast hpow
  have hER : (0 : ℝ) < E := by exact_mod_cast hE
  have hMD := multiDensity_lower blocks hprime q hq E hER hweight hpowR
  simp only [Fintype.card_fin] at hMD
  have hcover := multi_cover_inequality blocks hprime hdisj q a N hq hcov
  simp only [Fintype.card_fin] at hcover
  have hchoiceR : ((Fintype.piFinset (blockChoices blocks (q+1))).card : ℝ) ≤ H := by
    exact_mod_cast hchoices
  have hcover' : (N : ℝ) * multiDensity blocks (q+1) ≤ ((m : ℝ) + 1) * H := by
    have hm := mul_le_mul_of_nonneg_left hchoiceR (show (0 : ℝ) ≤ (m : ℝ)+1 by positivity)
    linarith
  let X : ℝ := ((m : ℝ)+1) * H + 1
  let D : ℝ := 2 * (2 * (E : ℝ))^m
  have hX0 : 0 ≤ X := by dsimp [X]; positivity
  have hD : 1 ≤ D * multiDensity blocks (q+1) := by simpa only [D] using hMD
  have hNX : (N : ℝ) = D * X := by
    simp only [N, D, X, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hNX' : X ≤ (N : ℝ) * multiDensity blocks (q+1) := by
    calc
      X ≤ X * (D * multiDensity blocks (q+1)) := le_mul_of_one_le_right hX0 hD
      _ = (N : ℝ) * multiDensity blocks (q+1) := by rw [hNX]; ring
  dsimp [X] at hNX'
  linarith

end Erdos970Multiscale
