import Submission.GPY.CollisionSubsetAverage
import Submission.GPY.SingularSecondCRT

/-!
# Gallagher's mean singular-series theorem

For each fixed tuple size `k`, the singular series summed over the `k`-element
subsets of `{1,...,H}` is asymptotic to `H^k/k!`.  The proof combines the
fixed-cutoff exact CRT average, a uniform cutoff second-moment bound, and
an elementary mean-square estimate for the large-prime collision tail.
No prime number theorem or Bombieri--Vinogradov theorem is used.
-/

open Filter Real Finset
open scoped Topology BigOperators

namespace GPY.Gallagher

open GPY.SingularLocal GPY.SingularBoxes GPY.SingularDistinct GPY.SubsetCounting
open GPY.SingularSubsets GPY.SingularConvergence GPY.SingularLower GPY.GallagherLower
open GPY.SingularSecondMoment GPY.SingularSecondCRT GPY.SingularCollision
open GPY.CollisionAverage GPY.CollisionSubsetAverage GPY.DivisorSquareTail

/-- The normalized mean of the finite small-prime cutoff. -/
noncomputable def cutoffSubsetMean (H k Y : ℕ) : ℝ :=
  (∑ S ∈ (Finset.Icc 1 H).powersetCard k, cutoff S Y) / (H : ℝ) ^ k

/-- The cutoff-weighted excess of the collision majorant. -/
noncomputable def collisionCrossMean (H k Y : ℕ) : ℝ :=
  (∑ S ∈ (Finset.Icc 1 H).powersetCard k,
    cutoff S Y * (collisionMajorant S Y - 1)) / (H : ℝ) ^ k

theorem collisionCrossMean_nonneg (H k Y : ℕ) : 0 ≤ collisionCrossMean H k Y := by
  unfold collisionCrossMean
  apply div_nonneg _ (pow_nonneg (Nat.cast_nonneg H) k)
  apply Finset.sum_nonneg
  intro S hS
  exact mul_nonneg (cutoff_nonneg S Y) (sub_nonneg.mpr (collisionMajorant_ge_one S Y))

/-- The singular-series mean is no larger than the cutoff mean plus the
cutoff-weighted collision excess. -/
theorem singularSubsetMean_le_cutoff_add_cross (H k Y : ℕ)
    (hY2 : 2 ≤ Y) (hYk : k ≤ Y) :
    singularSubsetMean H k ≤ cutoffSubsetMean H k Y + collisionCrossMean H k Y := by
  classical
  let P := (Finset.Icc 1 H).powersetCard k
  have heach (S : Finset ℕ) (hS : S ∈ P) :
      singularSeries S ≤ cutoff S Y + cutoff S Y * (collisionMajorant S Y - 1) := by
    have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have h := singularSeries_le_cutoff_collisionMajorant S Y hY2 (by simpa [hcard] using hYk)
    calc
      _ ≤ cutoff S Y * collisionMajorant S Y := h
      _ = _ := by ring
  have hsum := Finset.sum_le_sum heach
  have hdiv := div_le_div_of_nonneg_right hsum (pow_nonneg (Nat.cast_nonneg H) k)
  change (∑ S ∈ P, singularSeries S) / (H : ℝ) ^ k ≤
    (∑ S ∈ P, cutoff S Y) / (H : ℝ) ^ k +
      (∑ S ∈ P, cutoff S Y * (collisionMajorant S Y - 1)) / (H : ℝ) ^ k
  rw [← add_div, ← Finset.sum_add_distrib]
  exact hdiv

/-- Finite Cauchy--Schwarz bounds the squared cross error by the product of
the two normalized square means. -/
theorem collisionCrossMean_sq_le (H k Y : ℕ) :
    collisionCrossMean H k Y ^ 2 ≤
      cutoffSquareSubsetMean H k Y * collisionSquareSubsetMean H k Y := by
  classical
  let P := (Finset.Icc 1 H).powersetCard k
  let f : Finset ℕ → ℝ := fun S => cutoff S Y
  let g : Finset ℕ → ℝ := fun S => collisionMajorant S Y - 1
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq P f g
  have hden : 0 ≤ ((H : ℝ) ^ k) ^ 2 := sq_nonneg _
  have hdiv := div_le_div_of_nonneg_right hCS hden
  change ((∑ S ∈ P, f S * g S) / (H : ℝ) ^ k) ^ 2 ≤
    ((∑ S ∈ P, f S ^ 2) / (H : ℝ) ^ k) *
      ((∑ S ∈ P, g S ^ 2) / (H : ℝ) ^ k)
  rw [div_pow]
  calc
    _ ≤ ((∑ S ∈ P, f S ^ 2) * (∑ S ∈ P, g S ^ 2)) / ((H : ℝ) ^ k) ^ 2 := hdiv
    _ = _ := by ring

/-- For every `ε>0`, some finite cutoff has eventually less than `ε`
cutoff-weighted collision error.  The cutoff is selected after `ε` and
before `H`; no uniform-in-cutoff box threshold is assumed. -/
theorem exists_cutoff_eventually_cross_lt (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Y : ℕ, 2 ≤ Y ∧ k ≤ Y ∧
      ∀ᶠ H : ℕ in atTop, collisionCrossMean H k Y < ε := by
  let A := collisionConstant k
  let K : ℝ := 2 * secondBound k
  let t : ℝ := ε ^ 2 / K
  have hK : 0 < K := by dsimp [K]; linarith [secondBound_pos k]
  have ht : 0 < t := by dsimp [t]; positivity
  have hYlim : Tendsto (fun Y : ℕ => (k : ℝ) ^ 2 * squareTail A (Y - 1))
      atTop (𝓝 0) := by
    simpa using (tendsto_squareTail_pred_zero A).const_mul ((k : ℝ) ^ 2)
  have hgood := hYlim.eventually (Iio_mem_nhds (half_pos ht))
  obtain ⟨Y, hYgood, hYlarge⟩ := (hgood.and (eventually_ge_atTop (max 2 k))).exists
  have hY2 : 2 ≤ Y := (le_max_left 2 k).trans hYlarge
  have hYk : k ≤ Y := (le_max_right 2 k).trans hYlarge
  have hYlt : (k : ℝ) ^ 2 * squareTail A (Y - 1) < t :=
    hYgood.trans (half_lt_self ht)
  have hHlim : Tendsto (fun H : ℕ => (k : ℝ) ^ 2 * finiteTailBound A Y H)
      atTop (𝓝 ((k : ℝ) ^ 2 * squareTail A (Y - 1))) :=
    (tendsto_finiteTailBound A Y).const_mul ((k : ℝ) ^ 2)
  have hHgood := hHlim.eventually (Iio_mem_nhds hYlt)
  have hcut := eventually_cutoffSquareSubsetMean_le Y k
  refine ⟨Y, hY2, hYk, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hHgood, hcut] with H hH hbound hcutH
  have hHpos : 0 < H := by omega
  have hcoll : collisionSquareSubsetMean H k Y ≤
      (k : ℝ) ^ 2 * finiteTailBound A Y H := collisionSquareSubsetMean_le H k Y hHpos hY2
  have hcollsmall : collisionSquareSubsetMean H k Y < t := hcoll.trans_lt hbound
  have hcoll0 : 0 ≤ collisionSquareSubsetMean H k Y := collisionSquareSubsetMean_nonneg H k Y
  have hcutK : cutoffSquareSubsetMean H k Y ≤ K := hcutH
  have hCS := collisionCrossMean_sq_le H k Y
  have hprod : cutoffSquareSubsetMean H k Y * collisionSquareSubsetMean H k Y ≤
      K * collisionSquareSubsetMean H k Y := mul_le_mul_of_nonneg_right hcutK hcoll0
  have hstrict : K * collisionSquareSubsetMean H k Y < K * t :=
    mul_lt_mul_of_pos_left hcollsmall hK
  have hKt : K * t = ε ^ 2 := by dsimp [t]; field_simp
  have hsq : collisionCrossMean H k Y ^ 2 < ε ^ 2 := by
    rw [← hKt]
    exact (hCS.trans hprod).trans_lt hstrict
  have hcross0 := collisionCrossMean_nonneg H k Y
  nlinarith

/-- Upper half of Gallagher's theorem. -/
theorem eventually_singularSubsetMean_lt (k : ℕ) (c : ℝ)
    (hc : 1 / (k.factorial : ℝ) < c) :
    ∀ᶠ H : ℕ in atTop, singularSubsetMean H k < c := by
  let a : ℝ := 1 / (k.factorial : ℝ)
  let ε : ℝ := (c - a) / 2
  have hε : 0 < ε := by dsimp [ε, a]; linarith
  obtain ⟨Y, hY2, hYk, hcross⟩ := exists_cutoff_eventually_cross_lt k ε hε
  have hcut := tendsto_cutoff_subset_mean Y k
  have hcutgood := hcut.eventually (Iio_mem_nhds (show a < a + ε by linarith))
  filter_upwards [hcutgood, hcross] with H hcutH hcrossH
  have hbase := singularSubsetMean_le_cutoff_add_cross H k Y hY2 hYk
  change cutoffSubsetMean H k Y < a + ε at hcutH
  dsimp [ε] at *
  linarith

/-- **Gallagher's singular-series mean theorem, subset form.** For each
fixed `k`, the sum of the full singular series over `k`-element subsets of
`{1,...,H}`, divided by `H^k`, tends to `1/k!`. -/
theorem tendsto_singularSubsetMean (k : ℕ) :
    Tendsto (fun H : ℕ => singularSubsetMean H k) atTop
      (𝓝 (1 / (k.factorial : ℝ))) := by
  apply tendsto_order.2
  constructor
  · intro c hc
    exact eventually_singularSubsetMean_gt k c hc
  · intro c hc
    exact eventually_singularSubsetMean_lt k c hc

/-- Ordered-distinct-tuple form: the mean tends to exactly `1`. -/
theorem tendsto_ordered_singularSeries_mean (k : ℕ) :
    Tendsto (fun H : ℕ =>
      (∑ x ∈ distinctTuples H k,
        singularSeries ((tupleSet x).map (windowEmbedding H))) / (H : ℝ) ^ k)
      atTop (𝓝 1) := by
  have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero k)
  have hlim := (tendsto_singularSubsetMean k).const_mul (k.factorial : ℝ)
  have hone : (k.factorial : ℝ) * (1 / (k.factorial : ℝ)) = 1 := by field_simp
  rw [hone] at hlim
  apply hlim.congr'
  filter_upwards [] with H
  rw [sum_distinct_eq_factorial_sum_window H k singularSeries]
  simp [singularSubsetMean, mul_div_assoc]

#print axioms singularSubsetMean_le_cutoff_add_cross
#print axioms collisionCrossMean_sq_le
#print axioms exists_cutoff_eventually_cross_lt
#print axioms eventually_singularSubsetMean_lt
#print axioms tendsto_singularSubsetMean
#print axioms tendsto_ordered_singularSeries_mean

end GPY.Gallagher
