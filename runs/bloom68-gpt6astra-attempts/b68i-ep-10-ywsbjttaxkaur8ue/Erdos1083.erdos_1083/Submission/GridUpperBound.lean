/-
Copyright 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FormalConjecturesUtil

/-!
# Grid upper bounds for minimal distinct distances

We embed the integer box `{0, ..., k - 1}^d` into Euclidean space. Its nonzero squared
distances are natural numbers between `1` and `d * (k - 1)^2`. Taking a subset of any
prescribed cardinality at most `k^d` gives the elementary grid upper bound.

For `d ≥ 1`, a ceiling-root choice of `k` yields the uniform estimate
`minimalDistinctDistances (EuclideanSpace ℝ (Fin d)) n ≤ d * n^(2/d)` after casting
to the reals. Consequently, for every `ε > 0`, this minimum is eventually at most
`n^(2/d + ε)`.

These are unconditional upper bounds, independent of any distinct-distance conjecture.
No matching lower bound or two-sided asymptotic is asserted here.
-/

open scoped BigOperators
open Filter

namespace GridUpperBound

/-- The Euclidean point represented by a tuple of integers in `Fin k`. -/
def gridPoint {d k : ℕ} (x : Fin d → Fin k) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => ((x i).val : ℝ))

@[simp]
theorem gridPoint_apply {d k : ℕ} (x : Fin d → Fin k) (i : Fin d) :
    gridPoint x i = ((x i).val : ℝ) := rfl

/-- Distinct grid tuples give distinct Euclidean points. -/
theorem gridPoint_injective {d k : ℕ} :
    Function.Injective (gridPoint (d := d) (k := k)) := by
  intro x y h
  funext i
  apply Fin.ext
  have hi := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z i) h
  change ((x i).val : ℝ) = ((y i).val : ℝ) at hi
  exact_mod_cast hi

/-- The full finite integer grid in Euclidean `d`-space. -/
noncomputable def grid (d k : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact Finset.univ.image (gridPoint (d := d) (k := k))

@[simp]
theorem card_grid (d k : ℕ) : (grid d k).card = k ^ d := by
  classical
  rw [grid, Finset.card_image_of_injective _ gridPoint_injective]
  simp

/-- Squared distance on grid tuples, computed entirely in the natural numbers. -/
def squaredGridDistance {d k : ℕ} (x y : Fin d → Fin k) : ℕ :=
  ∑ i, (Int.natAbs ((x i).val - (y i).val : ℤ)) ^ 2

/-- Euclidean squared distances on the grid are natural numbers. -/
theorem dist_sq_gridPoint {d k : ℕ} (x y : Fin d → Fin k) :
    dist (gridPoint x) (gridPoint y) ^ 2 = (squaredGridDistance x y : ℝ) := by
  simp [EuclideanSpace.dist_sq_eq, squaredGridDistance, Real.dist_eq, Int.cast_abs]

/-- Every grid distance is the square root of its natural-valued squared distance. -/
theorem dist_gridPoint {d k : ℕ} (x y : Fin d → Fin k) :
    dist (gridPoint x) (gridPoint y) = Real.sqrt (squaredGridDistance x y : ℝ) := by
  rw [← dist_sq_gridPoint, Real.sqrt_sq (dist_nonneg)]

/-- Coordinate differences are at most `k - 1`, so squared distances are at most
`d * (k - 1)^2`. This also handles the degenerate grids. -/
theorem squaredGridDistance_le {d k : ℕ} (x y : Fin d → Fin k) :
    squaredGridDistance x y ≤ d * (k - 1) ^ 2 := by
  unfold squaredGridDistance
  calc
    (∑ i, (Int.natAbs ((x i).val - (y i).val : ℤ)) ^ 2)
        ≤ ∑ _i : Fin d, (k - 1) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Nat.pow_le_pow_left
      apply Int.natAbs_coe_sub_coe_le_of_le <;> omega
    _ = d * (k - 1) ^ 2 := by simp

/-- Off the diagonal, the squared distance is a positive integer. -/
theorem squaredGridDistance_pos {d k : ℕ} {x y : Fin d → Fin k} (hxy : x ≠ y) :
    0 < squaredGridDistance x y := by
  have hdist : 0 < dist (gridPoint x) (gridPoint y) :=
    dist_pos.mpr (fun h => hxy (gridPoint_injective h))
  have hsq : (0 : ℝ) < (squaredGridDistance x y : ℝ) := by
    rw [← dist_sq_gridPoint]
    exact sq_pos_of_pos hdist
  exact_mod_cast hsq

/-- All distances in the grid lie in the square-root image of an integer interval. -/
theorem distanceSet_grid_subset (d k : ℕ) :
    distanceSet (grid d k) ⊆
      (Finset.Icc 1 (d * (k - 1) ^ 2)).image (fun m : ℕ => Real.sqrt (m : ℝ)) := by
  classical
  intro r hr
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hab
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
  apply Finset.mem_image.mpr
  refine ⟨squaredGridDistance x y, Finset.mem_Icc.mpr ⟨?_, squaredGridDistance_le x y⟩,
    (dist_gridPoint x y).symm⟩
  exact squaredGridDistance_pos (fun h => hne (congrArg gridPoint h))

/-- The full grid determines at most `d * (k - 1)^2` distinct nonzero distances. -/
theorem distinctDistances_grid_le (d k : ℕ) :
    distinctDistances (grid d k) ≤ d * (k - 1) ^ 2 := by
  classical
  calc
    distinctDistances (grid d k)
        ≤ ((Finset.Icc 1 (d * (k - 1) ^ 2)).image
            (fun m : ℕ => Real.sqrt (m : ℝ))).card :=
      Finset.card_le_card (distanceSet_grid_subset d k)
    _ ≤ (Finset.Icc 1 (d * (k - 1) ^ 2)).card := Finset.card_image_le
    _ = d * (k - 1) ^ 2 := by simp

/-- Passing to a subset cannot increase the number of distinct distances. -/
theorem distinctDistances_mono {X : Type*} [MetricSpace X] {s t : Finset X}
    (hst : s ⊆ t) : distinctDistances s ≤ distinctDistances t := by
  classical
  exact Finset.card_le_card (Finset.image_subset_image (Finset.offDiag_mono hst))

/-- Any explicit finite configuration bounds the minimum from above. -/
theorem minimalDistinctDistances_le {X : Type*} [MetricSpace X] {n : ℕ}
    (s : Finset X) (hs : s.card = n) :
    minimalDistinctDistances X n ≤ distinctDistances s :=
  Nat.sInf_le ⟨s, hs, rfl⟩

/-- Choose any `n` points from the grid. No positivity hypotheses on `d` or `k` are
needed; in particular this proves the requested bound when `d ≥ 1` and `k ≥ 1`. -/
theorem minimalDistinctDistances_le_grid {d k n : ℕ} (hn : n ≤ k ^ d) :
    minimalDistinctDistances (EuclideanSpace ℝ (Fin d)) n ≤ d * (k - 1) ^ 2 := by
  classical
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq (by simpa using hn : n ≤ (grid d k).card)
  exact (minimalDistinctDistances_le s hcard).trans
    ((distinctDistances_mono hs).trans (distinctDistances_grid_le d k))

/-- A convenient slightly weaker version of the grid bound. -/
theorem minimalDistinctDistances_le_grid_sq {d k n : ℕ} (hn : n ≤ k ^ d) :
    minimalDistinctDistances (EuclideanSpace ℝ (Fin d)) n ≤ d * k ^ 2 := by
  apply (minimalDistinctDistances_le_grid hn).trans
  exact Nat.mul_le_mul_left d (Nat.pow_le_pow_left (Nat.sub_le k 1) 2)

/-- The ceiling of the real `d`-th root supplies a grid with at least `n` points. -/
theorem nat_le_ceil_root_pow {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    n ≤ ⌈(n : ℝ) ^ (d : ℝ)⁻¹⌉₊ ^ d := by
  have hroot : ((n : ℝ) ^ (d : ℝ)⁻¹) ^ d = (n : ℝ) :=
    Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) (by omega)
  have h : (n : ℝ) ≤ (⌈(n : ℝ) ^ (d : ℝ)⁻¹⌉₊ : ℝ) ^ d := by
    calc
      (n : ℝ) = ((n : ℝ) ^ (d : ℝ)⁻¹) ^ d := hroot.symm
      _ ≤ (⌈(n : ℝ) ^ (d : ℝ)⁻¹⌉₊ : ℝ) ^ d :=
        pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Nat.le_ceil _) d
  exact_mod_cast h

/-- An explicit ceiling-root version of the finite bound. -/
theorem minimalDistinctDistances_le_ceil_root {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    minimalDistinctDistances (EuclideanSpace ℝ (Fin d)) n ≤
      d * (⌈(n : ℝ) ^ (d : ℝ)⁻¹⌉₊ - 1) ^ 2 :=
  minimalDistinctDistances_le_grid (nat_le_ceil_root_pow hd n)

private theorem natCast_ceil_sub_one_le {x : ℝ} (hx : 0 ≤ x) :
    ((⌈x⌉₊ - 1 : ℕ) : ℝ) ≤ x := by
  by_cases hk : 1 ≤ ⌈x⌉₊
  · rw [Nat.cast_sub hk, Nat.cast_one]
    exact sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one hx).le
  · have hk0 : ⌈x⌉₊ = 0 := by omega
    simpa [hk0] using hx

/-- A uniform real-power upper bound. The sharp grid diameter even gives constant `d`,
rather than the coarser constant `4*d`. This holds for every `n`, including `0` and `1`. -/
theorem minimalDistinctDistances_le_rpow {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (minimalDistinctDistances (EuclideanSpace ℝ (Fin d)) n : ℝ) ≤
      (d : ℝ) * (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
  let x : ℝ := (n : ℝ) ^ (d : ℝ)⁻¹
  let k : ℕ := ⌈x⌉₊
  have hx : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hside : ((k - 1 : ℕ) : ℝ) ≤ x := natCast_ceil_sub_one_le hx
  have hbound : (minimalDistinctDistances (EuclideanSpace ℝ (Fin d)) n : ℝ) ≤
      (d : ℝ) * ((k - 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast minimalDistinctDistances_le_ceil_root hd n
  calc
    (minimalDistinctDistances (EuclideanSpace ℝ (Fin d)) n : ℝ)
        ≤ (d : ℝ) * ((k - 1 : ℕ) : ℝ) ^ 2 := hbound
    _ ≤ (d : ℝ) * x ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hside 2) (Nat.cast_nonneg d)
    _ = (d : ℝ) * (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
      congr 1
      dsimp [x]
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
      congr 1
      simp [div_eq_mul_inv, mul_comm]

/-- For every positive exponent error, the conjectured power is an eventual upper bound.
This proves only the upper half of the distinct-distance asymptotic. -/
theorem minimalDistinctDistances_eventually_le_rpow {d : ℕ} (hd : 1 ≤ d)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (minimalDistinctDistances (EuclideanSpace ℝ (Fin d)) n : ℝ) ≤
        (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) + ε) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ n : ℕ in atTop, (d : ℝ) ≤ (n : ℝ) ^ ε :=
    ht.eventually (eventually_ge_atTop _)
  filter_upwards [hlarge, eventually_ge_atTop (1 : ℕ)] with n hnε hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  calc
    (minimalDistinctDistances (EuclideanSpace ℝ (Fin d)) n : ℝ)
        ≤ (d : ℝ) * (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) :=
      minimalDistinctDistances_le_rpow hd n
    _ ≤ (n : ℝ) ^ ε * (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) :=
      mul_le_mul_of_nonneg_right hnε (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    _ = (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) + ε) := by
      rw [Real.rpow_add hnpos]
      exact mul_comm _ _

end GridUpperBound
