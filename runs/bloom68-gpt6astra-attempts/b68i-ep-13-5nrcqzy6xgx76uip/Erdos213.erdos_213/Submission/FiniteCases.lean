import FormalConjecturesUtil

/-!
# Independent finite configurations for Erdős problem 213

This file does not import the problem statement or either of its theorems.
The seven-point example below is checked using exact integer arithmetic after
clearing the common denominator 2227 of its rational coordinates. All finite
certificates use ordinary `decide` (kernel reduction). Taking subsets then
proves the same predicate for every `n ≤ 7`; no claim for larger `n` is made.
-/

open EuclideanGeometry

namespace Erdos213Finite

/-- The exact finite-configuration predicate, independent of `Submission.Spec`. -/
def GoodConfig (n : ℕ) : Prop :=
  ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
    (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
    (S.Pairwise fun p₁ p₂ => dist p₁ p₂ ∈ Set.range Int.cast)

/-- Coordinates `(x, s*y)` with integral coefficients. -/
noncomputable def point (s : ℝ) (a : ℤ × ℤ) : ℝ² :=
  WithLp.toLp 2 ![(a.1 : ℝ), (a.2 : ℝ) * s]

@[simp] theorem point_zero (s : ℝ) (a : ℤ × ℤ) : point s a 0 = (a.1 : ℝ) := rfl
@[simp] theorem point_one (s : ℝ) (a : ℤ × ℤ) : point s a 1 = (a.2 : ℝ) * s := rfl

/-- Twice the signed area, before scaling the second coordinate. -/
def area {R : Type*} [CommRing R] (a b c : R × R) : R :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- The squared norm for the diagonal quadratic form with coefficients `1,q`. -/
def liftNorm {R : Type*} [CommRing R] (q : R) (a : R × R) : R :=
  a.1 ^ 2 + q * a.2 ^ 2

/-- The four-point circle determinant, after subtracting the first row.
Up to sign this is the determinant with rows `(x,y,x²+q*y²,1)`. -/
def circleDet {R : Type*} [CommRing R] (q : R) (a b c d : R × R) : R :=
  (b.1 - a.1) * ((c.2 - a.2) * (liftNorm q d - liftNorm q a) -
    (liftNorm q c - liftNorm q a) * (d.2 - a.2)) -
  (b.2 - a.2) * ((c.1 - a.1) * (liftNorm q d - liftNorm q a) -
    (liftNorm q c - liftNorm q a) * (d.1 - a.1)) +
  (liftNorm q b - liftNorm q a) *
    ((c.1 - a.1) * (d.2 - a.2) - (c.2 - a.2) * (d.1 - a.1))

/-- The determinant vanishes when the lifted points lie in an affine plane. -/
theorem circleDet_eq_zero_of_lift {R : Type*} [CommRing R]
    (q : R) (a b c d : R × R) (u v w : R)
    (ha : liftNorm q a = u * a.1 + v * a.2 + w)
    (hb : liftNorm q b = u * b.1 + v * b.2 + w)
    (hc : liftNorm q c = u * c.1 + v * c.2 + w)
    (hd : liftNorm q d = u * d.1 + v * d.2 + w) :
    circleDet q a b c d = 0 := by
  simp only [circleDet, ha, hb, hc, hd]
  ring

/-- Squared Euclidean distance in the plane, in coordinate form. -/
theorem plane_dist_sq (p q : ℝ²) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  simpa [Fin.sum_univ_two, Real.dist_eq, sq_abs] using EuclideanSpace.dist_sq_eq p q

/-- Collinearity forces the two-dimensional cross product to vanish. -/
theorem cross_eq_zero_of_collinear (a b c : ℝ²)
    (h : Collinear ℝ ({a, b, c} : Set ℝ²)) :
    (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set ℝ²))).mp h
  obtain ⟨u, hu⟩ := hv b (by simp)
  obtain ⟨w, hw⟩ := hv c (by simp)
  have hb0 := congrArg (fun p : ℝ² => p 0) hu
  have hb1 := congrArg (fun p : ℝ² => p 1) hu
  have hc0 := congrArg (fun p : ℝ² => p 0) hw
  have hc1 := congrArg (fun p : ℝ² => p 1) hw
  change b 0 = u * v 0 + a 0 at hb0
  change b 1 = u * v 1 + a 1 at hb1
  change c 0 = w * v 0 + a 0 at hc0
  change c 1 = w * v 1 + a 1 at hc1
  rw [hb0, hb1, hc0, hc1]
  ring

/-- An integer area certificate rules out collinearity after nonzero scaling. -/
theorem not_collinear_of_area (s : ℝ) (hs : s ≠ 0) (a b c : ℤ × ℤ)
    (harea : area a b c ≠ 0) :
    ¬ Collinear ℝ ({point s a, point s b, point s c} : Set ℝ²) := by
  intro h
  have hcross := cross_eq_zero_of_collinear _ _ _ h
  simp only [point_zero, point_one] at hcross
  have hmul : ((area a b c : ℤ) : ℝ) * s = 0 := by
    calc
      _ = ((b.1 : ℝ) - a.1) * ((c.2 : ℝ) * s - (a.2 : ℝ) * s) -
          ((b.2 : ℝ) * s - (a.2 : ℝ) * s) * ((c.1 : ℝ) - a.1) := by
        simp only [area, Int.cast_sub, Int.cast_mul]
        ring
      _ = 0 := hcross
  exact harea (Int.cast_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hs))

/-- View integral coefficients as a pair of real numbers. -/
def realPair (a : ℤ × ℤ) : ℝ × ℝ := ((a.1 : ℝ), (a.2 : ℝ))

/-- A point on a circle satisfies a linear equation in its lifted coordinates. -/
theorem liftNorm_eq_of_dist (s : ℝ) (q : ℤ) (hs : s ^ 2 = (q : ℝ))
    (a : ℤ × ℤ) (o : ℝ²) (r : ℝ) (h : dist (point s a) o = r) :
    liftNorm (q : ℝ) (realPair a) =
      (2 * o 0) * (a.1 : ℝ) + (2 * o 1 * s) * (a.2 : ℝ) +
        (r ^ 2 - (o 0) ^ 2 - (o 1) ^ 2) := by
  have heq := plane_dist_sq (point s a) o
  rw [h] at heq
  simp only [point_zero, point_one] at heq
  dsimp only [liftNorm, realPair]
  rw [← hs]
  nlinarith [heq]

/-- An integer circle determinant certificate rules out cosphericity. -/
theorem not_cospherical_of_circleDet (s : ℝ) (q : ℤ) (hs : s ^ 2 = (q : ℝ))
    (a b c d : ℤ × ℤ) (hdet : circleDet q a b c d ≠ 0) :
    ¬ Cospherical ({point s a, point s b, point s c, point s d} : Set ℝ²) := by
  rintro ⟨o, r, h⟩
  have hd := circleDet_eq_zero_of_lift (q : ℝ)
    (realPair a) (realPair b) (realPair c) (realPair d)
    (2 * o 0) (2 * o 1 * s) (r ^ 2 - (o 0) ^ 2 - (o 1) ^ 2)
    (liftNorm_eq_of_dist s q hs a o r (h _ (by simp)))
    (liftNorm_eq_of_dist s q hs b o r (h _ (by simp)))
    (liftNorm_eq_of_dist s q hs c o r (h _ (by simp)))
    (liftNorm_eq_of_dist s q hs d o r (h _ (by simp)))
  apply hdet
  dsimp only [circleDet, liftNorm, realPair] at hd ⊢
  exact_mod_cast hd

/-- Exact squared-distance arithmetic suffices to prove an integral distance. -/
theorem dist_eq_of_sq (s : ℝ) (q : ℤ) (hs : s ^ 2 = (q : ℝ))
    (a b : ℤ × ℤ) (m : ℤ) (hm : 0 ≤ m)
    (heq : (a.1 - b.1) ^ 2 + q * (a.2 - b.2) ^ 2 = m ^ 2) :
    dist (point s a) (point s b) = (m : ℝ) := by
  apply (sq_eq_sq₀ dist_nonneg (by exact_mod_cast hm)).mp
  rw [plane_dist_sq]
  simp only [point_zero, point_one]
  calc
    _ = ((a.1 : ℝ) - (b.1 : ℝ)) ^ 2 +
        (q : ℝ) * ((a.2 : ℝ) - (b.2 : ℝ)) ^ 2 := by
      rw [← hs]
      ring
    _ = (m : ℝ) ^ 2 := by exact_mod_cast heq

/-- Turn pointwise geometric checks into the set-based predicate, including
its quantification over every four-element subset. -/
theorem goodConfig_of_points {n : ℕ} (p : Fin n → ℝ²)
    (hinj : Function.Injective p)
    (htri : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ Collinear ℝ ({p i, p j, p k} : Set ℝ²))
    (hquad : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ Cospherical ({p i, p j, p k, p l} : Set ℝ²))
    (hdist : ∀ i j, dist (p i) (p j) ∈ Set.range Int.cast) : GoodConfig n := by
  refine ⟨Set.range p, Set.finite_range p, ?_, ?_, ?_, ?_⟩
  · simpa using Set.ncard_range_of_injective hinj
  · rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩ c ⟨k, rfl⟩ hij hjk hik
    exact htri i j k (fun h => hij (congrArg p h))
      (fun h => hjk (congrArg p h)) (fun h => hik (congrArg p h))
  · rintro Q ⟨hQS, hcard⟩
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ :=
      Set.ncard_eq_four.mp hcard
    have ha := hQS (show a ∈ ({a, b, c, d} : Set ℝ²) by simp)
    have hb := hQS (show b ∈ ({a, b, c, d} : Set ℝ²) by simp)
    have hc := hQS (show c ∈ ({a, b, c, d} : Set ℝ²) by simp)
    have hd := hQS (show d ∈ ({a, b, c, d} : Set ℝ²) by simp)
    rcases ha with ⟨i, rfl⟩
    rcases hb with ⟨j, rfl⟩
    rcases hc with ⟨k, rfl⟩
    rcases hd with ⟨l, rfl⟩
    exact hquad i j k l (fun h => hab (congrArg p h))
      (fun h => hac (congrArg p h)) (fun h => had (congrArg p h))
      (fun h => hbc (congrArg p h)) (fun h => hbd (congrArg p h))
      (fun h => hcd (congrArg p h))
  · rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩ _
    exact hdist i j

/-- A reusable, purely integral certificate for finite configurations.
The points constructed are `(cᵢ.x, cᵢ.y * sqrt q)`. -/
theorem goodConfig_of_integer_certificate {n : ℕ} (q : ℤ) (hq : 0 < q)
    (c : Fin n → ℤ × ℤ) (d : Fin n → Fin n → ℤ)
    (hinj : Function.Injective (fun i => (c i).1))
    (hnonneg : ∀ i j, 0 ≤ d i j)
    (hsq : ∀ i j, ((c i).1 - (c j).1) ^ 2 + q * ((c i).2 - (c j).2) ^ 2 =
      (d i j) ^ 2)
    (harea : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → area (c i) (c j) (c k) ≠ 0)
    (hcircle : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      circleDet q (c i) (c j) (c k) (c l) ≠ 0) : GoodConfig n := by
  let s : ℝ := Real.sqrt (q : ℝ)
  have hs : s ^ 2 = (q : ℝ) := Real.sq_sqrt (by exact_mod_cast hq.le)
  have hs0 : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast hq))
  apply goodConfig_of_points (fun i => point s (c i))
  · intro i j h
    apply hinj
    have h0 := congrArg (fun p : ℝ² => p 0) h
    simp only [point_zero] at h0
    exact_mod_cast h0
  · intro i j k hij hjk hik
    exact not_collinear_of_area s hs0 _ _ _ (harea i j k hij hjk hik)
  · intro i j k l hij hik hil hjk hjl hkl
    exact not_cospherical_of_circleDet s q hs _ _ _ _
      (hcircle i j k l hij hik hil hjk hjl hkl)
  · intro i j
    exact ⟨d i j, (dist_eq_of_sq s q hs _ _ _ (hnonneg i j) (hsq i j)).symm⟩

/-- Integer coefficients obtained by multiplying the given rational heptagon
by 2227. The actual second coordinate is multiplied by `sqrt 2002`. -/
def heptagonCoords : Fin 7 → ℤ × ℤ :=
  ![(0, 0), (49595290, 0), (26127018, 932064), (32142553, 411864),
    (17615968, 238464), (7344908, 411864), (19079044, -54168)]

/-- The distances in the unscaled heptagon. Our configuration has these
distances multiplied by 2227. -/
def heptagonLengths : Fin 7 → Fin 7 → ℤ :=
  ![![0, 22270, 22098, 16637, 9248, 8908, 8636],
    ![22270, 0, 21488, 11397, 15138, 20698, 13746],
    ![22098, 21488, 0, 10795, 14450, 13430, 20066],
    ![16637, 11397, 10795, 0, 7395, 11135, 11049],
    ![9248, 15138, 14450, 7395, 0, 5780, 5916],
    ![8908, 20698, 13430, 11135, 5780, 0, 10744],
    ![8636, 13746, 20066, 11049, 5916, 10744, 0]]

/-- The distinct first coordinates certify that the seven points are distinct. -/
theorem heptagonCoords_injective : Function.Injective (fun i => (heptagonCoords i).1) := by
  decide

/-- Every recorded distance, including each zero on the diagonal, is nonnegative. -/
theorem heptagonLengths_nonneg : ∀ i j, 0 ≤ (2227 * heptagonLengths i j : ℤ) := by
  decide

/-- Exact checks of all squared distances (including the diagonal). -/
theorem heptagon_sq_dist : ∀ i j,
    ((heptagonCoords i).1 - (heptagonCoords j).1) ^ 2 +
      2002 * ((heptagonCoords i).2 - (heptagonCoords j).2) ^ 2 =
      (2227 * heptagonLengths i j) ^ 2 := by
  decide

/-- All triples of distinct indices have nonzero area, in every ordering. -/
theorem heptagon_areas : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    area (heptagonCoords i) (heptagonCoords j) (heptagonCoords k) ≠ 0 := by
  decide

/-- All quadruples of distinct indices have nonzero circle determinant,
in every ordering. This certificate is reduced by the kernel, not native code. -/
theorem heptagon_circleDets : ∀ i j k l,
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    circleDet 2002 (heptagonCoords i) (heptagonCoords j)
      (heptagonCoords k) (heptagonCoords l) ≠ 0 := by
  decide

/-- Seven points in the plane in general position with integral distances. -/
theorem goodConfig_seven : GoodConfig 7 := by
  exact goodConfig_of_integer_certificate 2002 (by norm_num)
    heptagonCoords (fun i j => 2227 * heptagonLengths i j)
    heptagonCoords_injective heptagonLengths_nonneg heptagon_sq_dist
    heptagon_areas heptagon_circleDets

/-- Every smaller cardinality is obtained by taking a subset. -/
theorem GoodConfig.mono {m n : ℕ} (hm : GoodConfig m) (hn : n ≤ m) : GoodConfig n := by
  rcases hm with ⟨S, hfin, hcard, htri, hquad, hpair⟩
  have hnS : n ≤ S.ncard := by simpa only [hcard] using hn
  obtain ⟨T, hTS, hTcard⟩ := Set.exists_subset_card_eq hnS
  exact ⟨T, hfin.subset hTS, hTcard, Set.Triplewise.mono hTS htri,
    fun Q hQ => hquad Q ⟨hQ.1.trans hTS, hQ.2⟩, Set.Pairwise.mono hTS hpair⟩

/-- Independent verified finite cases, including cardinalities zero through seven. -/
theorem goodConfig_of_le_seven (n : ℕ) (hn : n ≤ 7) : GoodConfig n :=
  goodConfig_seven.mono hn

/-- The finite cases with the entire predicate written out, in the same form
as the problem statement. This does not assert the universal conjecture. -/
theorem exists_config_of_le_seven (n : ℕ) (hn : n ≤ 7) :
    ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧
      NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ EuclideanGeometry.Cospherical Q) ∧
      (S.Pairwise fun p₁ p₂ => dist p₁ p₂ ∈ Set.range Int.cast) :=
  goodConfig_of_le_seven n hn

end Erdos213Finite
