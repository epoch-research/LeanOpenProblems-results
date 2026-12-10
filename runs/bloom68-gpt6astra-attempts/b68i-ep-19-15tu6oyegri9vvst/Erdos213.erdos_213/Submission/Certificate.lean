import FormalConjecturesUtil

/-!
# Exact certificates for finite integral-distance sets in the plane

This file proves only the finite cases up to seven points, not the unrestricted
Erdős problem. It is independent of `Submission.Spec`.

A rational pair `(a,b)` represents the Euclidean point `(a,b * sqrt D)`.
The reusable certificate below uses rational squared distances, signed areas,
and a circle determinant. All checks of the concrete data are kernel-checked
exact arithmetic; there is no floating-point or native decision procedure.
-/

namespace Erdos213Certificate

open EuclideanGeometry

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev RationalPoint := ℚ × ℚ

/-- The Euclidean realization of a rational point in a quadratic coordinate system. -/
noncomputable def point (D : ℚ) (p : RationalPoint) : Plane :=
  WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ) * Real.sqrt (D : ℝ)]

@[simp] theorem point_zero (D : ℚ) (p : RationalPoint) :
    point D p 0 = (p.1 : ℝ) := rfl

@[simp] theorem point_one (D : ℚ) (p : RationalPoint) :
    point D p 1 = (p.2 : ℝ) * Real.sqrt (D : ℝ) := rfl

/-- Squared norm before adjoining the square root. -/
def squaredNorm (D : ℚ) (p : RationalPoint) : ℚ := p.1 ^ 2 + D * p.2 ^ 2

/-- Squared Euclidean distance before adjoining the square root. -/
def squaredDistance (D : ℚ) (p q : RationalPoint) : ℚ :=
  (p.1 - q.1) ^ 2 + D * (p.2 - q.2) ^ 2

/-- Twice the signed area in the rational coordinate system. -/
def area (p q r : RationalPoint) : ℚ :=
  (q.1 - p.1) * (r.2 - p.2) - (r.1 - p.1) * (q.2 - p.2)

/-- The circle determinant, expanded after subtracting the first row.
Up to sign, this is the determinant with rows `[a,b,a^2 + D*b^2,1]`. -/
def circleDet (D : ℚ) (p q r s : RationalPoint) : ℚ :=
  (q.1 - p.1) * ((r.2 - p.2) * (squaredNorm D s - squaredNorm D p) -
    (s.2 - p.2) * (squaredNorm D r - squaredNorm D p)) -
  (r.1 - p.1) * ((q.2 - p.2) * (squaredNorm D s - squaredNorm D p) -
    (s.2 - p.2) * (squaredNorm D q - squaredNorm D p)) +
  (s.1 - p.1) * ((q.2 - p.2) * (squaredNorm D r - squaredNorm D p) -
    (r.2 - p.2) * (squaredNorm D q - squaredNorm D p))

theorem point_injective {D : ℚ} (hD : 0 < D) : Function.Injective (point D) := by
  intro p q h
  have hx := congrArg (fun z : Plane => z 0) h
  have hy := congrArg (fun z : Plane => z 1) h
  simp only [point_zero, point_one] at hx hy
  have hs : Real.sqrt (D : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hD)
  exact Prod.ext (Rat.cast_injective hx) (Rat.cast_injective (mul_right_cancel₀ hs hy))

/-- Squared distance to an arbitrary center, in coordinates. -/
theorem dist_point_sq {D : ℚ} (hD : 0 ≤ D) (p : RationalPoint) (c : Plane) :
    dist (point D p) c ^ 2 = (squaredNorm D p : ℝ) -
      2 * (p.1 : ℝ) * c 0 - 2 * (p.2 : ℝ) * Real.sqrt (D : ℝ) * c 1 +
      (c 0) ^ 2 + (c 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Fin.sum_univ_two, point_zero, point_one, Real.dist_eq, sq_abs]
  simp only [squaredNorm, Rat.cast_add, Rat.cast_mul, Rat.cast_pow]
  ring_nf
  rw [Real.sq_sqrt (by exact_mod_cast hD)]

/-- Rational squared distances agree with the actual squared Euclidean distances. -/
theorem dist_sq {D : ℚ} (hD : 0 ≤ D) (p q : RationalPoint) :
    dist (point D p) (point D q) ^ 2 = (squaredDistance D p q : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Fin.sum_univ_two, point_zero, point_one, Real.dist_eq, sq_abs]
  rw [← sub_mul, mul_pow, Real.sq_sqrt (by exact_mod_cast hD)]
  simp only [squaredDistance, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_sub]
  ring

/-- A nonnegative integer square in the certificate gives that integer as the distance. -/
theorem dist_eq_nat {D : ℚ} (hD : 0 ≤ D) (p q : RationalPoint) (d : ℕ)
    (h : squaredDistance D p q = (d : ℚ) ^ 2) :
    dist (point D p) (point D q) = (d : ℝ) := by
  apply (sq_eq_sq₀ dist_nonneg (Nat.cast_nonneg d)).mp
  rw [dist_sq hD, h]
  norm_cast

/-- Collinearity forces the ordinary signed area to vanish. -/
theorem area_eq_zero_of_collinear {p q r : Plane} (h : Collinear ℝ {p, q, r}) :
    (q 0 - p 0) * (r 1 - p 1) - (r 0 - p 0) * (q 1 - p 1) = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : p ∈ ({p, q, r} : Set Plane))).mp h
  obtain ⟨a, ha⟩ := hv q (by simp)
  obtain ⟨b, hb⟩ := hv r (by simp)
  have hq0 : q 0 = a * v 0 + p 0 := congrArg (fun z : Plane => z 0) ha
  have hq1 : q 1 = a * v 1 + p 1 := congrArg (fun z : Plane => z 1) ha
  have hr0 : r 0 = b * v 0 + p 0 := congrArg (fun z : Plane => z 0) hb
  have hr1 : r 1 = b * v 1 + p 1 := congrArg (fun z : Plane => z 1) hb
  rw [hq0, hq1, hr0, hr1]
  ring

/-- A nonzero rational area certifies noncollinearity in the Euclidean plane. -/
theorem not_collinear_of_area_ne_zero {D : ℚ} (hD : 0 < D)
    (p q r : RationalPoint) (harea : area p q r ≠ 0) :
    ¬ Collinear ℝ {point D p, point D q, point D r} := by
  intro h
  have hz := area_eq_zero_of_collinear h
  simp only [point_zero, point_one] at hz
  have heq : (area p q r : ℝ) * Real.sqrt (D : ℝ) = 0 := by
    simpa only [area, Rat.cast_sub, Rat.cast_mul, sub_mul, mul_assoc] using hz
  have hs : Real.sqrt (D : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hD)
  have ha : (area p q r : ℝ) = 0 := (mul_eq_zero.mp heq).resolve_right hs
  exact harea (by exact_mod_cast ha)

/-- Equidistance from a center makes the squared norm an affine-linear expression
in the two rational coordinates. -/
theorem squaredNorm_eq_of_dist_eq {D : ℚ} (hD : 0 ≤ D)
    (p : RationalPoint) (c : Plane) (radius : ℝ)
    (h : dist (point D p) c = radius) :
    (squaredNorm D p : ℝ) = (2 * c 0) * (p.1 : ℝ) +
      (2 * c 1 * Real.sqrt (D : ℝ)) * (p.2 : ℝ) +
      (radius ^ 2 - (c 0) ^ 2 - (c 1) ^ 2) := by
  have hs := dist_point_sq hD p c
  rw [h] at hs
  nlinarith [hs]

/-- A nonzero rational circle determinant excludes a common Euclidean sphere.
The proof is polynomial elimination of the center and radius, not a numerical test. -/
theorem not_cospherical_of_circleDet_ne_zero {D : ℚ} (hD : 0 ≤ D)
    (p q r s : RationalPoint) (hdet : circleDet D p q r s ≠ 0) :
    ¬ Cospherical {point D p, point D q, point D r, point D s} := by
  rintro ⟨c, radius, h⟩
  have hp := squaredNorm_eq_of_dist_eq hD p c radius (h _ (by simp))
  have hq := squaredNorm_eq_of_dist_eq hD q c radius (h _ (by simp))
  have hr := squaredNorm_eq_of_dist_eq hD r c radius (h _ (by simp))
  have hs := squaredNorm_eq_of_dist_eq hD s c radius (h _ (by simp))
  have heq : (circleDet D p q r s : ℝ) = 0 := by
    simp only [circleDet, Rat.cast_add, Rat.cast_sub, Rat.cast_mul]
    rw [hp, hq, hr, hs]
    ring
  exact hdet (by exact_mod_cast heq)

/-- An exact finite certificate. Every field is a decidable statement about
rational numbers, natural numbers, and finite indices. -/
structure ExactCertificate {n : ℕ} (D : ℚ) (p : Fin n → RationalPoint)
    (d : Fin n → Fin n → ℕ) : Prop where
  radicand_pos : 0 < D
  injective : Function.Injective p
  distances : ∀ i j, squaredDistance D (p i) (p j) = (d i j : ℚ) ^ 2
  areas : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → area (p i) (p j) (p k) ≠ 0
  circles : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    circleDet D (p i) (p j) (p k) (p l) ≠ 0

/-- The required geometric properties of a particular finite set. -/
def Configuration (n : ℕ) (S : Set Plane) : Prop :=
  S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
    (∀ Q : Set Plane, Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
    S.Pairwise (fun p q => dist p q ∈ Set.range Int.cast)

/-- Existence of a finite integral-distance configuration of size `n`.
This is the same expanded statement as the problem's predicate, but is independent
of its declarations and of the unresolved unrestricted conjecture. -/
def ExistsConfiguration (n : ℕ) : Prop := ∃ S : Set Plane, Configuration n S

/-- Soundness of the exact certificate for arbitrary finite sizes and positive
rational radicands. -/
theorem ExactCertificate.sound {n : ℕ} {D : ℚ} {p : Fin n → RationalPoint}
    {d : Fin n → Fin n → ℕ} (h : ExactCertificate D p d) :
    Configuration n (Set.range (fun i => point D (p i))) := by
  refine ⟨Set.finite_range _, ?_, ?_, ?_, ?_⟩
  · simpa only [Function.comp_def, Nat.card_fin] using
      Set.ncard_range_of_injective ((point_injective h.radicand_pos).comp h.injective)
  · intro x hx y hy z hz hxy hyz hxz
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    obtain ⟨k, rfl⟩ := hz
    apply not_collinear_of_area_ne_zero h.radicand_pos
    exact h.areas i j k (fun e => hxy (congrArg (fun i => point D (p i)) e))
      (fun e => hyz (congrArg (fun i => point D (p i)) e)) (fun e => hxz (congrArg (fun i => point D (p i)) e))
  · rintro Q ⟨hQ, hcard⟩
    obtain ⟨x, y, z, w, hxy, hxz, hxw, hyz, hyw, hzw, rfl⟩ := Set.ncard_eq_four.mp hcard
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff] at hQ
    rcases hQ with ⟨⟨i, rfl⟩, ⟨j, rfl⟩, ⟨k, rfl⟩, ⟨l, rfl⟩⟩
    apply not_cospherical_of_circleDet_ne_zero h.radicand_pos.le
    exact h.circles i j k l (fun e => hxy (congrArg (fun i => point D (p i)) e))
      (fun e => hxz (congrArg (fun i => point D (p i)) e)) (fun e => hxw (congrArg (fun i => point D (p i)) e))
      (fun e => hyz (congrArg (fun i => point D (p i)) e)) (fun e => hyw (congrArg (fun i => point D (p i)) e))
      (fun e => hzw (congrArg (fun i => point D (p i)) e))
  · intro x hx y hy _
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    refine ⟨(d i j : ℤ), ?_⟩
    simpa using (dist_eq_nat h.radicand_pos.le (p i) (p j) (d i j) (h.distances i j)).symm

/-- A certificate produces the required existential statement. -/
theorem ExactCertificate.exists_configuration {n : ℕ} {D : ℚ}
    {p : Fin n → RationalPoint} {d : Fin n → Fin n → ℕ}
    (h : ExactCertificate D p d) : ExistsConfiguration n :=
  ⟨_, h.sound⟩

/-- All the geometric requirements are inherited by a subset of the specified size. -/
theorem Configuration.subset {n m : ℕ} {S T : Set Plane} (h : Configuration n S)
    (hTS : T ⊆ S) (hcard : T.ncard = m) : Configuration m T := by
  refine ⟨h.1.subset hTS, hcard, h.2.2.1.mono hTS, ?_, ?_⟩
  · intro Q hQ
    exact h.2.2.2.1 Q ⟨hQ.1.trans hTS, hQ.2⟩
  · intro p hp q hq hpq
    exact h.2.2.2.2 (hTS hp) (hTS hq) hpq

/-- Existence is downward closed in the cardinality. -/
theorem ExistsConfiguration.of_le {n m : ℕ} (h : ExistsConfiguration n) (hm : m ≤ n) :
    ExistsConfiguration m := by
  obtain ⟨S, hS⟩ := h
  have hcard : m ≤ S.ncard := by simpa only [hS.2.1] using hm
  obtain ⟨T, hTS, hT⟩ := Set.exists_subset_card_eq hcard
  exact ⟨T, hS.subset hTS hT⟩

/-- The exact seven rational coordinate pairs, in the order of the distance table. -/
def sevenCoordinates : Fin 7 → RationalPoint :=
  ![(0, 0),
    (22270, 0),
    (26127018 / 2227, 932064 / 2227),
    (245363 / 17, 3144 / 17),
    (17615968 / 2227, 238464 / 2227),
    (56068 / 17, 3144 / 17),
    (19079044 / 2227, -54168 / 2227)]

/-- The exact, symmetric table of nonnegative integer distances. -/
def sevenDistances : Fin 7 → Fin 7 → ℕ :=
  ![![0, 22270, 22098, 16637, 9248, 8908, 8636],
    ![22270, 0, 21488, 11397, 15138, 20698, 13746],
    ![22098, 21488, 0, 10795, 14450, 13430, 20066],
    ![16637, 11397, 10795, 0, 7395, 11135, 11049],
    ![9248, 15138, 14450, 7395, 0, 5780, 5916],
    ![8908, 20698, 13430, 11135, 5780, 0, 10744],
    ![8636, 13746, 20066, 11049, 5916, 10744, 0]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Exact verification of the data. The finite universal checks include all
orders of the distinct triples and quadruples, not just their increasing orders.
`decide +kernel` uses kernel reduction (including the irreducible rational
arithmetic definitions); it does not use native evaluation or extra axioms. -/
theorem seven_certificate : ExactCertificate 2002 sevenCoordinates sevenDistances := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- The explicit seven-point set in the real Euclidean plane. -/
def sevenSet : Set Plane := Set.range (fun i => point 2002 (sevenCoordinates i))

/-- The explicit set has all the requested geometric properties. -/
theorem sevenSet_configuration : Configuration 7 sevenSet := seven_certificate.sound

/-- The seven-point existence theorem, stated without any custom geometric predicate. -/
theorem exists_seven : ∃ S : Set (EuclideanSpace ℝ (Fin 2)),
    S.Finite ∧ S.ncard = 7 ∧ NonTrilinear S ∧
    (∀ Q : Set (EuclideanSpace ℝ (Fin 2)), Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
    S.Pairwise (fun p q => dist p q ∈ Set.range Int.cast) :=
  ⟨sevenSet, sevenSet_configuration⟩

/-- All cardinalities at most seven, including the vacuous small cases. -/
theorem exists_configuration_le_seven (n : ℕ) (hn : n ≤ 7) : ExistsConfiguration n :=
  seven_certificate.exists_configuration.of_le hn

/-- The finite range of solved cases in the original expanded geometric form.
No assertion is made here about `n > 7`. -/
theorem exists_le_seven (n : ℕ) (hn : n ≤ 7) :
    ∃ S : Set (EuclideanSpace ℝ (Fin 2)), S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
      (∀ Q : Set (EuclideanSpace ℝ (Fin 2)), Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      S.Pairwise (fun p q => dist p q ∈ Set.range Int.cast) :=
  exists_configuration_le_seven n hn

end Erdos213Certificate
