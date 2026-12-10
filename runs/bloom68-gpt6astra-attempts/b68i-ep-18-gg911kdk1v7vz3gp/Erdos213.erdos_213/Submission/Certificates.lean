import FormalConjecturesUtil

/-!
# Exact certificates for seven planar integral-distance points

The geometry is proved once for arbitrary integer coordinates. A finite certificate then checks
injectivity, nonnegative integral distances with the prescribed squares, nonzero three-point area
determinants, and nonzero four-point circle determinants. The supplied seven-point configuration
is checked using kernel reduction over integers, not case splits over real coordinates.

The final results are finite partial progress: they give seven points and, by taking subsets,
every smaller cardinality. They do not establish existence for arbitrary cardinalities.
-/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos213Certificates

/-- Exact integer coordinates in the plane. -/
abbrev ZPoint := ℤ × ℤ

/-- Interpret integer coordinates in the Euclidean plane, with its Euclidean metric. -/
def point (a : ZPoint) : ℝ² := !₂[(a.1 : ℝ), (a.2 : ℝ)]

@[simp] lemma point_zero (a : ZPoint) : point a 0 = (a.1 : ℝ) := rfl
@[simp] lemma point_one (a : ZPoint) : point a 1 = (a.2 : ℝ) := rfl

/-- Casting integer coordinates to the real Euclidean plane preserves distinctness. -/
lemma point_injective : Function.Injective point := by
  intro a b h
  apply Prod.ext
  · have hx := congrArg (fun p : ℝ² => p 0) h
    change (a.1 : ℝ) = (b.1 : ℝ) at hx
    exact_mod_cast hx
  · have hy := congrArg (fun p : ℝ² => p 1) h
    change (a.2 : ℝ) = (b.2 : ℝ) at hy
    exact_mod_cast hy

/-- The polynomial giving squared Euclidean distance. -/
def sqDist {R : Type*} [CommRing R] (a b : R × R) : R :=
  (a.1 - b.1)^2 + (a.2 - b.2)^2

/-- The determinant with rows `[1, x, y]`, expanded after subtracting the first row. -/
def areaDet {R : Type*} [CommRing R] (a b c : R × R) : R :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- The polynomial giving squared Euclidean norm. -/
def normSq {R : Type*} [CommRing R] (a : R × R) : R := a.1^2 + a.2^2

/-- The determinant with rows `[1, x, y, x² + y²]`, expanded after subtracting the first row. -/
def circleDet {R : Type*} [CommRing R] (a b c d : R × R) : R :=
  (b.1 - a.1) * ((c.2 - a.2) * (normSq d - normSq a) -
    (normSq c - normSq a) * (d.2 - a.2)) -
  (b.2 - a.2) * ((c.1 - a.1) * (normSq d - normSq a) -
    (normSq c - normSq a) * (d.1 - a.1)) +
  (normSq b - normSq a) * ((c.1 - a.1) * (d.2 - a.2) -
    (c.2 - a.2) * (d.1 - a.1))

/-- Squared Euclidean distance expressed in the two coordinates. -/
lemma dist_sq (a b : ℝ²) :
    dist a b ^ 2 = (a 0 - b 0)^2 + (a 1 - b 1)^2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- A nonnegative integer with the correct squared distance is the actual distance. -/
lemma dist_point_eq {a b : ZPoint} {d : ℤ} (hd : 0 ≤ d)
    (hsq : sqDist a b = d^2) : dist (point a) (point b) = (d : ℝ) := by
  have hsq' : ((a.1 : ℝ) - (b.1 : ℝ))^2 + ((a.2 : ℝ) - (b.2 : ℝ))^2 =
      (d : ℝ)^2 := by exact_mod_cast hsq
  have hd' : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdist := dist_sq (point a) (point b)
  simp only [point_zero, point_one] at hdist
  nlinarith [dist_nonneg (x := point a) (y := point b)]

/-- Collinear points have vanishing area determinant. -/
lemma areaDet_eq_zero_of_collinear {a b c : ℝ²}
    (h : Collinear ℝ ({a, b, c} : Set ℝ²)) :
    areaDet (a 0, a 1) (b 0, b 1) (c 0, c 1) = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set ℝ²))).mp h
  obtain ⟨s, hs⟩ := hv b (by simp)
  obtain ⟨t, ht⟩ := hv c (by simp)
  rw [hs, ht]
  simp [areaDet, PiLp.add_apply, PiLp.smul_apply]
  ring

/-- An exact nonzero integer area determinant excludes collinearity after casting to `ℝ²`. -/
lemma not_collinear_of_areaDet_ne_zero {a b c : ZPoint} (h : areaDet a b c ≠ 0) :
    ¬ Collinear ℝ ({point a, point b, point c} : Set ℝ²) := by
  intro hc
  have hz := areaDet_eq_zero_of_collinear hc
  apply h
  dsimp [areaDet, point] at hz ⊢
  exact_mod_cast hz

/-- Equidistance from a center makes the four-point circle determinant vanish. -/
lemma circleDet_eq_zero_of_cospherical {a b c d : ℝ²}
    (h : Cospherical ({a, b, c, d} : Set ℝ²)) :
    circleDet (a 0, a 1) (b 0, b 1) (c 0, c 1) (d 0, d 1) = 0 := by
  obtain ⟨o, r, hr⟩ := h
  have ha := congrArg (fun t : ℝ => t^2) (hr a (by simp))
  have hb := congrArg (fun t : ℝ => t^2) (hr b (by simp))
  have hc := congrArg (fun t : ℝ => t^2) (hr c (by simp))
  have hd := congrArg (fun t : ℝ => t^2) (hr d (by simp))
  rw [dist_sq] at ha hb hc hd
  have hab : normSq (b 0, b 1) - normSq (a 0, a 1) =
      2 * o 0 * (b 0 - a 0) + 2 * o 1 * (b 1 - a 1) := by
    dsimp [normSq]
    nlinarith [ha, hb]
  have hac : normSq (c 0, c 1) - normSq (a 0, a 1) =
      2 * o 0 * (c 0 - a 0) + 2 * o 1 * (c 1 - a 1) := by
    dsimp [normSq]
    nlinarith [ha, hc]
  have had : normSq (d 0, d 1) - normSq (a 0, a 1) =
      2 * o 0 * (d 0 - a 0) + 2 * o 1 * (d 1 - a 1) := by
    dsimp [normSq]
    nlinarith [ha, hd]
  simp only [circleDet, hab, hac, had]
  ring

/-- An exact nonzero integer circle determinant excludes cosphericity in `ℝ²`. -/
lemma not_cospherical_of_circleDet_ne_zero {a b c d : ZPoint}
    (h : circleDet a b c d ≠ 0) :
    ¬ Cospherical ({point a, point b, point c, point d} : Set ℝ²) := by
  intro hc
  have hz := circleDet_eq_zero_of_cospherical hc
  apply h
  dsimp [circleDet, normSq, point] at hz ⊢
  exact_mod_cast hz

/- Reusable finite integer certificates. -/

/-- Sufficient, entirely integral checks for a planar configuration. -/
structure IntegerCertificate {n : ℕ} (p : Fin n → ZPoint) (d : Fin n → Fin n → ℤ) : Prop where
  injective : Function.Injective p
  distance_nonneg : ∀ i j, 0 ≤ d i j
  distance_sq : ∀ i j, sqDist (p i) (p j) = (d i j)^2
  area_ne : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → areaDet (p i) (p j) (p k) ≠ 0
  circle_ne : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    circleDet (p i) (p j) (p k) (p l) ≠ 0

/-- The finite set of real points represented by the integer coordinates. -/
def realization {n : ℕ} (p : Fin n → ZPoint) : Set ℝ² := Set.range (fun i => point (p i))

/-- Every finite coordinate family has a finite realization. -/
lemma realization_finite {n : ℕ} (p : Fin n → ZPoint) :
    (realization p).Finite := Set.finite_range _

namespace IntegerCertificate

variable {n : ℕ} {p : Fin n → ZPoint} {d : Fin n → Fin n → ℤ}
variable (h : IntegerCertificate p d)

include h

/-- A certificate ensures that all its real points are distinct. -/
lemma real_injective : Function.Injective (fun i => point (p i)) :=
  point_injective.comp h.injective

/-- The realization has exactly as many points as the index type. -/
lemma realization_ncard : (realization p).ncard = n := by
  rw [realization, Set.ncard_range_of_injective h.real_injective]
  simp

/-- Nonzero integer area determinants exclude all collinear triples. -/
lemma realization_nontrilinear : NonTrilinear (realization p) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hij hjk hik
  apply not_collinear_of_areaDet_ne_zero
  exact h.area_ne i j k (fun e => hij (congrArg (fun t => point (p t)) e))
    (fun e => hjk (congrArg (fun t => point (p t)) e)) (fun e => hik (congrArg (fun t => point (p t)) e))

/-- Nonzero integer circle determinants exclude every cospherical four-element subset. -/
lemma realization_no_four_cospherical :
    ∀ Q : Set ℝ², Q ⊆ realization p ∧ Q.ncard = 4 → ¬ Cospherical Q := by
  rintro Q ⟨hQ, hc⟩
  obtain ⟨a, b, c, e, hab, hac, hae, hbc, hbe, hce, rfl⟩ := Set.ncard_eq_four.mp hc
  obtain ⟨i, rfl⟩ := hQ (by simp : a ∈ ({a, b, c, e} : Set ℝ²))
  obtain ⟨j, rfl⟩ := hQ (by simp : b ∈ ({point (p i), b, c, e} : Set ℝ²))
  obtain ⟨k, rfl⟩ := hQ (by simp : c ∈ ({point (p i), point (p j), c, e} : Set ℝ²))
  obtain ⟨l, rfl⟩ := hQ (by simp : e ∈ ({point (p i), point (p j), point (p k), e} : Set ℝ²))
  apply not_cospherical_of_circleDet_ne_zero
  exact h.circle_ne i j k l (fun e => hab (congrArg (fun t => point (p t)) e))
    (fun e => hac (congrArg (fun t => point (p t)) e)) (fun e => hae (congrArg (fun t => point (p t)) e))
    (fun e => hbc (congrArg (fun t => point (p t)) e)) (fun e => hbe (congrArg (fun t => point (p t)) e))
    (fun e => hce (congrArg (fun t => point (p t)) e))

/-- The distance matrix in the certificate is the actual Euclidean distance matrix. -/
lemma dist_eq (i j : Fin n) : dist (point (p i)) (point (p j)) = (d i j : ℝ) :=
  dist_point_eq (h.distance_nonneg i j) (h.distance_sq i j)

/-- All pairwise distances in the realization are integers. -/
lemma realization_integer_distances :
    (realization p).Pairwise fun a b => dist a b ∈ Set.range Int.cast := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
  exact ⟨d i j, (h.dist_eq i j).symm⟩

/-- Every exact integer certificate gives a configuration with the specified cardinality. -/
theorem exists_configuration : ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧
    NonTrilinear S ∧ (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
    (S.Pairwise fun a b => dist a b ∈ Set.range Int.cast) := by
  exact ⟨realization p, realization_finite p, h.realization_ncard,
    h.realization_nontrilinear, h.realization_no_four_cospherical, h.realization_integer_distances⟩

end IntegerCertificate

/- The seven-point certificate. -/

/-- The seven integer-coordinate points, in the order used by `sevenDistances`. -/
def sevenCoordinates : Fin 7 → ZPoint :=
  ![(0, 0), (374400, -2230800), (1081600, -1488240), (-453024, -1630200),
    (426725, -1630200), (569088, -1291680), (-439040, -1308720)]

/-- The supplied exact distance table, including its zero diagonal. -/
def sevenDistances : Fin 7 → Fin 7 → ℤ :=
  ![![0, 2262000, 1839760, 1691976, 1685125, 1411488, 1380400],
    ![2262000, 0, 1025440, 1022424, 602875, 959088, 1229600],
    ![1839760, 1025440, 0, 1541176, 670085, 548912, 1531200],
    ![1691976, 1022424, 1541176, 0, 879749, 1076712, 321784],
    ![1685125, 602875, 670085, 879749, 0, 367237, 923525],
    ![1411488, 959088, 548912, 1076712, 367237, 0, 1008272],
    ![1380400, 1229600, 1531200, 321784, 923525, 1008272, 0]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- All certificate conditions are verified by kernel reduction on finite integer data.
This checks every ordered pair and every distinct ordered triple and quadruple. -/
theorem seven_certificate : IntegerCertificate sevenCoordinates sevenDistances where
  injective := by decide +kernel
  distance_nonneg := by decide +kernel
  distance_sq := by decide +kernel
  area_ne := by decide +kernel
  circle_ne := by decide +kernel

/-- The concrete set of seven Euclidean points specified by `sevenCoordinates`. -/
def sevenPoints : Set ℝ² := realization sevenCoordinates

/-- Every entry of the supplied table is the corresponding Euclidean distance. -/
theorem seven_point_distances (i j : Fin 7) :
    dist (point (sevenCoordinates i)) (point (sevenCoordinates j)) = (sevenDistances i j : ℝ) :=
  seven_certificate.dist_eq i j

/-- The concrete seven-point set is finite, in general position, and has integral distances. -/
theorem seven_points_spec : sevenPoints.Finite ∧ sevenPoints.ncard = 7 ∧
    NonTrilinear sevenPoints ∧
    (∀ Q : Set ℝ², Q ⊆ sevenPoints ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
    (sevenPoints.Pairwise fun a b => dist a b ∈ Set.range Int.cast) := by
  exact ⟨realization_finite _, seven_certificate.realization_ncard,
    seven_certificate.realization_nontrilinear, seven_certificate.realization_no_four_cospherical,
    seven_certificate.realization_integer_distances⟩

/-- A fully checked seven-point witness; this is only a finite-cardinality result. -/
theorem exists_seven_points : ∃ S : Set ℝ², S.Finite ∧ S.ncard = 7 ∧
    NonTrilinear S ∧ (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
    (S.Pairwise fun a b => dist a b ∈ Set.range Int.cast) :=
  ⟨sevenPoints, seven_points_spec⟩

/-- The stated finite configuration properties are inherited by subsets of any smaller size. -/
theorem exists_points_of_le {m n : ℕ} (hnm : n ≤ m)
    (h : ∃ S : Set ℝ², S.Finite ∧ S.ncard = m ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      (S.Pairwise fun a b => dist a b ∈ Set.range Int.cast)) :
    ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      (S.Pairwise fun a b => dist a b ∈ Set.range Int.cast) := by
  obtain ⟨S, hfin, hcard, htri, hcircle, hdist⟩ := h
  have hle : n ≤ S.ncard := by simpa only [hcard] using hnm
  obtain ⟨T, hTS, hTn⟩ := Set.exists_subset_card_eq hle
  refine ⟨T, hfin.subset hTS, hTn, ?_, ?_, ?_⟩
  · exact Set.Triplewise.mono hTS htri
  · rintro Q ⟨hQT, hQcard⟩
    exact hcircle Q ⟨hQT.trans hTS, hQcard⟩
  · exact Set.Pairwise.mono hTS hdist

/-- All cardinalities from zero through seven inherit the verified configuration properties. -/
theorem exists_points_of_le_seven (n : ℕ) (hn : n ≤ 7) :
    ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      (S.Pairwise fun a b => dist a b ∈ Set.range Int.cast) :=
  exists_points_of_le hn exists_seven_points

-- Transitive axiom checks for the reusable geometry and the final finite witnesses.
#print axioms point_injective
#print axioms dist_point_eq
#print axioms not_collinear_of_areaDet_ne_zero
#print axioms not_cospherical_of_circleDet_ne_zero
#print axioms IntegerCertificate.exists_configuration
#print axioms seven_certificate
#print axioms seven_point_distances
#print axioms seven_points_spec
#print axioms exists_seven_points
#print axioms exists_points_of_le_seven

end Erdos213Certificates
