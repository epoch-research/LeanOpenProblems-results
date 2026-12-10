import FormalConjecturesUtil

/-!
# Exact-coordinate certificates for finite planar configurations

These are conditional, reusable certificate lemmas only; they do not assert the existence
of configurations of any prescribed size.  Coordinates may be rational or integral, and
all finite certificate predicates involve only exact arithmetic and finite quantifiers.
The polynomials `det3` and `det4` are the scalar expansions of the determinants with rows
`[x, y, 1]` and `[x, y, x^2 + y^2, 1]`, respectively.  Their nonvanishing is a sufficient
obstruction; no converse to the four-point criterion is asserted.

For coordinate lists `x y : Fin n → ℚ`, use `a i := (x i, y i)` and
`p i := ratPoint (a i)`.  The theorem `certify_rat_range a length` takes four finite
certificates: injectivity of `a`, `TripleNondegenerate a`, `QuadrupleNondegenerate a`,
and `IntegerDistances a length`.  Its conclusion concerns `Set.range p` and matches the
finiteness, cardinality, general-position, and integer-distance requirements directly.
Use `certify_int_range` for integer coordinates.  Every certificate can be checked with
kernel-verified `decide +kernel` (useful for the opaque arithmetic operations on `ℚ`),
plain `decide` for integral arithmetic, or `norm_num` after enumerating the indices with
`Fin.forall_fin_succ` or `fin_cases`.  No computation over real numbers or decision
procedure for geometric predicates is required.

`RationalDistances.dist` handles rational rather than integer proposed lengths.
The general API `point f` / `certify_range f hf` also works for any commutative ring
with an injective ring homomorphism into `ℝ`.
-/

open EuclideanGeometry

namespace Erdos213.Certificate

section Polynomials

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Squared norm of a coordinate pair. -/
def sqNorm (a : R × R) : R := a.1 ^ 2 + a.2 ^ 2

/-- Squared distance, calculated in the coordinate ring. -/
def sqDist (a b : R × R) : R := (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2

/-- The determinant with rows `[x, y, 1]`, in difference form. -/
def det3 (a b c : R × R) : R :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- The determinant with rows `[x, y, x^2 + y^2, 1]`, expanded in its third column. -/
def det4 (a b c d : R × R) : R :=
  sqNorm a * det3 b c d - sqNorm b * det3 a c d +
    sqNorm c * det3 a b d - sqNorm d * det3 a b c

lemma det3_expansion (a b c : R × R) :
    det3 a b c = a.1 * (b.2 - c.2) + b.1 * (c.2 - a.2) + c.1 * (a.2 - b.2) := by
  dsimp [det3]
  ring

lemma map_sqNorm (f : R →+* S) (a : R × R) :
    f (sqNorm a) = sqNorm (f a.1, f a.2) := by
  simp [sqNorm]

lemma map_sqDist (f : R →+* S) (a b : R × R) :
    f (sqDist a b) = sqDist (f a.1, f a.2) (f b.1, f b.2) := by
  simp [sqDist]

lemma map_det3 (f : R →+* S) (a b c : R × R) :
    f (det3 a b c) = det3 (f a.1, f a.2) (f b.1, f b.2) (f c.1, f c.2) := by
  simp [det3]

lemma map_det4 (f : R →+* S) (a b c d : R × R) :
    f (det4 a b c d) =
      det4 (f a.1, f a.2) (f b.1, f b.2) (f c.1, f c.2) (f d.1, f d.2) := by
  simp [det4, map_sqNorm, map_det3]

/-- Four points whose squared norms are the same affine-linear function have zero `det4`. -/
lemma det4_eq_zero_of_sqNorm_eq (a b c d : R × R) (u v w : R)
    (ha : sqNorm a = u * a.1 + v * a.2 + w)
    (hb : sqNorm b = u * b.1 + v * b.2 + w)
    (hc : sqNorm c = u * c.1 + v * c.2 + w)
    (hd : sqNorm d = u * d.1 + v * d.2 + w) : det4 a b c d = 0 := by
  rw [det4, ha, hb, hc, hd]
  dsimp [det3]
  ring

end Polynomials

section RealGeometry

/-- The Euclidean squared-distance formula in the two standard coordinates. -/
lemma dist_sq (p q : ℝ²) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]

/-- Collinear real points have zero coordinate determinant. -/
lemma det3_eq_zero_of_collinear {a b c : ℝ²} (h : Collinear ℝ ({a, b, c} : Set ℝ²)) :
    det3 (a 0, a 1) (b 0, b 1) (c 0, c 1) = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set ℝ²))).mp h
  obtain ⟨s, hs⟩ := hv b (by simp)
  obtain ⟨t, ht⟩ := hv c (by simp)
  have hs0 := congrArg (fun p : ℝ² => p 0) hs
  have hs1 := congrArg (fun p : ℝ² => p 1) hs
  have ht0 := congrArg (fun p : ℝ² => p 0) ht
  have ht1 := congrArg (fun p : ℝ² => p 1) ht
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hs0 hs1 ht0 ht1
  dsimp [det3]
  rw [hs0, hs1, ht0, ht1]
  ring

lemma not_collinear_of_det3_ne_zero {a b c : ℝ²}
    (h : det3 (a 0, a 1) (b 0, b 1) (c 0, c 1) ≠ 0) :
    ¬ Collinear ℝ ({a, b, c} : Set ℝ²) :=
  fun hc => h (det3_eq_zero_of_collinear hc)

/-- The equation of a circle rewritten as an affine-linear equation for `x^2 + y^2`. -/
lemma sqNorm_eq_of_dist_eq {p center : ℝ²} {radius : ℝ} (h : dist p center = radius) :
    sqNorm (p 0, p 1) = 2 * center 0 * p 0 + 2 * center 1 * p 1 +
      (radius ^ 2 - center 0 ^ 2 - center 1 ^ 2) := by
  have hs := dist_sq p center
  rw [h] at hs
  dsimp [sqNorm]
  nlinarith [hs]

/-- Four cospherical real points have zero lifted-coordinate determinant. -/
lemma det4_eq_zero_of_cospherical {a b c d : ℝ²}
    (h : Cospherical ({a, b, c, d} : Set ℝ²)) :
    det4 (a 0, a 1) (b 0, b 1) (c 0, c 1) (d 0, d 1) = 0 := by
  obtain ⟨center, radius, h⟩ := h
  exact det4_eq_zero_of_sqNorm_eq _ _ _ _ (2 * center 0) (2 * center 1)
    (radius ^ 2 - center 0 ^ 2 - center 1 ^ 2)
    (sqNorm_eq_of_dist_eq (h a (by simp)))
    (sqNorm_eq_of_dist_eq (h b (by simp)))
    (sqNorm_eq_of_dist_eq (h c (by simp)))
    (sqNorm_eq_of_dist_eq (h d (by simp)))

lemma not_cospherical_of_det4_ne_zero {a b c d : ℝ²}
    (h : det4 (a 0, a 1) (b 0, b 1) (c 0, c 1) (d 0, d 1) ≠ 0) :
    ¬ Cospherical ({a, b, c, d} : Set ℝ²) :=
  fun hc => h (det4_eq_zero_of_cospherical hc)

end RealGeometry

section CoordinatePoints

variable {R : Type*} [CommRing R]

/-- Real Euclidean point obtained from coordinates using a ring homomorphism. -/
def point (f : R →+* ℝ) (a : R × R) : ℝ² := WithLp.toLp 2 ![f a.1, f a.2]

@[simp] lemma point_zero (f : R →+* ℝ) (a : R × R) : point f a 0 = f a.1 := rfl
@[simp] lemma point_one (f : R →+* ℝ) (a : R × R) : point f a 1 = f a.2 := rfl

lemma point_injective {f : R →+* ℝ} (hf : Function.Injective f) :
    Function.Injective (point f) := by
  intro a b h
  apply Prod.ext
  · exact hf (congrArg (fun p : ℝ² => p 0) h)
  · exact hf (congrArg (fun p : ℝ² => p 1) h)

lemma dist_point_sq (f : R →+* ℝ) (a b : R × R) :
    dist (point f a) (point f b) ^ 2 = f (sqDist a b) := by
  rw [dist_sq, map_sqDist]
  rfl

/-- The sign condition on the proposed length is essential. -/
lemma dist_point_eq_of_sq (f : R →+* ℝ) {a b : R × R} {length : ℝ}
    (h0 : 0 ≤ length) (h : f (sqDist a b) = length ^ 2) :
    dist (point f a) (point f b) = length := by
  apply (sq_eq_sq₀ dist_nonneg h0).mp
  rw [dist_point_sq, h]

lemma dist_point_eq_int (f : R →+* ℝ) {a b : R × R} {length : ℤ}
    (h0 : 0 ≤ length) (h : sqDist a b = (length : R) ^ 2) :
    dist (point f a) (point f b) = (length : ℝ) := by
  apply dist_point_eq_of_sq f (Int.cast_nonneg h0)
  rw [h, map_pow, map_intCast]

lemma not_collinear_point_of_det3_ne_zero {f : R →+* ℝ} (hf : Function.Injective f)
    {a b c : R × R} (h : det3 a b c ≠ 0) :
    ¬ Collinear ℝ ({point f a, point f b, point f c} : Set ℝ²) := by
  apply not_collinear_of_det3_ne_zero
  simpa only [point_zero, point_one, ← map_det3, ← map_zero f, hf.ne_iff] using h

lemma not_cospherical_point_of_det4_ne_zero {f : R →+* ℝ} (hf : Function.Injective f)
    {a b c d : R × R} (h : det4 a b c d ≠ 0) :
    ¬ Cospherical ({point f a, point f b, point f c, point f d} : Set ℝ²) := by
  apply not_cospherical_of_det4_ne_zero
  simpa only [point_zero, point_one, ← map_det4, ← map_zero f, hf.ne_iff] using h

end CoordinatePoints

section RangeHelpers

/-- Lift a check on distinct indices to the set-theoretic `NonTrilinear` predicate.
Injectivity is not needed: distinct image points necessarily have distinct indices. -/
lemma nonTrilinear_range {ι : Type*} (p : ι → ℝ²)
    (h : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      ¬ Collinear ℝ ({p i, p j, p k} : Set ℝ²)) : NonTrilinear (Set.range p) := by
  rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩ c ⟨k, rfl⟩ hab hbc hac
  exact h i j k (ne_of_apply_ne p hab) (ne_of_apply_ne p hac) (ne_of_apply_ne p hbc)

/-- Lift a check on distinct indices to *every* four-element subset of the range. -/
lemma no_four_cospherical_range {ι : Type*} (p : ι → ℝ²)
    (h : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ Cospherical ({p i, p j, p k, p l} : Set ℝ²)) :
    ∀ Q : Set ℝ², Q ⊆ Set.range p ∧ Q.ncard = 4 → ¬ Cospherical Q := by
  rintro Q ⟨hQ, hcard⟩
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Set.ncard_eq_four.mp hcard
  have ha : a ∈ Set.range p := hQ (by simp)
  have hb : b ∈ Set.range p := hQ (by simp)
  have hc : c ∈ Set.range p := hQ (by simp)
  have hd : d ∈ Set.range p := hQ (by simp)
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  obtain ⟨k, rfl⟩ := hc
  obtain ⟨l, rfl⟩ := hd
  exact h i j k l (ne_of_apply_ne p hab) (ne_of_apply_ne p hac) (ne_of_apply_ne p had)
    (ne_of_apply_ne p hbc) (ne_of_apply_ne p hbd) (ne_of_apply_ne p hcd)

lemma pairwise_integer_dist_range {ι : Type*} (p : ι → ℝ²) (length : ι → ι → ℤ)
    (h : ∀ i j, dist (p i) (p j) = (length i j : ℝ)) :
    (Set.range p).Pairwise (fun a b => dist a b ∈ Set.range (Int.cast : ℤ → ℝ)) := by
  rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩ _
  exact ⟨length i j, (h i j).symm⟩

end RangeHelpers

section FiniteCertificates

variable {R : Type*} [CommRing R] {n : ℕ}

/-- A finite, purely algebraic check for every triple of distinct indices. -/
def TripleNondegenerate (a : Fin n → R × R) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → det3 (a i) (a j) (a k) ≠ 0

/-- A finite, purely algebraic check for every quadruple of distinct indices. -/
def QuadrupleNondegenerate (a : Fin n → R × R) : Prop :=
  ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    det4 (a i) (a j) (a k) (a l) ≠ 0

/-- A nonnegative integer distance table, checked by squaring in the coordinate ring.
The table includes the diagonal; its diagonal entries must therefore be zero when the
coordinate ring embeds in `ℝ`. -/
def IntegerDistances (a : Fin n → R × R) (length : Fin n → Fin n → ℤ) : Prop :=
  ∀ i j, 0 ≤ length i j ∧ sqDist (a i) (a j) = (length i j : R) ^ 2

instance decidableTripleNondegenerate [DecidableEq R] (a : Fin n → R × R) :
    Decidable (TripleNondegenerate a) := by
  unfold TripleNondegenerate
  infer_instance

instance decidableQuadrupleNondegenerate [DecidableEq R] (a : Fin n → R × R) :
    Decidable (QuadrupleNondegenerate a) := by
  unfold QuadrupleNondegenerate
  infer_instance

instance decidableIntegerDistances [DecidableEq R] (a : Fin n → R × R)
    (length : Fin n → Fin n → ℤ) : Decidable (IntegerDistances a length) := by
  unfold IntegerDistances
  infer_instance

lemma finite_range_point (f : R →+* ℝ) (a : Fin n → R × R) :
    (Set.range (fun i => point f (a i))).Finite := Set.finite_range _

lemma ncard_range_point {f : R →+* ℝ} (hf : Function.Injective f)
    {a : Fin n → R × R} (ha : Function.Injective a) :
    (Set.range (fun i => point f (a i))).ncard = n := by
  have hi : Function.Injective (fun i => point f (a i)) := (point_injective hf).comp ha
  simpa only [Nat.card_fin] using Set.ncard_range_of_injective hi

lemma nonTrilinear_range_point {f : R →+* ℝ} (hf : Function.Injective f)
    {a : Fin n → R × R} (h : TripleNondegenerate a) :
    NonTrilinear (Set.range (fun i => point f (a i))) := by
  apply nonTrilinear_range
  intro i j k hij hik hjk
  exact not_collinear_point_of_det3_ne_zero hf (h i j k hij hik hjk)

lemma no_four_cospherical_range_point {f : R →+* ℝ} (hf : Function.Injective f)
    {a : Fin n → R × R} (h : QuadrupleNondegenerate a) :
    ∀ Q : Set ℝ², Q ⊆ Set.range (fun i => point f (a i)) ∧ Q.ncard = 4 →
      ¬ Cospherical Q := by
  apply no_four_cospherical_range
  intro i j k l hij hik hil hjk hjl hkl
  exact not_cospherical_point_of_det4_ne_zero hf (h i j k l hij hik hil hjk hjl hkl)

lemma IntegerDistances.dist {a : Fin n → R × R} {length : Fin n → Fin n → ℤ}
    (h : IntegerDistances a length) (f : R →+* ℝ) (i j : Fin n) :
    dist (point f (a i)) (point f (a j)) = (length i j : ℝ) :=
  dist_point_eq_int f (h i j).1 (h i j).2

lemma IntegerDistances.pairwise_range {a : Fin n → R × R}
    {length : Fin n → Fin n → ℤ} (h : IntegerDistances a length) (f : R →+* ℝ) :
    (Set.range (fun i => point f (a i))).Pairwise
      (fun p q => Dist.dist p q ∈ Set.range (Int.cast : ℤ → ℝ)) :=
  pairwise_integer_dist_range _ length (h.dist f)

/-- A strictly positive off-diagonal distance table can also certify injectivity. -/
lemma IntegerDistances.point_injective {a : Fin n → R × R}
    {length : Fin n → Fin n → ℤ} (h : IntegerDistances a length) (f : R →+* ℝ)
    (hpos : ∀ i j, i ≠ j → 0 < length i j) :
    Function.Injective (fun i => point f (a i)) := by
  intro i j hij
  by_contra hne
  change point f (a i) = point f (a j) at hij
  have hd := h.dist f i j
  rw [hij, dist_self] at hd
  have hp : (0 : ℝ) < length i j := by exact_mod_cast hpos i j hne
  linarith

lemma IntegerDistances.injective {a : Fin n → R × R}
    {length : Fin n → Fin n → ℤ} (h : IntegerDistances a length) (f : R →+* ℝ)
    (hpos : ∀ i j, i ≠ j → 0 < length i j) : Function.Injective a := by
  intro i j hij
  exact h.point_injective f hpos (congrArg (point f) hij)

/-- Assemble exact algebraic checks into the geometric properties of a finite range.
This is a conditional certificate theorem, not an existence theorem for configurations. -/
theorem certify_range (f : R →+* ℝ) (hf : Function.Injective f)
    (a : Fin n → R × R) (length : Fin n → Fin n → ℤ)
    (ha : Function.Injective a) (h3 : TripleNondegenerate a)
    (h4 : QuadrupleNondegenerate a) (hd : IntegerDistances a length) :
    let S := Set.range (fun i => point f (a i))
    S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      S.Pairwise (fun p q => dist p q ∈ Set.range (Int.cast : ℤ → ℝ)) := by
  exact ⟨finite_range_point f a, ncard_range_point hf ha, nonTrilinear_range_point hf h3,
    no_four_cospherical_range_point hf h4, hd.pairwise_range f⟩

end FiniteCertificates

section RationalAndIntegerCoordinates

/-- The Euclidean point with the given rational coordinates. -/
noncomputable def ratPoint (a : ℚ × ℚ) : ℝ² := point (Rat.castHom ℝ) a

/-- The Euclidean point with the given integer coordinates. -/
noncomputable def intPoint (a : ℤ × ℤ) : ℝ² := point (Int.castRingHom ℝ) a

@[simp] lemma ratPoint_zero (a : ℚ × ℚ) : ratPoint a 0 = (a.1 : ℝ) := rfl
@[simp] lemma ratPoint_one (a : ℚ × ℚ) : ratPoint a 1 = (a.2 : ℝ) := rfl
@[simp] lemma intPoint_zero (a : ℤ × ℤ) : intPoint a 0 = (a.1 : ℝ) := rfl
@[simp] lemma intPoint_one (a : ℤ × ℤ) : intPoint a 1 = (a.2 : ℝ) := rfl

lemma ratPoint_injective : Function.Injective ratPoint := point_injective Rat.cast_injective
lemma intPoint_injective : Function.Injective intPoint := point_injective Int.cast_injective

lemma dist_ratPoint_sq (a b : ℚ × ℚ) :
    dist (ratPoint a) (ratPoint b) ^ 2 = ((sqDist a b : ℚ) : ℝ) :=
  dist_point_sq (Rat.castHom ℝ) a b

lemma dist_intPoint_sq (a b : ℤ × ℤ) :
    dist (intPoint a) (intPoint b) ^ 2 = ((sqDist a b : ℤ) : ℝ) :=
  dist_point_sq (Int.castRingHom ℝ) a b

lemma dist_ratPoint_eq {a b : ℚ × ℚ} {length : ℚ}
    (h0 : 0 ≤ length) (h : sqDist a b = length ^ 2) :
    dist (ratPoint a) (ratPoint b) = (length : ℝ) := by
  apply dist_point_eq_of_sq (Rat.castHom ℝ) (by exact_mod_cast h0)
  change ((sqDist a b : ℚ) : ℝ) = (length : ℝ) ^ 2
  exact_mod_cast h

lemma dist_ratPoint_eq_int {a b : ℚ × ℚ} {length : ℤ}
    (h0 : 0 ≤ length) (h : sqDist a b = (length : ℚ) ^ 2) :
    dist (ratPoint a) (ratPoint b) = (length : ℝ) :=
  dist_point_eq_int (Rat.castHom ℝ) h0 h

lemma dist_intPoint_eq {a b : ℤ × ℤ} {length : ℤ}
    (h0 : 0 ≤ length) (h : sqDist a b = length ^ 2) :
    dist (intPoint a) (intPoint b) = (length : ℝ) :=
  dist_point_eq_int (Int.castRingHom ℝ) h0 h

lemma not_collinear_ratPoint_of_det3_ne_zero {a b c : ℚ × ℚ} (h : det3 a b c ≠ 0) :
    ¬ Collinear ℝ ({ratPoint a, ratPoint b, ratPoint c} : Set ℝ²) :=
  not_collinear_point_of_det3_ne_zero Rat.cast_injective h

lemma not_collinear_intPoint_of_det3_ne_zero {a b c : ℤ × ℤ} (h : det3 a b c ≠ 0) :
    ¬ Collinear ℝ ({intPoint a, intPoint b, intPoint c} : Set ℝ²) :=
  not_collinear_point_of_det3_ne_zero Int.cast_injective h

lemma not_cospherical_ratPoint_of_det4_ne_zero {a b c d : ℚ × ℚ}
    (h : det4 a b c d ≠ 0) :
    ¬ Cospherical ({ratPoint a, ratPoint b, ratPoint c, ratPoint d} : Set ℝ²) :=
  not_cospherical_point_of_det4_ne_zero Rat.cast_injective h

lemma not_cospherical_intPoint_of_det4_ne_zero {a b c d : ℤ × ℤ}
    (h : det4 a b c d ≠ 0) :
    ¬ Cospherical ({intPoint a, intPoint b, intPoint c, intPoint d} : Set ℝ²) :=
  not_cospherical_point_of_det4_ne_zero Int.cast_injective h

variable {n : ℕ}

lemma ncard_range_ratPoint {a : Fin n → ℚ × ℚ} (ha : Function.Injective a) :
    (Set.range (fun i => ratPoint (a i))).ncard = n :=
  ncard_range_point (f := Rat.castHom ℝ) Rat.cast_injective ha

lemma ncard_range_intPoint {a : Fin n → ℤ × ℤ} (ha : Function.Injective a) :
    (Set.range (fun i => intPoint (a i))).ncard = n :=
  ncard_range_point (f := Int.castRingHom ℝ) Int.cast_injective ha

lemma nonTrilinear_range_ratPoint {a : Fin n → ℚ × ℚ} (h : TripleNondegenerate a) :
    NonTrilinear (Set.range (fun i => ratPoint (a i))) :=
  nonTrilinear_range_point (f := Rat.castHom ℝ) Rat.cast_injective h

lemma nonTrilinear_range_intPoint {a : Fin n → ℤ × ℤ} (h : TripleNondegenerate a) :
    NonTrilinear (Set.range (fun i => intPoint (a i))) :=
  nonTrilinear_range_point (f := Int.castRingHom ℝ) Int.cast_injective h

lemma no_four_cospherical_range_ratPoint {a : Fin n → ℚ × ℚ}
    (h : QuadrupleNondegenerate a) :
    ∀ Q : Set ℝ², Q ⊆ Set.range (fun i => ratPoint (a i)) ∧ Q.ncard = 4 →
      ¬ Cospherical Q :=
  no_four_cospherical_range_point (f := Rat.castHom ℝ) Rat.cast_injective h

lemma no_four_cospherical_range_intPoint {a : Fin n → ℤ × ℤ}
    (h : QuadrupleNondegenerate a) :
    ∀ Q : Set ℝ², Q ⊆ Set.range (fun i => intPoint (a i)) ∧ Q.ncard = 4 →
      ¬ Cospherical Q :=
  no_four_cospherical_range_point (f := Int.castRingHom ℝ) Int.cast_injective h

/-- An exact nonnegative rational distance table. -/
def RationalDistances (a : Fin n → ℚ × ℚ) (length : Fin n → Fin n → ℚ) : Prop :=
  ∀ i j, 0 ≤ length i j ∧ sqDist (a i) (a j) = length i j ^ 2

instance decidableRationalDistances (a : Fin n → ℚ × ℚ) (length : Fin n → Fin n → ℚ) :
    Decidable (RationalDistances a length) := by
  unfold RationalDistances
  infer_instance

lemma RationalDistances.dist {a : Fin n → ℚ × ℚ} {length : Fin n → Fin n → ℚ}
    (h : RationalDistances a length) (i j : Fin n) :
    dist (ratPoint (a i)) (ratPoint (a j)) = (length i j : ℝ) :=
  dist_ratPoint_eq (h i j).1 (h i j).2

/-- Ready-to-use rational-coordinate certificate.  All four hypotheses can be checked
by finite exact computations (`decide +kernel`, or `norm_num` after unfolding and
enumerating the finite indices). -/
theorem certify_rat_range (a : Fin n → ℚ × ℚ) (length : Fin n → Fin n → ℤ)
    (ha : Function.Injective a) (h3 : TripleNondegenerate a)
    (h4 : QuadrupleNondegenerate a) (hd : IntegerDistances a length) :
    let S := Set.range (fun i => ratPoint (a i))
    S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      S.Pairwise (fun p q => dist p q ∈ Set.range (Int.cast : ℤ → ℝ)) :=
  certify_range (Rat.castHom ℝ) Rat.cast_injective a length ha h3 h4 hd

/-- Ready-to-use integer-coordinate certificate; the determinant and squared-distance
checks are performed in `ℤ`, not `ℝ`. -/
theorem certify_int_range (a : Fin n → ℤ × ℤ) (length : Fin n → Fin n → ℤ)
    (ha : Function.Injective a) (h3 : TripleNondegenerate a)
    (h4 : QuadrupleNondegenerate a) (hd : IntegerDistances a length) :
    let S := Set.range (fun i => intPoint (a i))
    S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      S.Pairwise (fun p q => dist p q ∈ Set.range (Int.cast : ℤ → ℝ)) :=
  certify_range (Int.castRingHom ℝ) Int.cast_injective a length ha h3 h4 hd

end RationalAndIntegerCoordinates

end Erdos213.Certificate
