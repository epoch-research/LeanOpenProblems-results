import Submission.FiniteWitness
import Submission.RationalReduction

/-!
# A single quadratic model for integral-distance planar configurations

`Erdos213.QuadraticModel.exists_normal_form` proves that any noncollinear planar set
with integral pairwise distances admits a global affine equivalence multiplying all
Euclidean distances by a positive **natural** number. Thus its scale is, in particular,
a positive rational number. Every transformed point has the form `(X, sqrt(k) * Y)`
with `X Y : ℤ` and the same `k : ℕ`, `0 < k`. No rationality of the original
coordinates is assumed; the normal-form theorem does not even require finiteness.

`exists_configuration_normal_form` also records preservation of finiteness,
cardinality, no collinear triple, no cospherical four-element subset, and integral
distances. `Certificate n` packages the resulting data as integer coordinate and
natural distance arrays, with integer orientation and weighted circle determinants.
For `n ≥ 3`, `integral_iff_certificate` proves equivalence with the exact integral
existential body, and `Erdos213.rationalConfiguration_iff_quadraticCertificate`
proves equivalence with the existing rational-distance formulation.

## Construction

Choose noncollinear anchors `A B C`, with integer distances `a = AB`, `b = AC`,
`c = BC`. Set `W = a² + b² - c²` and `K = 4a²b² - W²`. The Gram identity gives
`K = 4 * orientation A B C ^ 2 > 0`. For each vertex `P`, set
`U = AP² + a² - BP²` and `V = AP² + b² - CP²`. Both are integers. The coordinates
are `X = K*U`, `Y = 2a²*V - W*U`, and the similarity scale is `2*a*K`.
The distance identity is `ΔX² + K*ΔY² = (2*a*K*dist P Q)²`, proved by explicit
planar dot-product and orientation identities. The radicand need not be squarefree.

This file imports neither `Spec` nor the unproved Erdős conjecture. It proves a
normal form and equivalences only, not existence for new or arbitrary cardinalities.
-/

open EuclideanGeometry
open Erdos213.FiniteWitness

namespace Erdos213.QuadraticModel

/-- The point with coordinates `(x, sqrt(k) * y)`. -/
noncomputable def point (k : ℕ) (x y : ℤ) : ℝ² :=
  WithLp.toLp 2 ![(x : ℝ), Real.sqrt (k : ℝ) * (y : ℝ)]

@[simp] lemma point_zero (k : ℕ) (x y : ℤ) : point k x y 0 = (x : ℝ) := rfl
@[simp] lemma point_one (k : ℕ) (x y : ℤ) :
    point k x y 1 = Real.sqrt (k : ℝ) * (y : ℝ) := rfl

/- ## Anchor geometry and the explicit similarity -/

/-- In the real plane the orientation determinant detects collinearity. -/
lemma collinear_of_orientation_eq_zero {a b c : ℝ²} (h : orientation a b c = 0) :
    Collinear ℝ ({a, b, c} : Set ℝ²) := by
  by_cases hx : b 0 - a 0 = 0
  · by_cases hy : b 1 - a 1 = 0
    · have hab : b = a := by
        ext i
        fin_cases i <;> simp_all only [Fin.zero_eta, Fin.isValue, Fin.mk_one, sub_eq_zero]
      subst b
      simpa using (collinear_pair ℝ a c)
    · apply (collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set ℝ²))).mpr
      refine ⟨b - a, ?_⟩
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with hp | hp | hp <;> subst p
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
        have hc : c 0 - a 0 = 0 := by
          simp only [orientation, hx, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h
          exact h.resolve_left hy
        ext i
        fin_cases i
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
            smul_eq_mul]
          simp [hx, sub_eq_zero.mp hc]
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
            smul_eq_mul]
          change c 1 = (c 1 - a 1) / (b 1 - a 1) * (b 1 - a 1) + a 1
          rw [div_mul_cancel₀ _ hy]
          ring
  · apply (collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set ℝ²))).mpr
    refine ⟨b - a, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with hp | hp | hp <;> subst p
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
      ext i
      fin_cases i
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          smul_eq_mul]
        change c 0 = (c 0 - a 0) / (b 0 - a 0) * (b 0 - a 0) + a 0
        rw [div_mul_cancel₀ _ hx]
        ring
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          smul_eq_mul]
        change c 1 = (c 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) + a 1
        field_simp
        dsimp [orientation] at h
        nlinarith only [h]

/-- Twice the dot product of two displacements from `a`. -/
def projection (a b p : ℝ²) : ℝ :=
  2 * ((p 0 - a 0) * (b 0 - a 0) + (p 1 - a 1) * (b 1 - a 1))

lemma projection_eq_dist (a b p : ℝ²) :
    projection a b p = dist p a ^ 2 + dist a b ^ 2 - dist p b ^ 2 := by
  simp only [projection, dist_sq_coordinates]
  ring

/-- The planar Gram determinant is the squared orientation determinant. -/
lemma gram_eq_orientation (a b c : ℝ²) :
    4 * dist a b ^ 2 * dist a c ^ 2 - projection a b c ^ 2 =
      4 * orientation a b c ^ 2 := by
  simp only [dist_sq_coordinates, projection, orientation]
  ring

/-- Removing the projection along `AB` leaves the product of two orientations. -/
lemma orthogonal_projection (a b c p : ℝ²) :
    2 * dist a b ^ 2 * projection a c p - projection a b c * projection a b p =
      4 * orientation a b c * orientation a b p := by
  simp only [dist_sq_coordinates, projection, orientation]
  ring

/-- A real two-by-two matrix acts linearly on the Euclidean plane. -/
noncomputable def matrixLinear (r s t u : ℝ) : ℝ² →ₗ[ℝ] ℝ² where
  toFun p := WithLp.toLp 2 ![r * p 0 + s * p 1, t * p 0 + u * p 1]
  map_add' p q := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c p := by
    ext i
    fin_cases i <;> simp <;> ring

/-- The affine coordinate map based at the first anchor. -/
noncomputable def frameMap (a b c : ℝ²) (k : ℝ) : ℝ² →ᵃ[ℝ] ℝ² where
  toFun p := matrixLinear
    (2 * k * (b 0 - a 0)) (2 * k * (b 1 - a 1))
    (-4 * Real.sqrt k * orientation a b c * (b 1 - a 1))
    (4 * Real.sqrt k * orientation a b c * (b 0 - a 0)) (p - a)
  linear := matrixLinear
    (2 * k * (b 0 - a 0)) (2 * k * (b 1 - a 1))
    (-4 * Real.sqrt k * orientation a b c * (b 1 - a 1))
    (4 * Real.sqrt k * orientation a b c * (b 0 - a 0))
  map_vadd' p v := by
    simp only [vadd_eq_add, add_sub_assoc, map_add]

lemma frameMap_zero (a b c p : ℝ²) (k : ℝ) :
    frameMap a b c k p 0 = k * projection a b p := by
  simp [frameMap, matrixLinear, projection]
  ring

lemma frameMap_one (a b c p : ℝ²) (k : ℝ) :
    frameMap a b c k p 1 = Real.sqrt k *
      (2 * dist a b ^ 2 * projection a c p - projection a b c * projection a b p) := by
  rw [orthogonal_projection]
  simp [frameMap, matrixLinear, orientation]
  ring

/-- The squared-distance identity for the explicit normalizing map. -/
lemma frameMap_dist_sq (a b c p q : ℝ²) {k : ℝ}
    (hk : 0 ≤ k) (hgram : k = 4 * orientation a b c ^ 2) :
    dist (frameMap a b c k p) (frameMap a b c k q) ^ 2 =
      (2 * dist a b * k * dist p q) ^ 2 := by
  have hcoef : (4 * Real.sqrt k * orientation a b c) ^ 2 = (2 * k) ^ 2 := by
    calc
      _ = 16 * (Real.sqrt k ^ 2) * orientation a b c ^ 2 := by ring
      _ = (2 * k) ^ 2 := by rw [Real.sq_sqrt hk, hgram]; ring
  calc
    _ = (2 * k * ((b 0 - a 0) * (p 0 - q 0) +
          (b 1 - a 1) * (p 1 - q 1))) ^ 2 +
        (4 * Real.sqrt k * orientation a b c *
          ((b 0 - a 0) * (p 1 - q 1) - (b 1 - a 1) * (p 0 - q 0))) ^ 2 := by
      simp only [dist_sq_coordinates, frameMap, matrixLinear, AffineMap.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, PiLp.sub_apply]
      simp
      ring
    _ = (2 * k) ^ 2 * (((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) *
        ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2)) := by
      rw [mul_pow (2 * k), mul_pow (4 * Real.sqrt k * orientation a b c), hcoef]
      ring
    _ = _ := by simp only [mul_pow, dist_sq_coordinates]; ring

lemma frameMap_dist (a b c p q : ℝ²) {k : ℝ}
    (hk : 0 ≤ k) (hgram : k = 4 * orientation a b c ^ 2) :
    dist (frameMap a b c k p) (frameMap a b c k q) =
      2 * dist a b * k * dist p q := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  exact frameMap_dist_sq a b c p q hk hgram

/-- A distance-scaling affine map with positive scale is an affine equivalence. -/
lemma affineMap_bijective_of_dist {f : ℝ² →ᵃ[ℝ] ℝ²} {m : ℝ} (hm : 0 < m)
    (h : ∀ p q, dist (f p) (f q) = m * dist p q) : Function.Bijective f := by
  have hi : Function.Injective f := by
    intro p q hpq
    have hz : m * dist p q = 0 := by rw [← h, hpq, dist_self]
    exact dist_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hm.ne')
  exact ⟨hi, f.linear_surjective_iff.mp
    (LinearMap.surjective_of_injective (f.linear_injective_iff.mpr hi))⟩

/-- Integer nonnegative distances may be represented by natural numbers, including the diagonal. -/
lemma exists_nat_distance {S : Set ℝ²}
    (hdist : S.Pairwise fun p q => dist p q ∈ Set.range Int.cast)
    {p q : ℝ²} (hp : p ∈ S) (hq : q ∈ S) :
    ∃ d : ℕ, dist p q = (d : ℝ) := by
  by_cases hpq : p = q
  · subst q
    exact ⟨0, by simp⟩
  · obtain ⟨z, hz⟩ := hdist hp hq hpq
    have hz0 : 0 ≤ z := by
      exact_mod_cast (show (0 : ℝ) ≤ (z : ℝ) by rw [hz]; exact dist_nonneg)
    refine ⟨z.toNat, ?_⟩
    rw [← hz]
    exact_mod_cast (Int.toNat_of_nonneg hz0).symm

/- ## Normal form and preservation of configurations -/

/-- An integral-distance set with three noncollinear anchors has a quadratic model.
The change of coordinates is a global affine equivalence with positive natural scale.
No finiteness or rationality of the original coordinates is assumed. -/
theorem exists_normal_form_of_anchors {S : Set ℝ²} {A B C : ℝ²}
    (hA : A ∈ S) (hB : B ∈ S) (hC : C ∈ S)
    (hcol : ¬ Collinear ℝ ({A, B, C} : Set ℝ²))
    (hdist : S.Pairwise fun p q => dist p q ∈ Set.range Int.cast) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ ∃ f : ℝ² ≃ᵃ[ℝ] ℝ²,
      (∀ p q, dist (f p) (f q) = (m : ℝ) * dist p q) ∧
      (∀ p ∈ S, ∃ x y : ℤ, f p = point k x y) ∧
      (∀ p ∈ S, ∀ q ∈ S, ∃ d : ℕ, dist (f p) (f q) = (d : ℝ)) := by
  obtain ⟨a, ha⟩ := exists_nat_distance hdist hA hB
  obtain ⟨b, hb⟩ := exists_nat_distance hdist hA hC
  obtain ⟨c, hc⟩ := exists_nat_distance hdist hB hC
  have haPos : 0 < a := by
    have h := dist_pos.mpr (ne₁₂_of_not_collinear hcol)
    rw [ha] at h
    exact_mod_cast h
  have ho : orientation A B C ≠ 0 := fun h => hcol (collinear_of_orientation_eq_zero h)
  let W : ℤ := (a : ℤ) ^ 2 + (b : ℤ) ^ 2 - (c : ℤ) ^ 2
  let K : ℤ := 4 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 - W ^ 2
  have hW : (W : ℝ) = projection A B C := by
    simp only [W, Int.cast_sub, Int.cast_add, Int.cast_pow, Int.cast_natCast]
    rw [projection_eq_dist, dist_comm C A, dist_comm C B, ha, hb, hc]
    ring
  have hK : (K : ℝ) = 4 * orientation A B C ^ 2 := by
    rw [← gram_eq_orientation]
    simp only [K, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      Int.cast_natCast, hW, ha, hb]
  have hKpos : 0 < K := by
    exact_mod_cast (show (0 : ℝ) < (K : ℝ) by rw [hK]; positivity)
  let k := K.toNat
  have hkZ : (k : ℤ) = K := Int.toNat_of_nonneg hKpos.le
  have hk : 0 < k := by
    exact_mod_cast (show (0 : ℤ) < (k : ℤ) by rw [hkZ]; exact hKpos)
  have hkR : (k : ℝ) = 4 * orientation A B C ^ 2 := by
    calc
      _ = (K : ℝ) := by exact_mod_cast hkZ
      _ = _ := hK
  let m := 2 * a * k
  have hm : 0 < m := by dsimp [m]; positivity
  have hscale : ∀ p q, dist (frameMap A B C (k : ℝ) p) (frameMap A B C (k : ℝ) q) =
      (m : ℝ) * dist p q := by
    intro p q
    rw [frameMap_dist A B C p q (Nat.cast_nonneg k) hkR, ha]
    simp only [m, Nat.cast_mul, Nat.cast_ofNat]
  let f : ℝ² ≃ᵃ[ℝ] ℝ² := AffineEquiv.ofBijective
    (affineMap_bijective_of_dist (Nat.cast_pos.mpr hm) hscale)
  refine ⟨k, m, hk, hm, f, hscale, ?_, ?_⟩
  · intro p hp
    obtain ⟨ap, hap⟩ := exists_nat_distance hdist hp hA
    obtain ⟨bp, hbp⟩ := exists_nat_distance hdist hp hB
    obtain ⟨cp, hcp⟩ := exists_nat_distance hdist hp hC
    let U : ℤ := (ap : ℤ) ^ 2 + (a : ℤ) ^ 2 - (bp : ℤ) ^ 2
    let V : ℤ := (ap : ℤ) ^ 2 + (b : ℤ) ^ 2 - (cp : ℤ) ^ 2
    have hU : (U : ℝ) = projection A B p := by
      simp only [U, Int.cast_sub, Int.cast_add, Int.cast_pow, Int.cast_natCast]
      rw [projection_eq_dist, hap, ha, hbp]
    have hV : (V : ℝ) = projection A C p := by
      simp only [V, Int.cast_sub, Int.cast_add, Int.cast_pow, Int.cast_natCast]
      rw [projection_eq_dist, hap, hb, hcp]
    refine ⟨(k : ℤ) * U, 2 * (a : ℤ) ^ 2 * V - W * U, ?_⟩
    apply PiLp.ext
    intro i
    fin_cases i
    · change frameMap A B C (k : ℝ) p 0 = (((k : ℤ) * U : ℤ) : ℝ)
      rw [frameMap_zero]
      simp only [Int.cast_mul, Int.cast_natCast, hU]
    · change frameMap A B C (k : ℝ) p 1 =
        Real.sqrt (k : ℝ) * ((2 * (a : ℤ) ^ 2 * V - W * U : ℤ) : ℝ)
      rw [frameMap_one]
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
        Int.cast_natCast, hU, hV, hW, ha]
  · intro p hp q hq
    obtain ⟨d, hd⟩ := exists_nat_distance hdist hp hq
    refine ⟨m * d, ?_⟩
    change dist (frameMap A B C (k : ℝ) p) (frameMap A B C (k : ℝ) q) = _
    rw [hscale, hd]
    exact (Nat.cast_mul m d).symm

/-- Noncollinearity of a set is witnessed by three of its points. -/
lemma exists_noncollinear_triple {S : Set ℝ²} (hS : ¬ Collinear ℝ S) :
    ∃ A ∈ S, ∃ B ∈ S, ∃ C ∈ S, ¬ Collinear ℝ ({A, B, C} : Set ℝ²) := by
  by_contra! h
  apply hS
  rcases S.eq_empty_or_nonempty with rfl | ⟨A, hA⟩
  · exact collinear_empty ℝ ℝ²
  by_cases hB : ∃ B ∈ S, A ≠ B
  · obtain ⟨B, hB, hAB⟩ := hB
    apply (collinear_iff_of_mem hA).mpr
    refine ⟨B - A, ?_⟩
    intro p hp
    have hp' := (h A hA B hB p hp).mem_affineSpan_of_mem_of_ne
      (by simp : A ∈ ({A, B, p} : Set ℝ²)) (by simp : B ∈ ({A, B, p} : Set ℝ²))
      (by simp : p ∈ ({A, B, p} : Set ℝ²)) hAB
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp'
    exact ⟨r, by simpa only [AffineMap.lineMap_apply, vsub_eq_sub] using hr.symm⟩
  · apply (collinear_singleton (k := ℝ) A).subset
    intro p hp
    have hAp : A = p := by by_contra hn; exact hB ⟨p, hp, hn⟩
    simp [hAp]

/-- Every noncollinear integral-distance planar set, even without a finiteness assumption,
has integer coordinates in a single quadratic model after a positive integer similarity. -/
theorem exists_normal_form {S : Set ℝ²} (hS : ¬ Collinear ℝ S)
    (hdist : S.Pairwise fun p q => dist p q ∈ Set.range Int.cast) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ ∃ f : ℝ² ≃ᵃ[ℝ] ℝ²,
      (∀ p q, dist (f p) (f q) = (m : ℝ) * dist p q) ∧
      (∀ p ∈ S, ∃ x y : ℤ, f p = point k x y) ∧
      (∀ p ∈ S, ∀ q ∈ S, ∃ d : ℕ, dist (f p) (f q) = (d : ℝ)) := by
  obtain ⟨A, hA, B, hB, C, hC, hcol⟩ := exists_noncollinear_triple hS
  exact exists_normal_form_of_anchors hA hB hC hcol hdist

/-- An affine equivalence preserves and reflects collinearity. -/
lemma collinear_image_iff (f : ℝ² ≃ᵃ[ℝ] ℝ²) (S : Set ℝ²) :
    Collinear ℝ (f '' S) ↔ Collinear ℝ S := by
  constructor
  · intro h
    have hi := RationalReduction.collinear_image_affineMap f.symm.toAffineMap h
    simpa only [Set.image_image, AffineEquiv.coe_toAffineMap, f.symm_apply_apply,
      Set.image_id'] using hi
  · exact RationalReduction.collinear_image_affineMap f.toAffineMap

/-- An affine equivalence preserves the absence of collinear triples. -/
lemma nonTrilinear_image (f : ℝ² ≃ᵃ[ℝ] ℝ²) {S : Set ℝ²} (h : NonTrilinear S) :
    NonTrilinear (f '' S) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩ hpq hqr hpr hcol
  apply h hp hq hr (fun he => hpq (congrArg f he))
    (fun he => hqr (congrArg f he)) (fun he => hpr (congrArg f he))
  apply (collinear_image_iff f {p, q, r}).mp
  simpa only [Set.image_insert_eq, Set.image_singleton] using hcol

/-- Scaling all distances by a nonzero factor preserves and reflects cosphericity. -/
lemma cospherical_image_iff (f : ℝ² ≃ᵃ[ℝ] ℝ²) {m : ℝ} (hm : m ≠ 0)
    (hscale : ∀ p q, dist (f p) (f q) = m * dist p q) (S : Set ℝ²) :
    Cospherical (f '' S) ↔ Cospherical S := by
  constructor
  · rintro ⟨o, r, hr⟩
    refine ⟨f.symm o, r / m, ?_⟩
    intro p hp
    apply (eq_div_iff hm).mpr
    have ht := hscale p (f.symm o)
    rw [f.apply_symm_apply, hr (f p) ⟨p, hp, rfl⟩] at ht
    rw [mul_comm]
    exact ht.symm
  · rintro ⟨o, r, hr⟩
    refine ⟨f o, m * r, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    rw [hscale, hr p hp]

/-- A global similarity preserves the absence of cospherical four-element subsets. -/
lemma no_four_cospherical_image (f : ℝ² ≃ᵃ[ℝ] ℝ²) {m : ℝ} (hm : m ≠ 0)
    (hscale : ∀ p q, dist (f p) (f q) = m * dist p q) {S : Set ℝ²}
    (h : ∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) :
    ∀ Q : Set ℝ², Q ⊆ f '' S ∧ Q.ncard = 4 → ¬ Cospherical Q := by
  intro Q ⟨hQ, hcard⟩ hcos
  let T := f.symm '' Q
  have hT : T ⊆ S := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, rfl⟩ := hQ hp
    simpa only [f.symm_apply_apply] using hq
  have hTcard : T.ncard = 4 :=
    (Set.ncard_image_of_injective Q f.symm.injective).trans hcard
  apply h T ⟨hT, hTcard⟩
  apply (cospherical_image_iff f hm hscale T).mp
  simpa only [T, Set.image_image, f.apply_symm_apply, Set.image_id'] using hcos

/-- A finite integral configuration of at least three points has a quadratic normal form,
with unchanged cardinality and both general-position conditions. -/
theorem exists_configuration_normal_form {S : Set ℝ²} (hS : S.Finite)
    (hcard : 3 ≤ S.ncard) (hline : NonTrilinear S)
    (hcircle : ∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q)
    (hdist : S.Pairwise fun p q => dist p q ∈ Set.range Int.cast) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ ∃ f : ℝ² ≃ᵃ[ℝ] ℝ²,
      (∀ p q, dist (f p) (f q) = (m : ℝ) * dist p q) ∧
      (∀ p ∈ f '' S, ∃ x y : ℤ, p = point k x y) ∧
      (f '' S).Finite ∧ (f '' S).ncard = S.ncard ∧ NonTrilinear (f '' S) ∧
      (∀ Q : Set ℝ², Q ⊆ f '' S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      ((f '' S).Pairwise fun p q => dist p q ∈ Set.range Int.cast) := by
  obtain ⟨A, B, C, hA, hB, hC, hAB, hAC, hBC⟩ :=
    (Set.two_lt_ncard_iff hS).mp (by omega)
  obtain ⟨k, m, hk, hm, f, hscale, hcoords, hdist'⟩ :=
    exists_normal_form_of_anchors hA hB hC (hline hA hB hC hAB hBC hAC) hdist
  refine ⟨k, m, hk, hm, f, hscale, ?_, hS.image f,
    Set.ncard_image_of_injective S f.injective, nonTrilinear_image f hline,
    no_four_cospherical_image f (Nat.cast_ne_zero.mpr hm.ne') hscale hcircle, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hcoords p hp
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _
    obtain ⟨d, hd⟩ := hdist' p hp q hq
    exact ⟨(d : ℤ), by simpa only [Int.cast_natCast] using hd.symm⟩


/- ## Exact determinant tests and integer-array certificates -/

/-- The converse of the equal-radius linear equation for the center. -/
lemma dist_eq_of_normSq_sub {a b o : ℝ²}
    (h : normSq b - normSq a =
      2 * o 0 * (b 0 - a 0) + 2 * o 1 * (b 1 - a 1)) :
    dist b o = dist a o := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp only [dist_sq_coordinates]
  dsimp [normSq] at h
  nlinarith only [h]

/-- With the first three points noncollinear, a zero circle determinant is sufficient
for cosphericity. -/
lemma cospherical_of_circleDet_eq_zero {a b c d : ℝ²}
    (ho : orientation a b c ≠ 0) (hd : circleDet a b c d = 0) :
    Cospherical ({a, b, c, d} : Set ℝ²) := by
  let o : ℝ² := WithLp.toLp 2 ![
    ((normSq b - normSq a) * (c 1 - a 1) - (normSq c - normSq a) * (b 1 - a 1)) /
      (2 * orientation a b c),
    ((b 0 - a 0) * (normSq c - normSq a) - (c 0 - a 0) * (normSq b - normSq a)) /
      (2 * orientation a b c)]
  have hb : normSq b - normSq a =
      2 * o 0 * (b 0 - a 0) + 2 * o 1 * (b 1 - a 1) := by
    dsimp [o]
    field_simp
    dsimp [orientation]
    ring
  have hc : normSq c - normSq a =
      2 * o 0 * (c 0 - a 0) + 2 * o 1 * (c 1 - a 1) := by
    dsimp [o]
    field_simp
    dsimp [orientation]
    ring
  have hd' : normSq d - normSq a =
      2 * o 0 * (d 0 - a 0) + 2 * o 1 * (d 1 - a 1) := by
    dsimp [o]
    field_simp
    dsimp [circleDet] at hd
    dsimp [orientation]
    linear_combination hd
  refine ⟨o, dist a o, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with hp | hp | hp | hp <;> subst p
  · rfl
  · exact dist_eq_of_normSq_sub hb
  · exact dist_eq_of_normSq_sub hc
  · exact dist_eq_of_normSq_sub hd'

/-- An integer coordinate pair interpreted in the common quadratic model. -/
noncomputable def ofCoordinates (k : ℕ) (a : Fin 2 → ℤ) : ℝ² := point k (a 0) (a 1)

@[simp] lemma ofCoordinates_zero (k : ℕ) (a : Fin 2 → ℤ) :
    ofCoordinates k a 0 = (a 0 : ℝ) := rfl

@[simp] lemma ofCoordinates_one (k : ℕ) (a : Fin 2 → ℤ) :
    ofCoordinates k a 1 = Real.sqrt (k : ℝ) * (a 1 : ℝ) := rfl

/-- The integer quadratic form defining squared norms in the model. -/
def weightedNormSq (k : ℕ) (a : Fin 2 → ℤ) : ℤ := a 0 ^ 2 + (k : ℤ) * a 1 ^ 2

/-- The integer circle determinant for the quadratic model. -/
def weightedCircleDet (k : ℕ) (a b c d : Fin 2 → ℤ) : ℤ :=
  (b 0 - a 0) * ((c 1 - a 1) * (weightedNormSq k d - weightedNormSq k a) -
    (weightedNormSq k c - weightedNormSq k a) * (d 1 - a 1)) -
  (b 1 - a 1) * ((c 0 - a 0) * (weightedNormSq k d - weightedNormSq k a) -
    (weightedNormSq k c - weightedNormSq k a) * (d 0 - a 0)) +
  (weightedNormSq k b - weightedNormSq k a) * ((c 0 - a 0) * (d 1 - a 1) -
    (c 1 - a 1) * (d 0 - a 0))

lemma normSq_ofCoordinates (k : ℕ) (a : Fin 2 → ℤ) :
    normSq (ofCoordinates k a) = (weightedNormSq k a : ℝ) := by
  simp [normSq, weightedNormSq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]

lemma dist_sq_ofCoordinates (k : ℕ) (a b : Fin 2 → ℤ) :
    dist (ofCoordinates k a) (ofCoordinates k b) ^ 2 =
      (((a 0 - b 0) ^ 2 + (k : ℤ) * (a 1 - b 1) ^ 2 : ℤ) : ℝ) := by
  rw [dist_sq_coordinates]
  simp only [ofCoordinates_zero, ofCoordinates_one, Int.cast_add, Int.cast_pow,
    Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  calc
    _ = ((a 0 : ℝ) - (b 0 : ℝ)) ^ 2 + Real.sqrt (k : ℝ) ^ 2 *
        ((a 1 : ℝ) - (b 1 : ℝ)) ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg k)]

lemma orientation_ofCoordinates (k : ℕ) (a b c : Fin 2 → ℤ) :
    orientation (ofCoordinates k a) (ofCoordinates k b) (ofCoordinates k c) =
      Real.sqrt (k : ℝ) * ((orientation a b c : ℤ) : ℝ) := by
  simp only [orientation, ofCoordinates_zero, ofCoordinates_one]
  push_cast
  ring

lemma circleDet_ofCoordinates (k : ℕ) (a b c d : Fin 2 → ℤ) :
    circleDet (ofCoordinates k a) (ofCoordinates k b) (ofCoordinates k c)
      (ofCoordinates k d) = Real.sqrt (k : ℝ) * (weightedCircleDet k a b c d : ℝ) := by
  simp only [circleDet, weightedCircleDet, normSq_ofCoordinates,
    ofCoordinates_zero, ofCoordinates_one]
  push_cast
  ring

lemma ofCoordinates_injective {k : ℕ} (hk : 0 < k) :
    Function.Injective (ofCoordinates k) := by
  intro a b h
  have hx := congrArg (fun p : ℝ² => p 0) h
  have hy := congrArg (fun p : ℝ² => p 1) h
  simp only [ofCoordinates_zero] at hx
  simp only [ofCoordinates_one] at hy
  have hs : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)).ne'
  ext i
  fin_cases i
  · exact_mod_cast hx
  · exact_mod_cast (mul_left_cancel₀ hs hy)

lemma not_collinear_of_integer_orientation {k : ℕ} (hk : 0 < k)
    {a b c : Fin 2 → ℤ} (h : orientation a b c ≠ 0) :
    ¬ Collinear ℝ ({ofCoordinates k a, ofCoordinates k b, ofCoordinates k c} : Set ℝ²) := by
  apply not_collinear_of_orientation_ne_zero
  rw [orientation_ofCoordinates]
  exact mul_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)).ne' (by exact_mod_cast h)

lemma not_cospherical_of_integer_circleDet {k : ℕ} (hk : 0 < k)
    {a b c d : Fin 2 → ℤ} (h : weightedCircleDet k a b c d ≠ 0) :
    ¬ Cospherical ({ofCoordinates k a, ofCoordinates k b,
      ofCoordinates k c, ofCoordinates k d} : Set ℝ²) := by
  apply not_cospherical_of_circleDet_ne_zero
  rw [circleDet_ofCoordinates]
  exact mul_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)).ne' (by exact_mod_cast h)

/-- A finite, purely integer-array certificate. Every field is an integer/natural
arithmetic assertion over finite index sets. No squarefreeness of `k` is required. -/
structure Certificate (n : ℕ) where
  /-- The common radicand. -/
  k : ℕ
  /-- Positivity excludes collapse of the second coordinate. -/
  k_pos : 0 < k
  /-- Integer coordinate pairs for the vertices. -/
  coordinates : Fin n → Fin 2 → ℤ
  /-- The table of actual distances after realization. -/
  distances : Fin n → Fin n → ℕ
  /-- Distinct indices represent distinct vertices. -/
  injective : Function.Injective coordinates
  /-- Quadratic-form square-distance certificates, including the diagonal. -/
  distance_sq : ∀ i j,
    (coordinates i 0 - coordinates j 0) ^ 2 +
      (k : ℤ) * (coordinates i 1 - coordinates j 1) ^ 2 = (distances i j : ℤ) ^ 2
  /-- No three distinct vertices are collinear. -/
  orientation_ne : ∀ i j l,
    i ≠ j → j ≠ l → i ≠ l → orientation (coordinates i) (coordinates j) (coordinates l) ≠ 0
  /-- No four distinct vertices are cospherical. -/
  circle_ne : ∀ i j l r,
    i ≠ j → i ≠ l → i ≠ r → j ≠ l → j ≠ r → l ≠ r →
      weightedCircleDet k (coordinates i) (coordinates j) (coordinates l) (coordinates r) ≠ 0

/-- The Euclidean realization of a certificate. -/
noncomputable def Certificate.realize {n : ℕ} (c : Certificate n) (i : Fin n) : ℝ² :=
  ofCoordinates c.k (c.coordinates i)

lemma Certificate.realize_injective {n : ℕ} (c : Certificate n) :
    Function.Injective c.realize :=
  (ofCoordinates_injective c.k_pos).comp c.injective

lemma Certificate.realize_dist {n : ℕ} (c : Certificate n) (i j : Fin n) :
    dist (c.realize i) (c.realize j) = (c.distances i j : ℝ) := by
  apply (sq_eq_sq₀ dist_nonneg (Nat.cast_nonneg _)).mp
  rw [Certificate.realize, Certificate.realize, dist_sq_ofCoordinates]
  exact_mod_cast c.distance_sq i j

/-- Every integer-array certificate gives precisely an integral configuration of the
kind used in Erdős 213. This direction works for every cardinality. -/
theorem Certificate.exists_integral {n : ℕ} (c : Certificate n) :
    ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      (S.Pairwise fun p q => dist p q ∈ Set.range Int.cast) := by
  refine ⟨Set.range c.realize, Set.finite_range _, ?_, ?_, ?_, ?_⟩
  · simpa using Set.ncard_range_of_injective c.realize_injective
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨l, rfl⟩ hij hjl hil
    apply not_collinear_of_integer_orientation c.k_pos
    exact c.orientation_ne i j l (fun h => hij (congrArg c.realize h))
      (fun h => hjl (congrArg c.realize h)) (fun h => hil (congrArg c.realize h))
  · intro Q ⟨hQ, hcard⟩
    obtain ⟨a, b, d, e, hab, had, hae, hbd, hbe, hde, rfl⟩ := Set.ncard_eq_four.mp hcard
    obtain ⟨i, rfl⟩ := hQ (by simp : a ∈ ({a, b, d, e} : Set ℝ²))
    obtain ⟨j, rfl⟩ := hQ (by simp : b ∈ ({c.realize i, b, d, e} : Set ℝ²))
    obtain ⟨l, rfl⟩ := hQ (by simp : d ∈ ({c.realize i, c.realize j, d, e} : Set ℝ²))
    obtain ⟨r, rfl⟩ := hQ (by simp : e ∈ ({c.realize i, c.realize j, c.realize l, e} : Set ℝ²))
    apply not_cospherical_of_integer_circleDet c.k_pos
    exact c.circle_ne i j l r
      (fun h => hab (congrArg c.realize h)) (fun h => had (congrArg c.realize h))
      (fun h => hae (congrArg c.realize h)) (fun h => hbd (congrArg c.realize h))
      (fun h => hbe (congrArg c.realize h)) (fun h => hde (congrArg c.realize h))
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact ⟨(c.distances i j : ℤ), by simpa only [Int.cast_natCast] using (c.realize_dist i j).symm⟩

/-- A finite configuration already lying in a quadratic model gives a purely integer
certificate. The noncollinear triples make the circle determinant test necessary as well
as sufficient. -/
theorem certificate_of_grid {n k : ℕ} {S : Set ℝ²} (hk : 0 < k)
    (hS : S.Finite) (hcard : S.ncard = n) (hline : NonTrilinear S)
    (hcircle : ∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q)
    (hdist : S.Pairwise fun p q => dist p q ∈ Set.range Int.cast)
    (hcoords : ∀ p ∈ S, ∃ x y : ℤ, p = point k x y) :
    Nonempty (Certificate n) := by
  classical
  obtain ⟨N, p, hp, hrange⟩ := hS.fin_param
  have hN : N = n := by
    have ht := Set.ncard_range_of_injective hp
    rw [hrange, hcard] at ht
    simpa using ht.symm
  subst N
  have hpS (i : Fin n) : p i ∈ S := by
    rw [← hrange]
    exact Set.mem_range_self i
  choose x y hxy using fun i : Fin n => hcoords (p i) (hpS i)
  let a : Fin n → Fin 2 → ℤ := fun i => ![x i, y i]
  have ha (i : Fin n) : ofCoordinates k (a i) = p i := (hxy i).symm
  choose d hd using fun i j : Fin n => exists_nat_distance hdist (hpS i) (hpS j)
  have hai : Function.Injective a := by
    intro i j hij
    apply hp
    rw [← ha i, ← ha j, hij]
  have ho (i j l : Fin n) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
      orientation (p i) (p j) (p l) ≠ 0 := by
    intro hz
    exact hline (hpS i) (hpS j) (hpS l) (hp.ne hij) (hp.ne hjl) (hp.ne hil)
      (collinear_of_orientation_eq_zero hz)
  refine ⟨{
    k := k
    k_pos := hk
    coordinates := a
    distances := d
    injective := hai
    distance_sq := ?_
    orientation_ne := ?_
    circle_ne := ?_ }⟩
  · intro i j
    have ht := dist_sq_ofCoordinates k (a i) (a j)
    simp only [ha, hd] at ht
    exact_mod_cast ht.symm
  · intro i j l hij hjl hil hz
    apply ho i j l hij hjl hil
    rw [← ha i, ← ha j, ← ha l, orientation_ofCoordinates, hz, Int.cast_zero, mul_zero]
  · intro i j l r hij hil hir hjl hjr hlr hz
    have hQsub : ({p i, p j, p l, p r} : Set ℝ²) ⊆ S := by
      intro t ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> exact hpS _
    have hQcard : ({p i, p j, p l, p r} : Set ℝ²).ncard = 4 :=
      Set.ncard_eq_four.mpr ⟨p i, p j, p l, p r, hp.ne hij, hp.ne hil, hp.ne hir,
        hp.ne hjl, hp.ne hjr, hp.ne hlr, rfl⟩
    apply hcircle _ ⟨hQsub, hQcard⟩
    apply cospherical_of_circleDet_eq_zero (ho i j l hij hjl hil)
    rw [← ha i, ← ha j, ← ha l, ← ha r, circleDet_ofCoordinates, hz, Int.cast_zero, mul_zero]

/-- Every finite integral configuration of at least three points has an integer-array
certificate, without any rational-coordinate hypothesis. -/
theorem certificate_of_integral {n : ℕ} (hn : 3 ≤ n)
    (h : ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      (S.Pairwise fun p q => dist p q ∈ Set.range Int.cast)) :
    Nonempty (Certificate n) := by
  obtain ⟨S, hS, hcard, hline, hcircle, hdist⟩ := h
  obtain ⟨k, _m, hk, _hm, f, _hscale, hcoords, hT, hTcard, hTline, hTcircle, hTdist⟩ :=
    exists_configuration_normal_form hS (by omega) hline hcircle hdist
  exact certificate_of_grid hk hT (hTcard.trans hcard) hTline hTcircle hTdist hcoords

/-- For `n ≥ 3`, the exact integral-distance existential body is equivalent to a finite
integer-array certificate. This is a reformulation, not an existence assertion. -/
theorem integral_iff_certificate (n : ℕ) (hn : 3 ≤ n) :
    (∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      (S.Pairwise fun p q => dist p q ∈ Set.range Int.cast)) ↔
    Nonempty (Certificate n) := by
  constructor
  · exact certificate_of_integral hn
  · rintro ⟨c⟩
    exact c.exists_integral

end Erdos213.QuadraticModel

namespace Erdos213

/-- For `n ≥ 3`, rational-distance existence is equivalent to a single-quadratic-model
integer-array certificate. No assertion of existence for arbitrary `n` is made. -/
theorem rationalConfiguration_iff_quadraticCertificate (n : ℕ) (hn : 3 ≤ n) :
    RationalConfiguration n ↔ Nonempty (QuadraticModel.Certificate n) :=
  (rationalConfiguration_iff_integral n).trans (QuadraticModel.integral_iff_certificate n hn)

end Erdos213
