import Submission.Support

/-!
# Clearing denominators of finite rational-distance configurations

A positive integer dilation turns a finite rational-distance configuration into
an integer-distance configuration, without changing its cardinality, its
`NonTrilinear` property, or the exclusion of four cospherical points. Consequently
existence with rational distances is equivalent to `Support.Configuration` for
every natural cardinality. This file does not import `Submission.Spec` and does
not prove either universal target of Erdős problem 213.
-/

open EuclideanGeometry
open scoped BigOperators

namespace Support

namespace Scaling

/-- Scalar dilation of the Euclidean plane about the origin. -/
def dilation (c : ℝ) (p : Plane) : Plane := c • p

/-- The image of a point set under scalar dilation. -/
def dilateSet (c : ℝ) (S : Set Plane) : Set Plane := dilation c '' S

/-- Scalar dilation, bundled as an affine map. -/
noncomputable def dilationAffine (c : ℝ) : Plane →ᵃ[ℝ] Plane :=
  (c • (LinearMap.id : Plane →ₗ[ℝ] Plane)).toAffineMap

@[simp] theorem dilationAffine_apply (c : ℝ) (p : Plane) :
    dilationAffine c p = dilation c p := rfl

/-- A positive dilation is injective. -/
theorem dilation_injective {c : ℝ} (hc : 0 < c) : Function.Injective (dilation c) :=
  smul_right_injective Plane hc.ne'

/-- Dilation by the inverse scalar undoes a positive dilation. -/
@[simp] theorem dilation_inv_dilation {c : ℝ} (hc : 0 < c) (p : Plane) :
    dilation c⁻¹ (dilation c p) = p := by
  simp [dilation, smul_smul, hc.ne']

/-- Distances scale by the nonnegative dilation factor. -/
theorem dilation_dist {c : ℝ} (hc : 0 ≤ c) (p q : Plane) :
    dist (dilation c p) (dilation c q) = c * dist p q := by
  simpa only [dilation, Real.norm_of_nonneg hc] using dist_smul₀ c p q

/-- Dilation preserves finiteness. -/
theorem dilateSet_finite (c : ℝ) {S : Set Plane} (hS : S.Finite) :
    (dilateSet c S).Finite := hS.image (dilation c)

/-- Positive dilation preserves `ncard`, without needing a finiteness hypothesis. -/
theorem dilateSet_ncard {c : ℝ} (hc : 0 < c) (S : Set Plane) :
    (dilateSet c S).ncard = S.ncard :=
  Set.ncard_image_of_injective S (dilation_injective hc)

/-- Injective affine maps preserve the exact `NonTrilinear` predicate. -/
theorem nonTrilinear_image_affine (f : Plane →ᵃ[ℝ] Plane)
    (hf : Function.Injective f) {S : Set Plane} (hS : NonTrilinear S) :
    NonTrilinear (f '' S) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩ hpq hqr hpr
  have hnon : ¬ Collinear ℝ ({p, q, r} : Set Plane) :=
    hS hp hq hr (fun h => hpq (congrArg f h))
      (fun h => hqr (congrArg f h)) (fun h => hpr (congrArg f h))
  have hind := (affineIndependent_iff_not_collinear_set.mpr hnon).map' f hf
  have hcomp : f ∘ ![p, q, r] = ![f p, f q, f r] := by
    ext i
    fin_cases i <;> rfl
  apply affineIndependent_iff_not_collinear_set.mp
  simpa only [hcomp] using hind

/-- Positive dilation preserves the absence of three collinear points. -/
theorem dilateSet_nonTrilinear {c : ℝ} (hc : 0 < c) {S : Set Plane}
    (hS : NonTrilinear S) : NonTrilinear (dilateSet c S) :=
  nonTrilinear_image_affine (dilationAffine c) (dilation_injective hc) hS

/-- Pull a sphere back by dilation: its center and radius are multiplied by `c⁻¹`.
This applies to the full preimage of an arbitrary cospherical set. -/
theorem cospherical_preimage_dilation {c : ℝ} (hc : 0 < c) {Q : Set Plane}
    (hQ : Cospherical Q) : Cospherical (dilation c ⁻¹' Q) := by
  obtain ⟨o, r, hor⟩ := hQ
  refine ⟨dilation c⁻¹ o, c⁻¹ * r, ?_⟩
  intro p hp
  calc
    dist p (dilation c⁻¹ o) =
        dist (dilation c⁻¹ (dilation c p)) (dilation c⁻¹ o) := by
      rw [dilation_inv_dilation hc]
    _ = c⁻¹ * dist (dilation c p) o := dilation_dist (inv_pos.mpr hc).le _ _
    _ = c⁻¹ * r := by rw [hor _ hp]

/-- Dilation sends a cospherical set to a cospherical set. -/
theorem cospherical_dilateSet {c : ℝ} (hc : 0 ≤ c) {S : Set Plane}
    (hS : Cospherical S) : Cospherical (dilateSet c S) := by
  obtain ⟨o, r, hor⟩ := hS
  refine ⟨dilation c o, c * r, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  rw [dilation_dist hc, hor _ hp]

/-- A four-point cospherical subset of the image pulls back to a four-point
cospherical subset of the original set. The cardinality equality is justified
by injectivity and the subset-of-range condition, not by assuming finiteness. -/
theorem dilateSet_noFourCospherical {c : ℝ} (hc : 0 < c) {S : Set Plane}
    (hS : ∀ Q : Set Plane, Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) :
    ∀ Q : Set Plane, Q ⊆ dilateSet c S ∧ Q.ncard = 4 → ¬ Cospherical Q := by
  rintro Q ⟨hQS, hcard⟩ hcos
  have hpre : dilation c ⁻¹' Q ⊆ S := by
    intro p hp
    obtain ⟨q, hq, heq⟩ := hQS hp
    exact dilation_injective hc heq ▸ hq
  have hrange : Q ⊆ Set.range (dilation c) := by
    intro p hp
    obtain ⟨q, _, heq⟩ := hQS hp
    exact ⟨q, heq⟩
  have hpre_card : (dilation c ⁻¹' Q).ncard = Q.ncard :=
    Set.ncard_preimage_of_injective_subset_range (dilation_injective hc) hrange
  exact hS (dilation c ⁻¹' Q) ⟨hpre, hpre_card.trans hcard⟩
    (cospherical_preimage_dilation hc hcos)

/-- A finite family of rationals has a positive natural common denominator.
We use the product of all (positive) denominators; the empty product is `1`. -/
theorem exists_pos_nat_clearing_denominators {ι : Type*} [Finite ι] (q : ι → ℚ) :
    ∃ D : ℕ, 0 < D ∧
      ∀ i, (D : ℝ) * (q i : ℝ) ∈ Set.range (Int.cast : ℤ → ℝ) := by
  classical
  let := Fintype.ofFinite ι
  let D : ℕ := ∏ i, (q i).den
  refine ⟨D, Finset.prod_pos (fun i _ => (q i).den_pos), ?_⟩
  intro i
  have hdiv : (q i).den ∣ D :=
    Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
  obtain ⟨k, hk⟩ := hdiv
  refine ⟨(k : ℤ) * (q i).num, ?_⟩
  have hq : ((q i).den : ℝ) * (q i : ℝ) = ((q i).num : ℝ) := by
    exact_mod_cast Rat.den_mul_eq_num (q i)
  calc
    (((k : ℤ) * (q i).num : ℤ) : ℝ) =
        (k : ℝ) * (((q i).den : ℝ) * (q i : ℝ)) := by
      rw [Int.cast_mul, Int.cast_natCast, hq]
    _ = (D : ℝ) * (q i : ℝ) := by rw [hk, Nat.cast_mul]; ring

/-- Clear the denominators of all distances of a finite point set, including
its zero diagonal distances. Rational witnesses are chosen on the finite type
`S × S`, so the denominator is shared by every pair. -/
theorem exists_pos_nat_clearing_distances {S : Set Plane} (hfin : S.Finite)
    (hd : S.Pairwise (fun p q => dist p q ∈ Set.range (Rat.cast : ℚ → ℝ))) :
    ∃ D : ℕ, 0 < D ∧ ∀ p ∈ S, ∀ q ∈ S,
      (D : ℝ) * dist p q ∈ Set.range (Int.cast : ℤ → ℝ) := by
  classical
  let := hfin.fintype
  have hrat : ∀ pq : S × S, ∃ q : ℚ, (q : ℝ) = dist (pq.1 : Plane) (pq.2 : Plane) := by
    intro pq
    by_cases h : (pq.1 : Plane) = (pq.2 : Plane)
    · exact ⟨0, by simp [h]⟩
    · exact hd pq.1.property pq.2.property h
  choose q hq using hrat
  obtain ⟨D, hD, hclear⟩ := exists_pos_nat_clearing_denominators q
  refine ⟨D, hD, ?_⟩
  intro p hp r hr
  simpa only [hq] using hclear (⟨p, hp⟩, ⟨r, hr⟩)

/-- A finite rational-distance set has a positive integer dilation with integer
pairwise distances. -/
theorem exists_pos_nat_integerDistances_dilateSet {S : Set Plane} (hfin : S.Finite)
    (hd : S.Pairwise (fun p q => dist p q ∈ Set.range (Rat.cast : ℚ → ℝ))) :
    ∃ D : ℕ, 0 < D ∧ (dilateSet (D : ℝ) S).Pairwise
      (fun p q => dist p q ∈ Set.range (Int.cast : ℤ → ℝ)) := by
  obtain ⟨D, hD, hclear⟩ := exists_pos_nat_clearing_distances hfin hd
  refine ⟨D, hD, ?_⟩
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _
  have hDreal : (0 : ℝ) < D := by exact_mod_cast hD
  rw [dilation_dist hDreal.le]
  exact hclear p hp q hq

end Scaling

/-- The same finite geometric configuration as `Configuration`, but allowing
rational rather than integer pairwise distances. -/
def RationalConfiguration (S : Set Plane) (n : ℕ) : Prop :=
  S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
    (∀ Q : Set Plane, Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
    (S.Pairwise fun p q => dist p q ∈ Set.range (Rat.cast : ℚ → ℝ))

/-- Every integer-distance configuration is already a rational-distance one. -/
theorem Configuration.rational {S : Set Plane} {n : ℕ} (hS : Configuration S n) :
    RationalConfiguration S n := by
  obtain ⟨hfin, hcard, hnt, hnc, hd⟩ := hS
  refine ⟨hfin, hcard, hnt, hnc, ?_⟩
  intro p hp q hq hpq
  obtain ⟨z, hz⟩ := hd hp hq hpq
  exact ⟨(z : ℚ), by simpa only [Rat.cast_intCast] using hz⟩

/-- The stronger witness-level conversion: one positive natural dilation of the
original rational-distance configuration is an integer-distance configuration
of exactly the same cardinality. -/
theorem RationalConfiguration.exists_integer_dilation {S : Set Plane} {n : ℕ}
    (hS : RationalConfiguration S n) :
    ∃ D : ℕ, 0 < D ∧ Configuration (Scaling.dilateSet (D : ℝ) S) n := by
  obtain ⟨hfin, hcard, hnt, hnc, hd⟩ := hS
  obtain ⟨D, hD, hdist⟩ := Scaling.exists_pos_nat_integerDistances_dilateSet hfin hd
  have hDreal : (0 : ℝ) < D := by exact_mod_cast hD
  exact ⟨D, hD, Scaling.dilateSet_finite _ hfin,
    (Scaling.dilateSet_ncard hDreal S).trans hcard,
    Scaling.dilateSet_nonTrilinear hDreal hnt,
    Scaling.dilateSet_noFourCospherical hDreal hnc, hdist⟩

/-- Rational-distance existence implies integer-distance existence. -/
theorem RationalConfiguration.exists_configuration {S : Set Plane} {n : ℕ}
    (hS : RationalConfiguration S n) : ∃ T : Set Plane, Configuration T n := by
  obtain ⟨D, _, hD⟩ := hS.exists_integer_dilation
  exact ⟨Scaling.dilateSet (D : ℝ) S, hD⟩

/-- For every finite cardinality, rational and integer pairwise distances give
equivalent existence questions, with the same geometric general-position conditions. -/
theorem exists_rationalConfiguration_iff_exists_configuration (n : ℕ) :
    (∃ S : Set Plane, RationalConfiguration S n) ↔
      ∃ S : Set Plane, Configuration S n := by
  constructor
  · rintro ⟨S, hS⟩
    exact hS.exists_configuration
  · rintro ⟨S, hS⟩
    exact ⟨S, hS.rational⟩

/-- An unfolded interface for direct integration with the original existential
predicate; no hypotheses on `n` (including `n = 0`) are required. -/
theorem exists_rational_distances_iff_exists_configuration (n : ℕ) :
    (∃ S : Set Plane, S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
      (∀ Q : Set Plane, Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      (S.Pairwise fun p q => dist p q ∈ Set.range (Rat.cast : ℚ → ℝ))) ↔
    ∃ S : Set Plane, Configuration S n :=
  exists_rationalConfiguration_iff_exists_configuration n

end Support
