import Submission.Certificates

/-!
# Rational-distance reduction

For each cardinality, the configuration predicate from `Submission.Certificates`
is equivalent to the same predicate with rational distances.  Only distances,
not coordinates, are assumed rational.  A common positive natural denominator
of the finitely many distances gives an injective scalar dilation to an
integral-distance configuration.

This is an equivalence of existence predicates, not a proof that either
predicate holds for every cardinality.
-/

namespace Erdos213Certificates

open EuclideanGeometry
open scoped BigOperators

/-- The exact analogue of `Configuration` with rational rather than integer distances. -/
def RationalConfiguration (n : ℕ) : Prop :=
  ∃ S : Set Plane, S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
    (∀ T ⊆ S, T.ncard = 4 → ¬ Cospherical T) ∧
    S.Pairwise (fun a b => dist a b ∈ Set.range (Rat.cast : ℚ → ℝ))

/-- A finite family of rationals has a common positive natural denominator.
The conclusion is expressed directly in the real numbers. -/
theorem finite_common_denominator {ι : Type*} [Fintype ι] (q : ι → ℚ) :
    ∃ D : ℕ, 0 < D ∧
      ∀ i, (D : ℝ) * (q i : ℝ) ∈ Set.range (Int.cast : ℤ → ℝ) := by
  classical
  let D : ℕ := ∏ i, (q i).den
  refine ⟨D, Finset.prod_pos (fun i _ => (q i).den_pos), ?_⟩
  intro i
  have hdiv : (q i).den ∣ D :=
    Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
  obtain ⟨k, hk⟩ := hdiv
  have hq : ((q i).den : ℝ) * (q i : ℝ) = ((q i).num : ℝ) := by
    exact_mod_cast (Rat.den_mul_eq_num (q i))
  refine ⟨(q i).num * (k : ℤ), ?_⟩
  rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← hq]
  ring

/-- Clear all distances in a finite set, including the zero distances on the diagonal.
No hypothesis is made about the coordinates of its points. -/
theorem finite_rational_distances_common_denominator {S : Set Plane} (hfin : S.Finite)
    (hdist : S.Pairwise (fun a b => dist a b ∈ Set.range (Rat.cast : ℚ → ℝ))) :
    ∃ D : ℕ, 0 < D ∧ ∀ a ∈ S, ∀ b ∈ S,
      (D : ℝ) * dist a b ∈ Set.range (Int.cast : ℤ → ℝ) := by
  classical
  let : Fintype S := hfin.fintype
  have hr : ∀ ab : S × S, ∃ q : ℚ, (q : ℝ) = dist (ab.1 : Plane) (ab.2 : Plane) := by
    intro ab
    by_cases h : (ab.1 : Plane) = (ab.2 : Plane)
    · exact ⟨0, by simp [h]⟩
    · exact hdist ab.1.property ab.2.property h
  choose q hq using hr
  obtain ⟨D, hD, hden⟩ := finite_common_denominator q
  refine ⟨D, hD, ?_⟩
  intro a ha b hb
  simpa only [hq] using hden (⟨a, ha⟩, ⟨b, hb⟩)

/-- A nonzero scalar dilation of the plane is injective. -/
theorem dilation_injective {c : ℝ} (hc : c ≠ 0) :
    Function.Injective (fun p : Plane => c • p) :=
  smul_right_injective Plane hc

/-- Nonzero scalar dilation preserves the cardinality of any set. -/
theorem dilation_ncard {c : ℝ} (hc : c ≠ 0) (S : Set Plane) :
    ((fun p : Plane => c • p) '' S).ncard = S.ncard :=
  Set.ncard_image_of_injective S (dilation_injective hc)

/-- Collinearity of a triple is unchanged by nonzero scalar dilation.
This follows from preservation of affine independence by an injective affine map. -/
theorem collinear_dilation_triple_iff {c : ℝ} (hc : c ≠ 0) (a b d : Plane) :
    Collinear ℝ {c • a, c • b, c • d} ↔ Collinear ℝ {a, b, d} := by
  let f : Plane →ᵃ[ℝ] Plane := (c • (LinearMap.id : Plane →ₗ[ℝ] Plane)).toAffineMap
  have hf : Function.Injective f := dilation_injective hc
  have heq : f ∘ ![a, b, d] = ![c • a, c • b, c • d] := by
    ext i
    fin_cases i <;> rfl
  have hi := f.affineIndependent_iff (p := ![a, b, d]) hf
  rw [heq] at hi
  rw [collinear_iff_not_affineIndependent_set, collinear_iff_not_affineIndependent_set]
  exact not_congr hi

/-- Nonzero dilation preserves the absence of collinear triples. -/
theorem nonTrilinear_dilation {c : ℝ} (hc : c ≠ 0) {S : Set Plane}
    (hS : NonTrilinear S) : NonTrilinear ((fun p : Plane => c • p) '' S) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨d, hd, rfl⟩ hab hbd had hcol
  exact hS ha hb hd
    (fun h => hab (congrArg (fun p : Plane => c • p) h))
    (fun h => hbd (congrArg (fun p : Plane => c • p) h))
    (fun h => had (congrArg (fun p : Plane => c • p) h))
    ((collinear_dilation_triple_iff hc a b d).mp hcol)

/-- Dilation sends a cospherical set to a cospherical set, scaling the center
and multiplying its radius by the norm of the scalar. -/
theorem cospherical_dilation (c : ℝ) {S : Set Plane} (hS : Cospherical S) :
    Cospherical ((fun p : Plane => c • p) '' S) := by
  obtain ⟨o, r, hr⟩ := hS
  refine ⟨c • o, ‖c‖ * r, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  rw [dist_smul₀, hr p hp]

/-- Nonzero dilation both preserves and reflects cosphericity. -/
theorem cospherical_dilation_iff {c : ℝ} (hc : c ≠ 0) (S : Set Plane) :
    Cospherical ((fun p : Plane => c • p) '' S) ↔ Cospherical S := by
  constructor
  · intro hS
    have h := cospherical_dilation c⁻¹ hS
    simpa only [Set.image_image, inv_smul_smul₀ hc, Set.image_id'] using h
  · exact cospherical_dilation c

/-- Pulling back a four-point subset along an injective dilation preserves its
cardinality and cosphericity.  Consequently, the no-four-cospherical condition
is preserved. -/
theorem no_four_cospherical_dilation {c : ℝ} (hc : c ≠ 0) {S : Set Plane}
    (hS : ∀ T ⊆ S, T.ncard = 4 → ¬ Cospherical T) :
    ∀ T ⊆ (fun p : Plane => c • p) '' S, T.ncard = 4 → ¬ Cospherical T := by
  intro T hT hcard hcos
  let U : Set Plane := (fun p : Plane => c • p) ⁻¹' T
  have hUS : U ⊆ S := by
    intro p hp
    obtain ⟨q, hq, heq⟩ := hT hp
    exact (dilation_injective hc heq) ▸ hq
  have hTrange : T ⊆ Set.range (fun p : Plane => c • p) :=
    hT.trans (Set.image_subset_range _ _)
  have hUT : (fun p : Plane => c • p) '' U = T :=
    Set.image_preimage_eq_of_subset hTrange
  have hUcard : U.ncard = 4 := by
    rw [← dilation_ncard hc U, hUT, hcard]
  apply hS U hUS hUcard
  apply (cospherical_dilation_iff hc U).mp
  rwa [hUT]

/-- Rational distances on a finite set become integral after a positive natural dilation. -/
theorem finite_rational_distances_dilation {S : Set Plane} (hfin : S.Finite)
    (hdist : S.Pairwise (fun a b => dist a b ∈ Set.range (Rat.cast : ℚ → ℝ))) :
    ∃ D : ℕ, 0 < D ∧
      ((fun p : Plane => (D : ℝ) • p) '' S).Pairwise
        (fun a b => dist a b ∈ Set.range (Int.cast : ℤ → ℝ)) := by
  obtain ⟨D, hD, hden⟩ := finite_rational_distances_common_denominator hfin hdist
  refine ⟨D, hD, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _
  simpa only [dist_smul₀, Real.norm_natCast] using hden a ha b hb

/-- Every integral-distance configuration is already a rational-distance configuration. -/
theorem Configuration.rational {n : ℕ} (h : Configuration n) : RationalConfiguration n := by
  obtain ⟨S, hfin, hcard, htri, hcircle, hdist⟩ := h
  refine ⟨S, hfin, hcard, htri, hcircle, ?_⟩
  intro a ha b hb hab
  obtain ⟨z, hz⟩ := hdist ha hb hab
  exact ⟨(z : ℚ), by simpa only [Rat.cast_intCast] using hz⟩

/-- Clear the finitely many distance denominators, preserving all geometric
conditions and the exact cardinality. -/
theorem RationalConfiguration.integral {n : ℕ} (h : RationalConfiguration n) :
    Configuration n := by
  obtain ⟨S, hfin, hcard, htri, hcircle, hdist⟩ := h
  obtain ⟨D, hD, hintegral⟩ := finite_rational_distances_dilation hfin hdist
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  refine ⟨(fun p : Plane => (D : ℝ) • p) '' S, hfin.image _, ?_,
    nonTrilinear_dilation hD0 htri, no_four_cospherical_dilation hD0 hcircle, hintegral⟩
  exact (dilation_ncard hD0 S).trans hcard

/-- Exact equivalence for each cardinality: integral and rational distances yield
precisely the same existence predicate. -/
theorem configuration_iff_rationalConfiguration (n : ℕ) :
    Configuration n ↔ RationalConfiguration n :=
  ⟨Configuration.rational, RationalConfiguration.integral⟩

/-- The equivalence with the rational-distance predicate written out in full. -/
theorem configuration_iff_rational_distances (n : ℕ) :
    Configuration n ↔
      ∃ S : Set Plane, S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
        (∀ T ⊆ S, T.ncard = 4 → ¬ Cospherical T) ∧
        S.Pairwise (fun a b => dist a b ∈ Set.range (Rat.cast : ℚ → ℝ)) :=
  configuration_iff_rationalConfiguration n

end Erdos213Certificates

-- Trust audit: only propext, Classical.choice, and Quot.sound are allowed.
#print axioms Erdos213Certificates.finite_common_denominator
#print axioms Erdos213Certificates.finite_rational_distances_common_denominator
#print axioms Erdos213Certificates.dilation_injective
#print axioms Erdos213Certificates.dilation_ncard
#print axioms Erdos213Certificates.collinear_dilation_triple_iff
#print axioms Erdos213Certificates.nonTrilinear_dilation
#print axioms Erdos213Certificates.cospherical_dilation
#print axioms Erdos213Certificates.cospherical_dilation_iff
#print axioms Erdos213Certificates.no_four_cospherical_dilation
#print axioms Erdos213Certificates.finite_rational_distances_dilation
#print axioms Erdos213Certificates.Configuration.rational
#print axioms Erdos213Certificates.RationalConfiguration.integral
#print axioms Erdos213Certificates.configuration_iff_rationalConfiguration
#print axioms Erdos213Certificates.configuration_iff_rational_distances
