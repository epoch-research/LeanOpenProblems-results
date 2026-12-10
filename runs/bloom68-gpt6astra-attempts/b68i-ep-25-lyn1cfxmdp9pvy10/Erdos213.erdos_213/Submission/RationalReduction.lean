import FormalConjecturesUtil

/-!
# Rational-distance reformulation of the finite configuration in Erdős problem 213

`Erdos213.RationalConfiguration n` asks for a finite `n`-point set in Euclidean `ℝ²`,
with no collinear triple and no cospherical four-element subset, whose pairwise distances
are rational. `Erdos213.rationalConfiguration_iff_integral` proves its equivalence with
the exact integral-distance existential body used by `Erdos213For`.

The forward implication uses a positive natural common multiple of the finitely many
rational denominators, and dilates the original set by that integer. Distances are
multiplied by the scale, cardinality is unchanged, and applying the inverse affine
map and rescaling sphere centers preserve the two general-position conditions.

This file imports neither `Spec` nor `FiniteWitness`. It is a supporting reformulation,
not an existence assertion for any new cardinality or for all cardinalities.
-/

open EuclideanGeometry

namespace Erdos213

/-- A finite rational-distance planar configuration in general position. -/
def RationalConfiguration (n : ℕ) : Prop :=
  ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧
    NonTrilinear S ∧
    (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
    (S.Pairwise fun p q => dist p q ∈ Set.range Rat.cast)

namespace RationalReduction

/-- A finite family of rational numbers has a positive natural common denominator. -/
lemma exists_pos_common_denominator (t : Finset ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∀ q ∈ t, q.den ∣ m := by
  refine ⟨∏ q ∈ t, q.den, Finset.prod_pos (fun q _ => q.den_pos), ?_⟩
  exact fun q hq => Finset.dvd_prod_of_mem Rat.den hq

/-- A multiple of the denominator clears a rational number's denominator in `ℝ`. -/
lemma mul_ratCast_mem_intCast {q : ℚ} {m : ℕ} (hm : q.den ∣ m) :
    (m : ℝ) * (q : ℝ) ∈ Set.range Int.cast := by
  obtain ⟨k, rfl⟩ := hm
  refine ⟨q.num * (k : ℤ), ?_⟩
  have hq : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
    exact_mod_cast q.den_mul_eq_num
  simp only [Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  rw [mul_right_comm (q.den : ℝ) (k : ℝ) (q : ℝ), hq]

/-- A finite set of rational real numbers can be multiplied into the integers. -/
lemma clear_finite_rational_set (T : Set ℝ) (hT : T.Finite)
    (hRat : T ⊆ Set.range Rat.cast) :
    ∃ m : ℕ, 0 < m ∧ ∀ x ∈ T, (m : ℝ) * x ∈ Set.range Int.cast := by
  let R : Set ℚ := (Rat.cast : ℚ → ℝ) ⁻¹' T
  have hR : R.Finite := hT.preimage Rat.cast_injective.injOn
  obtain ⟨m, hm, hden⟩ := exists_pos_common_denominator hR.toFinset
  refine ⟨m, hm, ?_⟩
  intro x hx
  obtain ⟨q, rfl⟩ := hRat hx
  exact mul_ratCast_mem_intCast (hden q (hR.mem_toFinset.mpr hx))

/-- One positive natural number clears every pairwise rational distance in a finite set. -/
lemma clear_pairwise_denominators {X : Type*} [PseudoMetricSpace X]
    {S : Set X} (hS : S.Finite)
    (hRat : S.Pairwise fun p q => dist p q ∈ Set.range Rat.cast) :
    ∃ m : ℕ, 0 < m ∧
      S.Pairwise (fun p q => (m : ℝ) * dist p q ∈ Set.range Int.cast) := by
  have hD : (Set.image2 dist S S).Finite := Set.Finite.image2 dist hS hS
  have hRatD : Set.image2 dist S S ⊆ Set.range Rat.cast := by
    rintro _ ⟨p, hp, q, hq, rfl⟩
    by_cases hpq : p = q
    · subst q
      exact ⟨0, by simp⟩
    · exact hRat hp hq hpq
  obtain ⟨m, hm, hmul⟩ := clear_finite_rational_set _ hD hRatD
  exact ⟨m, hm, fun p hp q hq _ => hmul _ ⟨p, hp, q, hq, rfl⟩⟩


/-- Positive real dilation multiplies Euclidean distance by its scale. -/
lemma dist_smul_of_pos {c : ℝ} (hc : 0 < c) (p q : ℝ²) :
    dist (c • p) (c • q) = c * dist p q := by
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hc]

/-- Nonzero dilation is injective. -/
lemma smul_injective {c : ℝ} (hc : c ≠ 0) :
    Function.Injective (fun p : ℝ² => c • p) :=
  smul_right_injective ℝ² hc

/-- Nonzero dilation preserves set cardinality. -/
lemma ncard_smul_image {c : ℝ} (hc : c ≠ 0) (S : Set ℝ²) :
    ((fun p : ℝ² => c • p) '' S).ncard = S.ncard :=
  Set.ncard_image_of_injective S (smul_injective hc)

/-- Affine maps take collinear sets to collinear sets. -/
lemma collinear_image_affineMap (f : ℝ² →ᵃ[ℝ] ℝ²) {S : Set ℝ²}
    (h : Collinear ℝ S) : Collinear ℝ (f '' S) := by
  obtain ⟨p, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd S).mp h
  refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨f p, f.linear v, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨a, ha⟩ := hv q hq
  refine ⟨a, ?_⟩
  rw [ha, AffineMap.map_vadd, map_smul]

/-- Dilation is an affine map and hence preserves collinearity. -/
lemma collinear_smul_image {c : ℝ} {S : Set ℝ²} (h : Collinear ℝ S) :
    Collinear ℝ ((fun p : ℝ² => c • p) '' S) := by
  simpa only [AffineMap.coe_homothety, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero] using
    collinear_image_affineMap (AffineMap.homothety (0 : ℝ²) c) h

/-- Applying the inverse affine dilation also reflects collinearity. -/
lemma collinear_smul_image_iff {c : ℝ} (hc : c ≠ 0) (S : Set ℝ²) :
    Collinear ℝ ((fun p : ℝ² => c • p) '' S) ↔ Collinear ℝ S := by
  constructor
  · intro h
    simpa [Set.image_image, inv_smul_smul₀ hc] using
      (collinear_smul_image (c := c⁻¹) h)
  · exact collinear_smul_image

/-- Nonzero dilation preserves the absence of collinear triples. -/
lemma nonTrilinear_smul_image {c : ℝ} (hc : c ≠ 0) {S : Set ℝ²}
    (h : NonTrilinear S) : NonTrilinear ((fun p : ℝ² => c • p) '' S) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩ hpq hqr hpr hcol
  apply h hp hq hr (fun he => hpq (congrArg (fun x : ℝ² => c • x) he))
    (fun he => hqr (congrArg (fun x : ℝ² => c • x) he))
    (fun he => hpr (congrArg (fun x : ℝ² => c • x) he))
  apply (collinear_smul_image_iff hc {p, q, r}).mp
  simpa only [Set.image_insert_eq, Set.image_singleton] using hcol

/-- Scaling the center and radius proves preservation of cosphericity. -/
lemma cospherical_smul_image {c : ℝ} (hc : 0 < c) {S : Set ℝ²}
    (h : Cospherical S) : Cospherical ((fun p : ℝ² => c • p) '' S) := by
  obtain ⟨o, r, hr⟩ := h
  refine ⟨c • o, c * r, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  rw [dist_smul_of_pos hc, hr p hp]

/-- Inverse dilation rescales the center and radius in the reverse direction. -/
lemma cospherical_smul_image_iff {c : ℝ} (hc : 0 < c) (S : Set ℝ²) :
    Cospherical ((fun p : ℝ² => c • p) '' S) ↔ Cospherical S := by
  constructor
  · intro h
    simpa [Set.image_image, inv_smul_smul₀ hc.ne'] using
      cospherical_smul_image (inv_pos.mpr hc) h
  · exact cospherical_smul_image hc

/-- Positive dilation preserves the absence of cospherical four-element subsets. -/
lemma no_four_cospherical_smul_image {c : ℝ} (hc : 0 < c) {S : Set ℝ²}
    (h : ∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) :
    ∀ Q : Set ℝ², Q ⊆ (fun p : ℝ² => c • p) '' S ∧ Q.ncard = 4 →
      ¬ Cospherical Q := by
  intro Q ⟨hQ, hcard⟩ hcos
  let T : Set ℝ² := (fun p : ℝ² => c⁻¹ • p) '' Q
  have hT : T ⊆ S := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, rfl⟩ := hQ hp
    simpa only [inv_smul_smul₀ hc.ne'] using hq
  have hTcard : T.ncard = 4 :=
    (ncard_smul_image (inv_ne_zero hc.ne') Q).trans hcard
  exact h T ⟨hT, hTcard⟩ (cospherical_smul_image (inv_pos.mpr hc) hcos)


/-- A finite rational-distance set in general position admits a positive integer dilation
with integral distances, preserving its cardinality and both general-position conditions.
The scale is a positive natural number, regarded as a real scalar. -/
theorem exists_integral_dilation {S : Set ℝ²} (hS : S.Finite)
    (hline : NonTrilinear S)
    (hcircle : ∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q)
    (hdist : S.Pairwise fun p q => dist p q ∈ Set.range Rat.cast) :
    ∃ m : ℕ, 0 < m ∧
      let T := (fun p : ℝ² => (m : ℝ) • p) '' S
      T.Finite ∧ T.ncard = S.ncard ∧ NonTrilinear T ∧
      (∀ Q : Set ℝ², Q ⊆ T ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      (T.Pairwise fun p q => dist p q ∈ Set.range Int.cast) := by
  obtain ⟨m, hm, hmul⟩ := clear_pairwise_denominators hS hdist
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  refine ⟨m, hm, hS.image _, ncard_smul_image hmR.ne' S,
    nonTrilinear_smul_image hmR.ne' hline,
    no_four_cospherical_smul_image hmR hcircle, ?_⟩
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
  rw [dist_smul_of_pos hmR]
  exact hmul hp hq (fun he => hpq (congrArg (fun x : ℝ² => (m : ℝ) • x) he))

/-- Integer-valued pairwise distances are in particular rational-valued. -/
lemma pairwise_rational_of_pairwise_integer {X : Type*} [PseudoMetricSpace X]
    {S : Set X} (h : S.Pairwise fun p q => dist p q ∈ Set.range Int.cast) :
    S.Pairwise (fun p q => dist p q ∈ Set.range Rat.cast) := by
  intro p hp q hq hpq
  obtain ⟨z, hz⟩ := h hp hq hpq
  exact ⟨(z : ℚ), by simpa using hz⟩

end RationalReduction

/-- The rational-distance formulation is equivalent to the exact integral-distance
existential body of `Erdos213For n`, stated explicitly to avoid importing `Spec`.
This is an equivalence only; it does not assert existence for arbitrary `n`. -/
theorem rationalConfiguration_iff_integral (n : ℕ) :
    RationalConfiguration n ↔
      ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧
        NonTrilinear S ∧
        (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ EuclideanGeometry.Cospherical Q) ∧
        (S.Pairwise fun p q => dist p q ∈ Set.range Int.cast) := by
  constructor
  · rintro ⟨S, hS, hcard, hline, hcircle, hdist⟩
    obtain ⟨m, _, hT, hTcard, hTline, hTcircle, hTdist⟩ :=
      RationalReduction.exists_integral_dilation hS hline hcircle hdist
    exact ⟨(fun p : ℝ² => (m : ℝ) • p) '' S, hT, hTcard.trans hcard,
      hTline, hTcircle, hTdist⟩
  · rintro ⟨S, hS, hcard, hline, hcircle, hdist⟩
    exact ⟨S, hS, hcard, hline, hcircle,
      RationalReduction.pairwise_rational_of_pairwise_integer hdist⟩

end Erdos213
