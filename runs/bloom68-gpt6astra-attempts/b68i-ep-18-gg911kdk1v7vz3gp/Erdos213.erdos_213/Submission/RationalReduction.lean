import FormalConjecturesUtil

/-!
# Rational-to-integral distance reduction for finite planar configurations

A finite family of rational distances has a common positive integer multiplier. Dilation by that
multiplier preserves cardinality, nontrilinearity, and the exclusion of cospherical four-element
subsets. Consequently the finite existence properties with rational and integral pairwise distances
are equivalent, for every cardinality.

These are reductions only; no existence assertion for arbitrary cardinalities is proved here.
-/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos213Rational

/-- A finite set of rational real numbers has a positive natural common multiplier. -/
theorem exists_common_multiplier {s : Set ℝ} (hs : s.Finite)
    (hrat : ∀ x ∈ s, x ∈ Set.range (Rat.cast : ℚ → ℝ)) :
    ∃ m : ℕ, 0 < m ∧ ∀ x ∈ s, (m : ℝ) * x ∈ Set.range (Int.cast : ℤ → ℝ) := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty =>
      exact ⟨1, by norm_num, by simp⟩
  | @insert a s ha hs ih =>
      obtain ⟨q, hq⟩ := hrat a (Set.mem_insert a s)
      obtain ⟨m, hm, hmul⟩ := ih (fun x hx => hrat x (Set.mem_insert_of_mem a hx))
      refine ⟨q.den * m, Nat.mul_pos q.den_pos hm, ?_⟩
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · have hden : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
          exact_mod_cast q.den_mul_eq_num
        refine ⟨q.num * (m : ℤ), ?_⟩
        rw [Nat.cast_mul, ← hq, Int.cast_mul, Int.cast_natCast, ← hden]
        ring
      · obtain ⟨z, hz⟩ := hmul x hx
        refine ⟨(q.den : ℤ) * z, ?_⟩
        push_cast
        rw [hz]
        ring

/-- One positive natural multiplier makes every distance in a finite rational-distance set
integral, including the zero diagonal distances. -/
theorem exists_common_distance_multiplier {X : Type*} [PseudoMetricSpace X]
    {S : Set X} (hS : S.Finite)
    (hrat : S.Pairwise fun p q => dist p q ∈ Set.range (Rat.cast : ℚ → ℝ)) :
    ∃ m : ℕ, 0 < m ∧ ∀ p ∈ S, ∀ q ∈ S,
      (m : ℝ) * dist p q ∈ Set.range (Int.cast : ℤ → ℝ) := by
  have hfinite : ((fun pq : X × X => dist pq.1 pq.2) '' (S ×ˢ S)).Finite :=
    (hS.prod hS).image _
  have hrange : ∀ x ∈ ((fun pq : X × X => dist pq.1 pq.2) '' (S ×ˢ S)),
      x ∈ Set.range (Rat.cast : ℚ → ℝ) := by
    rintro _ ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
    by_cases hpq : p = q
    · subst q
      exact ⟨0, by simp⟩
    · exact hrat hp hq hpq
  obtain ⟨m, hm, hmul⟩ := exists_common_multiplier hfinite hrange
  exact ⟨m, hm, fun p hp q hq => hmul _ ⟨(p, q), ⟨hp, hq⟩, rfl⟩⟩

/-- The common distance multiplier can also be stated as a positive integer. -/
theorem exists_common_integer_distance_multiplier {X : Type*} [PseudoMetricSpace X]
    {S : Set X} (hS : S.Finite)
    (hrat : S.Pairwise fun p q => dist p q ∈ Set.range (Rat.cast : ℚ → ℝ)) :
    ∃ m : ℤ, 0 < m ∧ ∀ p ∈ S, ∀ q ∈ S,
      (m : ℝ) * dist p q ∈ Set.range (Int.cast : ℤ → ℝ) := by
  obtain ⟨m, hm, hmul⟩ := exists_common_distance_multiplier hS hrat
  refine ⟨(m : ℤ), by exact_mod_cast hm, ?_⟩
  simpa only [Int.cast_natCast] using hmul

/-- Uniform dilation about the origin. -/
def scale {E : Type*} [SMul ℝ E] (c : ℝ) (S : Set E) : Set E :=
  (fun p => c • p) '' S

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Scaling by one leaves a set unchanged. -/
@[simp] theorem scale_one (S : Set E) : scale 1 S = S := by
  simp [scale]

/-- Successive dilations multiply their scale factors. -/
theorem scale_scale (c d : ℝ) (S : Set E) : scale c (scale d S) = scale (c * d) S := by
  simp only [scale, Set.image_image, smul_smul]

/-- A dilation of a finite set is finite. -/
theorem scale_finite (c : ℝ) {S : Set E} (hS : S.Finite) : (scale c S).Finite :=
  hS.image _

/-- A nonzero dilation preserves `Set.ncard`, without requiring finiteness. -/
theorem scale_ncard {c : ℝ} (hc : c ≠ 0) (S : Set E) :
    (scale c S).ncard = S.ncard :=
  Set.ncard_image_of_injective S (smul_right_injective E hc)

/-- A dilation sends a collinear set to a collinear set. -/
theorem collinear_scale (c : ℝ) {S : Set E} (hS : Collinear ℝ S) :
    Collinear ℝ (scale c S) := by
  obtain ⟨p₀, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd S).mp hS
  refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨c • p₀, c • v, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨r, rfl⟩ := hv p hp
  refine ⟨r, ?_⟩
  simp only [vadd_eq_add, smul_add, smul_comm c r]

/-- Nonzero dilations preserve and reflect collinearity. -/
theorem collinear_scale_iff {c : ℝ} (hc : c ≠ 0) (S : Set E) :
    Collinear ℝ (scale c S) ↔ Collinear ℝ S := by
  refine ⟨fun h => ?_, collinear_scale c⟩
  have h' := collinear_scale c⁻¹ h
  simpa [scale_scale, hc] using h'

/-- A dilation sends a cospherical set to a cospherical set. -/
theorem cospherical_scale (c : ℝ) {S : Set E} (hS : Cospherical S) :
    Cospherical (scale c S) := by
  obtain ⟨o, r, hr⟩ := hS
  refine ⟨c • o, ‖c‖ * r, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  rw [dist_smul₀, hr p hp]

/-- Nonzero dilations preserve and reflect cosphericity. -/
theorem cospherical_scale_iff {c : ℝ} (hc : c ≠ 0) (S : Set E) :
    Cospherical (scale c S) ↔ Cospherical S := by
  refine ⟨fun h => ?_, cospherical_scale c⟩
  have h' := cospherical_scale c⁻¹ h
  simpa [scale_scale, hc] using h'

/-- Nonzero dilation preserves the exact four-point cospherical-subset exclusion. -/
theorem no_four_cospherical_scale {c : ℝ} (hc : c ≠ 0) {S : Set E}
    (hS : ∀ Q : Set E, Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) :
    ∀ Q : Set E, Q ⊆ scale c S ∧ Q.ncard = 4 → ¬ Cospherical Q := by
  rintro Q ⟨hQS, hQcard⟩ hQ
  have hsub : scale c⁻¹ Q ⊆ S := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hQS hq
    simpa [smul_smul, hc] using hp
  exact hS (scale c⁻¹ Q)
    ⟨hsub, (scale_ncard (inv_ne_zero hc) Q).trans hQcard⟩ (cospherical_scale c⁻¹ hQ)

/-- Nonzero dilation preserves and reflects the exact four-point exclusion. -/
theorem no_four_cospherical_scale_iff {c : ℝ} (hc : c ≠ 0) (S : Set E) :
    (∀ Q : Set E, Q ⊆ scale c S ∧ Q.ncard = 4 → ¬ Cospherical Q) ↔
      (∀ Q : Set E, Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) := by
  refine ⟨fun h => ?_, no_four_cospherical_scale hc⟩
  have h' := no_four_cospherical_scale (inv_ne_zero hc) h
  simpa [scale_scale, hc] using h'

end NormedSpace

/-- Nonzero dilation preserves the existing `NonTrilinear` predicate. -/
theorem nontrilinear_scale {c : ℝ} (hc : c ≠ 0) {S : Set ℝ²}
    (hS : NonTrilinear S) : NonTrilinear (scale c S) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨d, hd, rfl⟩ hab hbd had hcol
  apply hS ha hb hd
    (fun h => hab (congrArg (fun p : ℝ² => c • p) h))
    (fun h => hbd (congrArg (fun p : ℝ² => c • p) h))
    (fun h => had (congrArg (fun p : ℝ² => c • p) h))
  apply (collinear_scale_iff hc ({a, b, d} : Set ℝ²)).mp
  simpa only [scale, Set.image_insert_eq, Set.image_singleton] using hcol

/-- Nonzero dilation preserves and reflects the existing `NonTrilinear` predicate. -/
theorem nontrilinear_scale_iff {c : ℝ} (hc : c ≠ 0) (S : Set ℝ²) :
    NonTrilinear (scale c S) ↔ NonTrilinear S := by
  refine ⟨fun h => ?_, nontrilinear_scale hc⟩
  have h' := nontrilinear_scale (inv_ne_zero hc) h
  simpa [scale_scale, hc] using h'

/-- Every finite rational-distance set in a real normed vector space has a positive natural
scaling with integral distances, with no change in cardinality. -/
theorem exists_integral_scaling {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : S.Finite)
    (hrat : S.Pairwise fun p q => dist p q ∈ Set.range (Rat.cast : ℚ → ℝ)) :
    ∃ m : ℕ, 0 < m ∧ (scale (m : ℝ) S).Finite ∧
      (scale (m : ℝ) S).ncard = S.ncard ∧
      (scale (m : ℝ) S).Pairwise fun p q => dist p q ∈ Set.range (Int.cast : ℤ → ℝ) := by
  obtain ⟨m, hm, hmul⟩ := exists_common_distance_multiplier hS hrat
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
  refine ⟨m, hm, scale_finite _ hS, scale_ncard hm0 S, ?_⟩
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _
  simpa only [dist_smul₀, norm_natCast] using hmul p hp q hq

/-- A positive natural scaling makes finite rational planar distances integral while preserving
and reflecting both exact general-position conditions. No general-position assumption is needed
to select the common multiplier. -/
theorem finite_rational_scaling {S : Set ℝ²} (hS : S.Finite)
    (hrat : S.Pairwise fun p q => dist p q ∈ Set.range (Rat.cast : ℚ → ℝ)) :
    ∃ m : ℕ, 0 < m ∧ (scale (m : ℝ) S).Finite ∧
      (scale (m : ℝ) S).ncard = S.ncard ∧
      (NonTrilinear (scale (m : ℝ) S) ↔ NonTrilinear S) ∧
      ((∀ Q : Set ℝ², Q ⊆ scale (m : ℝ) S ∧ Q.ncard = 4 → ¬ Cospherical Q) ↔
        (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q)) ∧
      (scale (m : ℝ) S).Pairwise fun p q => dist p q ∈ Set.range (Int.cast : ℤ → ℝ) := by
  obtain ⟨m, hm, hfin, hcard, hint⟩ := exists_integral_scaling hS hrat
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
  exact ⟨m, hm, hfin, hcard, nontrilinear_scale_iff hm0 S,
    no_four_cospherical_scale_iff hm0 S, hint⟩

/-- For every cardinality, existence of a finite planar configuration in the exact required
general position is equivalent for rational and integer pairwise distances. This is a reduction,
not an existence theorem for either property. -/
theorem exists_rational_iff_exists_integer (n : ℕ) :
    (∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      (S.Pairwise fun p q => dist p q ∈ Set.range (Rat.cast : ℚ → ℝ))) ↔
    (∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      (S.Pairwise fun p q => dist p q ∈ Set.range (Int.cast : ℤ → ℝ))) := by
  constructor
  · rintro ⟨S, hfin, hcard, htri, hfour, hrat⟩
    obtain ⟨m, _, hmfin, hmcard, hmtri, hmfour, hmint⟩ := finite_rational_scaling hfin hrat
    exact ⟨scale (m : ℝ) S, hmfin, hmcard.trans hcard,
      hmtri.mpr htri, hmfour.mpr hfour, hmint⟩
  · rintro ⟨S, hfin, hcard, htri, hfour, hint⟩
    refine ⟨S, hfin, hcard, htri, hfour, ?_⟩
    intro p hp q hq hpq
    obtain ⟨z, hz⟩ := hint hp hq hpq
    exact ⟨(z : ℚ), by simpa only [Rat.cast_intCast] using hz⟩

-- Transitive axiom checks for the common multipliers, geometry, and final equivalence.
#print axioms exists_common_multiplier
#print axioms exists_common_distance_multiplier
#print axioms exists_common_integer_distance_multiplier
#print axioms scale_ncard
#print axioms collinear_scale_iff
#print axioms cospherical_scale_iff
#print axioms no_four_cospherical_scale_iff
#print axioms nontrilinear_scale_iff
#print axioms exists_integral_scaling
#print axioms finite_rational_scaling
#print axioms exists_rational_iff_exists_integer

end Erdos213Rational
