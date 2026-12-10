import FormalConjecturesUtil

/-!
# A finite rational-distance to integral-distance scaling bridge

For a finite set, the product of the denominators of its rational pairwise distances
is a positive common denominator. Scaling uniformly by this integer makes all
pairwise distances integral, without changing the cardinality or general position.

The geometric lemmas below apply to every nonzero real scale, including negative
ones. Collinearity is transported by affine maps, and cosphericity by scaling the
center and the radius (the latter by the absolute value of the scale).

This is only a bridge from an already given finite rational-distance configuration.
It does not construct such configurations of arbitrary cardinality.
-/

namespace RationalScaling

open EuclideanGeometry

/-- The Euclidean plane, with its Euclidean metric. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

section Denominators

/-- A multiple of the denominator clears a rational number in `ℝ`. -/
theorem mul_ratCast_mem_intCast_of_den_dvd {q : ℚ} {N : ℕ} (h : q.den ∣ N) :
    (N : ℝ) * (q : ℝ) ∈ Set.range (Int.cast : ℤ → ℝ) := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨(k : ℤ) * q.num, ?_⟩
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Rat.cast_def]
  field_simp

/-- An explicit finite common denominator: the product of all `Rat.den`s is
positive, divisible by each denominator, and clears every member of the family. -/
theorem finset_common_denominator {ι : Type*} (s : Finset ι) (q : ι → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∀ i ∈ s,
      (q i).den ∣ N ∧ (N : ℝ) * (q i : ℝ) ∈ Set.range (Int.cast : ℤ → ℝ) := by
  refine ⟨∏ i ∈ s, (q i).den, Finset.prod_pos (fun i _ => (q i).den_pos), ?_⟩
  intro i hi
  have hd := Finset.dvd_prod_of_mem (fun j => (q j).den) hi
  exact ⟨hd, mul_ratCast_mem_intCast_of_den_dvd hd⟩

/-- A finite rational-distance set has a positive natural common denominator.
The finite product is taken over the Cartesian square of the finite set;
the conclusion also covers diagonal pairs. No general-position assumption is needed. -/
theorem finite_dist_common_denominator {α : Type*} [PseudoMetricSpace α]
    {S : Set α} (hfin : S.Finite)
    (hrat : S.Pairwise (fun p q => dist p q ∈ Set.range (Rat.cast : ℚ → ℝ))) :
    ∃ N : ℕ, 0 < N ∧
      ∀ p ∈ S, ∀ q ∈ S, (N : ℝ) * dist p q ∈ Set.range (Int.cast : ℤ → ℝ) := by
  classical
  let pairs := hfin.toFinset ×ˢ hfin.toFinset
  have hpair : ∀ e ∈ pairs, ∃ r : ℚ, (r : ℝ) = dist e.1 e.2 := by
    rintro ⟨p, q⟩ he
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp he
    by_cases hpq : p = q
    · exact ⟨0, by simp [hpq]⟩
    · exact hrat (hfin.mem_toFinset.mp hp) (hfin.mem_toFinset.mp hq) hpq
  choose! r hr using hpair
  obtain ⟨N, hN, hclear⟩ := finset_common_denominator pairs r
  refine ⟨N, hN, ?_⟩
  intro p hp q hq
  have hpq : (p, q) ∈ pairs :=
    Finset.mem_product.mpr ⟨hfin.mem_toFinset.mpr hp, hfin.mem_toFinset.mpr hq⟩
  simpa only [hr (p, q) hpq] using (hclear (p, q) hpq).2

/-- The integer-valued version of the common-denominator statement. -/
theorem exists_pos_int_clearing_distances {α : Type*} [PseudoMetricSpace α]
    {S : Set α} (hfin : S.Finite)
    (hrat : S.Pairwise (fun p q => dist p q ∈ Set.range (Rat.cast : ℚ → ℝ))) :
    ∃ N : ℤ, 0 < N ∧
      ∀ p ∈ S, ∀ q ∈ S, (N : ℝ) * dist p q ∈ Set.range (Int.cast : ℤ → ℝ) := by
  obtain ⟨N, hN, hclear⟩ := finite_dist_common_denominator hfin hrat
  refine ⟨(N : ℤ), by exact_mod_cast hN, ?_⟩
  simpa only [Int.cast_natCast] using hclear

end Denominators

section AffineScaling

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- Affine maps take collinear sets to collinear sets. -/
theorem collinear_image_affineMap (f : V →ᵃ[ℝ] W) {S : Set V}
    (h : Collinear ℝ S) : Collinear ℝ (f '' S) := by
  obtain ⟨p₀, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd S).mp h
  apply (collinear_iff_exists_forall_eq_smul_vadd (f '' S)).mpr
  refine ⟨f p₀, f.linear v, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨r, rfl⟩ := hv p hp
  exact ⟨r, by rw [f.map_vadd, f.linear.map_smul]⟩

/-- Uniform scaling preserves collinearity, even when the scale is zero. -/
theorem collinear_smul_image (c : ℝ) {S : Set V} (h : Collinear ℝ S) :
    Collinear ℝ ((fun p : V => c • p) '' S) := by
  simpa [AffineMap.coe_homothety] using
    collinear_image_affineMap (AffineMap.homothety (0 : V) c) h

/-- Nonzero uniform scaling preserves and reflects collinearity. -/
theorem collinear_smul_image_iff {c : ℝ} (hc : c ≠ 0) (S : Set V) :
    Collinear ℝ ((fun p : V => c • p) '' S) ↔ Collinear ℝ S := by
  constructor
  · intro h
    simpa [Set.image_image, smul_smul, hc] using collinear_smul_image c⁻¹ h
  · exact collinear_smul_image c

/-- Nonzero scaling preserves set cardinality; finiteness is not required here. -/
theorem ncard_smul_image {c : ℝ} (hc : c ≠ 0) (S : Set V) :
    ((fun p : V => c • p) '' S).ncard = S.ncard :=
  Set.ncard_image_of_injective S (smul_right_injective V hc)

end AffineScaling

section MetricScaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Scaling the center by `c` and the radius by `|c|` preserves cosphericity. -/
theorem cospherical_smul_image (c : ℝ) {S : Set E} (h : Cospherical S) :
    Cospherical ((fun p : E => c • p) '' S) := by
  obtain ⟨o, r, hr⟩ := h
  refine ⟨c • o, |c| * r, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  rw [dist_smul₀, Real.norm_eq_abs, hr p hp]

/-- Nonzero uniform scaling preserves and reflects cosphericity. -/
theorem cospherical_smul_image_iff {c : ℝ} (hc : c ≠ 0) (S : Set E) :
    Cospherical ((fun p : E => c • p) '' S) ↔ Cospherical S := by
  constructor
  · intro h
    simpa [Set.image_image, smul_smul, hc] using cospherical_smul_image c⁻¹ h
  · exact cospherical_smul_image c

/-- Excluding cospherical subsets of a specified cardinality is preserved by
any nonzero real scaling. In particular this applies to four-point subsets. -/
theorem no_cospherical_subsets_smul_image {c : ℝ} (hc : c ≠ 0)
    {S : Set E} {n : ℕ}
    (hS : ∀ Q : Set E, Q ⊆ S ∧ Q.ncard = n → ¬ Cospherical Q) :
    ∀ Q : Set E, Q ⊆ (fun p : E => c • p) '' S ∧ Q.ncard = n →
      ¬ Cospherical Q := by
  rintro Q ⟨hQ, hcard⟩ hcos
  have hsub : (fun p : E => c⁻¹ • p) '' Q ⊆ S := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hQ hq
    simpa [smul_smul, hc] using hp
  exact hS ((fun p : E => c⁻¹ • p) '' Q)
    ⟨hsub, (ncard_smul_image (inv_ne_zero hc) Q).trans hcard⟩
    (cospherical_smul_image c⁻¹ hcos)

/-- The exclusion of cospherical subsets of any fixed cardinality is invariant
under every nonzero real scaling. -/
theorem no_cospherical_subsets_smul_image_iff {c : ℝ} (hc : c ≠ 0)
    (S : Set E) (n : ℕ) :
    (∀ Q : Set E, Q ⊆ (fun p : E => c • p) '' S ∧ Q.ncard = n → ¬ Cospherical Q) ↔
      (∀ Q : Set E, Q ⊆ S ∧ Q.ncard = n → ¬ Cospherical Q) := by
  constructor
  · intro h
    simpa [Set.image_image, smul_smul, hc] using
      no_cospherical_subsets_smul_image (inv_ne_zero hc) h
  · exact no_cospherical_subsets_smul_image hc

end MetricScaling

section NonTrilinearScaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every nonzero real scaling preserves the absence of collinear triples. -/
theorem nonTrilinear_smul_image {c : ℝ} (hc : c ≠ 0) {S : Set E}
    (hS : NonTrilinear S) : NonTrilinear ((fun p : E => c • p) '' S) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨d, hd, rfl⟩ hab hbd had hcol
  apply hS ha hb hd (by rintro rfl; exact hab rfl)
    (by rintro rfl; exact hbd rfl) (by rintro rfl; exact had rfl)
  apply (collinear_smul_image_iff hc {a, b, d}).mp
  simpa only [Set.image_insert_eq, Set.image_singleton] using hcol

/-- The exact `NonTrilinear` predicate is invariant under nonzero real scaling. -/
theorem nonTrilinear_smul_image_iff {c : ℝ} (hc : c ≠ 0) (S : Set E) :
    NonTrilinear ((fun p : E => c • p) '' S) ↔ NonTrilinear S := by
  constructor
  · intro h
    simpa [Set.image_image, smul_smul, hc] using
      nonTrilinear_smul_image (inv_ne_zero hc) h
  · exact nonTrilinear_smul_image hc

end NonTrilinearScaling

/-- **Finite scaling bridge, with a positive integer homothety.**
Starting from a finite rational-distance configuration in general position,
there is a positive integer `N` such that its image under `p ↦ (N : ℝ) • p`
is a finite integral-distance configuration of the same cardinality, with no
collinear triple and no cospherical four-point subset. This is conditional on
the given rational-distance configuration, not an arbitrary-size existence result. -/
theorem exists_pos_int_homothety {S : Set Plane} (hfin : S.Finite)
    (hrat : S.Pairwise (fun p q => dist p q ∈ Set.range (Rat.cast : ℚ → ℝ)))
    (htri : NonTrilinear S)
    (hcircle : ∀ Q : Set Plane, Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) :
    ∃ N : ℤ, 0 < N ∧ ∃ T : Set Plane,
      T = (fun p : Plane => (N : ℝ) • p) '' S ∧
      T.Finite ∧ T.ncard = S.ncard ∧ NonTrilinear T ∧
      (∀ Q : Set Plane, Q ⊆ T ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      T.Pairwise (fun p q => dist p q ∈ Set.range (Int.cast : ℤ → ℝ)) := by
  obtain ⟨N, hN, hclear⟩ := exists_pos_int_clearing_distances hfin hrat
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  refine ⟨N, hN, (fun p : Plane => (N : ℝ) • p) '' S, rfl, hfin.image _,
    ncard_smul_image hNreal.ne' S, nonTrilinear_smul_image hNreal.ne' htri,
    no_cospherical_subsets_smul_image hNreal.ne' hcircle, ?_⟩
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _
  simpa only [dist_smul₀, Real.norm_eq_abs, abs_of_pos hNreal] using hclear p hp q hq

/-- **Finite scaling bridge, forgetting the scale.** The conclusion lists the
finite-set, cardinality, general-position, and integral-distance properties explicitly. -/
theorem exists_integral_same_card {S : Set Plane} (hfin : S.Finite)
    (hrat : S.Pairwise (fun p q => dist p q ∈ Set.range (Rat.cast : ℚ → ℝ)))
    (htri : NonTrilinear S)
    (hcircle : ∀ Q : Set Plane, Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) :
    ∃ T : Set Plane, T.Finite ∧ T.ncard = S.ncard ∧ NonTrilinear T ∧
      (∀ Q : Set Plane, Q ⊆ T ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      T.Pairwise (fun p q => dist p q ∈ Set.range (Int.cast : ℤ → ℝ)) := by
  obtain ⟨_, _, T, _, hT⟩ := exists_pos_int_homothety hfin hrat htri hcircle
  exact ⟨T, hT⟩

end RationalScaling
