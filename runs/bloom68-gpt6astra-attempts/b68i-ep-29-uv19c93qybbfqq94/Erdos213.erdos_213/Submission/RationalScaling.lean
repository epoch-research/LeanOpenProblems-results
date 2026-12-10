import Submission.FiniteCriteria

/-!
# Clearing denominators in finite rational-distance configurations

Positive homotheties preserve the two general-position conditions.  A common
multiple of the finitely many distance denominators therefore turns any finite
rational-distance configuration into an integral-distance configuration of the
same cardinality.
-/

open EuclideanGeometry

namespace Erdos213.Config

lemma common_denominator {ι : Type*} [Fintype ι] (d : ι → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∀ i, ∃ z : ℤ, (N : ℚ) * d i = z := by
  classical
  let N := ∏ i, (d i).den
  refine ⟨N, Finset.prod_pos (fun i _ => (d i).den_pos), ?_⟩
  intro i
  have hdiv : (d i).den ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  obtain ⟨m, hm⟩ := hdiv
  refine ⟨(m : ℤ) * (d i).num, ?_⟩
  calc
    (N : ℚ) * d i = (m : ℚ) * ((d i).den * d i) := by rw [hm]; push_cast; ring
    _ = ((m : ℤ) * (d i).num : ℤ) := by rw [Rat.den_mul_eq_num]; push_cast; rfl

lemma collinear_smul_image (a : ℝ) {S : Set ℝ²} (h : Collinear ℝ S) :
    Collinear ℝ ((fun p => a • p) '' S) := by
  obtain ⟨p₀, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd S).mp h
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a • p₀, a • v, ?_⟩
  rintro p ⟨q, hq, rfl⟩
  obtain ⟨r, rfl⟩ := hv q hq
  refine ⟨r, ?_⟩
  simp [vadd_eq_add, smul_add, smul_smul, mul_comm]

lemma cospherical_smul_image (a : ℝ) {S : Set ℝ²} (h : Cospherical S) :
    Cospherical ((fun p => a • p) '' S) := by
  obtain ⟨c, r, hc⟩ := h
  refine ⟨a • c, ‖a‖ * r, ?_⟩
  rintro p ⟨q, hq, rfl⟩
  rw [dist_smul₀, hc q hq]

lemma nonTrilinear_smul_image {a : ℝ} (ha : a ≠ 0) {S : Set ℝ²}
    (h : NonTrilinear S) : NonTrilinear ((fun p => a • p) '' S) := by
  rintro p ⟨p, hp, rfl⟩ q ⟨q, hq, rfl⟩ r ⟨r, hr, rfl⟩ hpq hqr hpr hc
  apply h hp hq hr (fun he => hpq (congrArg (a • ·) he))
    (fun he => hqr (congrArg (a • ·) he)) (fun he => hpr (congrArg (a • ·) he))
  have hc' := collinear_smul_image a⁻¹ hc
  simpa [Set.image_insert_eq, Set.image_singleton, smul_smul, ha] using hc'

lemma no_four_cospherical_smul_image {a : ℝ} (ha : a ≠ 0) {S : Set ℝ²}
    (h : ∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) :
    ∀ Q : Set ℝ², Q ⊆ (fun p => a • p) '' S ∧ Q.ncard = 4 → ¬ Cospherical Q := by
  rintro Q ⟨hQS, hQcard⟩ hQ
  let R : Set ℝ² := (fun p => a⁻¹ • p) '' Q
  have hRS : R ⊆ S := by
    rintro p ⟨q, hq, rfl⟩
    obtain ⟨r, hr, rfl⟩ := hQS hq
    simpa [smul_smul, ha] using hr
  have hRcard : R.ncard = 4 := by
    rw [Set.ncard_image_of_injective Q (smul_right_injective ℝ² (inv_ne_zero ha))]
    exact hQcard
  exact h R ⟨hRS, hRcard⟩ (cospherical_smul_image a⁻¹ hQ)

/-- Clearing all distance denominators preserves cardinality and full general position. -/
theorem integral_of_rational {S : Set ℝ²} (hfin : S.Finite)
    (htri : NonTrilinear S)
    (hcircle : ∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q)
    (hdist : S.Pairwise fun p q => dist p q ∈ Set.range Rat.cast) :
    ∃ T : Set ℝ², T.Finite ∧ T.ncard = S.ncard ∧ NonTrilinear T ∧
      (∀ Q : Set ℝ², Q ⊆ T ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      (T.Pairwise fun p q => dist p q ∈ Set.range Int.cast) := by
  classical
  let : Fintype S := hfin.fintype
  have hall : ∀ p : S × S, ∃ r : ℚ, (r : ℝ) = dist (p.1 : ℝ²) (p.2 : ℝ²) := by
    intro p
    by_cases hp : (p.1 : ℝ²) = (p.2 : ℝ²)
    · exact ⟨0, by simp [hp]⟩
    · exact hdist p.1.property p.2.property hp
  choose d hd using hall
  obtain ⟨N, hN, hden⟩ := common_denominator d
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  let T : Set ℝ² := (fun p => (N : ℝ) • p) '' S
  refine ⟨T, hfin.image _, ?_, nonTrilinear_smul_image hNne htri,
    no_four_cospherical_smul_image hNne hcircle, ?_⟩
  · exact Set.ncard_image_of_injective S (smul_right_injective ℝ² hNne)
  · rintro p ⟨p, hp, rfl⟩ q ⟨q, hq, rfl⟩ _
    obtain ⟨z, hz⟩ := hden (⟨p, hp⟩, ⟨q, hq⟩)
    refine ⟨z, ?_⟩
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hNpos,
      ← hd (⟨p, hp⟩, ⟨q, hq⟩)]
    exact_mod_cast hz.symm

end Erdos213.Config
