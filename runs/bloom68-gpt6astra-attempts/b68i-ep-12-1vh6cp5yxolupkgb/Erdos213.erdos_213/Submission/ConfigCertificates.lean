import FormalConjecturesUtil

/-!
# Coordinate certificates for finite planar configurations

This module is independent of `Submission.Spec`. It turns algebraic certificates on a
finite list of real planar points into injectivity, cardinality, no-three-collinear,
no-four-cospherical, and integer-distance conclusions.
-/

namespace Erdos213.ConfigCertificates

open EuclideanGeometry
open scoped Matrix

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The affine coordinate determinant of three points. -/
noncomputable def lineDet (a b c : Plane) : ℝ :=
  Matrix.det !![1, a 0, a 1;
               1, b 0, b 1;
               1, c 0, c 1]

/-- An expansion convenient for algebraic certificates. -/
theorem lineDet_eq (a b c : Plane) :
    lineDet a b c = (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) := by
  simp [lineDet, Matrix.det_fin_three]
  ring

/-- Collinear triples have zero affine coordinate determinant, even with repeated points. -/
theorem lineDet_eq_zero_of_collinear {a b c : Plane}
    (h : Collinear ℝ ({a, b, c} : Set Plane)) : lineDet a b c = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set Plane))).mp h
  obtain ⟨r, hr⟩ := hv b (by simp)
  obtain ⟨s, hs⟩ := hv c (by simp)
  rw [lineDet_eq, hr, hs]
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- A nonzero affine coordinate determinant certifies noncollinearity. -/
theorem not_collinear_of_lineDet_ne_zero {a b c : Plane} (h : lineDet a b c ≠ 0) :
    ¬ Collinear ℝ ({a, b, c} : Set Plane) :=
  fun hc => h (lineDet_eq_zero_of_collinear hc)

/-- Squared Euclidean distance written in the two real coordinates. -/
theorem dist_sq_eq (a b : Plane) :
    dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_two]

/-- The four rows used in the concyclicity determinant. -/
noncomputable def circleMatrix (p : Fin 4 → Plane) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i => ![1, p i 0, p i 1, (p i 0) ^ 2 + (p i 1) ^ 2]

/-- The determinant of the rows `(1,x,y,x²+y²)` for four points. -/
noncomputable def circleDet (a b c d : Plane) : ℝ :=
  (circleMatrix ![a, b, c, d]).det

/-- The explicit four-by-four matrix form, useful for evaluating certificates. -/
theorem circleDet_eq_matrix (a b c d : Plane) :
    circleDet a b c d = Matrix.det
      !![1, a 0, a 1, (a 0) ^ 2 + (a 1) ^ 2;
         1, b 0, b 1, (b 0) ^ 2 + (b 1) ^ 2;
         1, c 0, c 1, (c 0) ^ 2 + (c 1) ^ 2;
         1, d 0, d 1, (d 0) ^ 2 + (d 1) ^ 2] := by
  unfold circleDet circleMatrix
  congr 1
  ext i j
  fin_cases i <;> rfl

/-- Points on one circle give a nontrivial kernel vector for `circleMatrix`. -/
theorem circleMatrix_det_eq_zero_of_cospherical (p : Fin 4 → Plane)
    (h : Cospherical (Set.range p)) : (circleMatrix p).det = 0 := by
  obtain ⟨c, r, hcr⟩ := h
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨![(c 0) ^ 2 + (c 1) ^ 2 - r ^ 2, -2 * c 0, -2 * c 1, 1], ?_, ?_⟩
  · intro hv
    exact one_ne_zero (show (1 : ℝ) = 0 from congrFun hv 3)
  · ext i
    have hi : (p i 0 - c 0) ^ 2 + (p i 1 - c 1) ^ 2 = r ^ 2 := by
      rw [← dist_sq_eq, hcr (p i) (Set.mem_range_self i)]
    simp [circleMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    nlinarith [hi]

/-- Cospherical quadruples have zero concyclicity determinant. -/
theorem circleDet_eq_zero_of_cospherical {a b c d : Plane}
    (h : Cospherical ({a, b, c, d} : Set Plane)) : circleDet a b c d = 0 := by
  apply circleMatrix_det_eq_zero_of_cospherical
  simpa only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union] using h

/-- A nonzero concyclicity determinant certifies that four points are not cospherical. -/
theorem not_cospherical_of_circleDet_ne_zero {a b c d : Plane}
    (h : circleDet a b c d ≠ 0) : ¬ Cospherical ({a, b, c, d} : Set Plane) :=
  fun hc => h (circleDet_eq_zero_of_cospherical hc)

/-- A squared-distance identity determines the distance up to absolute value. -/
theorem dist_eq_abs_of_sq_eq {a b : Plane} {r : ℝ}
    (h : (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 = r ^ 2) : dist a b = |r| := by
  apply (sq_eq_sq₀ dist_nonneg (abs_nonneg r)).mp
  simpa only [dist_sq_eq, sq_abs] using h

/-- Nonnegative squared-distance witnesses need no absolute value. -/
theorem dist_eq_of_sq_eq {a b : Plane} {r : ℝ} (hr : 0 ≤ r)
    (h : (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 = r ^ 2) : dist a b = r := by
  rw [dist_eq_abs_of_sq_eq h, abs_of_nonneg hr]

/-- An integral square certificate gives an integer distance; the witness can have either sign. -/
theorem dist_mem_intCast_of_sq_eq {a b : Plane} {z : ℤ}
    (h : (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 = (z : ℝ) ^ 2) :
    dist a b ∈ Set.range (Int.cast : ℤ → ℝ) := by
  refine ⟨|z|, ?_⟩
  simpa only [Int.cast_abs] using (dist_eq_abs_of_sq_eq h).symm

/-- Coordinate separation certifies injectivity. -/
theorem injective_of_coordinate_ne {ι : Type*} {p : ι → Plane}
    (h : ∀ ⦃i j⦄, i ≠ j → p i 0 ≠ p j 0 ∨ p i 1 ≠ p j 1) : Function.Injective p := by
  intro i j hij
  by_contra hne
  rcases h hne with hx | hy
  · exact hx (congrArg (fun q : Plane => q 0) hij)
  · exact hy (congrArg (fun q : Plane => q 1) hij)

/-- Positive squared distances also certify injectivity. -/
theorem injective_of_sqDist_pos {ι : Type*} {p : ι → Plane}
    (h : ∀ ⦃i j⦄, i ≠ j → 0 < (p i 0 - p j 0) ^ 2 + (p i 1 - p j 1) ^ 2) :
    Function.Injective p := by
  intro i j hij
  by_contra hne
  have hpos := h hne
  rw [hij] at hpos
  simp at hpos

/-- With at least three indices, nonzero triple determinants already force injectivity. -/
theorem injective_of_lineDet_ne_zero {n : ℕ} {p : Fin n → Plane} (hn : 3 ≤ n)
    (h : Triplewise (fun i j k => lineDet (p i) (p j) (p k) ≠ 0)) :
    Function.Injective p := by
  intro i j hij
  by_contra hne
  obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by omega)
  apply h hne hkj.symm hki.symm
  rw [hij, lineDet_eq]
  ring

/-- An injective `Fin n` parametrization has a finite range of exactly `n` points. -/
theorem finite_range_and_ncard {n : ℕ} {p : Fin n → Plane} (hp : Function.Injective p) :
    (Set.range p).Finite ∧ (Set.range p).ncard = n := by
  exact ⟨Set.finite_range p, by simpa using Set.ncard_range_of_injective hp⟩

/-- Triple determinants certify the standard `NonTrilinear` predicate on the range. -/
theorem nonTrilinear_range_of_lineDet_ne_zero {ι : Type*} {p : ι → Plane}
    (h : Triplewise (fun i j k => lineDet (p i) (p j) (p k) ≠ 0)) :
    NonTrilinear (Set.range p) := by
  intro a ha b hb c hc hab hbc hac
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  obtain ⟨k, rfl⟩ := hc
  exact not_collinear_of_lineDet_ne_zero
    (h (ne_of_apply_ne p hab) (ne_of_apply_ne p hbc) (ne_of_apply_ne p hac))

/-- Quadruple determinants rule out every cospherical four-element subset of the range. -/
theorem no_four_cospherical_of_circleDet_ne_zero {ι : Type*} {p : ι → Plane}
    (h : ∀ ⦃i j k l⦄, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      circleDet (p i) (p j) (p k) (p l) ≠ 0) :
    ∀ Q : Set Plane, Q ⊆ Set.range p → Q.ncard = 4 → ¬ Cospherical Q := by
  intro Q hQ hcard
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Set.ncard_eq_four.mp hcard
  have ha : a ∈ Set.range p := hQ (by simp)
  have hb : b ∈ Set.range p := hQ (by simp)
  have hc : c ∈ Set.range p := hQ (by simp)
  have hd : d ∈ Set.range p := hQ (by simp)
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  obtain ⟨k, rfl⟩ := hc
  obtain ⟨l, rfl⟩ := hd
  exact not_cospherical_of_circleDet_ne_zero
    (h (ne_of_apply_ne p hab) (ne_of_apply_ne p hac) (ne_of_apply_ne p had)
      (ne_of_apply_ne p hbc) (ne_of_apply_ne p hbd) (ne_of_apply_ne p hcd))

/-- Integral square witnesses on distinct indices certify integer distances on the range. -/
theorem pairwise_integer_dist_of_sq_eq {ι : Type*} {p : ι → Plane}
    (h : ∀ ⦃i j⦄, i ≠ j → ∃ z : ℤ,
      (p i 0 - p j 0) ^ 2 + (p i 1 - p j 1) ^ 2 = (z : ℝ) ^ 2) :
    (Set.range p).Pairwise (fun a b => dist a b ∈ Set.range (Int.cast : ℤ → ℝ)) := by
  intro a ha b hb hab
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  obtain ⟨z, hz⟩ := h (ne_of_apply_ne p hab)
  exact dist_mem_intCast_of_sq_eq hz

/-- Assemble the coordinate certificates into the exact set properties needed for a
finite planar integer-distance configuration. No lower bound on `n` is required here. -/
theorem range_properties {n : ℕ} {p : Fin n → Plane}
    (hp : Function.Injective p)
    (hline : Triplewise (fun i j k => lineDet (p i) (p j) (p k) ≠ 0))
    (hcircle : ∀ ⦃i j k l⦄, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      circleDet (p i) (p j) (p k) (p l) ≠ 0)
    (hdist : ∀ ⦃i j⦄, i ≠ j → ∃ z : ℤ,
      (p i 0 - p j 0) ^ 2 + (p i 1 - p j 1) ^ 2 = (z : ℝ) ^ 2) :
    (Set.range p).Finite ∧ (Set.range p).ncard = n ∧ NonTrilinear (Set.range p) ∧
      (∀ Q : Set Plane, Q ⊆ Set.range p ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      (Set.range p).Pairwise (fun a b => dist a b ∈ Set.range (Int.cast : ℤ → ℝ)) := by
  exact ⟨(finite_range_and_ncard hp).1, (finite_range_and_ncard hp).2,
    nonTrilinear_range_of_lineDet_ne_zero hline,
    fun Q hQ => no_four_cospherical_of_circleDet_ne_zero hcircle Q hQ.1 hQ.2,
    pairwise_integer_dist_of_sq_eq hdist⟩

/-- For `n ≥ 3`, determinant and integral-square certificates alone give a configuration:
injectivity is a consequence of the triple determinants, not an extra hypothesis. -/
theorem configuration_of_certificates {n : ℕ} (p : Fin n → Plane) (hn : 3 ≤ n)
    (hline : Triplewise (fun i j k => lineDet (p i) (p j) (p k) ≠ 0))
    (hcircle : ∀ ⦃i j k l⦄, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      circleDet (p i) (p j) (p k) (p l) ≠ 0)
    (hdist : ∀ ⦃i j⦄, i ≠ j → ∃ z : ℤ,
      (p i 0 - p j 0) ^ 2 + (p i 1 - p j 1) ^ 2 = (z : ℝ) ^ 2) :
    ∃ S : Set Plane, S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
      (∀ Q : Set Plane, Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      S.Pairwise (fun a b => dist a b ∈ Set.range (Int.cast : ℤ → ℝ)) :=
  ⟨Set.range p, range_properties (injective_of_lineDet_ne_zero hn hline) hline hcircle hdist⟩

end Erdos213.ConfigCertificates
