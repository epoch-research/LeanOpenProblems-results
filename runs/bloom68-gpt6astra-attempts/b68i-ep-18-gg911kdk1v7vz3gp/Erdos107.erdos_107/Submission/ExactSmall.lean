import Submission.UpperBoundGeometry

/-!
# Exact small Erdős–Szekeres thresholds

Five planar points in general position contain four convex-independent points.
The proof uses a positive product of four oriented triangle areas to certify
convexity, and the parity identity for the five four-point subsets.
This module proves the geometric five-point theorem independently of `Spec`.
-/

open EuclideanGeometry GeometryCertificate

namespace ExactSmall

/-- Product of the four oriented triangle areas of an ordered quadruple. -/
def quadProduct (a b c d : ℝ²) : ℝ :=
  det a b c * det a b d * det a c d * det b c d

theorem det_swap_last (a b c : ℝ²) : det a c b = -det a b c := by
  unfold det
  ring

theorem det_affine_identity (a b c d : ℝ²) :
    det a b c - det a b d + det a c d - det b c d = 0 := by
  unfold det
  ring

theorem quadProduct_swap (a b c d : ℝ²) :
    quadProduct b a c d = quadProduct a b c d := by
  unfold quadProduct
  rw [det_swap a b c, det_swap a b d]
  ring

/-- The affine identity rules out the alternating sign pattern. -/
theorem four_signs {A B C D : ℝ} (hA : 0 < A)
    (hprod : 0 < A * B * C * D) (hid : A - B + C - D = 0) :
    (0 < B ∧ 0 < C ∧ 0 < D) ∨
    (0 < B ∧ C < 0 ∧ D < 0) ∨
    (B < 0 ∧ C < 0 ∧ 0 < D) := by
  have hBCD : 0 < B * (C * D) :=
    (mul_pos_iff_of_pos_left hA).mp (by simpa only [mul_assoc] using hprod)
  rcases mul_pos_iff.mp hBCD with ⟨hB, hCD⟩ | ⟨hB, hCD⟩
  · rcases mul_pos_iff.mp hCD with ⟨hC, hD⟩ | ⟨hC, hD⟩
    · exact Or.inl ⟨hB, hC, hD⟩
    · exact Or.inr (Or.inl ⟨hB, hC, hD⟩)
  · rcases mul_neg_iff.mp hCD with ⟨hC, hD⟩ | ⟨hC, hD⟩
    · exfalso
      linarith
    · exact Or.inr (Or.inr ⟨hB, hC, hD⟩)

/-- The four increasing triples suffice for a homogeneous cyclic order. -/
theorem convexIndep_of_four_pos (a b c d : ℝ²)
    (h1 : 0 < det a b c) (h2 : 0 < det a b d)
    (h3 : 0 < det a c d) (h4 : 0 < det b c d) :
    ConvexIndep ({a, b, c, d} : Set ℝ²) := by
  have hconv := UpperBound.convexIndep_of_det_pos (n := 4) (by decide)
    ![a, b, c, d] (by
      intro i j k hij hjk
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl
      · have hj : j = 1 ∨ j = 2 := by omega
        rcases hj with rfl | rfl
        · have hk : k = 2 ∨ k = 3 := by omega
          rcases hk with rfl | rfl
          · exact h1
          · exact h2
        · have hk : k = 3 := by omega
          subst k
          exact h3
      · have hj : j = 2 := by omega
        have hk : k = 3 := by omega
        subst j k
        exact h4)
  have hr : Set.range ![a, b, c, d] = ({a, b, c, d} : Set ℝ²) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  rwa [hr] at hconv

theorem convexIndep_of_quadProduct_pos_aux (a b c d : ℝ²)
    (hA : 0 < det a b c) (hq : 0 < quadProduct a b c d) :
    ConvexIndep ({a, b, c, d} : Set ℝ²) := by
  rcases four_signs hA hq (det_affine_identity a b c d) with
    ⟨hB, hC, hD⟩ | ⟨hB, hC, hD⟩ | ⟨hB, hC, hD⟩
  · exact convexIndep_of_four_pos a b c d hA hB hC hD
  · have hc := convexIndep_of_four_pos a b d c hB hA
      (by rw [det_swap_last]; linarith) (by rw [det_swap_last]; linarith)
    have heq : ({a, b, d, c} : Set ℝ²) = {a, b, c, d} := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rwa [heq] at hc
  · have hc := convexIndep_of_four_pos a d b c
      (by rw [det_swap_last]; linarith) (by rw [det_swap_last]; linarith)
      hA (by rw [← UpperBound.det_cycle d b c]; exact hD)
    have heq : ({a, d, b, c} : Set ℝ²) = {a, b, c, d} := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rwa [heq] at hc

/-- Positive quadruple product certifies genuine convex independence. -/
theorem convexIndep_of_quadProduct_pos (a b c d : ℝ²)
    (hq : 0 < quadProduct a b c d) :
    ConvexIndep ({a, b, c, d} : Set ℝ²) := by
  by_cases hA : 0 < det a b c
  · exact convexIndep_of_quadProduct_pos_aux a b c d hA hq
  · have hne : det a b c ≠ 0 := by
      intro hz
      simp [quadProduct, hz] at hq
    have hneg : det a b c < 0 := lt_of_le_of_ne (le_of_not_gt hA) hne
    have hc := convexIndep_of_quadProduct_pos_aux b a c d
      (by rw [det_swap]; linarith) (by rwa [quadProduct_swap])
    have heq : ({b, a, c, d} : Set ℝ²) = {a, b, c, d} := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rwa [heq] at hc

/-- Each triangle occurs twice among the five quadruple products. -/
theorem five_product_identity (a b c d e : ℝ²) :
    quadProduct a b c d * quadProduct a b c e * quadProduct a b d e *
        quadProduct a c d e * quadProduct b c d e =
      (det a b c * det a b d * det a b e * det a c d * det a c e *
        det a d e * det b c d * det b c e * det b d e * det c d e) ^ 2 := by
  unfold quadProduct
  ring

/-- An odd number of nonpositive factors cannot have positive product. -/
theorem one_pos_of_five_product_pos {A B C D E : ℝ}
    (h : 0 < A * B * C * D * E) :
    0 < A ∨ 0 < B ∨ 0 < C ∨ 0 < D ∨ 0 < E := by
  by_contra hn
  push Not at hn
  have hAB := mul_nonneg_of_nonpos_of_nonpos hn.1 hn.2.1
  have hCD := mul_nonneg_of_nonpos_of_nonpos hn.2.2.1 hn.2.2.2.1
  have hle := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hAB hCD) hn.2.2.2.2
  have : A * B * C * D * E ≤ 0 := by simpa only [mul_assoc] using hle
  exact (not_lt_of_ge this) h

/-- A positive-product quadruple gives a four-element witness in the indexed set. -/
theorem indexed_quad {m : ℕ} (p : Fin m → ℝ²) (hp : Function.Injective p)
    (i j k l : Fin m) (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hq : 0 < quadProduct (p i) (p j) (p k) (p l)) :
    HasConvexNGon 4 (Set.range p) := by
  classical
  have hik := hij.trans hjk
  have hjl := hjk.trans hkl
  have hil := hij.trans hjl
  refine ⟨{p i, p j, p k, p l}, ?_, ?_, ?_⟩
  · simp [hp.ne hij.ne, hp.ne hik.ne, hp.ne hil.ne,
      hp.ne hjk.ne, hp.ne hjl.ne, hp.ne hkl.ne]
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨i, rfl⟩
    · exact ⟨j, rfl⟩
    · exact ⟨k, rfl⟩
    · exact ⟨l, rfl⟩
  · simpa only [Finset.coe_insert, Finset.coe_singleton] using
      convexIndep_of_quadProduct_pos (p i) (p j) (p k) (p l) hq

/-- The parity identity forces one of the five quadruples to be convex. -/
theorem indexed_five (p : Fin 5 → ℝ²) (hp : Function.Injective p)
    (hgp : ∀ i j k, i < j → j < k → det (p i) (p j) (p k) ≠ 0) :
    HasConvexNGon 4 (Set.range p) := by
  have hprod :
      0 < quadProduct (p 0) (p 1) (p 2) (p 3) *
        quadProduct (p 0) (p 1) (p 2) (p 4) *
        quadProduct (p 0) (p 1) (p 3) (p 4) *
        quadProduct (p 0) (p 2) (p 3) (p 4) *
        quadProduct (p 1) (p 2) (p 3) (p 4) := by
    rw [five_product_identity]
    apply sq_pos_of_ne_zero
    repeat' apply mul_ne_zero
    all_goals exact hgp _ _ _ (by decide) (by decide)
  rcases one_pos_of_five_product_pos hprod with h | h | h | h | h
  · exact indexed_quad p hp 0 1 2 3 (by decide) (by decide) (by decide) h
  · exact indexed_quad p hp 0 1 2 4 (by decide) (by decide) (by decide) h
  · exact indexed_quad p hp 0 1 3 4 (by decide) (by decide) (by decide) h
  · exact indexed_quad p hp 0 2 3 4 (by decide) (by decide) (by decide) h
  · exact indexed_quad p hp 1 2 3 4 (by decide) (by decide) (by decide) h

/-- Five planar points with no three collinear contain a convex quadrilateral. -/
theorem five_points_contain_convex_four :
    ∀ pts : Finset ℝ², pts.card = 5 → NonTrilinear (pts : Set ℝ²) →
      HasConvexNGon 4 pts := by
  intro pts hc hgen
  classical
  let e : pts ≃ Fin 5 := pts.equivFin.trans (finCongr hc)
  let p : Fin 5 → ℝ² := fun i => (e.symm i).val
  have hp : Function.Injective p := Subtype.val_injective.comp e.symm.injective
  have hmem (i : Fin 5) : p i ∈ (pts : Set ℝ²) := (e.symm i).property
  have hdet (i j k : Fin 5) (hij : i < j) (hjk : j < k) :
      det (p i) (p j) (p k) ≠ 0 :=
    UpperBound.det_ne_zero_of_nonTrilinear hgen (hmem i) (hmem j) (hmem k)
      (hp.ne hij.ne) (hp.ne hjk.ne) (hp.ne (hij.trans hjk).ne)
  obtain ⟨S, hSc, hsub, hconv⟩ := indexed_five p hp hdet
  refine ⟨S, hSc, ?_, hconv⟩
  intro x hx
  obtain ⟨i, rfl⟩ := hsub hx
  exact hmem i

/-- Membership in the raw threshold set, without unfolding any target conjecture. -/
theorem five_mem_raw_threshold :
    5 ∈ {N : ℕ | ∀ pts : Finset ℝ², pts.card = N →
      NonTrilinear (pts : Set ℝ²) → HasConvexNGon 4 pts} :=
  five_points_contain_convex_four

end ExactSmall
