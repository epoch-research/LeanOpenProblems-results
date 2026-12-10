import Submission.FiniteCertificate

/-!
# An explicit characteristic-1 integer-distance heptagon

The seven integer coordinate pairs below are the characteristic-1 configuration
of Kurz--Noll--Rathbun--Simmons (arXiv:1312.2318).  Its distances are the entries
of `d`.  All certificate computations are over `ℤ` and checked by Lean's kernel.

Using `Erdos213.FiniteCertificate.integer_certificate`, this file establishes the
finite existence statement for every `n ≤ 7`, including `n = 0`.  It neither
imports `Submission.Spec` nor asserts existence for arbitrary cardinalities.
-/

open EuclideanGeometry Erdos213.FiniteCertificate

namespace Erdos213.Heptagon

/-- Integer coordinates of the characteristic-1 heptagon, in matrix order. -/
def p : Fin 7 → Fin 2 → ℤ :=
  ![![0, 0],
    ![374400, -2230800],
    ![1081600, -1488240],
    ![-453024, -1630200],
    ![426725, -1630200],
    ![569088, -1291680],
    ![-439040, -1308720]]

/-- The exact, nonnegative integer distance matrix. -/
def d : Fin 7 → Fin 7 → ℤ :=
  ![![0, 2262000, 1839760, 1691976, 1685125, 1411488, 1380400],
    ![2262000, 0, 1025440, 1022424, 602875, 959088, 1229600],
    ![1839760, 1025440, 0, 1541176, 670085, 548912, 1531200],
    ![1691976, 1022424, 1541176, 0, 879749, 1076712, 321784],
    ![1685125, 602875, 670085, 879749, 0, 367237, 923525],
    ![1411488, 959088, 548912, 1076712, 367237, 0, 1008272],
    ![1380400, 1229600, 1531200, 321784, 923525, 1008272, 0]]

/-- The seven coordinate pairs are distinct; already their first coordinates are. -/
theorem p_injective : Function.Injective p := by
  have hx : Function.Injective (fun i => p i 0) := by decide
  intro i j hij
  exact hx (congrFun hij 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every ordered triple of distinct indices has nonzero collinearity determinant. -/
theorem h3 : ∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k →
    det3 (p i) (p j) (p k) ≠ 0 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every ordered quadruple of distinct indices has nonzero circle determinant. -/
theorem h4 : ∀ i j k l : Fin 7, i ≠ j → i ≠ k → i ≠ l →
    j ≠ k → j ≠ l → k ≠ l → det4 (p i) (p j) (p k) (p l) ≠ 0 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- All 49 squared-distance equations, including the diagonal. -/
theorem squaredDist_eq : ∀ i j : Fin 7, squaredDist (p i) (p j) = d i j ^ 2 := by
  decide

/-- All entries of the distance matrix are nonnegative. -/
theorem d_nonneg : ∀ i j : Fin 7, 0 ≤ d i j := by
  decide

/-- The Euclidean distances themselves, not only their squares, equal the table. -/
theorem dist_eq (i j : Fin 7) :
    dist (intPoint (p i)) (intPoint (p j)) = (d i j : ℝ) := by
  rw [dist_coordinates, squaredDist_intPoint, squaredDist_eq, Int.cast_pow,
    Real.sqrt_sq (Int.cast_nonneg (d_nonneg i j))]

/-- Every coordinate is rational (in fact integral), as befits characteristic 1. -/
theorem rational_coordinates (i : Fin 7) (k : Fin 2) :
    intPoint (p i) k ∈ Set.range (Rat.cast : ℚ → ℝ) := by
  exact ⟨(p i k : ℚ), by simp⟩

/-- The configuration is also a rational-distance configuration. -/
theorem rational_distances (i j : Fin 7) :
    dist (intPoint (p i)) (intPoint (p j)) ∈ Set.range (Rat.cast : ℚ → ℝ) := by
  exact ⟨(d i j : ℚ), by simp [dist_eq]⟩

/-- Any injective selection of the seven indices inherits the whole certificate. -/
theorem certificate_of_injective {n : ℕ} (f : Fin n → Fin 7)
    (hf : Function.Injective f) :
    (Set.range (fun i => intPoint (p (f i)))).Finite ∧
      (Set.range (fun i => intPoint (p (f i)))).ncard = n ∧
      NonTrilinear (Set.range (fun i => intPoint (p (f i)))) ∧
      (∀ Q : Set ℝ², Q ⊆ Set.range (fun i => intPoint (p (f i))) ∧ Q.ncard = 4 →
        ¬ Cospherical Q) ∧
      (Set.range (fun i => intPoint (p (f i)))).Pairwise
        (fun a b => dist a b ∈ Set.range Int.cast) := by
  apply integer_certificate (fun i => p (f i)) (p_injective.comp hf)
  · intro i j k hij hik hjk
    exact h3 (f i) (f j) (f k) (hf.ne hij) (hf.ne hik) (hf.ne hjk)
  · intro i j k l hij hik hil hjk hjl hkl
    exact h4 (f i) (f j) (f k) (f l)
      (hf.ne hij) (hf.ne hik) (hf.ne hil) (hf.ne hjk) (hf.ne hjl) (hf.ne hkl)
  · intro i j _
    exact ⟨d (f i) (f j), squaredDist_eq (f i) (f j)⟩

/-- The full seven-point integer-distance general-position certificate. -/
theorem certificate :
    (Set.range (fun i => intPoint (p i))).Finite ∧
      (Set.range (fun i => intPoint (p i))).ncard = 7 ∧
      NonTrilinear (Set.range (fun i => intPoint (p i))) ∧
      (∀ Q : Set ℝ², Q ⊆ Set.range (fun i => intPoint (p i)) ∧ Q.ncard = 4 →
        ¬ Cospherical Q) ∧
      (Set.range (fun i => intPoint (p i))).Pairwise
        (fun a b => dist a b ∈ Set.range Int.cast) := by
  exact certificate_of_injective (fun i => i) Function.injective_id

/-- For each `n ≤ 7`, take the first `n` points using `Fin.castLE`.
The conclusion is the explicit finite existence conjunction, independent of `Spec`. -/
theorem exists_le_seven (n : ℕ) (hn : n ≤ 7) :
    ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      S.Pairwise (fun a b => dist a b ∈ Set.range Int.cast) := by
  refine ⟨Set.range (fun i : Fin n => intPoint (p (Fin.castLE hn i))), ?_⟩
  exact certificate_of_injective (Fin.castLE hn) (Fin.castLE_injective hn)

/-- In particular, the displayed coordinates give seven such points. -/
theorem exists_seven :
    ∃ S : Set ℝ², S.Finite ∧ S.ncard = 7 ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      S.Pairwise (fun a b => dist a b ∈ Set.range Int.cast) := by
  exact ⟨Set.range (fun i => intPoint (p i)), certificate⟩

end Erdos213.Heptagon
