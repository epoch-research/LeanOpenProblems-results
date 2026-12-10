import Submission.RealFrameRank
import Submission.StudyMoment

/-! # Real interpolation from a fixed signed Cayley projection

The input rank is on the original tagged cloud: the projection is target minus
frame times source. The fixed diagonal in the signed Cayley frame acts on the
source (on the right of the Cayley rotation). -/

noncomputable section
open Matrix MvPolynomial
open scoped Matrix
attribute [local instance low] Classical.propDecidable

namespace Erdos1083.StudyPackets
open CayleyCenter Hilbert BaseSupport

variable {Z : Type*} {d : ℕ} {E : Type} [Field E] [Algebra ℝ E]

/-- Visible coordinates at the canonical signed Cayley matrix. Its matrix is
`MixedFrameField.signedCayley t (if s then -1 else 1) u`, written out so that no
mixed-field or tangent results are needed for real specialization. -/
abbrev signedProjection (t : Fin d) (s : Bool) (u : Edge d → E) (x y : Fin d → ℝ) : Fin d → E :=
  (algebraMap ℝ E ∘ y) - (cayley u * diagonal (fun j => if j = t then
    (if s then (-1 : E) else 1) else 1)) *ᵥ (algebraMap ℝ E ∘ x)

/-- Even for the signed component there is *one* real orthogonal matrix for
all subclouds, with no loss in the degree or the extracted proportion. -/
theorem exists_signed_blocks (a b : Z → Fin d → ℝ) (U : Finset Z) (s : Bool) (k D : ℕ)
    (t : Fin d) (u : Edge d → E) (hu : (1 + skew u).det ≠ 0)
    (h : ∀ C ⊆ U, C.card ≤ k * imageHilbert
      (cloud (fun i : C => signedProjection t s u (a i) (b i))) D) :
    ∃ M : Matrix (Fin d) (Fin d) ℝ, Mᵀ * M = 1 ∧ M.det = (if s then -1 else 1) ∧
      ∀ C ⊆ U, ∃ A ⊆ C, C.card ≤ k * A.card ∧ ∃ p : A → MvPolynomial (Fin d) ℝ,
        (∀ i, (p i).totalDegree ≤ D) ∧ ∀ i j : A,
          eval (b i - M *ᵥ a i) (p j) = if i.val = j.val then 1 else 0 := by
  classical
  let J := diagonal (fun j : Fin d => if j = t then (if s then (-1 : ℝ) else 1) else 1)
  have hJ : Jᵀ * J = 1 := by
    ext i j
    by_cases hij : i = j
    · subst j; by_cases hit : i = t <;> cases s <;> simp [J, hit]
    · simp [J, hij]
  have hJdet : J.det = (if s then -1 else 1) := by simp [J, det_diagonal]
  have hmap (x : Fin d → ℝ) : algebraMap ℝ E ∘ (J *ᵥ x) =
      diagonal (fun j => if j = t then (if s then (-1 : E) else 1) else 1) *ᵥ
        (algebraMap ℝ E ∘ x) := by
    funext j
    by_cases hj : j = t <;> cases s <;> simp [J, mulVec_diagonal, hj]
  have hvis (z : Z) : RealFrame.visible (algebraMap ℝ E) (cayley u) (J *ᵥ a z) (b z) =
      signedProjection t s u (a z) (b z) := by
    rw [RealFrame.visible, hmap, mulVec_mulVec]
  obtain ⟨M, hM, hdet, hblocks⟩ := RealFrame.exists_large_blocks (fun z => J *ᵥ a z) b U k D u hu
    (fun C hC => by simpa only [RealFrame.rankOn, hvis] using h C hC)
  refine ⟨M * J, ?_, ?_, ?_⟩
  · rw [transpose_mul, mul_assoc, ← mul_assoc Mᵀ, hM, one_mul, hJ]
  · rw [det_mul, hdet, one_mul, hJdet]
  · intro C hC
    obtain ⟨A, hA, hcard, p, hp, hδ⟩ := hblocks C hC
    exact ⟨A, hA, hcard, p, hp, fun i j => by simpa only [mulVec_mulVec] using hδ i j⟩

/-- Hereditary projected rank at any regular signed Cayley parameter suffices
for the physical `SignedSplit` on the original labels and endpoint data. -/
theorem signedSplit_of_regularRank (a b : Z → Fin 3 → ℝ) (U : Finset Z) (s : Bool) (k D : ℕ)
    (t : Fin 3) (u : Edge 3 → E) (hu : (1 + skew u).det ≠ 0)
    (h : ∀ C ⊆ U, C.card ≤ k * imageHilbert
      (cloud (fun i : C => signedProjection t s u (a i) (b i))) D) : SignedSplit a b U s k D := by
  obtain ⟨M, hM, hd, hblocks⟩ := exists_signed_blocks a b U s k D t u hu h
  intro C hC
  obtain ⟨A, hA, hcard, hP⟩ := hblocks C hC
  exact ⟨A, hA, hcard, M, hM, hd, hP⟩

/-- The canonical generic-rank input. Independence over the caller's constant
field gives regularity; no choice of a new parameter or a different subcloud
is required in the rank hypothesis. -/
theorem signedSplit_of_genericRank {K : Type} [Field K] [Algebra K E]
    (a b : Z → Fin 3 → ℝ) (U : Finset Z) (s : Bool) (k D : ℕ)
    (t : Fin 3) (u : Edge 3 → E) (hu : AlgebraicIndependent K u)
    (h : ∀ C ⊆ U, C.card ≤ k * imageHilbert
      (cloud (fun i : C => signedProjection t s u (a i) (b i))) D) : SignedSplit a b U s k D :=
  signedSplit_of_regularRank a b U s k D t u (det_skew_add_ne_zero u hu) h

/-- Tower form with physical coordinates embedded by `ℝ → K → F`. In
particular, the caller need not install a separate `Algebra ℝ F` instance or
prove that its algebra map agrees with the composite. -/
theorem signedSplit_of_towerRank {K F : Type} [Field K] [Field F] [Algebra ℝ K] [Algebra K F]
    (a b : Z → Fin 3 → ℝ) (U : Finset Z) (s : Bool) (k D : ℕ)
    (t : Fin 3) (u : Edge 3 → F) (hu : AlgebraicIndependent K u)
    (h : ∀ C ⊆ U, C.card ≤ k * imageHilbert (cloud (fun i : C =>
      RealFrame.visible ((algebraMap K F).comp (algebraMap ℝ K))
        (cayley u * diagonal (fun j => if j = t then (if s then (-1 : F) else 1) else 1))
        (a i) (b i))) D) : SignedSplit a b U s k D := by
  let : Algebra ℝ F := ((algebraMap K F).comp (algebraMap ℝ K)).toAlgebra
  exact signedSplit_of_genericRank a b U s k D t u hu h

end Erdos1083.StudyPackets
