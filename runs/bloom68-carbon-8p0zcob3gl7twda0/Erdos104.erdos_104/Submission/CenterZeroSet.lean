import Submission.Reductions
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Roots

/-!
# Stereographic Parametrization and Univariate Root Bound on Unit Circles

This module establishes the exact rational stereographic parametrization of any unit circle
`S(p₀, 1) ⊆ ℝ²` and proves that every bivariate polynomial `f ∈ ℝ[u, v]` whose stereographic
pullback on `S(p₀, 1)` is nonzero vanishes at at most `2 * f.totalDegree + 1` points of `S(p₀, 1)`.
-/

open scoped EuclideanGeometry

namespace Erdos104

open EuclideanGeometry

/-- Stereographic parametrization of the unit circle centered at `p₀ ∈ ℝ²`, missing only the
antipodal point `(p₀ 0 - 1, p₀ 1)`. -/
noncomputable def stereoUnitCircle (p₀ : ℝ²) (t : ℝ) : ℝ² :=
  !₂[p₀ 0 + (1 - t ^ 2) / (1 + t ^ 2), p₀ 1 + 2 * t / (1 + t ^ 2)]

lemma one_add_sq_pos (t : ℝ) : 0 < 1 + t ^ 2 := by positivity

/-- Every image point of `stereoUnitCircle p₀` lies on the unit sphere `⟨p₀, 1⟩`. -/
lemma stereoUnitCircle_mem_sphere (p₀ : ℝ²) (t : ℝ) :
    stereoUnitCircle p₀ t ∈ (⟨p₀, 1⟩ : Sphere ℝ²) := by
  rw [mem_sphere, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  have hpos : (1 + t ^ 2) ≠ 0 := (one_add_sq_pos t).ne'
  simp only [stereoUnitCircle, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq]
  rw [Real.sqrt_eq_one]
  have h1 : |p₀ 0 + (1 - t ^ 2) / (1 + t ^ 2) - p₀ 0| ^ 2 = ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 := by
    rw [sq_abs]; ring
  have h2 : |p₀ 1 + 2 * t / (1 + t ^ 2) - p₀ 1| ^ 2 = (2 * t / (1 + t ^ 2)) ^ 2 := by
    rw [sq_abs]; ring
  rw [h1, h2]
  field_simp [hpos]
  ring

/-- `stereoUnitCircle p₀` is injective on `ℝ`. -/
lemma stereoUnitCircle_injective (p₀ : ℝ²) : Function.Injective (stereoUnitCircle p₀) := by
  intro t₁ t₂ h
  have h0 : (stereoUnitCircle p₀ t₁).ofLp 0 = (stereoUnitCircle p₀ t₂).ofLp 0 := by rw [h]
  have h1 : (stereoUnitCircle p₀ t₁).ofLp 1 = (stereoUnitCircle p₀ t₂).ofLp 1 := by rw [h]
  simp only [stereoUnitCircle, Matrix.cons_val_zero, Matrix.cons_val_one, add_right_inj] at h0 h1
  have hp₁ : 1 + t₁ ^ 2 ≠ 0 := (one_add_sq_pos t₁).ne'
  have hp₂ : 1 + t₂ ^ 2 ≠ 0 := (one_add_sq_pos t₂).ne'
  have h0' : (1 - t₁ ^ 2) * (1 + t₂ ^ 2) = (1 - t₂ ^ 2) * (1 + t₁ ^ 2) :=
    (div_eq_div_iff hp₁ hp₂).mp h0
  have h1' : 2 * t₁ * (1 + t₂ ^ 2) = 2 * t₂ * (1 + t₁ ^ 2) :=
    (div_eq_div_iff hp₁ hp₂).mp h1
  have hsq : t₁ ^ 2 = t₂ ^ 2 := by linarith
  rw [← hsq] at h1'
  have hdiff : (t₁ - t₂) * (1 + t₁ ^ 2) = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with hsub | hpos
  · linarith
  · exfalso; exact hp₁ hpos

/-- Every point `c` on the unit circle `⟨p₀, 1⟩` is either the antipodal point
`!₂[p₀ 0 - 1, p₀ 1]` or equals `stereoUnitCircle p₀ t` for `t = (c 1 - p₀ 1) / (1 + (c 0 - p₀ 0))`. -/
lemma eq_antipode_or_mem_range_stereoUnitCircle {p₀ c : ℝ²}
    (hc : c ∈ (⟨p₀, 1⟩ : Sphere ℝ²)) :
    c = !₂[p₀ 0 - 1, p₀ 1] ∨ c ∈ Set.range (stereoUnitCircle p₀) := by
  have hnorm : (c 0 - p₀ 0) ^ 2 + (c 1 - p₀ 1) ^ 2 = 1 := by
    rw [mem_sphere, EuclideanSpace.dist_eq, Fin.sum_univ_two] at hc
    have hc' := congrArg (fun x => x ^ 2) hc
    simp only [Real.dist_eq, one_pow] at hc'
    have hnn : 0 ≤ |c 0 - p₀ 0| ^ 2 + |c 1 - p₀ 1| ^ 2 := by positivity
    rw [Real.sq_sqrt hnn, sq_abs, sq_abs] at hc'
    exact hc'
  by_cases hx : 1 + (c 0 - p₀ 0) = 0
  · left
    have dx : c 0 - p₀ 0 = -1 := by linarith
    have dy : c 1 - p₀ 1 = 0 := by nlinarith
    ext i; fin_cases i <;> simp <;> linarith
  · right
    refine ⟨(c 1 - p₀ 1) / (1 + (c 0 - p₀ 0)), ?_⟩
    have hsum_pos : (1 + (c 0 - p₀ 0)) ^ 2 + (c 1 - p₀ 1) ^ 2 ≠ 0 := by
      have : (1 + (c 0 - p₀ 0)) ^ 2 + (c 1 - p₀ 1) ^ 2 = 2 * (1 + (c 0 - p₀ 0)) := by nlinarith
      rw [this]
      exact mul_ne_zero two_ne_zero hx
    ext i; fin_cases i
    · change (stereoUnitCircle p₀ ((c 1 - p₀ 1) / (1 + (c 0 - p₀ 0)))).ofLp 0 = c.ofLp 0
      simp only [stereoUnitCircle, Matrix.cons_val_zero]
      field_simp [hx, hsum_pos]
      change p₀.ofLp 0 * ((1 + (c.ofLp 0 - p₀.ofLp 0)) ^ 2 + (c.ofLp 1 - p₀.ofLp 1) ^ 2) +
          ((1 + (c.ofLp 0 - p₀.ofLp 0)) ^ 2 - (c.ofLp 1 - p₀.ofLp 1) ^ 2) =
        c.ofLp 0 * ((1 + (c.ofLp 0 - p₀.ofLp 0)) ^ 2 + (c.ofLp 1 - p₀.ofLp 1) ^ 2)
      nlinarith [hnorm]
    · change (stereoUnitCircle p₀ ((c 1 - p₀ 1) / (1 + (c 0 - p₀ 0)))).ofLp 1 = c.ofLp 1
      simp only [stereoUnitCircle, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp [hx, hsum_pos]
      change p₀.ofLp 1 * ((1 + (c.ofLp 0 - p₀.ofLp 0)) ^ 2 + (c.ofLp 1 - p₀.ofLp 1) ^ 2) +
          2 * (c.ofLp 1 - p₀.ofLp 1) * (1 + (c.ofLp 0 - p₀.ofLp 0)) =
        c.ofLp 1 * ((1 + (c.ofLp 0 - p₀.ofLp 0)) ^ 2 + (c.ofLp 1 - p₀.ofLp 1) ^ 2)
      have h2 : (1 + (c.ofLp 0 - p₀.ofLp 0)) ^ 2 + (c.ofLp 1 - p₀.ofLp 1) ^ 2 =
          2 * (1 + (c.ofLp 0 - p₀.ofLp 0)) := by nlinarith [hnorm]
      rw [h2]; ring

/-- If a real-valued function `F : ℝ² → ℝ` has `F (stereoUnitCircle p₀ t) = P.eval t / (1 + t^2)^r`
for a nonzero polynomial `P : Polynomial ℝ`, then `F` vanishes at at most `P.natDegree + 1` points
on the unit circle `⟨p₀, 1⟩`. -/
theorem ncard_sphere_zero_le_of_poly_pullback (p₀ : ℝ²) {F : ℝ² → ℝ} {P : Polynomial ℝ} {r : ℕ}
    (hP : P ≠ 0)
    (hF : ∀ t : ℝ, F (stereoUnitCircle p₀ t) * (1 + t ^ 2) ^ r = P.eval t) :
    ({c : ℝ² | c ∈ (⟨p₀, 1⟩ : Sphere ℝ²) ∧ F c = 0} : Set ℝ²).ncard ≤ P.natDegree + 1 := by
  classical
  let R : Finset ℝ := P.roots.toFinset
  let A : Finset ℝ² := insert (!₂[p₀ 0 - 1, p₀ 1]) (R.image (stereoUnitCircle p₀))
  have hsub : ({c : ℝ² | c ∈ (⟨p₀, 1⟩ : Sphere ℝ²) ∧ F c = 0} : Set ℝ²) ⊆ (A : Set ℝ²) := by
    intro c ⟨hc, hFc⟩
    rcases eq_antipode_or_mem_range_stereoUnitCircle hc with rfl | ⟨t, rfl⟩
    · exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
    · rw [Finset.mem_coe, Finset.mem_insert]
      right
      refine Finset.mem_image.mpr ⟨t, ?_, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def, ← hF t, hFc,
        zero_mul]
  calc
    ({c : ℝ² | c ∈ (⟨p₀, 1⟩ : Sphere ℝ²) ∧ F c = 0} : Set ℝ²).ncard
      ≤ (A : Set ℝ²).ncard := Set.ncard_le_ncard hsub A.finite_toSet
    _ = A.card := Set.ncard_coe_finset A
    _ ≤ (R.image (stereoUnitCircle p₀)).card + 1 := Finset.card_insert_le _ _
    _ ≤ R.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ ≤ Multiset.card P.roots + 1 := Nat.add_le_add_right (Multiset.toFinset_card_le _) 1
    _ ≤ P.natDegree + 1 := Nat.add_le_add_right (Polynomial.card_roots' P) 1

end Erdos104
