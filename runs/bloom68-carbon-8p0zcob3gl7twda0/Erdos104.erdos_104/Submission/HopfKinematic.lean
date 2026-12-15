import Submission.CenterZeroSet

/-!
# Blaschke–Grünwald Skew Hopf Line Congruence for Unit Circles in `ℝ³`

This module formalizes the kinematic embedding of planar unit-circle incidences into `ℝ³`:
- Every center `c = (u, v) ∈ ℝ²` maps to the straight line
  `hopfCenterLine c = { (u + S * v, v - S * u, S) | S ∈ ℝ } ⊆ ℝ³`.
- Every point `p = (x, y) ∈ ℝ²` maps to the straight line
  `hopfPointLine p = { ((x - 1) + S * y, y - S * (x + 1), S) | S ∈ ℝ } ⊆ ℝ³`.
- Because `1 + S^2 > 0` over `ℝ`, distinct center lines are globally disjoint (pairwise skew)
  in `ℝ³`, and distinct point lines are globally disjoint in `ℝ³`.
- Moreover, `hopfCenterLine c` and `hopfPointLine p` intersect at height `S` if and only if
  `p = stereoUnitCircle c (-S)` (in particular `dist p c = 1`).
-/

open scoped EuclideanGeometry

namespace Erdos104

open EuclideanGeometry

/-- Parameterized point at height `S` on the Blaschke–Grünwald center line of `c ∈ ℝ²`. -/
noncomputable def hopfCenterAt (c : ℝ²) (S : ℝ) : ℝ × ℝ × ℝ :=
  (c 0 + S * c 1, c 1 - S * c 0, S)

/-- Parameterized point at height `S` on the Blaschke–Grünwald point line of `p ∈ ℝ²`. -/
noncomputable def hopfPointAt (p : ℝ²) (S : ℝ) : ℝ × ℝ × ℝ :=
  ((p 0 - 1) + S * p 1, p 1 - S * (p 0 + 1), S)

/-- Distinct centers `c₁ ≠ c₂` have globally disjoint lines in `ℝ³` (relying crucially on
`1 + S^2 > 0` over `ℝ`, which fails over `ℂ` at `S = ±i`). -/
theorem hopfCenterAt_disjoint {c₁ c₂ : ℝ²} (hne : c₁ ≠ c₂) (S₁ S₂ : ℝ) :
    hopfCenterAt c₁ S₁ ≠ hopfCenterAt c₂ S₂ := by
  intro heq
  rcases Prod.mk.injEq _ _ _ _ |>.mp heq with ⟨hx, heq'⟩
  rcases Prod.mk.injEq _ _ _ _ |>.mp heq' with ⟨hy, rfl⟩
  apply hne
  have hd0 : (c₁ 0 - c₂ 0) * (1 + S₁ ^ 2) = 0 := by linear_combination hx - S₁ * hy
  have hd1 : (c₁ 1 - c₂ 1) * (1 + S₁ ^ 2) = 0 := by linear_combination S₁ * hx + hy
  have hpos : 1 + S₁ ^ 2 ≠ 0 := (one_add_sq_pos S₁).ne'
  have hc0 : c₁ 0 = c₂ 0 := sub_eq_zero.mp ((mul_eq_zero.mp hd0).resolve_right hpos)
  have hc1 : c₁ 1 = c₂ 1 := sub_eq_zero.mp ((mul_eq_zero.mp hd1).resolve_right hpos)
  ext i; fin_cases i
  · exact hc0
  · exact hc1

/-- Distinct planar points `p₁ ≠ p₂` also have globally disjoint lines in `ℝ³`. -/
theorem hopfPointAt_disjoint {p₁ p₂ : ℝ²} (hne : p₁ ≠ p₂) (S₁ S₂ : ℝ) :
    hopfPointAt p₁ S₁ ≠ hopfPointAt p₂ S₂ := by
  intro heq
  rcases Prod.mk.injEq _ _ _ _ |>.mp heq with ⟨hx, heq'⟩
  rcases Prod.mk.injEq _ _ _ _ |>.mp heq' with ⟨hy, rfl⟩
  apply hne
  have hd0 : (p₁ 0 - p₂ 0) * (1 + S₁ ^ 2) = 0 := by linear_combination hx - S₁ * hy
  have hd1 : (p₁ 1 - p₂ 1) * (1 + S₁ ^ 2) = 0 := by linear_combination S₁ * hx + hy
  have hpos : 1 + S₁ ^ 2 ≠ 0 := (one_add_sq_pos S₁).ne'
  have hp0 : p₁ 0 = p₂ 0 := sub_eq_zero.mp ((mul_eq_zero.mp hd0).resolve_right hpos)
  have hp1 : p₁ 1 = p₂ 1 := sub_eq_zero.mp ((mul_eq_zero.mp hd1).resolve_right hpos)
  ext i; fin_cases i
  · exact hp0
  · exact hp1

/-- Exact kinematic incidence law: `hopfCenterAt c S = hopfPointAt p S` holds if and only if
`p = stereoUnitCircle c S`, which implies `p ∈ ⟨c, 1⟩`. -/
theorem hopfCenterAt_eq_hopfPointAt_iff (c p : ℝ²) (S : ℝ) :
    hopfCenterAt c S = hopfPointAt p S ↔ p = stereoUnitCircle c S := by
  have hpos : 1 + S ^ 2 ≠ 0 := (one_add_sq_pos S).ne'
  constructor
  · intro heq
    rcases Prod.mk.injEq _ _ _ _ |>.mp heq with ⟨hx, heq'⟩
    rcases Prod.mk.injEq _ _ _ _ |>.mp heq' with ⟨hy, _⟩
    ext i; fin_cases i
    · change p.ofLp 0 = (stereoUnitCircle c S).ofLp 0
      simp only [stereoUnitCircle, Matrix.cons_val_zero]
      field_simp [hpos]
      linear_combination S * hy - hx
    · change p.ofLp 1 = (stereoUnitCircle c S).ofLp 1
      simp only [stereoUnitCircle, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp [hpos]
      linear_combination -S * hx - hy
  · rintro rfl
    have h0 : (stereoUnitCircle c S 0 - 1) + S * stereoUnitCircle c S 1 = c 0 + S * c 1 := by
      simp only [stereoUnitCircle, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hpos]
      ring
    have h1 : stereoUnitCircle c S 1 - S * (stereoUnitCircle c S 0 + 1) = c 1 - S * c 0 := by
      simp only [stereoUnitCircle, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hpos]
      ring
    exact Prod.ext h0.symm (Prod.ext h1.symm rfl)

end Erdos104
