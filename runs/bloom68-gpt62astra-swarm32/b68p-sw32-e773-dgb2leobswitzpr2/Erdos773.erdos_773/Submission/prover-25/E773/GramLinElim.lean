import FormalConjecturesUtil

/-!
# Linear coefficient elimination for two nonparallel Gram spins

`A,B` are the linear coefficients at the two unconjugated endpoints;
`C,D` are those at the conjugated endpoints. The first pair of integer
arguments is `(dx+ey, dy-ex)`, the second `(dx-ey, dy+ex)`.
We only use integral scalar multiplication, so the results apply on
`AddCircle (1 : ℝ)` without dividing an element of the circle by an integer.
-/

namespace E773.GramElim

/-- Signed determinant of the two ordered spins. -/
def linDet (d e u v : ℤ) : ℤ := d * v - u * e

/-- One positive denominator for all four endpoints if the input denominators
are positive and the spins are nonparallel. -/
def linDen (q₁ q₂ d e u v : ℤ) : ℤ := 2 * |linDet d e u v| * q₁ * q₂

section Algebra
variable {G : Type*} [AddCommGroup G]

/-- Coefficient of the first lattice coordinate. -/
def linL (d e : ℤ) (A B C D : G) : G := d • (A - C) - e • (B + D)

/-- Coefficient of the second lattice coordinate. -/
def linV (d e : ℤ) (A B C D : G) : G := e • (A + C) + d • (B - D)

/-- Ordered-slot expansion. The `+e` first spin and `-e` last spin are
already incorporated into `linL` and `linV`. -/
theorem lin_slots_expand (d e x y : ℤ) (A B C D : G) :
    (d*x + e*y) • A + (d*y - e*x) • B - ((d*x - e*y) • C + (d*y + e*x) • D) =
      x • linL d e A B C D + y • linV d e A B C D := by
  unfold linL linV
  module

/-- Inverting both pairs of rows integrally. No determinant is cancelled. -/
theorem lin_adjugate (d e u v : ℤ) (A B C D : G) :
    linDet d e u v • (A - C) = v • linL d e A B C D - e • linL u v A B C D ∧
    linDet d e u v • (B + D) = u • linL d e A B C D - d • linL u v A B C D ∧
    linDet d e u v • (A + C) = d • linV u v A B C D - u • linV d e A B C D ∧
    linDet d e u v • (B - D) = v • linV d e A B C D - e • linV u v A B C D := by
  unfold linDet linL linV
  exact ⟨by module, by module, by module, by module⟩

end Algebra

/-- With signed components of magnitude at most `M`, the determinant costs at most `2M²`. -/
theorem lin_det_le {d e u v M : ℤ} (hd : |d| ≤ M) (he : |e| ≤ M) (hu : |u| ≤ M)
    (hv : |v| ≤ M) : |linDet d e u v| ≤ 2 * M^2 := by
  have hM := (abs_nonneg d).trans hd
  calc
    |linDet d e u v| ≤ |d*v| + |-(u*e)| := abs_add_le _ _
    _ ≤ M*M + M*M := by
      simp only [abs_neg, abs_mul]
      exact add_le_add (mul_le_mul hd hv (abs_nonneg _) hM) (mul_le_mul hu he (abs_nonneg _) hM)
    _ = _ := by ring

/-- Positivity and polynomial size of the explicit common denominator. -/
theorem lin_den_bounds {d e u v q₁ q₂ M : ℤ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hdet : linDet d e u v ≠ 0) (hd : |d| ≤ M) (he : |e| ≤ M) (hu : |u| ≤ M) (hv : |v| ≤ M) :
    0 < linDen q₁ q₂ d e u v ∧ linDen q₁ q₂ d e u v ≤ 4 * q₁ * q₂ * M^2 := by
  have hpos := abs_pos.mpr hdet
  unfold linDen
  refine ⟨by positivity, ?_⟩
  calc
    2 * |linDet d e u v| * q₁ * q₂ ≤ 2 * (2 * M^2) * q₁ * q₂ := by
      gcongr
      exact lin_det_le hd he hu hv
    _ = _ := by ring

section Bounds
variable {G : Type*} [SeminormedAddCommGroup G]

private theorem lin_smul_bound {k m : ℤ} {x : G} {E : ℝ} (hk : |k| ≤ m) (hx : ‖x‖ ≤ E) :
    ‖k • x‖ ≤ (m : ℝ) * E := by
  have h : ‖k‖ ≤ (m : ℝ) := by rw [Int.norm_eq_abs]; exact_mod_cast hk
  exact (norm_zsmul_le k x).trans (mul_le_mul h hx (norm_nonneg x) ((norm_nonneg k).trans h))

/-- Bound one adjugate row by first cross-multiplying its two measured inputs. -/
private theorem lin_row_bound {a b q₁ q₂ M : ℤ} {x y : G} {E₁ E₂ : ℝ}
    (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (ha : |a| ≤ M) (hb : |b| ≤ M)
    (hx : ‖q₁ • x‖ ≤ E₁) (hy : ‖q₂ • y‖ ≤ E₂) :
    ‖(q₁*q₂) • (a • x - b • y)‖ ≤ (M : ℝ) * ((q₂ : ℝ)*E₁ + (q₁ : ℝ)*E₂) := by
  have coef {k q : ℤ} (hk : |k| ≤ M) (hq : 0 ≤ q) : |k*q| ≤ M*q := by
    rw [abs_mul, abs_of_nonneg hq]
    exact mul_le_mul_of_nonneg_right hk hq
  calc
    _ = ‖(a*q₂) • (q₁ • x) - (b*q₁) • (q₂ • y)‖ := congrArg norm (by module)
    _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := add_le_add (lin_smul_bound (coef ha hq₂) hx) (lin_smul_bound (coef hb hq₁) hy)
    _ = _ := by push_cast; ring

/-- The extra factor two recovers each endpoint from a sum and a difference. -/
private theorem lin_pair_bound (k : ℤ) {x y : G} {F : ℝ}
    (hp : ‖k • (x + y)‖ ≤ F) (hm : ‖k • (x - y)‖ ≤ F) :
    ‖(2*k) • x‖ ≤ 2*F ∧ ‖(2*k) • y‖ ≤ 2*F := by
  have hx : (2*k) • x = k • (x+y) + k • (x-y) := by module
  have hy : (2*k) • y = k • (x+y) - k • (x-y) := by module
  rw [hx, hy]
  have h := (add_le_add hp hm).trans_eq (two_mul F).symm
  exact ⟨(norm_add_le _ _).trans h, (norm_sub_le _ _).trans h⟩

/-- Raw residuals at `linDen`. The two spins may have different error budgets;
the coefficient of `E₁` involves `q₂`, and conversely. -/
theorem lin_common_residuals {d e u v q₁ q₂ M : ℤ} {A B C D : G} {E₁ E₂ : ℝ}
    (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (hd : |d| ≤ M) (he : |e| ≤ M) (hu : |u| ≤ M) (hv : |v| ≤ M)
    (hL₁ : ‖q₁ • linL d e A B C D‖ ≤ E₁) (hV₁ : ‖q₁ • linV d e A B C D‖ ≤ E₁)
    (hL₂ : ‖q₂ • linL u v A B C D‖ ≤ E₂) (hV₂ : ‖q₂ • linV u v A B C D‖ ≤ E₂) :
    ‖linDen q₁ q₂ d e u v • A‖ ≤ 2 * (M : ℝ) * ((q₂ : ℝ)*E₁ + (q₁ : ℝ)*E₂) ∧
    ‖linDen q₁ q₂ d e u v • B‖ ≤ 2 * (M : ℝ) * ((q₂ : ℝ)*E₁ + (q₁ : ℝ)*E₂) ∧
    ‖linDen q₁ q₂ d e u v • C‖ ≤ 2 * (M : ℝ) * ((q₂ : ℝ)*E₁ + (q₁ : ℝ)*E₂) ∧
    ‖linDen q₁ q₂ d e u v • D‖ ≤ 2 * (M : ℝ) * ((q₂ : ℝ)*E₁ + (q₁ : ℝ)*E₂) := by
  let k : ℤ := (q₁*q₂) * linDet d e u v
  let F : ℝ := (M : ℝ) * ((q₂ : ℝ)*E₁ + (q₁ : ℝ)*E₂)
  have clear (t : G) : k • t = (q₁*q₂) • (linDet d e u v • t) := mul_smul _ _ _
  obtain ⟨hACm, hBDp, hACp, hBDm⟩ := lin_adjugate d e u v A B C D
  have acm : ‖k • (A-C)‖ ≤ F := by
    rw [clear, hACm]
    exact lin_row_bound hq₁ hq₂ hv he hL₁ hL₂
  have bdp : ‖k • (B+D)‖ ≤ F := by
    rw [clear, hBDp]
    exact lin_row_bound hq₁ hq₂ hu hd hL₁ hL₂
  have acp : ‖k • (A+C)‖ ≤ F := by
    rw [clear, hACp, smul_sub, norm_sub_rev, ← smul_sub]
    exact lin_row_bound hq₁ hq₂ hu hd hV₁ hV₂
  have bdm : ‖k • (B-D)‖ ≤ F := by
    rw [clear, hBDm]
    exact lin_row_bound hq₁ hq₂ hv he hV₁ hV₂
  obtain ⟨ha, hc⟩ := lin_pair_bound k acp acm
  obtain ⟨hb, hd'⟩ := lin_pair_bound k bdp bdm
  have hden : linDen q₁ q₂ d e u v = |2*k| := by
    simp only [linDen, k, abs_mul, abs_of_nonneg hq₁, abs_of_nonneg hq₂, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)]
    ring
  simp only [hden, norm_abs_zsmul, mul_assoc]
  exact ⟨ha, hb, hc, hd'⟩

/-- Two nonparallel signed spins force a single small positive denominator for
all four linear endpoint coefficients, with an explicit polynomial residual. -/
theorem lin_common_exists {d e u v q₁ q₂ M : ℤ} {A B C D : G} {E : ℝ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hdet : linDet d e u v ≠ 0)
    (hd : |d| ≤ M) (he : |e| ≤ M) (hu : |u| ≤ M) (hv : |v| ≤ M)
    (hL₁ : ‖q₁ • linL d e A B C D‖ ≤ E) (hV₁ : ‖q₁ • linV d e A B C D‖ ≤ E)
    (hL₂ : ‖q₂ • linL u v A B C D‖ ≤ E) (hV₂ : ‖q₂ • linV u v A B C D‖ ≤ E) :
    ∃ r : ℤ, 0 < r ∧ r ≤ 4 * q₁ * q₂ * M^2 ∧
      ‖r • A‖ ≤ 2 * (M : ℝ) * ((q₁ : ℝ) + (q₂ : ℝ)) * E ∧
      ‖r • B‖ ≤ 2 * (M : ℝ) * ((q₁ : ℝ) + (q₂ : ℝ)) * E ∧
      ‖r • C‖ ≤ 2 * (M : ℝ) * ((q₁ : ℝ) + (q₂ : ℝ)) * E ∧
      ‖r • D‖ ≤ 2 * (M : ℝ) * ((q₁ : ℝ) + (q₂ : ℝ)) * E := by
  obtain ⟨hpos, hle⟩ := lin_den_bounds hq₁ hq₂ hdet hd he hu hv
  obtain ⟨a, b, c, d'⟩ := lin_common_residuals hq₁.le hq₂.le hd he hu hv hL₁ hV₁ hL₂ hV₂
  have ec : 2 * (M : ℝ) * ((q₂ : ℝ)*E + (q₁ : ℝ)*E) =
      2 * (M : ℝ) * ((q₁ : ℝ) + (q₂ : ℝ)) * E := by ring
  exact ⟨linDen q₁ q₂ d e u v, hpos, hle, a.trans_eq ec, b.trans_eq ec, c.trans_eq ec, d'.trans_eq ec⟩

/-- Natural-denominator version, with ordinary natural scalar multiplication on `G`. -/
theorem lin_common_exists_nat {d e u v : ℤ} {q₁ q₂ M : ℕ} {A B C D : G} {E : ℝ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hdet : linDet d e u v ≠ 0)
    (hd : |d| ≤ (M : ℤ)) (he : |e| ≤ (M : ℤ)) (hu : |u| ≤ (M : ℤ)) (hv : |v| ≤ (M : ℤ))
    (hL₁ : ‖q₁ • linL d e A B C D‖ ≤ E) (hV₁ : ‖q₁ • linV d e A B C D‖ ≤ E)
    (hL₂ : ‖q₂ • linL u v A B C D‖ ≤ E) (hV₂ : ‖q₂ • linV u v A B C D‖ ≤ E) :
    ∃ r : ℕ, 0 < r ∧ r ≤ 4 * q₁ * q₂ * M^2 ∧
      ‖r • A‖ ≤ 2 * (M : ℝ) * ((q₁ : ℝ) + (q₂ : ℝ)) * E ∧
      ‖r • B‖ ≤ 2 * (M : ℝ) * ((q₁ : ℝ) + (q₂ : ℝ)) * E ∧
      ‖r • C‖ ≤ 2 * (M : ℝ) * ((q₁ : ℝ) + (q₂ : ℝ)) * E ∧
      ‖r • D‖ ≤ 2 * (M : ℝ) * ((q₁ : ℝ) + (q₂ : ℝ)) * E := by
  obtain ⟨r, hr, hs, a, b, c, d'⟩ :=
    lin_common_exists (A := A) (B := B) (C := C) (D := D) (E := E)
      (by exact_mod_cast hq₁ : 0 < (q₁ : ℤ)) (by exact_mod_cast hq₂ : 0 < (q₂ : ℤ))
      hdet hd he hu hv (by simpa using hL₁) (by simpa using hV₁)
      (by simpa using hL₂) (by simpa using hV₂)
  lift r to ℕ using hr.le
  exact ⟨r, by exact_mod_cast hr, by exact_mod_cast hs, by simpa using a, by simpa using b,
    by simpa using c, by simpa using d'⟩

end Bounds
end E773.GramElim
