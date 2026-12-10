import FormalConjecturesUtil

/-!
# Planar orientation and generic shears

A finite set of planar points admits a shear whose first coordinate is injective.
The signed planar determinant detects collinearity and is invariant under these shears.
-/

open scoped EuclideanGeometry

namespace Erdos107.Existence

/-- The signed determinant of the two displacement vectors based at `a`. -/
def orient (a b c : ℝ²) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- The first coordinate after a horizontal shear. -/
def shearX (t : ℝ) (p : ℝ²) : ℝ := p 0 + t * p 1

/-- The horizontal shear `(x, y) ↦ (x + t * y, y)`. -/
def shear (t : ℝ) (p : ℝ²) : ℝ² :=
  WithLp.toLp 2 ![shearX t p, p 1]

@[simp] theorem shear_apply_zero (t : ℝ) (p : ℝ²) : shear t p 0 = shearX t p := rfl

@[simp] theorem shear_apply_one (t : ℝ) (p : ℝ²) : shear t p 1 = p 1 := rfl

/-- A generic shear separates the first coordinates of any finite set of points. -/
theorem exists_shearX_injOn (pts : Finset ℝ²) :
    ∃ t : ℝ, Set.InjOn (shearX t) (pts : Set ℝ²) := by
  classical
  let forbidden : Finset ℝ := (pts ×ˢ pts).image
    (fun pq : ℝ² × ℝ² => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1))
  obtain ⟨t, ht⟩ := forbidden.exists_notMem
  refine ⟨t, ?_⟩
  intro p hp q hq h
  by_cases h1 : p 1 = q 1
  · ext i
    fin_cases i
    · change p 0 = q 0
      dsimp [shearX] at h
      rw [h1] at h
      linarith
    · exact h1
  · exfalso
    apply ht
    apply Finset.mem_image.mpr
    refine ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr h1)).mpr
    dsimp [shearX] at h
    nlinarith

/-- Subtype formulation of `exists_shearX_injOn`. -/
theorem exists_shearX_injective (pts : Finset ℝ²) :
    ∃ t : ℝ, Function.Injective (fun p : pts => shearX t p) := by
  obtain ⟨t, ht⟩ := exists_shearX_injOn pts
  exact ⟨t, fun p q h => Subtype.ext (ht p.property q.property h)⟩

/-- Collinear triples have zero planar determinant. -/
theorem orient_eq_zero_of_collinear {a b c : ℝ²}
    (h : Collinear ℝ ({a, b, c} : Set ℝ²)) : orient a b c = 0 := by
  obtain ⟨v, hv⟩ :=
    (collinear_iff_of_mem (show a ∈ ({a, b, c} : Set ℝ²) by simp)).mp h
  obtain ⟨r, hr⟩ := hv b (by simp)
  obtain ⟨s, hs⟩ := hv c (by simp)
  rw [hr, hs]
  simp only [orient, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Zero planar determinant implies collinearity, including degenerate triples. -/
theorem collinear_of_orient_eq_zero {a b c : ℝ²} (h : orient a b c = 0) :
    Collinear ℝ ({a, b, c} : Set ℝ²) := by
  by_cases hab : a = b
  · subst b
    simpa using collinear_pair ℝ a c
  refine (collinear_iff_of_mem (show a ∈ ({a, b, c} : Set ℝ²) by simp)).mpr ?_
  refine ⟨b - a, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with hp | hp | hp
  · subst p
    exact ⟨0, by simp⟩
  · subst p
    exact ⟨1, by simp [vadd_eq_add]⟩
  · subst p
    dsimp [orient] at h
    by_cases h0 : b 0 - a 0 = 0
    · have h1 : b 1 - a 1 ≠ 0 := by
        intro h1
        apply hab
        ext i
        fin_cases i
        · exact (sub_eq_zero.mp h0).symm
        · exact (sub_eq_zero.mp h1).symm
      have hc0 : c 0 - a 0 = 0 := by
        apply (mul_eq_zero.mp (show (b 1 - a 1) * (c 0 - a 0) = 0 by
          rw [h0, zero_mul, zero_sub, neg_eq_zero] at h
          exact h)).resolve_left h1
      refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
      ext i
      fin_cases i
      · change c 0 = (c 1 - a 1) / (b 1 - a 1) * (b 0 - a 0) + a 0
        rw [h0, mul_zero, zero_add]
        exact sub_eq_zero.mp hc0
      · change c 1 = (c 1 - a 1) / (b 1 - a 1) * (b 1 - a 1) + a 1
        rw [div_mul_cancel₀ _ h1, sub_add_cancel]
    · refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
      ext i
      fin_cases i
      · change c 0 = (c 0 - a 0) / (b 0 - a 0) * (b 0 - a 0) + a 0
        rw [div_mul_cancel₀ _ h0, sub_add_cancel]
      · change c 1 = (c 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) + a 1
        field_simp
        nlinarith

/-- The determinant criterion for collinearity of three arbitrary planar points. -/
theorem orient_eq_zero_iff_collinear (a b c : ℝ²) :
    orient a b c = 0 ↔ Collinear ℝ ({a, b, c} : Set ℝ²) :=
  ⟨collinear_of_orient_eq_zero, orient_eq_zero_of_collinear⟩

/-- Noncollinear triples have nonzero planar determinant. -/
theorem orient_ne_zero_of_not_collinear {a b c : ℝ²}
    (h : ¬Collinear ℝ ({a, b, c} : Set ℝ²)) : orient a b c ≠ 0 :=
  fun hz => h (collinear_of_orient_eq_zero hz)

theorem orient_ne_zero_iff_not_collinear (a b c : ℝ²) :
    orient a b c ≠ 0 ↔ ¬Collinear ℝ ({a, b, c} : Set ℝ²) :=
  not_congr (orient_eq_zero_iff_collinear a b c)

/-- Horizontal shears preserve the signed planar determinant. -/
@[simp] theorem orient_shear (t : ℝ) (a b c : ℝ²) :
    orient (shear t a) (shear t b) (shear t c) = orient a b c := by
  simp only [orient, shear_apply_zero, shear_apply_one, shearX]
  ring

/-- In particular, a shear preserves collinearity of triples in both directions. -/
@[simp] theorem collinear_shear_iff (t : ℝ) (a b c : ℝ²) :
    Collinear ℝ ({shear t a, shear t b, shear t c} : Set ℝ²) ↔
      Collinear ℝ ({a, b, c} : Set ℝ²) := by
  rw [← orient_eq_zero_iff_collinear, orient_shear, orient_eq_zero_iff_collinear]

end Erdos107.Existence
