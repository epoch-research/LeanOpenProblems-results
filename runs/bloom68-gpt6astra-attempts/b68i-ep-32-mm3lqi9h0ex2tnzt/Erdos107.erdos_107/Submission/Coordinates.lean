import Submission.Geometry
/-!
# Coordinate certificates and general-position configurations

The determinant criterion below turns exact coordinate arithmetic into proofs of
non-collinearity. Finite subsets of a parabola supply general-position sets of
every prescribed cardinality.
-/
open EuclideanGeometry
namespace Erdos107

def point (x y : ℝ) : ℝ² := WithLp.toLp 2 ![x, y]

def orient (a b c : ℝ²) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (c 0 - a 0) * (b 1 - a 1)

theorem orient_eq_zero_of_collinear {a b c : ℝ²}
    (h : Collinear ℝ ({a, b, c} : Set ℝ²)) : orient a b c = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set ℝ²))).mp h
  obtain ⟨r, hr⟩ := hv b (by simp)
  obtain ⟨s, hs⟩ := hv c (by simp)
  rw [orient, hr, hs]
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem noncollinear_of_orient_ne {a b c : ℝ²} (h : orient a b c ≠ 0) :
    ¬ Collinear ℝ ({a, b, c} : Set ℝ²) :=
  fun hc ↦ h (orient_eq_zero_of_collinear hc)

def parabola (x : ℝ) : ℝ² := point x (x ^ 2)

theorem parabola_injective : Function.Injective parabola := by
  intro a b h
  exact congrArg (fun p : ℝ² ↦ p 0) h

theorem orient_parabola (a b c : ℝ) :
    orient (parabola a) (parabola b) (parabola c) = (b - a) * (c - a) * (c - b) := by
  change (b - a) * (c ^ 2 - a ^ 2) - (c - a) * (b ^ 2 - a ^ 2) = _
  ring

theorem parabola_nonTrilinear (s : Set ℝ) : NonTrilinear (parabola '' s) := by
  rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩ z ⟨c, hc, rfl⟩ hab hbc hac
  apply noncollinear_of_orient_ne
  rw [orient_parabola]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact sub_ne_zero.mpr (fun h ↦ hab (congrArg parabola h.symm))
  · exact sub_ne_zero.mpr (fun h ↦ hac (congrArg parabola h.symm))
  · exact sub_ne_zero.mpr (fun h ↦ hbc (congrArg parabola h.symm))

/-- General-position sets exist at every cardinality, so the defining universal
property of a polygon threshold cannot hold merely by vacuity. -/
theorem exists_nonTrilinear_card (N : ℕ) :
    ∃ s : Finset ℝ², s.card = N ∧ NonTrilinear (s : Set ℝ²) := by
  classical
  let p : ℕ → ℝ² := fun i ↦ parabola i
  have hp : Function.Injective p := by
    intro i j hij
    have h : (i : ℝ) = j := parabola_injective hij
    exact_mod_cast h
  refine ⟨(Finset.range N).image p, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hp, Finset.card_range]
  · apply Set.Triplewise.mono (s := parabola '' Set.univ) ?_ (parabola_nonTrilinear _)
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨i, Set.mem_univ _, rfl⟩

end Erdos107
