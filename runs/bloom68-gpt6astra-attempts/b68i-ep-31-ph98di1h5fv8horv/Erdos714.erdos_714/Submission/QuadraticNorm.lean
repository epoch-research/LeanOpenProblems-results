import FormalConjecturesUtil
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# Two-circle intersections in a quadratic field

The two norms `N(x)` and `N(x+1)` determine the trace of `x`. Thus all points
with prescribed values of these two norms satisfy one quadratic, and there
are at most two of them. Translation and scaling give the same result for
two arbitrary distinct centers.
-/

namespace Erdos714BaseCase.QuadraticNorm

open QuadraticAlgebra

variable {F : Type*} [Field F] {d : F}

abbrev Ext (F : Type*) [Field F] (d : F) := QuadraticAlgebra F d 0

/-- The quadratic norm, including its preservation of zero. -/
def norm : Ext F d →*₀ F where
  toMonoidHom := QuadraticAlgebra.norm
  map_zero' := QuadraticAlgebra.norm_zero

@[simp] theorem norm_apply (z : Ext F d) : norm z = QuadraticAlgebra.norm z := rfl

/-- Difference of the two norms recovers the trace. -/
theorem norm_add_one (z : Ext F d) :
    norm (z + 1) = norm z + trace z + 1 := by
  simp only [norm_apply, norm_def, trace_def, re_add, im_add, re_one, im_one]
  ring

variable [Fact (∀ r : F, r ^ 2 ≠ d + 0 * r)]

@[simp] theorem norm_eq_zero {z : Ext F d} : norm z = 0 ↔ z = 0 :=
  QuadraticAlgebra.norm_eq_zero_iff_eq_zero

/-- Equal norm and trace leave just an element and its conjugate. -/
theorem eq_or_eq_star {x y : Ext F d}
    (hn : norm x = norm y) (ht : trace x = trace y) :
    x = y ∨ x = star y := by
  have h := sq_sub_trace_smul_add_norm_eq_zero x
  rw [Algebra.smul_def, ht, ← norm_apply, hn, norm_apply,
    algebraMap_trace_eq_add_star, algebraMap_norm_eq_mul_star] at h
  have hf : (x - y) * (x - star y) = 0 := by linear_combination h
  simpa only [sub_eq_zero] using mul_eq_zero.mp hf

/-- Three points with the same norms at centers zero and minus one repeat. -/
theorem three_eq_of_norm_eq {x y z : Ext F d}
    (hxy : norm x = norm y) (hxz : norm x = norm z)
    (hxy' : norm (x + 1) = norm (y + 1))
    (hxz' : norm (x + 1) = norm (z + 1)) :
    x = y ∨ x = z ∨ y = z := by
  have hty : trace y = trace x := by
    rw [norm_add_one, norm_add_one, hxy] at hxy'
    exact (add_left_cancel (add_right_cancel hxy')).symm
  have htz : trace z = trace x := by
    rw [norm_add_one, norm_add_one, hxz] at hxz'
    exact (add_left_cancel (add_right_cancel hxz')).symm
  rcases eq_or_eq_star hxy.symm hty with h | h
  · exact Or.inl h.symm
  rcases eq_or_eq_star hxz.symm htz with h' | h'
  · exact Or.inr (Or.inl h'.symm)
  · exact Or.inr (Or.inr (h.trans h'.symm))

/-- Two distinct translated norm circles have at most two intersection points. -/
theorem two_circles {c₁ c₂ x y z : Ext F d} (hc : c₁ ≠ c₂)
    (hxy₁ : norm (x + c₁) = norm (y + c₁))
    (hxz₁ : norm (x + c₁) = norm (z + c₁))
    (hxy₂ : norm (x + c₂) = norm (y + c₂))
    (hxz₂ : norm (x + c₂) = norm (z + c₂)) :
    x = y ∨ x = z ∨ y = z := by
  let D := c₁ - c₂
  have hD : D ≠ 0 := sub_ne_zero.mpr hc
  have hshift (t : Ext F d) : (t + c₂) / D + 1 = (t + c₁) / D := by
    dsimp [D]
    field_simp
    ring
  have hi : Function.Injective (fun t : Ext F d => (t + c₂) / D) := by
    intro u v h
    exact add_right_cancel ((div_left_inj' hD).mp h)
  have h := three_eq_of_norm_eq
    (x := (x + c₂) / D) (y := (y + c₂) / D) (z := (z + c₂) / D)
    (by rw [map_div₀, map_div₀, hxy₂])
    (by rw [map_div₀, map_div₀, hxz₂])
    (by rw [hshift, hshift, map_div₀, map_div₀, hxy₁])
    (by rw [hshift, hshift, map_div₀, map_div₀, hxz₁])
  rcases h with h | h | h
  · exact Or.inl (hi h)
  · exact Or.inr (Or.inl (hi h))
  · exact Or.inr (Or.inr (hi h))

/-- Finiteness and cardinality are read off from the two coordinates. -/
noncomputable instance [Fintype F] : Fintype (Ext F d) :=
  Fintype.ofEquiv (F × F) (equivProd d 0).symm

omit [Fact (∀ r : F, r ^ 2 ≠ d + 0 * r)] in
theorem card_ext [Fintype F] : Fintype.card (Ext F d) = Fintype.card F ^ 2 := by
  rw [Fintype.card_congr (equivProd d 0), Fintype.card_prod, sq]

end Erdos714BaseCase.QuadraticNorm
