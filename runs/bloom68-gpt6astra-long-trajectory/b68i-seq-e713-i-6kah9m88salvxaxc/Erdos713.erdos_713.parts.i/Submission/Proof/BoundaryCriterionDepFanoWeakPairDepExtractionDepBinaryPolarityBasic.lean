import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic

/-!
# Normalized points of the projective plane

The three constructors represent `(1,a,b)`, `(0,1,a)`, and `(0,0,1)`.
All incidence lemmas in this file work over an arbitrary field.  There is no
quotient by scalar multiplication, and no hypothesis about finite fields.
-/

namespace BinaryPolarity

open Matrix

abbrev Point (K : Type*) := (K × K) ⊕ K ⊕ Unit

variable {K : Type*} [Field K]

/-- The unique vector representative whose first nonzero coordinate is one. -/
def vec : Point K → (Fin 3 → K)
  | .inl (a, b) => ![1, a, b]
  | .inr (.inl a) => ![0, 1, a]
  | .inr (.inr _) => ![0, 0, 1]

lemma vec_ne_zero (p : Point K) : vec p ≠ 0 := by
  rcases p with ⟨a, b⟩ | a | u
  · intro h
    have := congrFun h 0
    simp [vec] at this
  · intro h
    have := congrFun h 1
    simp [vec] at this
  · intro h
    have := congrFun h 2
    simp [vec] at this

/-- Normalization removes the ambiguity of a scalar multiple. -/
lemma eq_of_vec_eq_smul {p q : Point K} {t : K}
    (h : vec p = t • vec q) : p = q := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  rcases p with ⟨a, b⟩ | a | u <;>
    rcases q with ⟨c, d⟩ | c | v <;>
    simp [vec] at h0 h1 h2
  all_goals clear h
  all_goals (subst t; simp_all)

lemma vec_injective : Function.Injective (vec (K := K)) := by
  intro p q h
  exact eq_of_vec_eq_smul (t := 1) (by simpa using h)

/-- Every nonzero vector has a representative in `Point K`.  Together with
`eq_of_vec_eq_smul`, this verifies that these are exactly the projective points. -/
lemma exists_normalized (u : Fin 3 → K) (hu : u ≠ 0) :
    ∃ p : Point K, ∃ t : K, t ≠ 0 ∧ u = t • vec p := by
  by_cases h0 : u 0 = 0
  · by_cases h1 : u 1 = 0
    · have h2 : u 2 ≠ 0 := by
        intro h2
        apply hu
        ext i
        fin_cases i <;> simp [h0, h1, h2]
      refine ⟨.inr (.inr ()), u 2, h2, ?_⟩
      ext i
      fin_cases i <;> simp [vec, h0, h1]
    · refine ⟨.inr (.inl (u 2 / u 1)), u 1, h1, ?_⟩
      ext i
      fin_cases i <;> simp [vec, h0, mul_div_cancel₀, h1]
  · refine ⟨.inl (u 1 / u 0, u 2 / u 0), u 0, h0, ?_⟩
    ext i
    fin_cases i <;> simp [vec, mul_div_cancel₀, h0]

/-- Two different normalized projective points give independent vectors. -/
lemma independent_pair {p q : Point K} (h : p ≠ q) :
    LinearIndependent K ![vec p, vec q] := by
  rw [LinearIndependent.pair_iff' (vec_ne_zero p)]
  intro t ht
  exact h (eq_of_vec_eq_smul ht.symm).symm

lemma cross_ne_zero {p q : Point K} (h : p ≠ q) :
    vec p ⨯₃ vec q ≠ 0 :=
  crossProduct_ne_zero_iff_linearIndependent.mpr (independent_pair h)

/-- A cross product of two vectors perpendicular to a normalized point is a
scalar multiple of its vector.  The scalar is allowed to vanish here. -/
lemma cross_eq_smul_of_dot_eq_zero (u v : Fin 3 → K) (p : Point K)
    (hu : u ⬝ᵥ vec p = 0) (hv : v ⬝ᵥ vec p = 0) :
    ∃ t : K, u ⨯₃ v = t • vec p := by
  rcases p with ⟨a, b⟩ | a | z
  · refine ⟨u 1 * v 2 - u 2 * v 1, ?_⟩
    simp [vec, dotProduct, Fin.sum_univ_succ] at hu hv
    ext i
    fin_cases i <;> simp [cross_apply, vec]
    · linear_combination u 2 * hv - v 2 * hu
    · linear_combination v 1 * hu - u 1 * hv
  · refine ⟨u 2 * v 0 - u 0 * v 2, ?_⟩
    simp [vec, dotProduct, Fin.sum_univ_succ] at hu hv
    ext i
    fin_cases i <;> simp [cross_apply, vec]
    · linear_combination v 2 * hu - u 2 * hv
    · linear_combination u 0 * hv - v 0 * hu
  · refine ⟨u 0 * v 1 - u 1 * v 0, ?_⟩
    simp [vec, dotProduct, Fin.sum_univ_succ] at hu hv
    ext i
    fin_cases i <;> simp [cross_apply, vec, hu, hv]

/-- The scalar above is nonzero for two distinct normalized points. -/
lemma cross_eq_nonzero_smul {p q r : Point K} (hpq : p ≠ q)
    (hp : vec p ⬝ᵥ vec r = 0) (hq : vec q ⬝ᵥ vec r = 0) :
    ∃ t : K, t ≠ 0 ∧ vec p ⨯₃ vec q = t • vec r := by
  obtain ⟨t, ht⟩ := cross_eq_smul_of_dot_eq_zero (vec p) (vec q) r hp hq
  refine ⟨t, ?_, ht⟩
  intro h
  exact cross_ne_zero hpq (by simpa [h] using ht)

lemma eq_of_nonzero_smul_eq {p q : Point K} {s t : K} (hs : s ≠ 0)
    (h : s • vec p = t • vec q) : p = q := by
  apply eq_of_vec_eq_smul (t := s⁻¹ * t)
  have hh := congrArg (fun v : Fin 3 → K => s⁻¹ • v) h
  simpa [smul_smul, hs] using hh

/-- Two distinct projective points have at most one common perpendicular
projective point.  This is the one-dimensional common-orthogonal-space fact. -/
lemma common_orthogonal_unique {p q x y : Point K} (hpq : p ≠ q)
    (hpx : vec p ⬝ᵥ vec x = 0) (hqx : vec q ⬝ᵥ vec x = 0)
    (hpy : vec p ⬝ᵥ vec y = 0) (hqy : vec q ⬝ᵥ vec y = 0) : x = y := by
  obtain ⟨s, hs, hx⟩ := cross_eq_nonzero_smul hpq hpx hqx
  obtain ⟨t, _, hy⟩ := cross_eq_nonzero_smul hpq hpy hqy
  exact eq_of_nonzero_smul_eq hs (hx.symm.trans hy)

end BinaryPolarity
