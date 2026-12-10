import Submission.Geometry.Targets
import Submission.Fivefold.Chart

/-! # Exact coordinates for the repeated-pair triangles

`A` and `B` are the unit and Moser rims of the two-sum chart. The third rim
is built from their differences: `H k = Q (k+1) - Q (k+5)` in the plane.
This gives the turn `s = (√33 + i√3)/6`. All edge and determinant tests are
on the integer coordinates, before translating and rotating the drawing.
-/

namespace Erdos508.Geometry.RepeatedChart
open Fivefold

def A (k : Fin 6) : Coord := Chart.site (Chart.rim false k)
def B (k : Fin 6) : Coord := Chart.site (Chart.rim true k)
def Q (k : Fin 6) : Coord := (A k).add (B (k+3))
def H (k : Fin 6) : Coord := (Q (k+1)).sub (Q (k+5))

private theorem w_eq_sixth : w = (sixth : ℂ) := by
  apply Complex.ext
  · exact sixth_re.symm
  · exact sixth_im.symm

theorem point_A (k : Fin 6) : (A k).point = (hex k : ℂ) := by
  simpa only [A, Bool.false_eq_true, if_false, one_mul, w_eq_sixth, hex, Circle.coe_pow]
    using Chart.point_rim false k

theorem point_B (k : Fin 6) : (B k).point = (moser : ℂ) * (hex k : ℂ) := by
  simpa only [B, if_true, w_eq_sixth, hex, Circle.coe_pow, show m = (moser : ℂ) from rfl]
    using Chart.point_rim true k

theorem point_Q (k : Fin 6) : (Q k).point = (1 - (moser : ℂ)) * (hex k : ℂ) := by
  rw [Q, Coord.point_add, point_A, point_B, hex_opp]; ring

noncomputable def root : Circle := ⟨(H 0).point,
  mem_sphere_zero_iff_norm.mpr ((Coord.unit_iff _).mpr (by decide +kernel))⟩

theorem root_coe : (root : ℂ) = ⟨Real.sqrt 33 / 6, Real.sqrt 3 / 6⟩ := by
  have addr : H 0 = ⟨0,2,2,0⟩ := by decide +kernel
  change (H 0).point = _
  rw [addr, show (33 : ℝ) = 3 * 11 by norm_num, Real.sqrt_mul (by norm_num : 0 ≤ (3 : ℝ))]
  apply Complex.ext <;> norm_num [Coord.point] <;> ring

theorem root_sq : root ^ 2 = moser := by
  apply Circle.ext
  rw [Circle.coe_pow, root_coe, show (33 : ℝ) = 3 * 11 by norm_num,
    Real.sqrt_mul (by norm_num : 0 ≤ (3 : ℝ)), pow_two]
  have h₃ := Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))
  have h₁₁ := Real.sq_sqrt (by norm_num : 0 ≤ (11 : ℝ))
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, moser]
  · ring_nf; rw [h₃, h₁₁]; norm_num
  · ring_nf; rw [h₃]; ring

theorem point_H (k : Fin 6) : (H k).point = (root : ℂ) * (hex k : ℂ) := by
  have hr : (root : ℂ) = (1 - (moser : ℂ)) * ((hex 1 : ℂ) - (hex 5 : ℂ)) := by
    change (H 0).point = _
    simp only [H, Coord.point_sub, zero_add, point_Q]; ring
  rw [hr, H, Coord.point_sub, point_Q, point_Q, hex_add, hex_add, Circle.coe_mul, Circle.coe_mul]
  ring

/-- `positive` selects `(2ε,d) = (2,4)` or `(4,5)` modulo six. -/
def step (positive : Bool) : Fin 6 := if positive then 2 else 4
def hstep (positive : Bool) : Fin 6 := if positive then 4 else 5

def Y (positive : Bool) (k : Fin 6) : Coord := (A k).add (B (k + step positive))
def Z (positive : Bool) (k : Fin 6) : Coord := (A (k + step positive)).add (H (k + hstep positive))

def evenSlot (j : Fin 3) : Fin 6 := ⟨2 * j.val, by have := j.isLt; omega⟩

/-- Each row is a triangle `Q,Y,Z`; the first column is also a triangle. -/
def vertex (positive : Bool) (j : Fin 3) : Fin 3 → Coord :=
  ![Q (evenSlot j), Y positive (evenSlot j), Z positive (evenSlot j)]

noncomputable def place (x : ℂ) (t : Circle) (p : Coord) : ℂ := x + (t : ℂ) * p.point

private theorem dist_place {x : ℂ} {t : Circle} {p q : Coord} (h : (p.sub q).UnitTest) :
    dist (place x t p) (place x t q) = 1 := by
  rw [dist_eq_norm, show place x t p - place x t q = (t : ℂ) * (p.sub q).point by
    simp [place, Coord.point_sub, mul_sub], norm_mul, Circle.norm_coe, one_mul, Coord.unit_iff]
  exact h

theorem row_unit (x : ℂ) (t : Circle) (b : Bool) (j k l : Fin 3) (hne : k ≠ l) :
    dist (place x t (vertex b j k)) (place x t (vertex b j l)) = 1 := by
  apply dist_place
  revert b j k l; decide +kernel

theorem column_unit (x : ℂ) (t : Circle) (b : Bool) (i j : Fin 3) (hne : i ≠ j) :
    dist (place x t (vertex b i 0)) (place x t (vertex b j 0)) = 1 := by
  apply dist_place
  revert b i j; decide +kernel

/-- The two auxiliary hexagons, selected independently of the triangle sign. -/
def aux (useRoot : Bool) (k : Fin 6) : Coord := if useRoot then H k else B k
noncomputable def turn (useRoot : Bool) : Circle := if useRoot then root else moser

private theorem point_aux (b : Bool) (k : Fin 6) : (aux b k).point = (turn b : ℂ) * (hex k : ℂ) := by
  cases b
  · exact point_B k
  · exact point_H k

private theorem source_excluded {C : Cover} (hs : C.Shadows) {x : ℂ} {t : Circle} {p q : Coord}
    (hr : C.RegularAt x ((t : ℂ) * p.point)) (hn : ‖q.point‖ = 1) (ht : ¬p.Parallel q)
    {a : Fin 5} (ha : a ∈ C.L (x + (t : ℂ) * (p.point + q.point))) : a ∉ C.L (place x t p) := by
  intro h
  apply hs x ((t : ℂ) * p.point) ((t : ℂ) * q.point) a (hr.arc h)
    (by rw [norm_mul, Circle.norm_coe, one_mul, hn])
    (by rw [turn_det]; exact fun e => ht ((Coord.parallel_iff _ _).mp e))
  simpa only [mul_add, add_assoc] using ha

/-- At a tested two-source sum the shadows from both *regular source arcs*
exclude their names. This says nothing about lists across collinear edges. -/
theorem exclusions {C : Cover} (hs : C.Shadows) {x : ℂ} {t : Circle} (b : Bool) (i k : Fin 6)
    (ht : C.good x t) (hu : C.good x (t * turn b)) {a : Fin 5}
    (ha : a ∈ C.L (place x t ((A i).add (aux b k)))) :
    a ∉ C.word x t i ∧ a ∉ C.word x (t * turn b) k := by
  have dets := (show ∀ (b : Bool) (i k : Fin 6),
      ¬(A i).Parallel (aux b k) ∧ ¬(aux b k).Parallel (A i) by decide +kernel) b i k
  simp only [place, Coord.point_add] at ha
  have rg : C.RegularAt x ((t : ℂ) * (aux b k).point) := by
    simpa only [point_aux, Circle.coe_mul, mul_assoc] using hu k
  have left := source_excluded hs (p := A i) (q := aux b k)
    (by simpa only [point_A] using ht i) (by simp only [point_aux, norm_mul, Circle.norm_coe, one_mul]) dets.1 ha
  have right := source_excluded hs (p := aux b k) (q := A i) rg
    (by rw [point_A, Circle.norm_coe]) dets.2 (by rwa [add_comm (aux b k).point])
  simpa only [place, Cover.word, point_A, point_aux, Circle.coe_mul, mul_assoc] using And.intro left right

end Erdos508.Geometry.RepeatedChart
