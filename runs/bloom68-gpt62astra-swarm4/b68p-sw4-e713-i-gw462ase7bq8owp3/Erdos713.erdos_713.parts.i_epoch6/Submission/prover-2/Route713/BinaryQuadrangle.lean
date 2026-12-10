import Submission.Route713.NonFanoGraph
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.LinearCombination

/-!
# The diagonal identity in characteristic two

For homogeneous representatives `a,b,c,d`, the cross products giving the
first and second opposite-side meets add to the third *before division by
any determinants*. We specialize this polynomial identity to the affine
point–line relation `On (x,y) (m,b) ↔ y+b=m*x`. Thus extra incidences and
points on their own polars need no special treatment.
-/

namespace Route713.Affine

open Matrix
open scoped Matrix

variable {F : Type*} [Field F]

/-- The affine point `(x,y)` lies on the line with parameters `(m,b)` if
`y + b = m*x`. We use these same parameters as vertex labels in the graph. -/
def On (p l : F × F) : Prop := p.2 + l.2 = l.1 * p.1

theorem On.symm {p l : F × F} (h : On p l) : On l p := by
  simpa only [On, add_comm l.2, mul_comm p.1] using h

theorem fst_ne_of_on {p q l : F × F} (hpq : p ≠ q) (hp : On p l) (hq : On q l) :
    p.1 ≠ q.1 := by
  intro he
  apply hpq
  exact Prod.ext he (add_right_cancel (hp.trans ((congrArg (l.1 * ·) he).trans (Eq.symm hq))))

/-- Uniqueness of the line parameters for a pair of distinct incident points. -/
theorem line_unique {p q l m : F × F} (hpq : p ≠ q)
    (hpl : On p l) (hql : On q l) (hpm : On p m) (hqm : On q m) : l = m := by
  have hx := sub_ne_zero.mpr (fst_ne_of_on hpq hpl hql)
  have hm : l.1 = m.1 := mul_right_cancel₀ hx (by
    unfold On at *
    linear_combination - hpl + hql + hpm - hqm)
  exact Prod.ext hm (add_left_cancel (hpl.trans ((congrArg (· * p.1) hm).trans (Eq.symm hpm))))

/-- Homogeneous point and dual line coordinates, normalized in the affine chart. -/
def homPoint (p : F × F) : Fin 3 → F := ![p.1, p.2, 1]
def homLine (l : F × F) : Fin 3 → F := ![l.1, -1, -l.2]

theorem on_iff_dot (p l : F × F) : On p l ↔ homLine l ⬝ᵥ homPoint p = 0 := by
  simp only [On, vec3_dotProduct, homPoint, homLine, Matrix.cons_val, mul_one, neg_one_mul]
  constructor <;> intro h <;> linear_combination -h

/-- The join of two (possibly equal) points on `l`, with its exact scalar. -/
theorem cross_points {p q l : F × F} (hp : On p l) (hq : On q l) :
    homPoint p ⨯₃ homPoint q = (p.1 - q.1) • homLine l := by
  unfold On at hp hq
  rw [cross_apply, homPoint, homPoint, homLine, smul_vec3]
  apply vec3_eq <;> simp only [Matrix.cons_val, mul_one, one_mul, smul_eq_mul]
  · linear_combination hp - hq
  · ring
  · linear_combination p.1 * hq - q.1 * hp

/-- The meet of two (possibly equal) lines through `p`, with its exact scalar. -/
theorem cross_lines {p l m : F × F} (hl : On p l) (hm : On p m) :
    homLine l ⨯₃ homLine m = (m.1 - l.1) • homPoint p := by
  unfold On at hl hm
  rw [cross_apply, homLine, homLine, homPoint, smul_vec3]
  apply vec3_eq <;> simp only [Matrix.cons_val, smul_eq_mul]
  · linear_combination hm - hl
  · linear_combination l.1 * hm - m.1 * hl
  · ring

/-- Raw homogeneous meet of the opposite sides `ab` and `cd`. -/
def oppositeMeet (a b c d : Fin 3 → F) : Fin 3 → F := (a ⨯₃ b) ⨯₃ (c ⨯₃ d)

/-- A realized opposite-side meet is a particular scalar multiple of its
affine homogeneous point. No generic-position assumptions enter this identity. -/
theorem oppositeMeet_eq {a b c d t l m : F × F}
    (ha : On a l) (hb : On b l) (hc : On c m) (hd : On d m)
    (htl : On t l) (htm : On t m) :
    oppositeMeet (homPoint a) (homPoint b) (homPoint c) (homPoint d) =
      ((a.1 - b.1) * (c.1 - d.1) * (m.1 - l.1)) • homPoint t := by
  simp only [oppositeMeet, cross_points ha hb, cross_points hc hd,
    map_smul, LinearMap.smul_apply, cross_lines htl htm, smul_smul, mul_assoc, mul_left_comm]

/-- `t` is a realized meet of the joining lines `l = ab`, `m = cd`;
the data specify only positive incidences. -/
structure OppositeAt (a b c d t l m : F × F) : Prop where
  al : On a l
  bl : On b l
  cm : On c m
  dm : On d m
  tl : On t l
  tm : On t m

theorem OppositeAt.hom_eq {a b c d t l m : F × F} (h : OppositeAt a b c d t l m) :
    oppositeMeet (homPoint a) (homPoint b) (homPoint c) (homPoint d) =
      ((a.1 - b.1) * (c.1 - d.1) * (m.1 - l.1)) • homPoint t :=
  oppositeMeet_eq h.al h.bl h.cm h.dm h.tl h.tm

section CharTwo
variable [CharP F 2]

private theorem cross_comm (a b : Fin 3 → F) : a ⨯₃ b = b ⨯₃ a := by
  rw [← cross_anticomm]
  funext i
  simp only [Pi.neg_apply, CharTwo.neg_eq]

private theorem swap_dot (a b c : Fin 3 → F) :
    (a ⨯₃ b) ⬝ᵥ c = b ⬝ᵥ (a ⨯₃ c) := by
  rw [dotProduct_comm (a ⨯₃ b) c, cross_comm a b, triple_product_permutation c b a]

/-- Characteristic-two complete-quadrangle identity in homogeneous coordinates.
No normalization, independence, or nonvanishing hypotheses are required. -/
theorem oppositeMeet_add (a b c d : Fin 3 → F) :
    oppositeMeet a b c d + oppositeMeet a c b d = oppositeMeet a d b c := by
  simp only [oppositeMeet, cross_cross_eq_smul_sub_smul']
  rw [swap_dot a b d, swap_dot a c d, dotProduct_comm (a ⨯₃ d) c,
    ← dotProduct_comm (a ⨯₃ b) c, swap_dot a b c]
  -- In characteristic two the remaining repeated term cancels.
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, CharTwo.sub_eq_add]
  rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero, add_comm]

/-- In a characteristic-two affine quadrangle, a line incident with the
first two diagonal points is incident with the third. Only the two endpoint
separations and the line separation at the *third* meet are needed. -/
theorem third_diagonal_on {a b c d x y z l m n o s t j : F × F}
    (hx : OppositeAt a b c d x l m) (hy : OppositeAt a c b d y n o)
    (hz : OppositeAt a d b c z s t) (had : a ≠ d) (hbc : b ≠ c) (hst : s ≠ t)
    (hxj : On x j) (hyj : On y j) : On z j := by
  have e := congrArg (fun v => homLine j ⬝ᵥ v)
    (oppositeMeet_add (homPoint a) (homPoint b) (homPoint c) (homPoint d))
  simp only [hx.hom_eq, hy.hom_eq, hz.hom_eq, dotProduct_add, dotProduct_smul,
    smul_eq_mul, (on_iff_dot _ _).mp hxj, (on_iff_dot _ _).mp hyj, mul_zero, add_zero] at e
  have hcoef : (a.1 - d.1) * (b.1 - c.1) * (t.1 - s.1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (fst_ne_of_on had hz.al hz.bl))
      (sub_ne_zero.mpr (fst_ne_of_on hbc hz.cm hz.dm)))
      (sub_ne_zero.mpr (fst_ne_of_on hst.symm hz.tm.symm hz.tl.symm))
  exact (on_iff_dot _ _).mpr ((mul_eq_zero.mp e.symm).resolve_left hcoef)

open NonFano

/-- The concrete non-Fano incidence list is impossible even for separately
injective point and line lists (without requiring disjoint image sets). -/
theorem not_realizable_nonFano (P : Point → F × F) (L : Line → F × F)
    (hP : Function.Injective P) (hL : Function.Injective L) :
    ¬ ∀ p l, Inc p l → On (P p) (L l) := by
  intro hI
  have hx : OppositeAt (P .p1) (P .p2) (P .p3) (P .p4) (P .d1) (L .l12) (L .l34) := by
    constructor <;> apply hI <;> decide
  have hy : OppositeAt (P .p1) (P .p3) (P .p2) (P .p4) (P .d2) (L .l13) (L .l24) := by
    constructor <;> apply hI <;> decide
  have hz : OppositeAt (P .p1) (P .p4) (P .p2) (P .p3) (P .d3) (L .l14) (L .l23) := by
    constructor <;> apply hI <;> decide
  have h3 := third_diagonal_on hx hy hz (hP.ne (by decide)) (hP.ne (by decide))
    (hL.ne (by decide)) (hI .d1 .j12 (by decide)) (hI .d2 .j12 (by decide))
  apply hL.ne (by decide : Line.j12 ≠ .j13)
  exact line_unique (hP.ne (by decide : Point.d1 ≠ .d3))
    (hI .d1 .j12 (by decide)) h3 (hI .d1 .j13 (by decide)) (hI .d3 .j13 (by decide))

end CharTwo
end Route713.Affine
