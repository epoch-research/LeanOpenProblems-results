import Submission.LatinStability713Metric

/-! # Rounding an approximately closed set of permutations

A gap at radius `1/2` makes approximate equality transitive. Multiplication
may be rounded to the given finite atlas; the quotient group is exact.
-/
noncomputable section
namespace LatinStability713
open Equiv

variable {U D : Type*} [Fintype U]

structure Atlas (U D : Type*) [Fintype U] where
  val : D → Perm U
  gap : ∀ x y, hd (val x) (val y) < 1/2 → hd (val x) (val y) ≤ 1/100
  cover : ∀ x y, ∃ z, hd (val z) (val x * val y) ≤ 1/100
  unit : ∃ x, val x = 1
  invert : ∀ x, ∃ y, val y = (val x)⁻¹

namespace Atlas
variable (A : Atlas U D)

def rel : Setoid D where
  r x y := hd (A.val x) (A.val y) < 1/2
  iseqv := {
    refl := fun x ↦ by simp
    symm := fun {x y} h ↦ (hd_comm (A.val x) (A.val y)) ▸ h
    trans := fun {x y z} h₁ h₂ ↦ by
      linarith only [A.gap x y h₁, A.gap y z h₂, hd_triangle (A.val x) (A.val y) (A.val z)] }

/-- Classes of atlas entries; multiple entries can denote the same permutation. -/
abbrev Class := Quotient A.rel

def project (d : D) : A.Class := Quotient.mk A.rel d

def perm (x : A.Class) : Perm U := A.val x.out

theorem project_close (d : D) : hd (A.perm (A.project d)) (A.val d) ≤ 1/100 :=
  A.gap _ _ (Quotient.exact (Quotient.out_eq (A.project d)))

theorem class_ext {x y : A.Class} (h : hd (A.perm x) (A.perm y) < 1/2) : x = y :=
  (Quotient.out_eq x).symm.trans ((Quotient.sound (s := A.rel) h).trans (Quotient.out_eq y))

private def prod (x y : A.Class) : A.Class := A.project (A.cover x.out y.out).choose
private def neutral : A.Class := A.project A.unit.choose
private def reverse (x : A.Class) : A.Class := A.project (A.invert x.out).choose

private theorem prod_close (x y : A.Class) :
    hd (A.perm (A.prod x y)) (A.perm x * A.perm y) ≤ 1/50 := by
  let d := (A.cover x.out y.out).choose
  have h : hd (A.val d) (A.perm x * A.perm y) ≤ 1/100 := (A.cover x.out y.out).choose_spec
  change hd (A.perm (A.project d)) _ ≤ _
  linarith only [h, A.project_close d, hd_triangle (A.perm (A.project d)) (A.val d) (A.perm x * A.perm y)]

private theorem neutral_close : hd (A.perm A.neutral) 1 ≤ 1/100 := by
  simpa only [neutral, A.unit.choose_spec] using A.project_close A.unit.choose

private theorem reverse_close (x : A.Class) : hd (A.perm (A.reverse x)) (A.perm x)⁻¹ ≤ 1/100 := by
  simpa only [reverse, (A.invert x.out).choose_spec, perm] using A.project_close (A.invert x.out).choose

instance : Group A.Class where
  mul := A.prod
  one := A.neutral
  inv := A.reverse
  mul_assoc x y z := by
    apply A.class_ext
    change hd (A.perm (A.prod (A.prod x y) z)) (A.perm (A.prod x (A.prod y z))) < _
    let p := A.perm x * A.perm y * A.perm z
    have h₁ : hd (A.perm (A.prod (A.prod x y) z)) p ≤ 2/50 := by
      apply (hd_triangle _ (A.perm (A.prod x y) * A.perm z) _).trans
      dsimp [p]; rw [hd_right]; linarith only [A.prod_close (A.prod x y) z, A.prod_close x y]
    have h₂ : hd (A.perm (A.prod x (A.prod y z))) p ≤ 2/50 := by
      apply (hd_triangle _ (A.perm x * A.perm (A.prod y z)) _).trans
      dsimp [p]; rw [mul_assoc, hd_left]; linarith only [A.prod_close x (A.prod y z), A.prod_close y z]
    linarith only [h₁, h₂,
      hd_triangle (A.perm (A.prod (A.prod x y) z)) p (A.perm (A.prod x (A.prod y z))),
      hd_comm p (A.perm (A.prod x (A.prod y z)))]
  one_mul x := by
    apply A.class_ext
    change hd (A.perm (A.prod A.neutral x)) (A.perm x) < _
    have h := hd_right (A.perm x) (A.perm A.neutral) 1
    rw [one_mul] at h
    linarith only [h, A.neutral_close, A.prod_close A.neutral x,
      hd_triangle (A.perm (A.prod A.neutral x)) (A.perm A.neutral * A.perm x) (A.perm x)]
  mul_one x := by
    apply A.class_ext
    change hd (A.perm (A.prod x A.neutral)) (A.perm x) < _
    have h := hd_left (A.perm x) (A.perm A.neutral) 1
    rw [mul_one] at h
    linarith only [h, A.neutral_close, A.prod_close x A.neutral,
      hd_triangle (A.perm (A.prod x A.neutral)) (A.perm x * A.perm A.neutral) (A.perm x)]
  inv_mul_cancel x := by
    apply A.class_ext
    change hd (A.perm (A.prod (A.reverse x) x)) (A.perm A.neutral) < _
    have h := hd_right (A.perm x) (A.perm (A.reverse x)) (A.perm x)⁻¹
    rw [inv_mul_cancel] at h
    linarith only [h, A.reverse_close x, A.prod_close (A.reverse x) x, A.neutral_close,
      hd_comm 1 (A.perm A.neutral),
      hd_three (A.perm (A.prod (A.reverse x) x)) (A.perm (A.reverse x) * A.perm x) 1 (A.perm A.neutral)]

theorem mul_close (x y : A.Class) : hd (A.perm (x*y)) (A.perm x * A.perm y) ≤ 1/50 :=
  A.prod_close x y

theorem one_close : hd (A.perm 1) 1 ≤ 1/100 := A.neutral_close

/-- A class very close to an approximate involution is an actual involution
(with the identity included). -/
theorem square_one_of_near {p : Perm U} {x : A.Class} (h : hd (A.perm x) p ≤ 1/50)
    (hs : hd (p*p) 1 ≤ 1/100) : x*x = 1 := by
  apply A.class_ext
  have h₂ := hd_mul (A.perm x) (A.perm x) p p
  have h₃ := hd_triangle (A.perm x * A.perm x) (p*p) 1
  linarith only [h, hs, h₂, h₃, A.mul_close x x, A.one_close, hd_comm 1 (A.perm 1),
    hd_three (A.perm (x*x)) (A.perm x * A.perm x) 1 (A.perm 1)]

end Atlas
end LatinStability713

#print axioms LatinStability713.Atlas.instGroupClass
#print axioms LatinStability713.Atlas.square_one_of_near
