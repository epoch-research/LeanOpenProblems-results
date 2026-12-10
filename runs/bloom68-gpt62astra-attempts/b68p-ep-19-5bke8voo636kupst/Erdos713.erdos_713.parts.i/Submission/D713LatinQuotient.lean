import Submission.D713LatinMetric

/-! Rounding a separated-at-scale family in permutation Hamming distance to an exact group.
`W` is a type of names: its map to permutations need not even be injective. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Latin
noncomputable section
open scoped Classical
variable {X W : Type*} [Fintype X] [Nonempty X] {t : ℝ}

structure Chunk (X W : Type*) [Fintype X] (t : ℝ) where
  val : W → Equiv.Perm X
  unit : W
  unit_val : val unit = 1
  flip : W → W
  flip_val : ∀ a, val (flip a) = (val a)⁻¹
  prod : W → W → W
  close_prod : ∀ a b, hd (val (prod a b)) (val a * val b) ≤ t
  gap : ∀ a b, hd (val a) (val b) < 1/2 → hd (val a) (val b) ≤ t
  small : 8*t < 1/2

namespace Chunk
variable (R : Chunk X W t)

include R in
theorem tol_nn : 0 ≤ t := by simpa using R.gap R.unit R.unit (by simp)

def rel : Setoid W where
  r a b := hd (R.val a) (R.val b) < 1/2
  iseqv := ⟨fun a ↦ by simp,
    fun {a b} h ↦ by rwa [hd_symm], fun {a b c} hab hbc ↦ by
      linarith only [R.gap _ _ hab,R.gap _ _ hbc,hd_tri (R.val a) (R.val b) (R.val c),R.small]⟩

def Q := Quotient R.rel

def cls (a : W) : R.Q := Quotient.mk R.rel a

def rep (a : R.Q) : W := Quotient.out (s := R.rel) a

def v (a : R.Q) : Equiv.Perm X := R.val (R.rep a)

theorem cls_rep (a : R.Q) : R.cls (R.rep a) = a := Quotient.out_eq _

theorem cls_eq {a b : W} : R.cls a = R.cls b ↔ hd (R.val a) (R.val b) < 1/2 :=
  Quotient.eq

theorem v_cls (u : W) : hd (R.v (R.cls u)) (R.val u) ≤ t := R.gap _ _ (R.cls_eq.mp (R.cls_rep _))

theorem eq_of_close {a b : R.Q} (h : hd (R.v a) (R.v b) < 1/2) : a = b := by
  simpa only [cls_rep] using R.cls_eq.mpr h

instance : One R.Q := ⟨R.cls R.unit⟩
instance : Inv R.Q := ⟨fun a ↦ R.cls (R.flip (R.rep a))⟩
instance : Mul R.Q := ⟨fun a b ↦ R.cls (R.prod (R.rep a) (R.rep b))⟩

theorem v_one : hd (R.v 1) 1 ≤ t := R.unit_val ▸ R.v_cls R.unit

theorem v_inv (a : R.Q) : hd (R.v a⁻¹) (R.v a)⁻¹ ≤ t := R.flip_val _ ▸ R.v_cls _

theorem v_mul (a b : R.Q) : hd (R.v (a*b)) (R.v a * R.v b) ≤ 2*t := by
  have := hd_tri (R.v (a*b)) (R.val (R.prod (R.rep a) (R.rep b))) (R.v a * R.v b)
  have h : hd (R.v (a*b)) (R.val (R.prod (R.rep a) (R.rep b))) ≤ t := R.v_cls _
  have h' : hd (R.val (R.prod (R.rep a) (R.rep b))) (R.v a * R.v b) ≤ t := R.close_prod ..
  linarith

/-- Products on both sides of either association are close to the same actual triple product. -/
instance : Group R.Q := Group.ofLeftAxioms (fun a b c ↦ by
  apply R.eq_of_close
  let z := R.v a * R.v b * R.v c
  have hl : hd (R.v (a*b*c)) z ≤ 4*t := calc
    _ ≤ hd (R.v (a*b*c)) (R.v (a*b)*R.v c) + hd (R.v (a*b)*R.v c) z := hd_tri ..
    _ ≤ _ := by dsimp [z]; rw [hd_right]; linarith only [R.v_mul (a*b) c,R.v_mul a b]
  have hr : hd (R.v (a*(b*c))) z ≤ 4*t := calc
    _ ≤ hd (R.v (a*(b*c))) (R.v a*R.v (b*c)) + hd (R.v a*R.v (b*c)) z := hd_tri ..
    _ ≤ _ := by dsimp [z]; rw [mul_assoc,hd_left]; linarith only [R.v_mul a (b*c), R.v_mul b c]
  rw [hd_symm] at hr
  linarith only [hl,hr,hd_tri (R.v (a*b*c)) z (R.v (a*(b*c))), R.small]) (fun a ↦ by
  apply R.eq_of_close
  have h : hd (R.v 1 * R.v a) (R.v a) ≤ t := by simpa using (hd_right (R.v 1) 1 (R.v a)).le.trans R.v_one
  linarith only [hd_tri (R.v (1*a)) (R.v 1 * R.v a) (R.v a),h,R.v_mul 1 a,R.small,R.tol_nn]) (fun a ↦ by
  apply R.eq_of_close
  have h : hd (R.v a⁻¹ * R.v a) 1 ≤ t := by simpa using (hd_right (R.v a⁻¹) (R.v a)⁻¹ (R.v a)).le.trans (R.v_inv a)
  linarith only [hd_tri (R.v (a⁻¹*a)) (R.v a⁻¹ * R.v a) 1, hd_tri (R.v (a⁻¹*a)) 1 (R.v 1),
    R.v_mul a⁻¹ a,h,hd_symm (R.v 1) 1,R.v_one,R.small,R.tol_nn])

instance [Finite W] : Fintype R.Q := Fintype.ofFinite (Quotient R.rel)

/-- A nearly self-inverse name gives an exactly self-inverse class. -/
theorem cls_inv_eq {u : W} (h : hd (R.val u)⁻¹ (R.val u) ≤ 1/4) : (R.cls u)⁻¹ = R.cls u := by
  apply R.eq_of_close
  let a := R.cls u
  have hc : hd (R.v a) (R.val u) ≤ t := R.v_cls u
  have hi : hd (R.v a)⁻¹ (R.val u)⁻¹ ≤ t := by simpa using hc
  change hd (R.v a⁻¹) (R.v a) < 1/2
  linarith only [hd_tri (R.v a⁻¹) (R.v a)⁻¹ (R.val u)⁻¹,
    hd_tri (R.v a⁻¹) (R.val u)⁻¹ (R.val u), hd_tri (R.v a⁻¹) (R.val u) (R.v a),
    R.v_inv a,hi,h,hc,hd_symm (R.val u) (R.v a),R.small,R.tol_nn]

end Chunk
end
end D713.Latin
