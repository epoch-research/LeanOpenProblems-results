import Submission.Rigidity713.RoundTools

/-! # A group of rounded permutation words

Representatives in an `Atlas` satisfy a Hamming gap, contain identity and inverses,
and approximate each two-fold product. The quotient at the small end of the gap is a group.
-/

open Fintype Finset
open scoped Classical

namespace Rigidity713.Rounding

structure Atlas (I V : Type*) [Fintype V] (e : ℕ) where
  eval : I → Equiv.Perm V
  gap : ∀ i j, Near (100*e) (eval i) (eval j) → Near (4*e) (eval i) (eval j)
  unit : I
  unit_spec : eval unit = 1
  invRep : ∀ i, ∃ j, eval j = (eval i)⁻¹
  mulRep : ∀ i j, ∃ k, Near (4*e) (eval k) (eval i * eval j)

namespace Atlas

variable {I V : Type*} [Fintype V] {e : ℕ} (A : Atlas I V e)

def setoid : Setoid I where
  r i j := Near (4*e) (A.eval i) (A.eval j)
  iseqv := {
    refl := fun i => Near.refl _ _
    symm := Near.symm
    trans := fun {i _ k} h j => A.gap i k ((h.trans j).weaken (by omega)) }

/-- The rounded group. Its elements are clusters of word representatives. -/
def H := Quotient A.setoid

noncomputable instance [Finite I] : Fintype A.H := Fintype.ofFinite (Quotient A.setoid)

def cls (i : I) : A.H := Quotient.mk A.setoid i

noncomputable def rep (a : A.H) : I := @Quotient.out I A.setoid a

theorem cls_rep (a : A.H) : A.cls (A.rep a) = a := Quotient.out_eq a

theorem cls_eq_of_near {i j : I} (h : Near (100*e) (A.eval i) (A.eval j)) :
    A.cls i = A.cls j := Quotient.sound (s := A.setoid) (A.gap i j h)

theorem near_of_cls_eq {i j : I} (h : A.cls i = A.cls j) : Near (4*e) (A.eval i) (A.eval j) :=
  Quotient.exact (s := A.setoid) h

noncomputable def perm (a : A.H) : Equiv.Perm V := A.eval (A.rep a)

theorem perm_cls (i : I) : Near (4*e) (A.perm (A.cls i)) (A.eval i) :=
  A.near_of_cls_eq (A.cls_rep _)

theorem eq_of_near {a b : A.H} (h : Near (100*e) (A.perm a) (A.perm b)) : a = b := by
  simpa only [cls_rep] using A.cls_eq_of_near (i := A.rep a) (j := A.rep b) h

private def oneH : A.H := A.cls A.unit

private noncomputable def invH (a : A.H) : A.H := A.cls (A.invRep (A.rep a)).choose

private noncomputable def mulH (a b : A.H) : A.H :=
  A.cls (A.mulRep (A.rep a) (A.rep b)).choose

private theorem oneH_near : Near (4*e) (A.perm A.oneH) 1 := by
  simpa only [oneH, A.unit_spec] using A.perm_cls A.unit

private theorem invH_near (a : A.H) : Near (4*e) (A.perm (A.invH a)) (A.perm a)⁻¹ := by
  simpa only [invH, perm, (A.invRep (A.rep a)).choose_spec] using
    A.perm_cls (A.invRep (A.rep a)).choose

private theorem mulH_near (a b : A.H) : Near (8*e) (A.perm (A.mulH a b)) (A.perm a * A.perm b) :=
  ((A.perm_cls _).trans (A.mulRep (A.rep a) (A.rep b)).choose_spec).weaken (by omega)

noncomputable instance : Group A.H where
  mul := A.mulH
  one := A.oneH
  inv := A.invH
  mul_assoc a b c := by
    have hl := (A.mulH_near (A.mulH a b) c).trans ((A.mulH_near a b).right (A.perm c))
    have hr := (A.mulH_near a (A.mulH b c)).trans ((A.mulH_near b c).left (A.perm a))
    rw [mul_assoc] at hl
    exact A.eq_of_near ((hl.trans hr.symm).weaken (by omega))
  one_mul a := by
    have h := (A.mulH_near A.oneH a).trans (A.oneH_near.right (A.perm a))
    rw [one_mul] at h
    exact A.eq_of_near (h.weaken (by omega))
  mul_one a := by
    have h := (A.mulH_near a A.oneH).trans (A.oneH_near.left (A.perm a))
    rw [mul_one] at h
    exact A.eq_of_near (h.weaken (by omega))
  inv_mul_cancel a := by
    have h := (A.mulH_near (A.invH a) a).trans ((A.invH_near a).right (A.perm a))
    rw [inv_mul_cancel] at h
    exact A.eq_of_near ((h.trans A.oneH_near.symm).weaken (by omega))

/-- An approximate square relation of an original representative is exact in the quotient. -/
theorem square_cls (i : I) (h : Near e ((A.eval i)^2) 1) : (A.cls i)^2 = 1 := by
  rw [pow_two] at h ⊢
  have h' := (A.mulH_near (A.cls i) (A.cls i)).trans ((A.perm_cls i).mul (A.perm_cls i))
  exact A.eq_of_near (((h'.trans h).trans A.oneH_near.symm).weaken (by omega))

end Atlas

/-- If fewer than a quarter of a finite group are exceptions to the involution law, its
order is a power of two. Four simultaneous translates suffice to prove centrality. -/
theorem power_of_many_involutions {G : Type*} [Group G] [Fintype G] (d : ℕ)
    (h : Often d (fun a : G => a⁻¹ = a)) (hs : 4*d < card G) : ∃ k : ℕ, card G = 2^k := by
  have comm {x y : G} (hx : x⁻¹ = x) (hy : y⁻¹ = y) (hxy : (x*y)⁻¹ = x*y) : x*y = y*x := by
    simpa only [mul_inv_rev, hx, hy] using hxy.symm
  have central {x : G} (hx : x⁻¹ = x) (z : G) : x*z = z*x := by
    -- Pick y so that both y and yz commute with x.
    have hL := h.comp (Equiv.mulLeft x)
    have hR := h.comp (Equiv.mulRight z)
    have hLR := hL.comp (Equiv.mulRight z)
    obtain ⟨y, ⟨hy, hxy⟩, hyz, hxyz⟩ := ((h.and hL).and (hR.and hLR)).exists_of_lt (by omega)
    have c₁ := comm hx hy hxy
    have c₂ := comm (y := y*z) hx hyz hxyz
    apply mul_left_cancel (a := y)
    calc y * (x*z) = (x*y)*z := by rw [c₁, mul_assoc]
         _ = (y*z)*x := (mul_assoc _ _ _).trans c₂
         _ = y*(z*x) := mul_assoc _ _ _
  have allInv (z : G) : z⁻¹ = z := by
    obtain ⟨y, hy, hyz⟩ := (h.and (h.comp (Equiv.mulRight z))).exists_of_lt (by omega)
    change (y*z)⁻¹ = y*z at hyz
    rw [mul_inv_rev, hy, central hy z] at hyz
    exact mul_right_cancel hyz
  have pg : IsPGroup 2 G := fun z => ⟨1, by simpa only [pow_one, pow_two] using
    (inv_eq_iff_mul_eq_one.mp (allInv z))⟩
  simpa only [Nat.card_eq_fintype_card] using (IsPGroup.iff_card.mp pg)

end Rigidity713.Rounding
