import Submission.E713.GroupMetric

/-! Exact group construction from the gapped metric and rounded products in a finite
set of ambient permutations. -/
open Finset
open scoped Classical
namespace E713.Latin.GroupRounding
noncomputable section
variable {X : Type*} [Fintype X] {η : ℝ}

/-- Data for rounding: inverse-closed representatives, rounded products, and a
large gap between the two possible scales of pairwise distance. -/
structure Frame (X : Type*) [Fintype X] (η : ℝ) where
  P : Finset (Equiv.Perm X)
  nonneg : 0 ≤ η
  tiny : η < 1/1000
  one_mem : 1 ∈ P
  inv_mem : ∀ p ∈ P, p⁻¹ ∈ P
  product : ∀ a b : P, ∃ c : P, dh (a.val*b.val) c.val ≤ 4*η
  gap : ∀ a b : P, dh a.val b.val ≤ 4*η ∨ 1-5*η ≤ dh a.val b.val

namespace Frame
variable (F : Frame X η)

theorem small {p q : F.P} (h : dh p.val q.val ≤ 16*η) : dh p.val q.val ≤ 4*η :=
  (F.gap p q).resolve_right (by linarith only [F.tiny, h])

def rel : Setoid F.P where
  r a b := dh a.val b.val ≤ 4*η
  iseqv := {
    refl := fun a => by simpa using (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) F.nonneg)
    symm := fun {a b} h => by rwa [dh_comm]
    trans := fun {a b c} h₁ h₂ => F.small (by linarith only [h₁,h₂, dh_triangle a.val b.val c.val, F.nonneg]) }

/-- The finite quotient of the representatives. -/
def K := Quotient F.rel

instance : Fintype F.K := Fintype.ofFinite (Quotient F.rel)

def cls : F.P → F.K := Quotient.mk F.rel

def rep : F.K → F.P := Quotient.out

@[simp] theorem cls_rep (u : F.K) : F.cls (F.rep u) = u := Quotient.out_eq u

theorem cls_eq {a b : F.P} : F.cls a = F.cls b ↔ dh a.val b.val ≤ 4*η :=
  ⟨@Quotient.exact _ F.rel a b, @Quotient.sound _ F.rel a b⟩

/-- Round a product of representatives, arbitrarily if there are ties. -/
def snap (a b : F.P) : F.P := (F.product a b).choose

theorem snap_spec (a b : F.P) : dh (F.snap a b).val (a.val*b.val) ≤ 4*η := by
  rw [dh_comm]
  exact (F.product a b).choose_spec

private theorem snap_dist (a b c d : F.P) :
    dh (F.snap a b).val (F.snap c d).val ≤ 8*η + dh (a.val*b.val) (c.val*d.val) := by
  have h₁ := dh_triangle (F.snap a b).val (a.val*b.val) (F.snap c d).val
  have h₂ := dh_triangle (a.val*b.val) (c.val*d.val) (F.snap c d).val
  rw [dh_comm (c.val*d.val)] at h₂
  linarith only [h₁,h₂,F.snap_spec a b,F.snap_spec c d]

instance : Mul F.K where
  mul := Quotient.map₂ (sa := F.rel) (sb := F.rel) (sc := F.rel) F.snap (by
    intro a c hac b d hbd
    change dh a.val c.val ≤ 4*η at hac
    change dh b.val d.val ≤ 4*η at hbd
    exact F.small (by linarith only [F.snap_dist a b c d, dh_mul_le a.val b.val c.val d.val,hac,hbd]))

instance : One F.K := ⟨F.cls ⟨1,F.one_mem⟩⟩

instance : Inv F.K where
  inv := Quotient.map (sa := F.rel) (sb := F.rel) (fun a => ⟨a.val⁻¹, F.inv_mem _ a.property⟩) (by
    intro a b hab
    change dh a.val⁻¹ b.val⁻¹ ≤ 4*η
    rwa [dh_inv_inv])

instance : Group F.K where
  mul_assoc x y z := by
    refine Quotient.inductionOn₃ x y z ?_
    intro a b c
    change F.cls (F.snap (F.snap a b) c) = F.cls (F.snap a (F.snap b c))
    apply F.cls_eq.mpr
    apply F.small
    have ht := dh_triangle ((F.snap a b).val*c.val) (a.val*b.val*c.val) (a.val*(F.snap b c).val)
    rw [dh_mul_right, mul_assoc, dh_mul_left, dh_comm (b.val*c.val)] at ht
    linarith only [ht, F.snap_dist (F.snap a b) c a (F.snap b c), F.snap_spec a b, F.snap_spec b c]
  one_mul x := by
    refine Quotient.inductionOn x ?_
    intro a
    change F.cls (F.snap ⟨1,F.one_mem⟩ a) = F.cls a
    exact F.cls_eq.mpr (by simpa using F.snap_spec ⟨1,F.one_mem⟩ a)
  mul_one x := by
    refine Quotient.inductionOn x ?_
    intro a
    change F.cls (F.snap a ⟨1,F.one_mem⟩) = F.cls a
    exact F.cls_eq.mpr (by simpa using F.snap_spec a ⟨1,F.one_mem⟩)
  inv_mul_cancel x := by
    refine Quotient.inductionOn x ?_
    intro a
    change F.cls (F.snap ⟨a.val⁻¹, F.inv_mem _ a.property⟩ a) = F.cls ⟨1,F.one_mem⟩
    exact F.cls_eq.mpr (by simpa using F.snap_spec ⟨a.val⁻¹, F.inv_mem _ a.property⟩ a)

/-- A near-involution gives an exact element of exponent dividing two. -/
theorem cls_sq {a : F.P} (h : dh (a.val^2) 1 ≤ η) : (F.cls a)^2 = 1 := by
  rw [pow_two]
  change F.cls (F.snap a a) = F.cls ⟨1,F.one_mem⟩
  apply F.cls_eq.mpr
  apply F.small
  change dh (F.snap a a).val 1 ≤ 16*η
  rw [pow_two] at h
  linarith only [dh_triangle (F.snap a a).val (a.val*a.val) 1, F.snap_spec a a,h,F.nonneg]

end Frame
end
end E713.Latin.GroupRounding
