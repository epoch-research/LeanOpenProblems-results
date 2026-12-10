import Submission.E713LatinMetric

/-! # Rounding a separated permutation chunk to a finite group

A Hamming gap upgrades small distance to an equivalence relation. The estimates
below are on actual representatives; in particular no exact closure in the
ambient symmetric group is assumed.
-/

namespace E713.Latin
open Equiv
noncomputable section

variable {X : Type*} [Fintype X]

/-- A permutation chunk with a uniform distance gap and approximately closed products. -/
structure Chunk (X : Type*) [Fintype X] where
  mem : Perm X → Prop
  one_mem : mem 1
  inv_mem : ∀ x, mem x → mem x⁻¹
  gap : ∀ {x y}, mem x → mem y → hd x y < 0.5 → hd x y ≤ 0.03
  nearMul : ∀ {x y}, mem x → mem y → ∃ z, mem z ∧ hd z (x * y) ≤ 0.03

namespace Chunk
variable (C : Chunk X)

def rel : Setoid {x // C.mem x} where
  r x y := hd x y ≤ 0.03
  iseqv := {
    refl := fun x ↦ by rw [hd_self]; norm_num
    symm := fun {x y} h ↦ by rwa [hd_symm]
    trans := fun {x y z} h k ↦ C.gap x.2 z.2 (by linarith [hd_tri (x : Perm X) y z]) }

/-- The rounded finite group. -/
def Q := Quotient C.rel

instance : Finite C.Q := by unfold Q; infer_instance
noncomputable instance : Fintype C.Q := Fintype.ofFinite _

def cl (t : {x // C.mem x}) : C.Q := Quotient.mk _ t

def rep (q : C.Q) : Perm X := (Quotient.out (s := C.rel) q).val

theorem rep_mem (q : C.Q) : C.mem (C.rep q) := (Quotient.out (s := C.rel) q).property

theorem rep_cl (t : {x // C.mem x}) : hd (C.rep (C.cl t)) t ≤ 0.03 :=
  Quotient.exact (s := C.rel) (Quotient.out_eq (C.cl t))

theorem eq_of_close {q r : C.Q} (h : hd (C.rep q) (C.rep r) < 0.5) : q = r :=
  (Quotient.out_eq (s := C.rel) q).symm.trans <| (Quotient.sound (s := C.rel)
    (C.gap (C.rep_mem q) (C.rep_mem r) h)).trans (Quotient.out_eq r)

private def approxProd (q r : C.Q) : {x // C.mem x} :=
  let h := C.nearMul (C.rep_mem q) (C.rep_mem r)
  ⟨h.choose, h.choose_spec.1⟩

instance : Mul C.Q := ⟨fun q r ↦ C.cl (C.approxProd q r)⟩
instance : One C.Q := ⟨C.cl ⟨1, C.one_mem⟩⟩
instance : Inv C.Q := ⟨fun q ↦ C.cl ⟨(C.rep q)⁻¹, C.inv_mem _ (C.rep_mem q)⟩⟩

theorem rep_mul (q r : C.Q) : hd (C.rep (q * r)) (C.rep q * C.rep r) ≤ 0.06 := by
  have h : hd (C.approxProd q r) (C.rep q * C.rep r) ≤ 0.03 :=
    (C.nearMul (C.rep_mem q) (C.rep_mem r)).choose_spec.2
  change hd (C.rep (C.cl _)) _ ≤ _
  linarith [hd_tri (C.rep (C.cl (C.approxProd q r))) (C.approxProd q r) (C.rep q * C.rep r),
    C.rep_cl (C.approxProd q r)]

theorem rep_one : hd (C.rep 1) 1 ≤ 0.03 := C.rep_cl ⟨1, C.one_mem⟩
theorem rep_inv (q : C.Q) : hd (C.rep q⁻¹) (C.rep q)⁻¹ ≤ 0.03 :=
  C.rep_cl ⟨_, C.inv_mem _ (C.rep_mem q)⟩

instance : Group C.Q := Group.ofLeftAxioms (by
    intro q r s
    apply C.eq_of_close
    let w := C.rep q * C.rep r * C.rep s
    have h : hd (C.rep ((q*r)*s)) w ≤ 0.12 := calc
      _ ≤ hd (C.rep ((q*r)*s)) (C.rep (q*r)*C.rep s) + hd (C.rep (q*r)*C.rep s) w := hd_tri ..
      _ ≤ _ := by dsimp [w]; rw [hd_right]; linarith [C.rep_mul (q*r) s, C.rep_mul q r]
    have k : hd (C.rep (q*(r*s))) w ≤ 0.12 := calc
      _ ≤ hd (C.rep (q*(r*s))) (C.rep q*C.rep (r*s)) + hd (C.rep q*C.rep (r*s)) w := hd_tri ..
      _ ≤ _ := by dsimp [w]; rw [mul_assoc, hd_left]; linarith [C.rep_mul q (r*s), C.rep_mul r s]
    linarith [hd_tri (C.rep ((q*r)*s)) w (C.rep (q*(r*s))), hd_symm w (C.rep (q*(r*s)))]) (by
    intro q
    apply C.eq_of_close
    have h := hd_right (C.rep 1) 1 (C.rep q)
    rw [one_mul] at h
    linarith [C.rep_mul 1 q, C.rep_one, hd_tri (C.rep (1*q)) (C.rep 1 * C.rep q) (C.rep q)]) (by
    intro q
    apply C.eq_of_close
    have h := hd_right (C.rep q⁻¹) (C.rep q)⁻¹ (C.rep q)
    rw [inv_mul_cancel] at h
    linarith [C.rep_mul q⁻¹ q, C.rep_inv q, C.rep_one, hd_symm 1 (C.rep 1),
      hd_four (C.rep (q⁻¹*q)) (C.rep q⁻¹ * C.rep q) 1 (C.rep 1)])

/-- A nearly self-inverse member of the chunk gives a genuine involution (or identity). -/
theorem cl_sq (t : {x // C.mem x}) (h : hd t.val t.val⁻¹ ≤ 0.01) : C.cl t ^ 2 = 1 := by
  let q := C.cl t
  have hq : hd (C.rep q) t.val ≤ 0.03 := C.rep_cl t
  have h2 : hd (t.val * t.val) 1 ≤ 0.01 := by simpa only [← pow_two, hd_sq] using h
  rw [pow_two]; apply C.eq_of_close
  have k := hd_mul (C.rep q) (C.rep q) t.val t.val
  change hd (C.rep (q*q)) (C.rep 1) < _
  linarith [C.rep_mul q q, C.rep_one, hd_symm 1 (C.rep 1),
    hd_four (C.rep (q*q)) (C.rep q * C.rep q) (t.val*t.val) 1,
    hd_tri (C.rep (q*q)) 1 (C.rep 1)]

end Chunk
end
end E713.Latin
