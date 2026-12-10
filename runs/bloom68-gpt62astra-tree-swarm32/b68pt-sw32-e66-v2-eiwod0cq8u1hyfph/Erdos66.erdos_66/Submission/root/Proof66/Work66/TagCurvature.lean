import FormalConjecturesUtil

/-! Compatible ordered pairs of cyclic tags of two possibly different dyadic widths. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
namespace E66.TagCurvature
open Finset
open scoped Classical BigOperators

/-- Reflection in the cyclically shifted antidiagonal. -/
def reflTag {b : ℕ} (n : ℕ) (j : Fin b) : Fin b :=
  ⟨(n+b-j.val)%b, Nat.mod_lt _ (by have := j.isLt; omega)⟩

theorem add_reflTag {b : ℕ} (n : ℕ) (j : Fin b) :
    j.val+(reflTag n j).val ≡ n [MOD b] := by
  change (j.val+(n+b-j.val)%b)%b = n%b
  rw [Nat.add_mod_mod, Nat.add_sub_of_le (by have := j.isLt; omega),Nat.add_mod_right]

@[simp] theorem reflTag_reflTag {b : ℕ} (n : ℕ) (j : Fin b) : reflTag n (reflTag n j)=j := by
  have h := (add_reflTag n (reflTag n j)).trans (add_reflTag n j).symm
  rw [Nat.add_comm j.val] at h
  exact Fin.ext ((h.add_left_cancel' _).eq_of_lt_of_lt (reflTag ..).isLt j.isLt)

/-- A fixed sum residue `n%a` modulo the coarser period determines exactly
one first tag per second tag. `reflTag n` permits the parameter to be given by
the *first raw archive digit* instead, as in the physical count. -/
def equivOfMem {a b : ℕ} (n : ℕ) (ha : 0<a) (hab : a ∣ b) (S : Finset (ℕ×ℕ))
    (hm : ∀ u v, (u,v)∈S ↔ u<a ∧ v<b ∧ (u+v)%a=n%a) : Fin b ≃ ↥S where
  toFun j := ⟨(j.val%a,(reflTag n j).val), (hm ..).2 ⟨Nat.mod_lt _ ha,(reflTag ..).isLt,by
    rw [Nat.mod_add_mod]; exact (add_reflTag n j).of_dvd hab⟩⟩
  invFun z := reflTag n ⟨z.val.2,((hm ..).1 z.property).2.1⟩
  left_inv j := reflTag_reflTag n j
  right_inv z := by
    obtain ⟨hu,hv,hz⟩ := (hm ..).1 z.property
    let v : Fin b := ⟨z.val.2,hv⟩
    apply Subtype.ext; apply Prod.ext
    · change (reflTag n v).val%a=z.val.1
      have h : z.val.2 + (reflTag n v).val ≡ z.val.1+z.val.2 [MOD a] :=
        ((add_reflTag n v).of_dvd hab).trans (Nat.ModEq.symm hz)
      rw [Nat.add_comm z.val.1] at h
      exact (show (reflTag n v).val%a=z.val.1%a from h.add_left_cancel' _).trans (Nat.mod_eq_of_lt hu)
    · exact congrArg Fin.val (reflTag_reflTag n v)

theorem sum_eq {M : Type*} [AddCommMonoid M] {a b : ℕ} (n : ℕ) (ha : 0<a) (hab : a ∣ b)
    (S : Finset (ℕ×ℕ)) (hm : ∀ u v, (u,v)∈S ↔ u<a ∧ v<b ∧ (u+v)%a=n%a)
    (f : ℕ×ℕ → M) : (∑ j : Fin b, f (j.val%a,(n+b-j.val)%b)) = ∑ z ∈ S, f z := by
  let e := equivOfMem n ha hab S hm
  calc
    _ = ∑ z : ↥S, f z.val := e.sum_comp (fun z => f z.val)
    _ = _ := S.sum_attach f

end E66.TagCurvature
