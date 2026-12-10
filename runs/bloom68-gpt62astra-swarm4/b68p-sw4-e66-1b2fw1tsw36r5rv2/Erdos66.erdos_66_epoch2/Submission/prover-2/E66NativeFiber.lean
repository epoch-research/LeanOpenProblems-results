import Submission.E66CohortUse
import Submission.E66Slot

/-! Cardinality of the two-coordinate native source fiber, after forcing the two
partner digits. The one-sided tests are graphs (also in the reflected orientation). -/
set_option autoImplicit false
noncomputable section
namespace E66NativeMean
open Finset
open scoped Classical

lemma cast_reflect {p : ℕ} (hp : 0 < p) (T x : ℕ) :
    (E66Slot.reflectDigit p T x : ZMod p) = (T : ZMod p) - x := by
  apply eq_sub_iff_add_eq.mpr
  rw [← Nat.cast_add]; exact (ZMod.natCast_eq_natCast_iff ..).2 (E66Slot.reflectDigit_add hp ..)

lemma cast_target {p : ℕ} (hp : 0 < p) (h T : ℕ) (b : Bool) (x : ℕ) :
    (E66Slot.digitTarget h p T b x : ZMod p) = ((T/h : ℕ) : ZMod p) - b.toNat - x := by
  rw [E66Slot.digitTarget,cast_reflect hp,Nat.cast_add]; abel

/-- First-coordinate counting: zero, one or two graph tests, with the second
written in reflected coordinates. In particular the neither case has p² rows. -/
theorem graph_card {p : ℕ} [Fact p.Prime] (A B X Y : ZMod p) (hA : A ≠ 0) (hB : B ≠ 0)
    (L R : Prop) [Decidable L] [Decidable R] :
    (univ.filter fun v : Fin p × Fin p =>
      (L → A * (v.2.val : ZMod p) = (v.1.val : ZMod p)^2) ∧
      (R → B * (Y - v.2.val) = (X - v.1.val)^2)).card =
      if L ∧ R then (E66Parabola.fiber A B X Y).card else (if L then 1 else p)*(if R then 1 else p) := by
  classical
  let l (x : ZMod p) := x^2/A
  let r (x : ZMod p) := Y - (X-x)^2/B
  have ha (x y : ZMod p) : A*y=x^2 ↔ y=l x := by rw [eq_div_iff hA]; simp [mul_comm]
  have hb (x y : ZMod p) : B*(Y-y)=(X-x)^2 ↔ y=r x := by
    calc
      _ ↔ Y-y = (X-x)^2/B := by rw [eq_div_iff hB,mul_comm]
      _ ↔ _ := by unfold r; constructor <;> intro h <;> linear_combination -h
  simp_rw [ha,hb]
  have count (f : ZMod p → ZMod p) (U : Finset (ZMod p)) :
      (univ.filter fun v : Fin p × Fin p => (v.1.val : ZMod p) ∈ U ∧ (v.2.val : ZMod p) = f v.1.val).card = U.card := by
    refine card_bij' (fun v _ => (v.1.val : ZMod p)) (fun x _ => (⟨x.val,x.val_lt⟩,⟨(f x).val,(f x).val_lt⟩)) ?_ ?_ ?_ ?_
    · intro v hv; exact (mem_filter.mp hv).2.1
    · intro x hx; simp [hx]
    · rintro ⟨x,y⟩ hv; apply Prod.ext <;> apply Fin.ext
      · exact ZMod.val_natCast_of_lt x.isLt
      · exact (congrArg ZMod.val (mem_filter.mp hv).2.2.symm).trans (ZMod.val_natCast_of_lt y.isLt)
    · intro _ _; exact ZMod.natCast_zmod_val _
  by_cases hL : L <;> by_cases hR : R
  · simp only [hL,hR,true_and,if_true,forall_const]
    rw [← count l (E66Parabola.fiber A B X Y)]; congr 1; apply filter_congr; intro v _
    rw [E66Parabola.mem_fiber]
    simp only [l,r,eq_sub_iff_add_eq]; constructor
    · rintro ⟨h,h₂⟩; exact ⟨h ▸ h₂,h⟩
    · rintro ⟨h₂,h⟩; exact ⟨h,h.symm ▸ h₂⟩
  · simpa [hL,hR] using count l univ
  · simpa [hL,hR] using count r univ
  · simp [hL,hR]

lemma graph_swap {p : ℕ} [Fact p.Prime] (A B X Y : ZMod p) :
    (E66Parabola.fiber A B X Y).card = (E66Parabola.fiber B A X Y).card := by
  apply card_bij' (fun x _ => X-x) (fun x _ => X-x) <;> intros <;> simp_all [add_comm]
end E66NativeMean
