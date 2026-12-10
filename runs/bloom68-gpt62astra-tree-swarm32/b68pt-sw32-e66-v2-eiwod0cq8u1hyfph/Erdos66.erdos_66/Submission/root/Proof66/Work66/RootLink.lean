import Submission.Proof66.Work66.Local
import Submission.Proof66.Work66.SlotBlock

/-! Local modular root counts of digit masks after subtracting each incoming carry. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
namespace E66.Slot

open Erdos66.SlotGuard Finset
open scoped Classical

/-- The ordinary integer target of a digit congruence with the carry removed. -/
def shiftTarget {p : ℕ} (T : Fin p) (c : Bit) : Fin p :=
  ⟨shift p c.val T.val, Nat.mod_lt _ (by have := T.isLt; omega)⟩

@[simp] theorem val_shiftTarget {p : ℕ} (T : Fin p) (c : Bit) :
    (shiftTarget T c).val = shift p c.val T.val := rfl

theorem matchDigit_iff_shift {p} (a b T : Fin p) (c : Bit) :
    matchDigit a b T c ↔ (a.val+b.val)%p=(shiftTarget T c).val := by
  have hc : c.val ≤ T.val+p := by have := c.isLt; have := T.isLt; omega
  change _ % p = T.val ↔ _ % p = (T.val+p-c.val)%p
  calc
    _ ↔ a.val+b.val+c.val ≡ T.val+p-c.val+c.val [MOD p] := by
      simp [Nat.ModEq,Nat.sub_add_cancel hc,Nat.mod_eq_of_lt T.isLt]
    _ ↔ _ := Nat.ModEq.add_iff_right Nat.ModEq.rfl

theorem matchDigit_iff_fin {p : ℕ} (a b T : Fin p) (c : Bit) :
    matchDigit a b T c ↔ a+b=shiftTarget T c := by
  rw [matchDigit_iff_shift,Fin.ext_iff,Fin.val_add]

private theorem fin_match_split {p : ℕ} [NeZero p] (a T : Fin p) (c : Bit) :
    matchDigit a (shiftTarget T c-a) T c :=
  (matchDigit_iff_fin ..).2 (by abel)

private theorem fin_match_split' {p : ℕ} [NeZero p] (b T : Fin p) (c : Bit) :
    matchDigit (shiftTarget T c-b) b T c :=
  (matchDigit_iff_fin ..).2 (sub_add_cancel _ _)

/-- Fully active masks: keep both first digits, since both second digits
are determined by the graphs; `l.roots` is the matching physical finite set. -/
def activeRootEquiv (l : Slot) (u w : ℕ) (X Y : Fin l.p) (c v : Bit) :
    Root (l.dataPred True u) (l.dataPred True w) X Y c v ≃
      ↥(l.roots u w (shiftTarget X c).val (shiftTarget Y v).val) where
  toFun r := ⟨(r.val.1.1.val,r.val.1.2.val), by
    rw [roots,mem_filter,mem_product,mem_range,mem_range]
    refine ⟨⟨r.val.1.1.isLt,r.val.1.2.isLt⟩,(matchDigit_iff_shift ..).1 r.property.2.2.1,?_⟩
    simpa only [Prod.fst,Prod.snd,←r.property.1 trivial,←r.property.2.1 trivial] using
      (matchDigit_iff_shift ..).1 r.property.2.2.2⟩
  invFun q := by
    have hq : q.val ∈ l.roots u w (shiftTarget X c).val (shiftTarget Y v).val := q.property
    simp only [roots,mem_filter,mem_product,mem_range] at hq
    exact ⟨((⟨q.val.1,hq.1.1⟩,⟨q.val.2,hq.1.2⟩),
      (⟨l.val u q.val.1,l.hval ..⟩,⟨l.val w q.val.2,l.hval ..⟩)),
      fun _ => rfl,fun _ => rfl,(matchDigit_iff_shift ..).2 hq.2.1,(matchDigit_iff_shift ..).2 hq.2.2⟩
  left_inv r := by
    apply Subtype.ext; apply Prod.ext
    · rfl
    · apply Prod.ext <;> apply Fin.ext
      · exact (r.property.1 trivial).symm
      · exact (r.property.2.1 trivial).symm
  right_inv _ := rfl

@[simp] theorem active_root_card (l : Slot) (u w : ℕ) (X Y : Fin l.p) (c v : Bit) :
    Fintype.card (Root (l.dataPred True u) (l.dataPred True w) X Y c v) =
      (l.roots u w (shiftTarget X c).val (shiftTarget Y v).val).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (activeRootEquiv l u w X Y c v)

/-- If only the first graph is active, the first digit of the first point determines all four. -/
def leftRootEquiv (l : Slot) (u w : ℕ) (X Y : Fin l.p) (c v : Bit) :
    Root (l.dataPred True u) (l.dataPred False w) X Y c v ≃ Fin l.p := by
  letI : NeZero l.p := ⟨by have := l.hp; omega⟩
  let f : Fin l.p → Fin l.p := fun x => ⟨l.val u x.val,l.hval ..⟩
  exact {
    toFun := fun r => r.val.1.1,
    invFun := fun x => ⟨((x,shiftTarget X c-x),(f x,shiftTarget Y v-f x)),
      fun _ => rfl,IsEmpty.elim inferInstance,(fin_match_split ..),(fin_match_split ..)⟩,
    left_inv := by
      intro r
      have hx := (matchDigit_iff_fin ..).1 r.property.2.2.1
      have hy := (matchDigit_iff_fin ..).1 r.property.2.2.2
      have hf : f r.val.1.1=r.val.2.1 := Fin.ext (r.property.1 trivial).symm
      apply Subtype.ext; apply Prod.ext <;> apply Prod.ext
      · rfl
      · exact sub_eq_of_eq_add (by simpa [add_comm] using hx.symm)
      · exact hf
      · change shiftTarget Y v-f r.val.1.1=_
        rw [hf]; exact sub_eq_of_eq_add (by simpa [add_comm] using hy.symm),
    right_inv := fun _ => rfl }

def rightRootEquiv (l : Slot) (u w : ℕ) (X Y : Fin l.p) (c v : Bit) :
    Root (l.dataPred False u) (l.dataPred True w) X Y c v ≃ Fin l.p := by
  letI : NeZero l.p := ⟨by have := l.hp; omega⟩
  let f : Fin l.p → Fin l.p := fun x => ⟨l.val w x.val,l.hval ..⟩
  exact {
    toFun := fun r => r.val.1.2,
    invFun := fun x => ⟨((shiftTarget X c-x,x),(shiftTarget Y v-f x,f x)),
      IsEmpty.elim inferInstance,fun _ => rfl,(fin_match_split' ..),(fin_match_split' ..)⟩,
    left_inv := by
      intro r
      have hx := (matchDigit_iff_fin ..).1 r.property.2.2.1
      have hy := (matchDigit_iff_fin ..).1 r.property.2.2.2
      have hf : f r.val.1.2=r.val.2.2 := Fin.ext (r.property.2.1 trivial).symm
      apply Subtype.ext; apply Prod.ext <;> apply Prod.ext
      · exact sub_eq_of_eq_add hx.symm
      · rfl
      · change shiftTarget Y v-f r.val.1.2=_
        rw [hf]; exact sub_eq_of_eq_add hy.symm
      · exact hf,
    right_inv := fun _ => rfl }

def freeRootEquiv (l : Slot) (u w : ℕ) (X Y : Fin l.p) (c v : Bit) :
    Root (l.dataPred False u) (l.dataPred False w) X Y c v ≃ Fin l.p × Fin l.p := by
  letI : NeZero l.p := ⟨by have := l.hp; omega⟩
  exact {
    toFun := fun r => (r.val.1.1,r.val.2.1),
    invFun := fun ⟨x,y⟩ => ⟨((x,shiftTarget X c-x),(y,shiftTarget Y v-y)),
      IsEmpty.elim inferInstance,IsEmpty.elim inferInstance,(fin_match_split ..),(fin_match_split ..)⟩,
    left_inv := by
      intro r
      have hx := (matchDigit_iff_fin ..).1 r.property.2.2.1
      have hy := (matchDigit_iff_fin ..).1 r.property.2.2.2
      apply Subtype.ext; apply Prod.ext <;> apply Prod.ext
      · rfl
      · exact sub_eq_of_eq_add (by simpa [add_comm] using hx.symm)
      · rfl
      · exact sub_eq_of_eq_add (by simpa [add_comm] using hy.symm),
    right_inv := fun _ => rfl }

@[simp] theorem left_root_card (l : Slot) (u w : ℕ) (X Y : Fin l.p) (c v : Bit) :
    Fintype.card (Root (l.dataPred True u) (l.dataPred False w) X Y c v) = l.p := by
  simpa using Fintype.card_congr (leftRootEquiv l u w X Y c v)

@[simp] theorem right_root_card (l : Slot) (u w : ℕ) (X Y : Fin l.p) (c v : Bit) :
    Fintype.card (Root (l.dataPred False u) (l.dataPred True w) X Y c v) = l.p := by
  simpa using Fintype.card_congr (rightRootEquiv l u w X Y c v)

@[simp] theorem free_root_card (l : Slot) (u w : ℕ) (X Y : Fin l.p) (c v : Bit) :
    Fintype.card (Root (l.dataPred False u) (l.dataPred False w) X Y c v) = l.p^2 := by
  simpa [pow_two] using Fintype.card_congr (freeRootEquiv l u w X Y c v)

/-- Uniform normalizer: a free side contributes its `p` redundant digit choices;
for two active sides only the true algebraic root-count remains. -/
theorem root_card_normalize (l : Slot) (A B : Prop) (u w : ℕ)
    (X Y : Fin l.p) (c v : Bit) :
    Fintype.card (Root (l.dataPred A u) (l.dataPred B w) X Y c v) =
      (if A then 1 else l.p) * (if B then 1 else l.p) *
        (if A ∧ B then (l.roots u w (shiftTarget X c).val (shiftTarget Y v).val).card else 1) := by
  by_cases ha : A <;> by_cases hb : B <;> simp [ha,hb,pow_two]

end E66.Slot
