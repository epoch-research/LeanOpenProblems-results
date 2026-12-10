import Submission.Proof66.Work66.Prefix
import Submission.Proof66.Work66.ArchiveCarry

/-! Base case of the digit recursion: a fixed tag in an unconstrained archive. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66.Radix
open Finset Erdos66.SlotGuard Erdos66.Period
open scoped Classical

def ov {m : ℕ} (t a : Fin m) : Bit := if t < a then 1 else 0

lemma mate_add_fin {m : ℕ} (t a : Fin m) :
    a.val + mate m t a = t.val + m*(ov t a).val := by
  rw [mate_add _ _ _ a.isLt]; unfold ov overflow
  by_cases h : t.val<a.val
  · simp [show t<a from h,h]
  · simp [show ¬t<a from h,h]

def arcPred {m : ℕ} (t : Fin m) (J j : ℕ) (d : Bit) (a : Fin m) := a.val%J=j ∧ ov t a = d

noncomputable def archiveEquiv {m : ℕ} (t : Fin m) (J j : ℕ) (d : Bit) :
    PairSol (fun a => a.val%J=j) (fun _ => True) t 0 d ≃ {a : Fin m // arcPred t J j d a} := by
  have e_sol (z : PairSol (fun a => a.val%J=j) (fun _ => True) t 0 d) :
      mate m t z.val.1=z.val.2.val ∧ ov t z.val.1 = d := by
    have h := z.property.2.2
    change z.val.1.val + z.val.2.val + 0 = t.val + m*d.val at h
    rw [Nat.add_zero] at h
    have ha : mate m t z.val.1=z.val.2.val := (mate_eq_iff t.isLt z.val.1.isLt z.val.2.isLt).mpr
      (by rw [h,Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.isLt])
    refine ⟨ha, Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt t.isLt) ?_)⟩
    apply Nat.add_left_cancel (n := t.val)
    rw [← mate_add_fin t z.val.1,ha,h]
  exact {
    toFun := fun z => ⟨z.val.1,z.property.1,(e_sol z).2⟩
    invFun := fun z => ⟨(z.val,⟨mate m t z.val,mate_lt t.isLt z.val.isLt⟩),z.property.1,trivial,
      by have e:=mate_add_fin t z.val; rw [z.property.2] at e; exact Nat.add_zero _ ▸ e⟩
    left_inv := fun z => Subtype.ext (Prod.ext rfl (Fin.ext (e_sol z).1))
    right_inv := fun _ => rfl }

lemma preCount_base (L : Layout) (b : ℕ) (J j : ℕ) (P Q : ℕ → ℕ → Prop) (t : ℕ) (d : Bit) :
    (preCount L b b (fun x => x%J=j) (fun _ => True) P Q t 0 d : ℝ) =
      archiveWeight (L.M b) J j (t%L.M b) (decide (d≠0)) := by
  let T := finmod (L.M b) (L.M_pos b) t
  have hmod (a : Fin (L.M b)) : a.val%L.M b = a.val := Nat.mod_eq_of_lt a.isLt
  have h1 : preCount L b b (fun x => x%J=j) (fun _ => True) P Q t 0 d =
      cnt (fun a => a.val%J=j) (fun _ => True) T 0 d := by
    apply cnt_cast rfl _ _ _ _ _ _ rfl <;> simp [prePred,hmod]
  have h2 : cnt (fun a => a.val%J=j) (fun _ => True) T 0 d = Fintype.card {a : Fin (L.M b) // arcPred T J j d a} := by
    unfold cnt; simp only [← Nat.card_eq_fintype_card]; exact Nat.card_congr (archiveEquiv ..)
  rw [h1,h2]
  classical
  rw [Fintype.card_subtype, archiveWeight]
  push_cast [Finset.card_filter]
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl; intro a _
  fin_cases d <;> simp only [arcPred,ov,overflow,T,finmod,Fin.lt_def, Fin.val_mk]
  all_goals split <;> simp_all

end E66.Radix

namespace E66.Radix
open Finset Erdos66.SlotGuard Erdos66.Period

noncomputable def arcLo {m : ℕ} (t : Fin m) (J : ℕ) (d : Bit) : ℝ :=
  max 0 ((archiveLen m t (decide (d≠0)):ℝ)/J-1)
noncomputable def arcHi {m : ℕ} (t : Fin m) (J : ℕ) (d : Bit) : ℝ := (archiveLen m t (decide (d≠0)):ℝ)/J+1

lemma preCount_base_bounds (L : Layout) (b J : ℕ) {j : ℕ} (hj : j<J) (P Q : ℕ → ℕ → Prop) (t : ℕ) (d : Bit) :
    arcLo (finmod _ (L.M_pos b) t) J d ≤ (preCount L b b (fun x=>x%J=j) (fun _ => True) P Q t 0 d:ℝ) ∧
    (preCount L b b (fun x=>x%J=j) (fun _ => True) P Q t 0 d:ℝ) ≤ arcHi (finmod _ (L.M_pos b) t) J d := by
  rw [preCount_base]; exact archiveWeight_bounds (Nat.mod_lt _ (L.M_pos b)) hj _

lemma arcLo_nonneg {m : ℕ} (t : Fin m) (J : ℕ) (c : Bit) : 0 ≤ arcLo t J c := le_max_left ..
lemma arcHi_nonneg {m : ℕ} (t : Fin m) (J : ℕ) (c : Bit) : 0 ≤ arcHi t J c := by unfold arcHi; positivity
lemma sum_arcLo {m : ℕ} (t : Fin m) (J : ℕ) : (m:ℝ)/J-2 ≤ ∑ c : Bit, arcLo t J c := by
  unfold arcLo; rw [Fin.sum_univ_two]
  have hpart := show (archiveLen m t false:ℝ) + (archiveLen m t true:ℝ) = m by
    exact_mod_cast (show archiveLen m t false + archiveLen m t true=m by simp [archiveLen])
  have h := add_le_add (le_max_right 0 ((archiveLen m t false:ℝ)/J-1)) (le_max_right 0 ((archiveLen m t true:ℝ)/J-1))
  change _ ≤ max 0 ((archiveLen m t false:ℝ)/J-1) + max 0 ((archiveLen m t true:ℝ)/J-1)
  apply le_trans _ h
  rw [← hpart]; ring_nf; exact le_rfl

lemma sum_arcHi {m : ℕ} (t : Fin m) (J : ℕ) : ∑ c : Bit, arcHi t J c = (m:ℝ)/J+2 := by
  unfold arcHi; rw [Fin.sum_univ_two]
  have hpart : (archiveLen m t false:ℝ) + (archiveLen m t true:ℝ) = m := by
    exact_mod_cast (show archiveLen m t false + archiveLen m t true=m by simp [archiveLen])
  change ((archiveLen m t false:ℝ)/J+1)+((archiveLen m t true:ℝ)/J+1) = _
  rw [← hpart]; ring

end E66.Radix
