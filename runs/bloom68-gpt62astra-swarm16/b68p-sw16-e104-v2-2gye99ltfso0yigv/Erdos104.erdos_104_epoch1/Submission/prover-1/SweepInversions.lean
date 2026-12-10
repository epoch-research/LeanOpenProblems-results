import Submission.SweepEdits
import Mathlib
set_option autoImplicit false
namespace Erdos104.RankSweep
open Finset
variable {α : Type*}
theorem Script.trans {u v w : List α} {s c t d : ℕ}
    (first : Script u v s c) (second : Script v w t d) : Script u w (s + t) (c + d) := by
  induction second with
  | nil => exact first
  | swap p q a b _ ih => exact .swap p q a b ih
  | ins p q a _ ih => exact .ins p q a ih
  | del p q a _ ih => exact .del p q a ih
theorem Script.cons {u v : List α} {s c : ℕ} (h : Script u v s c) (x : α) :
    Script (x :: u) (x :: v) s c := by
  induction h with
  | nil => exact .nil
  | swap p q a b _ ih => exact .swap (x :: p) q a b ih
  | ins p q a _ ih => exact .ins (x :: p) q a ih
  | del p q a _ ih => exact .del (x :: p) q a ih
theorem Script.symm {u v : List α} {s c : ℕ} (h : Script u v s c) : Script v u s c := by
  induction h with
  | nil => exact .nil
  | swap p q a b _ ih =>
    simpa only [Nat.zero_add, Nat.one_add] using (Script.swap p q b a .nil).trans ih
  | ins p q a _ ih =>
    simpa only [Nat.zero_add, Nat.one_add] using (Script.del p q a .nil).trans ih
  | del p q a _ ih =>
    simpa only [Nat.zero_add, Nat.one_add] using (Script.ins p q a .nil).trans ih
theorem Script.pullFront (p q : List α) (a : α) :
    Script (p ++ a :: q) (a :: (p ++ q)) p.length 0 := by
  induction p with
  | nil => exact .nil
  | cons b p ih => exact .swap [] (p ++ q) b a (ih.cons b)
variable [DecidableEq α]
def inversionPairs (u v : List α) : Finset (α × α) :=
  let shared := u.toFinset ∩ v.toFinset
  (shared ×ˢ shared).filter fun xy =>
    u.idxOf xy.1 < u.idxOf xy.2 ∧ v.idxOf xy.2 < v.idxOf xy.1
@[simp] theorem mem_inversionPairs {u v : List α} {x y : α} :
    (x, y) ∈ inversionPairs u v ↔
      x ∈ u ∧ x ∈ v ∧ y ∈ u ∧ y ∈ v ∧ u.idxOf x < u.idxOf y ∧ v.idxOf y < v.idxOf x := by
  simp [inversionPairs, and_assoc]
theorem Script.deleteToInter {u : List α} (hu : u.Nodup) (v : List α) :
    Script u (u ∩ v) 0 (u.toFinset \ v.toFinset).card := by
  induction u with
  | nil => simpa using (Script.nil : Script ([] : List α) [] 0 0)
  | cons a u ih =>
    have h := (ih hu.tail).cons a
    rw [List.toFinset_cons]
    by_cases ha : a ∈ v
    · rw [List.inter_cons_of_mem _ ha, Finset.insert_sdiff_of_mem _ (List.mem_toFinset.mpr ha)]
      exact h
    · rw [List.inter_cons_of_notMem _ ha, Finset.insert_sdiff_of_notMem _ (by simpa using ha),
        Finset.card_insert_of_notMem (by simp [hu.notMem])]
      exact .del [] (u ∩ v) a h
private def passed (u v : List α) (a : α) : Finset α :=
  (u.toFinset ∩ v.toFinset).filter fun x => a ∈ u ∧ u.idxOf x < u.idxOf a
private theorem inversionPairs_cons {a : α} {u v : List α} (ha : a ∉ v) :
    inversionPairs u (a :: v) = inversionPairs u v ∪ (passed u v a ×ˢ {a}) := by
  ext ⟨x, y⟩
  by_cases hax : a = x
  · subst x; simp [passed, ha]
  · by_cases hay : a = y
    · subst y; simp [passed, ha, Ne.symm hax, List.idxOf_cons_ne _ hax, and_assoc]
    · simp [Ne.symm hax, Ne.symm hay, hay, List.idxOf_cons_ne _ hax, List.idxOf_cons_ne _ hay]
private theorem card_inversionPairs_cons {a : α} {u v : List α} (ha : a ∉ v) :
    (inversionPairs u (a :: v)).card = (passed u v a).card + (inversionPairs u v).card := by
  have hd : Disjoint (inversionPairs u v) (passed u v a ×ˢ {a}) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨x, y⟩ hi hp
    have he : y = a := Finset.mem_singleton.mp (Finset.mem_product.mp hp).2
    exact ha (he ▸ (mem_inversionPairs.mp hi).2.2.2.1)
  rw [inversionPairs_cons ha, Finset.card_union_of_disjoint hd, Finset.card_product]
  simp [Nat.add_comm]
private theorem passed_split {p q : List α} {a : α} (hp : a ∉ p) (v : List α) :
    passed (p ++ a :: q) v a = (p ∩ v).toFinset := by
  ext x
  have hpre := (List.prefix_append p (a :: q)).mem_iff_idxOf_lt_length x
  have hi : (p ++ a :: q).idxOf a = p.length := by
    rw [List.idxOf_append_of_notMem hp, List.idxOf_cons_self, Nat.add_zero]
  simp only [passed, Finset.mem_filter, Finset.mem_inter, List.mem_toFinset, List.mem_inter_iff,
    hi, ← hpre]
  constructor
  · rintro ⟨⟨_, hxv⟩, _, hxp⟩; exact ⟨hxp, hxv⟩
  · rintro ⟨hxp, hxv⟩; exact ⟨⟨List.mem_append_left _ hxp, hxv⟩, by simp, hxp⟩
private theorem append_inter (p q v : List α) :
    (p ++ q) ∩ v = (p ∩ v) ++ (q ∩ v) := by simp only [List.inter_def, List.filter_append]
private theorem inter_cons_right {u : List α} (v : List α) {a : α} (h : a ∉ u) :
    u ∩ (a :: v) = u ∩ v := by
  simp only [List.inter_def]
  apply List.filter_congr
  intro x hx
  have hxa : x ≠ a := fun he => h (he ▸ hx)
  simp [hxa]
theorem Script.permuteShared {u v : List α} (hu : u.Nodup) (hv : v.Nodup) :
    Script (u ∩ v) (v ∩ u) (inversionPairs u v).card 0 := by
  induction v with
  | nil => simpa [inversionPairs] using (Script.nil : Script ([] : List α) [] 0 0)
  | cons a v ih =>
    have tailPath := ih hv.tail
    rw [card_inversionPairs_cons hv.notMem]
    by_cases ha : a ∈ u
    · obtain ⟨p, q, rfl⟩ := List.append_of_mem ha
      have hpa : a ∉ p := fun h => (List.nodup_middle.mp hu).notMem (List.mem_append_left _ h)
      have hqa : a ∉ q := hu.of_append_right.notMem
      have hp : (p ∩ v).Nodup := hu.of_append_left.filter _
      rw [passed_split hpa, List.toFinset_card_of_nodup hp, List.inter_cons_of_mem _ ha,
        append_inter, List.inter_cons_of_mem _ List.mem_cons_self, inter_cons_right v hpa,
        inter_cons_right v hqa]
      rw [append_inter, List.inter_cons_of_notMem _ hv.notMem] at tailPath
      exact (Script.pullFront (p ∩ v) (q ∩ v) a).trans (tailPath.cons a)
    · simpa [inter_cons_right v ha, List.inter_cons_of_notMem _ ha, passed, ha] using tailPath
theorem Script.of_nodup {u v : List α} (hu : u.Nodup) (hv : v.Nodup) :
    Script u v (inversionPairs u v).card
      ((u.toFinset \ v.toFinset).card + (v.toFinset \ u.toFinset).card) := by
  simpa only [Nat.zero_add, Nat.add_zero] using
    ((Script.deleteToInter hu v).trans (Script.permuteShared hu hv)).trans
      (Script.deleteToInter hv u).symm
end Erdos104.RankSweep
