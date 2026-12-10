import Submission.Local3Base
import Submission.Local3Edges

/-! # Checked clauses of the local triple frame

The lists refer directly to edge labels; a tag describes how to *check* the
row, not a promise about what the row says. The checker never enumerates
families of edges or tests `Admissible` on an assignment.
-/

namespace Erdos1020.Local3
open Finset

/-- Local witnesses for clauses. A shift moves the old vertex `x` to `y`. -/
inductive Tag where
  | shift (x y : Fin 11)
  | up (x : Fin 11)
  | edgeArm (x y z : Fin 11)
  | block (j : Fin 3)
  | arm (j : Fin 3)
  | hole
  | noPartition
  deriving Repr, DecidableEq

abbrev Clause := List (Fin 220) × List (Fin 220)

/-- Check the shape, labels and local witnesses of a forbidden assignment. -/
def valid : Tag → List (Fin 220) → List (Fin 220) → Bool
  | .shift x y, [a], [b] => decide (
      x ∈ edge a ∧ y ∉ edge a ∧ y.val + 1 = x.val ∧ zone y = zone x ∧
      edge b = insert y ((edge a).erase x))
  | .up x, [a], [b] => decide (
      (edge a).card = 2 ∧ x ∉ edge a ∧ edge b = insert x (edge a))
  | .edgeArm x y z, [a], [b,c,d] => decide (
      (edge a).card = 3 ∧ Disjoint (edge a) hole ∧ x < y ∧ y < z ∧
      edge a = {x,y,z} ∧ edge b = insert x hole ∧
      edge c = insert y hole ∧ edge d = insert z hole)
  | .block j, [], [b] => decide (edge b = block j)
  | .arm j, [], [b] => decide (edge b = insert (arm j) hole)
  | .hole, [a], [] => decide (edge a = hole)
  | .noPartition, [a,b,c,d], [] => decide (
      (edge a).card = 2 ∧ (edge b).card = 3 ∧ (edge c).card = 3 ∧ (edge d).card = 3 ∧
      [edge a, edge b, edge c, edge d].Pairwise Disjoint)
  | _, _, _ => false

/-- The checker on one raw `(positive, negative)` row. -/
def RowOK (t : Tag) (pq : Clause) : Bool := valid t pq.1 pq.2

/-- Check in lockstep, rejecting length mismatches (including extra tags). -/
def rulesOKList : List Tag → List Clause → Bool
  | [], [] => true
  | t :: ts, pq :: pqs => RowOK t pq && rulesOKList ts pqs
  | _, _ => false

/-- Array interface for emitted certificates; rows need not be distinct. -/
def rulesOK (tags : Array Tag) (cls : Array Clause) : Bool := rulesOKList tags.toList cls.toList

private theorem in_left {L R : Finset Edge} (h : Admissible L R) {i : Fin 220}
    (hc : (edge i).card = 2) (hv : val L R i = 1) : edge i ∈ L := by
  apply (mem_union.mp (val_eq_one.mp hv)).resolve_right
  intro he
  have := h.triples _ he
  omega

private theorem in_right {L R : Finset Edge} (h : Admissible L R) {i : Fin 220}
    (hc : (edge i).card = 3) (hv : val L R i = 1) : edge i ∈ R := by
  apply (mem_union.mp (val_eq_one.mp hv)).resolve_left
  intro he
  have := h.pairs _ he
  omega

/-- A row accepted by `valid` forbids the indicated simultaneous values of `val`. -/
theorem valid_sound {L R : Finset Edge} (h : Admissible L R) {t : Tag} {pos neg : List (Fin 220)}
    (hc : valid t pos neg = true) :
    ¬ ((∀ i ∈ pos, val L R i = 1) ∧ (∀ i ∈ neg, val L R i = 0)) := by
  rintro ⟨hp, hn⟩
  unfold valid at hc
  split at hc
  next x y a b =>
    obtain ⟨hx, hy, hadj, hz, hb⟩ := of_decide_eq_true hc
    have hyx : y < x := Fin.lt_def.mpr (by omega)
    apply val_eq_zero.mp (hn b (by simp))
    rw [hb]
    rcases mem_union.mp (val_eq_one.mp (hp a (by simp))) with he | he
    · exact mem_union_left _ (h.pairShift _ he x hx y hy hyx hz)
    · exact mem_union_right _ (h.tripleShift _ he x hx y hy hyx hz)
  next x a b =>
    obtain ⟨hca, hx, hb⟩ := of_decide_eq_true hc
    apply val_eq_zero.mp (hn b (by simp))
    rw [hb]
    exact mem_union_right _ (h.upper _ (in_left h hca (hp a (by simp))) x hx)
  next x y z a b c d =>
    obtain ⟨hca, hd, _, _, ha, hb, hc', hd'⟩ := of_decide_eq_true hc
    obtain ⟨w, hw, hwR⟩ := h.edgeArm _ (in_right h hca (hp a (by simp))) hd
    simp only [ha, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact val_eq_zero.mp (hn b (by simp)) (mem_union_right _ (hb.symm ▸ hwR))
    · exact val_eq_zero.mp (hn c (by simp)) (mem_union_right _ (hc'.symm ▸ hwR))
    · exact val_eq_zero.mp (hn d (by simp)) (mem_union_right _ (hd'.symm ▸ hwR))
  next j b =>
    apply val_eq_zero.mp (hn b (by simp))
    rw [of_decide_eq_true hc]
    exact mem_union_right _ (h.hasBlock j)
  next j b =>
    apply val_eq_zero.mp (hn b (by simp))
    rw [of_decide_eq_true hc]
    exact mem_union_right _ (h.hasArm j)
  next a =>
    have ha := of_decide_eq_true hc
    have hca : (edge a).card = 2 := ha ▸ (by decide : hole.card = 2)
    exact h.noHole (ha ▸ in_left h hca (hp a (by simp)))
  next a b c d =>
    obtain ⟨ha, hb, hc', hd, hpw⟩ := of_decide_eq_true hc
    exact h.noPartition _ (in_left h ha (hp a (by simp)))
      _ (in_right h hb (hp b (by simp))) _ (in_right h hc' (hp c (by simp)))
      _ (in_right h hd (hp d (by simp))) hpw
  next => contradiction

/-- Membership formulation compatible with repeated rows or tags. -/
theorem rulesList_sound {L R : Finset Edge} (h : Admissible L R) {ts : List Tag} {cs : List Clause}
    (hc : rulesOKList ts cs = true) :
    ∀ pq ∈ cs, ¬ ((∀ i ∈ pq.1, val L R i = 1) ∧ (∀ i ∈ pq.2, val L R i = 0)) := by
  induction ts generalizing cs with
  | nil => cases cs <;> simp_all [rulesOKList]
  | cons t ts ih =>
    cases cs with
    | nil => simp
    | cons pq cs =>
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hc
      simpa only [List.forall_mem_cons] using And.intro (valid_sound h h₁) (ih h₂)

/-- Discharge all semantic clause hypotheses from a single checked array. -/
theorem rules_sound {L R : Finset Edge} (h : Admissible L R) {tags : Array Tag} {cls : Array Clause}
    (hc : rulesOK tags cls = true) :
    ∀ pq ∈ cls, ¬ ((∀ i ∈ pq.1, val L R i = 1) ∧ (∀ i ∈ pq.2, val L R i = 0)) :=
  fun pq hpq => rulesList_sound h hc pq (by simpa using hpq)

end Erdos1020.Local3
