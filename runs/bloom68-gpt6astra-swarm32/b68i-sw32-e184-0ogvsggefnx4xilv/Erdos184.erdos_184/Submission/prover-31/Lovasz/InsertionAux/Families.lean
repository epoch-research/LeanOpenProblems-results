import Submission.Lovasz.InsertionAux.Forms
import Submission.Lovasz.InsertionAux.Orientation

/-! Reorienting all branches of an indexed path family. -/

open SimpleGraph
open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.tacticCheckInstances true

namespace Lovasz.InsertionAux

variable {V : Type*} [DecidableEq V]

lemma star_injective (u : V) : Function.Injective (fun x => s(u, x)) := by
  intro x y h
  rcases Sym2.eq_iff.mp h with h | h
  · exact h.2
  · exact h.2.trans h.1

namespace FormFamily

variable {u : V} {k : ℕ} (F : Fin k → PathForm u)

@[implicit_reducible] def pieces : Fin k → PathPiece V := fun i => (F i).piece

/-- The nonempty root-branches, indexed by a path and one of its two sides. -/
abbrev Slot := {s : Fin k × Bool // ((F s.1).branch s.2).active}

@[implicit_reducible] def oldAttach (b : Slot F) : V := ((F b.1.1).branch b.1.2).attach
@[implicit_reducible] def far (b : Slot F) : V := ((F b.1.1).branch b.1.2).tip

@[implicit_reducible] def flag (o : Slot F → Bool) (i : Fin k) (s : Bool) : Bool :=
  if h : ((F i).branch s).active then o ⟨(i, s), h⟩ else false

@[implicit_reducible] def oriented (o : Slot F → Bool) : Fin k → PathPiece V :=
  fun i => ((F i).orient (flag F o i)).piece

@[implicit_reducible] def newAttach (o : Slot F → Bool) : Slot F → V :=
  attachment (oldAttach F) (far F) o

lemma flag_slot (o : Slot F → Bool) (b : Slot F) : flag F o b.1.1 b.1.2 = o b := by
  simp [flag, b.2]

lemma attach_flag (o : Slot F → Bool) (b : Slot F) :
    (((F b.1.1).branch b.1.2).orient (flag F o b.1.1 b.1.2)).attach = newAttach F o b := by
  rw [Branch.attach_orient, flag_slot]
  rfl

lemma root_ne_oldAttach (b : Slot F) : u ≠ oldAttach F b :=
  Branch.root_ne_attach _ b.2

lemma root_ne_far (b : Slot F) : u ≠ far F b :=
  Branch.root_ne_tip _ b.2

lemma old_star_mem (b : Slot F) : s(u, oldAttach F b) ∈ (pieces F b.1.1).edgeFinset :=
  (F b.1.1).star_mem b.1.2 b.2

lemma oldAttach_injective {S : Finset (Sym2 V)} (hP : Covers (pieces F) S) :
    Function.Injective (oldAttach F) := by
  rintro ⟨⟨i, s⟩, hs⟩ ⟨⟨j, t⟩, ht⟩ h
  change ((F i).branch s).attach = ((F j).branch t).attach at h
  have hij : i = j := by
    by_contra hij
    apply Finset.disjoint_left.mp (hP.2 i j hij) ((F i).star_mem s hs)
    rw [h]
    exact (F j).star_mem t ht
  subst j
  have hst : s = t := (F i).attach_injective hs ht h
  subst t
  rfl

lemma mem_covered {S : Finset (Sym2 V)} (hP : Covers (pieces F) S) (e : Sym2 V) :
    e ∈ S ↔ (u ∉ e ∧ e ∈ S) ∨ ∃ b : Slot F, e = s(u, oldAttach F b) := by
  constructor
  · intro he
    obtain ⟨i, hi⟩ := (hP.1 e).mp he
    rcases ((F i).mem_edges e).mp hi with ⟨hu, _⟩ | ⟨s, hs, hse⟩
    · exact Or.inl ⟨hu, he⟩
    · exact Or.inr ⟨⟨(i, s), hs⟩, hse⟩
  · rintro (⟨_, he⟩ | ⟨b, rfl⟩)
    · exact he
    · exact (hP.1 _).2 ⟨b.1.1, old_star_mem F b⟩

lemma mem_oriented (o : Slot F → Bool) (i : Fin k) (e : Sym2 V) :
    e ∈ (oriented F o i).edgeFinset ↔
      (u ∉ e ∧ e ∈ (pieces F i).edgeFinset) ∨
        ∃ b : Slot F, b.1.1 = i ∧ e = s(u, newAttach F o b) := by
  rw [oriented, PathForm.mem_orient_edges]
  apply or_congr_right
  constructor
  · rintro ⟨s, hs, he⟩
    refine ⟨⟨(i, s), hs⟩, rfl, ?_⟩
    exact he.trans (congrArg (fun x => s(u, x)) (attach_flag F o ⟨(i, s), hs⟩))
  · rintro ⟨⟨⟨j, s⟩, hs⟩, hji, he⟩
    dsimp at hji
    subst j
    refine ⟨s, hs, ?_⟩
    exact he.trans (congrArg (fun x => s(u, x)) (attach_flag F o ⟨(i, s), hs⟩).symm)

/-- The original edges not incident to the root, together with all selected
root-attachments. -/
def rotatedSet (o : Slot F → Bool) (S : Finset (Sym2 V)) : Finset (Sym2 V) :=
  S.filter (fun e => u ∉ e) ∪ Finset.univ.image (fun b => s(u, newAttach F o b))

lemma covers_oriented {S : Finset (Sym2 V)} (hP : Covers (pieces F) S)
    (o : Slot F → Bool) (ho : Function.Injective (newAttach F o)) :
    Covers (oriented F o) (rotatedSet F o S) := by
  constructor
  · intro e
    simp only [rotatedSet, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨he, hu⟩ | ⟨b, hb⟩)
      · obtain ⟨i, hi⟩ := (hP.1 e).mp he
        exact ⟨i, (mem_oriented F o i e).2 (Or.inl ⟨hu, hi⟩)⟩
      · exact ⟨b.1.1, (mem_oriented F o _ e).2 (Or.inr ⟨b, rfl, hb.symm⟩)⟩
    · rintro ⟨i, hi⟩
      rcases (mem_oriented F o i e).1 hi with ⟨hu, he⟩ | ⟨b, _, hb⟩
      · exact Or.inl ⟨(hP.1 e).2 ⟨i, he⟩, hu⟩
      · exact Or.inr ⟨b, hb.symm⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro e hei hej
    rcases (mem_oriented F o i e).1 hei with ⟨hui, hei⟩ | ⟨b, hbi, hbe⟩
    · rcases (mem_oriented F o j e).1 hej with ⟨_, hej⟩ | ⟨c, _, rfl⟩
      · exact Finset.disjoint_left.mp (hP.2 i j hij) hei hej
      · exact hui (by simp)
    · rcases (mem_oriented F o j e).1 hej with ⟨huj, _⟩ | ⟨c, hcj, hce⟩
      · exact huj (hbe ▸ (by simp : u ∈ s(u, newAttach F o b)))
      · have hbc := ho (star_injective u (hbe.symm.trans hce))
        have hind : b.1.1 = c.1.1 := congrArg (fun d : Slot F => d.1.1) hbc
        exact hij (hbi.symm.trans (hind.trans hcj))

variable [Fintype V]

lemma missing_fresh {S : Finset (Sym2 V)} {o : Slot F → Bool} {v w : V}
    (h : Missing (oldAttach F) (far F) v o w) :
    s(u, w) ∉ rotatedSet F o S := by
  intro he
  rcases Finset.mem_union.mp he with he | he
  · exact (Finset.mem_filter.mp he).2 (by simp)
  · obtain ⟨b, _, hb⟩ := Finset.mem_image.mp he
    exact h.2.1 (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, star_injective u hb⟩)

lemma insert_rotatedSet {S : Finset (Sym2 V)} (hP : Covers (pieces F) S)
    {o : Slot F → Bool} {v w : V} (h : Missing (oldAttach F) (far F) v o w) :
    insert s(u, w) (rotatedSet F o S) = insert s(u, v) S := by
  have hS : S = S.filter (fun e => u ∉ e) ∪
      Finset.univ.image (fun b : Slot F => s(u, oldAttach F b)) := by
    ext e
    rw [mem_covered F hP e]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hu, he⟩ | ⟨b, hb⟩)
      · exact Or.inl ⟨he, hu⟩
      · exact Or.inr ⟨b, hb.symm⟩
    · rintro (⟨he, hu⟩ | ⟨b, hb⟩)
      · exact Or.inl ⟨hu, he⟩
      · exact Or.inr ⟨b, hb.symm⟩
  have hstars := congrArg (Finset.image (fun x => s(u, x))) h.2.2
  simp only [Finset.image_insert, Finset.image_image] at hstars
  change insert s(u, w) (Finset.univ.image (fun b : Slot F => s(u, newAttach F o b))) =
    insert s(u, v) (Finset.univ.image (fun b : Slot F => s(u, oldAttach F b))) at hstars
  change insert s(u, w) (S.filter (fun e => u ∉ e) ∪ _) = _
  rw [← Finset.union_insert, hstars, Finset.union_insert, ← hS]

lemma sum_slots (f : Fin k × Bool → ℕ) :
    (∑ b : Slot F, f b.1) =
      ∑ i, ∑ s : Bool, if ((F i).branch s).active then f (i, s) else 0 := by
  have h := Finset.sum_subtype (F := inferInstance)
    (p := fun s : Fin k × Bool => ((F s.1).branch s.2).active)
    (Finset.univ.filter fun s : Fin k × Bool => ((F s.1).branch s.2).active)
    (by intro s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]) f
  rw [Finset.sum_filter] at h
  rw [← h, Fintype.sum_prod_type]

lemma sum_newAttach (o : Slot F → Bool) (x : V) :
    (∑ b : Slot F, if newAttach F o b = x then (1 : ℕ) else 0) =
      ∑ i, ∑ s : Bool, if ((F i).branch s).active then
        (if (((F i).branch s).orient (flag F o i s)).attach = x then 1 else 0) else 0 := by
  rw [← sum_slots F (fun s : Fin k × Bool =>
    if (((F s.1).branch s.2).orient (flag F o s.1 s.2)).attach = x then 1 else 0)]
  apply Finset.sum_congr rfl
  intro b _
  rw [attach_flag]

lemma sum_oldAttach (x : V) :
    (∑ b : Slot F, if oldAttach F b = x then (1 : ℕ) else 0) =
      ∑ i, ∑ s : Bool, if ((F i).branch s).active then
        (if ((F i).branch s).attach = x then 1 else 0) else 0 :=
  sum_slots F (fun s : Fin k × Bool => if ((F s.1).branch s.2).attach = x then 1 else 0)

lemma ends_balance (o : Slot F → Bool) (x : V) :
    endpointCount (oriented F o) x +
        (∑ b : Slot F, if newAttach F o b = x then 1 else 0) =
      endpointCount (pieces F) x + (∑ b : Slot F, if oldAttach F b = x then 1 else 0) := by
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin k))) rfl
    (fun i _ => (F i).ends_balance (flag F o i) x)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h
  rw [sum_newAttach, sum_oldAttach]
  exact h

lemma missing_ends_balance {S : Finset (Sym2 V)} (hP : Covers (pieces F) S)
    {o : Slot F → Bool} {v w : V}
    (hv : v ∉ Finset.univ.image (oldAttach F))
    (h : Missing (oldAttach F) (far F) v o w) (x : V) :
    endpointCount (oriented F o) x + (if v = x then 1 else 0) =
      endpointCount (pieces F) x + (if w = x then 1 else 0) := by
  have h₁ := ends_balance F o x
  have h₂ := missing_balance (oldAttach_injective F hP) hv h x
  change (∑ i, if newAttach F o i = x then 1 else 0) + _ = _ at h₂
  omega

end FormFamily

end Lovasz.InsertionAux
