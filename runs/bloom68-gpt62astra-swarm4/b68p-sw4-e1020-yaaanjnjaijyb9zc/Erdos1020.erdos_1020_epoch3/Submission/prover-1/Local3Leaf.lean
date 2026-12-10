import Submission.Local3Rules
import Submission.Packed

/-! # Checked weighted combinations of frame and path inequalities

A leaf contains finitely many forbidden assignments from the frame, each used
with a nonnegative multiplier. Further inequalities in the sum can assert
binary decisions already made on the path to this leaf of the decision tree.
-/
namespace Erdos1020.Local3
open Packed

abbrev FrameFact := Tag × Clause × ℕ
abbrev BranchFact := Fin 220 × Bool × ℕ

def factsOK (ff : List FrameFact) : Bool := ff.all (fun (t,c,_) => RowOK t c)

def branchesOK (v : Fin 220 → ℕ) : List BranchFact → Prop
  | [] => True
  | (i,b,_) :: bs => (v i = if b then 1 else 0) ∧ branchesOK v bs

private def combo : List (ℕ × Row 220) → Row 220
  | [] => nilRow 220
  | (k,r)::rs => plus (scaled k r) (combo rs)

private lemma combo_holds {v : Fin 220 → ℕ} (rs : List (ℕ × Row 220))
    (h : ∀ z ∈ rs, z.2.Holds v) : (combo rs).Holds v := by
  induction rs with
  | nil => simp [combo, nilRow, Row.Holds, Row.value]
  | cons h' t ih =>
    obtain ⟨k,r⟩ := h'
    simp only [List.forall_mem_cons] at h
    exact plus_holds (scaled_holds _ h.1) (ih h.2)

def facts (ff : List FrameFact) (bs : List BranchFact) : List (ℕ × Row 220) :=
  (ff.map (fun (_,c,k) ↦ (k,clause c.1 c.2))) ++ (bs.map (fun (i,b,k) ↦ (k,branchRow i b)))

private lemma branches_holds {v : Fin 220 → ℕ} {bs : List BranchFact} (h : branchesOK v bs) :
    ∀ a ∈ bs, (branchRow a.1 a.2.1).Holds v := by
  induction bs with
  | nil => simp
  | cons a t ih =>
    obtain ⟨i,b,k⟩ := a
    exact List.forall_mem_cons.mpr ⟨branch_holds i b h.1, ih h.2⟩

def checkedLeaf (obj : Row 220) (ff : List FrameFact) (bs : List BranchFact)
    (bits d : ℕ) (up lo : Terms 220) : Bool :=
  factsOK ff && checkLeaf obj (combo (facts ff bs)) bits d up lo

theorem frameLeaf {L R : Finset Edge} (h : Admissible L R) (obj : Row 220)
    (ff : List FrameFact) (bs : List BranchFact) (bits d : ℕ) (up lo : Terms 220)
    (hc : checkedLeaf obj ff bs bits d up lo = true) (hb : branchesOK (val L R) bs) :
    obj.Holds (val L R) := by
  obtain ⟨hff,hc⟩ := Bool.and_eq_true_iff.mp hc
  apply leaf_sound (val_le_one L R) (combo_holds _ ?_) hc
  intro a ha
  rcases List.mem_append.mp ha with ha|ha
  · obtain ⟨⟨t,c,k⟩,hmem,rfl⟩ := List.mem_map.mp ha
    exact clause_holds (val_le_one L R) (valid_sound h (List.all_eq_true.mp hff _ hmem))
  · obtain ⟨⟨i,b,k⟩,hmem,rfl⟩ := List.mem_map.mp ha
    exact branches_holds hb _ hmem

end Erdos1020.Local3
