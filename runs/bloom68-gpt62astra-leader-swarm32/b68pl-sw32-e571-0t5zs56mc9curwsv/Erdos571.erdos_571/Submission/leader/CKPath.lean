import FormalConjecturesUtil

/-! # Finite vertex sequences and their contiguous path segments -/

open SimpleGraph Finset Function
open scoped Classical

namespace Erdos571.CK

variable {V : Type*} {l j k : ℕ}

/-- A vertex sequence with `l` ordered steps. -/
abbrev Word (V : Type*) (l : ℕ) := Fin (l + 1) → V

/-- An injective sequence which traverses an edge at each step. -/
def IsSeqPath (G : SimpleGraph V) {l : ℕ} (p : Word V l) : Prop :=
  Injective p ∧ ∀ i : Fin l, G.Adj (p i.castSucc) (p i.succ)

noncomputable def seqPaths [Fintype V] (G : SimpleGraph V) (l : ℕ) : Finset (Word V l) :=
  {p | IsSeqPath G p}

@[simp] theorem mem_seqPaths [Fintype V] {G : SimpleGraph V} {p : Word V l} :
    p ∈ seqPaths G l ↔ IsSeqPath G p := by classical simp [seqPaths]

/-- The contiguous `j`-step interval starting at position `i`. -/
def cut (p : Word V l) (i j : ℕ) (h : i + j ≤ l) : Word V j :=
  fun t ↦ p ⟨i + t.val, by have := t.isLt; omega⟩

@[simp] theorem cut_apply (p : Word V l) (i j : ℕ) (h : i+j ≤ l) (t : Fin (j+1)) :
    cut p i j h t = p ⟨i+t.val,by have := t.isLt; omega⟩ := rfl

theorem cut_zero (p : Word V l) (i j : ℕ) (h : i+j ≤ l) :
    cut p i j h 0 = p ⟨i,by omega⟩ := rfl

theorem cut_last (p : Word V l) (i j : ℕ) (h : i+j ≤ l) :
    cut p i j h (Fin.last j) = p ⟨i+j,by omega⟩ := rfl

@[simp] theorem cut_all (p : Word V l) : cut p 0 l (by omega) = p := by
  ext t; simp [cut]

theorem cut_cut (p : Word V l) (i j : ℕ) (h : i+j ≤ l) (a b : ℕ) (h' : a+b ≤ j) :
    cut (cut p i j h) a b h' = cut p (i+a) b (by omega) := by
  ext t; simp [cut, Nat.add_assoc]

theorem IsSeqPath.cut {G : SimpleGraph V} {p : Word V l} (hp : IsSeqPath G p)
    (i j : ℕ) (h : i+j ≤ l) : IsSeqPath G (cut p i j h) := by
  refine ⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩
  · have he := congrArg Fin.val (hp.1 hab)
    exact Fin.ext (Nat.add_left_cancel he)
  · exact hp.2 ⟨i+a,by have := a.isLt; omega⟩

/-- All distinct contiguous `j`-step windows appearing in a family of `l`-step words. -/
noncomputable def windows [Fintype V] (P : Finset (Word V l)) (j : ℕ) : Finset (Word V j) :=
  {q | ∃ p ∈ P, ∃ i : ℕ, ∃ h : i+j ≤ l, cut p i j h = q}

@[simp] theorem mem_windows [Fintype V] {P : Finset (Word V l)} {q : Word V j} :
    q ∈ windows P j ↔ ∃ p ∈ P, ∃ i : ℕ, ∃ h : i+j ≤ l, cut p i j h = q := by
  classical simp [windows]

theorem windows_mono [Fintype V] {P Q : Finset (Word V l)} (h : P ⊆ Q) (j : ℕ) :
    windows P j ⊆ windows Q j := by
  intro q hq; rcases mem_windows.mp hq with ⟨p,hp,i,hi,rfl⟩
  exact mem_windows.mpr ⟨p,h hp,i,hi,rfl⟩

theorem windows_windows_subset [Fintype V] (P : Finset (Word V l)) (j k : ℕ) :
    windows (windows P j) k ⊆ windows P k := by
  intro q hq; rcases mem_windows.mp hq with ⟨q',hq',i,hi,rfl⟩
  rcases mem_windows.mp hq' with ⟨p,hp,a,ha,rfl⟩
  exact mem_windows.mpr ⟨p,hp,a+i,by omega,(cut_cut ..).symm⟩

theorem windows_subset_seqPaths [Fintype V] {G : SimpleGraph V} {P : Finset (Word V l)}
    (h : P ⊆ seqPaths G l) (j : ℕ) : windows P j ⊆ seqPaths G j := by
  intro q hq; rcases mem_windows.mp hq with ⟨p,hp,i,hi,rfl⟩
  exact mem_seqPaths.mpr ((mem_seqPaths.mp (h hp)).cut ..)

/-- Endpoint fiber of any family of ordered words. -/
noncomputable def between (P : Finset (Word V l)) (x y : V) : Finset (Word V l) :=
  {p ∈ P | p 0 = x ∧ p (Fin.last l) = y}

@[simp] theorem mem_between {P : Finset (Word V l)} {x y : V} {p : Word V l} :
    p ∈ between P x y ↔ p ∈ P ∧ p 0 = x ∧ p (Fin.last l) = y := by
  classical simp [between]

theorem between_mono {P Q : Finset (Word V l)} (h : P ⊆ Q) (x y : V) :
    between P x y ⊆ between Q x y := by
  intro p hp; exact mem_between.mpr ⟨h (mem_between.mp hp).1, (mem_between.mp hp).2⟩

/-- Values at strictly interior positions; not an erase operation (so defined even for walks). -/
noncomputable def inner (p : Word V l) : Finset V :=
  ({i : Fin (l+1) | 0 < i.val ∧ i.val < l} : Finset (Fin (l+1))).image p

@[simp] theorem mem_inner {p : Word V l} {z : V} :
    z ∈ inner p ↔ ∃ i : Fin (l+1), 0 < i.val ∧ i.val < l ∧ p i=z := by
  classical simp [inner, and_assoc]

theorem card_inner_le (p : Word V l) : #(inner p) ≤ l+1 := by
  classical
  exact card_image_le.trans <| (card_filter_le ..).trans_eq (by simp)

/-- Reverse orientation of a finite word. -/
def revWord (p : Word V l) : Word V l := fun i ↦ p i.rev

@[simp] theorem revWord_apply (p : Word V l) (i) : revWord p i = p i.rev := rfl

@[simp] theorem revWord_revWord (p : Word V l) : revWord (revWord p) = p := by ext; simp

theorem IsSeqPath.revWord {G : SimpleGraph V} {p : Word V l} (hp : IsSeqPath G p) :
    IsSeqPath G (revWord p) := ⟨hp.1.comp Fin.rev_injective, fun i ↦ by
      simpa only [revWord_apply, Fin.rev_succ, Fin.rev_castSucc] using (hp.2 i.rev).symm⟩

@[simp] theorem inner_revWord (p : Word V l) : inner (revWord p) = inner p := by
  ext z; rw [mem_inner, mem_inner]
  constructor
  · rintro ⟨i,h₁,h₂,hz⟩
    exact ⟨i.rev,by rw [Fin.val_rev]; omega,by rw [Fin.val_rev]; omega,hz⟩
  · rintro ⟨i,h₁,h₂,hz⟩
    exact ⟨i.rev,by rw [Fin.val_rev]; omega,by rw [Fin.val_rev]; omega,by simpa using hz⟩

end Erdos571.CK
