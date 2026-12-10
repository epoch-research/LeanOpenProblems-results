import Submission.E101.Extract.RankTreeBasic

/-! # The four-child stopping tree

An internal node requires all four children, not just a passing child through
one point. The terminal rule includes its reason for stopping.
-/
namespace E101.RankTree
open Finset

inductive Stopped (P : Node → Prop) (bottom : ℕ) : Node → Finset Node → Prop
  | leaf (S : Node) (pass : P S) (floor : bottom ≤ S.lev)
      (reason : S.lev = bottom ∨ ∃ C, C.Child S ∧ ¬ P C) : Stopped P bottom S {S}
  | split (l : ℕ) (a : Addr) (pass : P ⟨l+1,a⟩) (above : bottom ≤ l) (F : Addr → Finset Node)
      (children : ∀ b ∈ Jensen.tile 1 a, Stopped P bottom ⟨l,b⟩ (F b)) :
      Stopped P bottom ⟨l+1,a⟩ ((Jensen.tile 1 a).biUnion F)

variable {P : Node → Prop} {bottom : ℕ} {Q : Node} {F : Finset Node}

theorem exists_stopped (h : bottom ≤ Q.lev) (hp : P Q) : ∃ F, Stopped P bottom Q F := by
  classical
  obtain ⟨l,a⟩ := Q; change bottom ≤ l at h
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction n generalizing a with
  | zero => exact ⟨_,.leaf _ hp le_rfl (Or.inl rfl)⟩
  | succ n ih =>
    by_cases hc : ∀ b ∈ Jensen.tile 1 a, P ⟨bottom+n,b⟩
    · have aux (b) (hb : b ∈ Jensen.tile 1 a) := ih b (hc _ hb)
      choose! f hf using aux
      exact ⟨_,.split (bottom+n) _ hp (Nat.le_add_right ..) f hf⟩
    · push Not at hc
      obtain ⟨b,hb,hp'⟩ := hc
      exact ⟨_,.leaf _ hp (by dsimp; omega) (Or.inr ⟨_,⟨rfl,hb⟩,hp'⟩)⟩

namespace Stopped

theorem pass (h : Stopped P bottom Q F) : P Q := by cases h <;> assumption

theorem terminal (h : Stopped P bottom Q F) {S : Node} (hs : S ∈ F) :
    P S ∧ bottom ≤ S.lev ∧ S.lev ≤ Q.lev ∧ (S.lev = bottom ∨ ∃ C, C.Child S ∧ ¬ P C) := by
  induction h with
  | leaf T hp floor reason => simpa only [mem_singleton.mp hs] using And.intro hp ⟨floor,le_rfl,reason⟩
  | split l a _ _ _ _ ih =>
    obtain ⟨b,hb,hs⟩ := mem_biUnion.mp hs
    obtain ⟨hp,floor,hi,reason⟩ := ih b hb hs
    exact ⟨hp,floor,hi.trans (Nat.le_succ l),reason⟩

theorem partition (h : Stopped P bottom Q F) : Partition F Q := by
  classical
  induction h with
  | leaf S _ _ _ => exact ⟨by simp, by simp⟩
  | split l a _ _ f _ ih =>
    let B := Jensen.tile 1 a
    have sub (b) (hb : b ∈ B) {S} (hs : S ∈ f b) : S.cells ⊆ (Node.mk l b).cells := (ih b hb).subset hs
    constructor
    · intro S hs T ht hne
      obtain ⟨b,hb,hs⟩ := mem_biUnion.mp hs
      obtain ⟨c,hc,ht⟩ := mem_biUnion.mp ht
      by_cases he : b = c
      · subst c; exact (ih b hb).disjoint hs ht hne
      · apply disjoint_left.mpr; intro z hz hz'
        exact he ((Node.mem_cells.mp (sub b hb hs hz)).symm.trans (Node.mem_cells.mp (sub c hc ht hz')))
    · ext z; constructor
      · intro hz; obtain ⟨S,hs,hz⟩ := mem_biUnion.mp hz
        obtain ⟨b,hb,hs⟩ := mem_biUnion.mp hs
        exact Node.Child.sub (C := ⟨l,b⟩) (S := ⟨l+1,a⟩) ⟨rfl,hb⟩ (sub b hb hs hz)
      · intro hz
        have hb : Jensen.address l z ∈ B := Jensen.mem_tile.mpr ((Jensen.address_add l 1 z) ▸ Node.mem_cells.mp hz)
        have hm : z ∈ (f (Jensen.address l z)).biUnion Node.cells := by
          rw [(ih _ hb).cover]; exact Node.mem_cells.mpr rfl
        obtain ⟨S,hs,hz'⟩ := mem_biUnion.mp hm
        exact mem_biUnion.mpr ⟨S,mem_biUnion.mpr ⟨_,hb,hs⟩,hz'⟩

end Stopped
end E101.RankTree
