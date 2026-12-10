import Submission.Upper.MoveCoords

/-! Named slots and fresh private slots of the concrete transition. -/

namespace Erdos571.Hub.Mark.Transition
open Finset
variable {h k : ℕ} {a : Hubs h → ℕ} {M C : Finset (Hubs h)} {B : Interval h}
variable {lab : Root a → Role a k} {hk : 2 ≤ k}

theorem coord_anchor (v : Role a k) (ha : Anchor (M ∪ C) v) :
    coord B hk C lab v = name (updateLab B hk C lab) v := by
  rcases v with r|i|⟨l,j⟩
  · rfl
  · rfl
  · exact False.elim ha

theorem coord_old (g : Gap M B) (sub : C ⊆ B.inside) (v : Role a k) (ha : Anchor M v) :
    coord B hk C lab v = name lab v := by
  rcases v with r|i|⟨l,j⟩
  · exact if_neg (fun hc ↦ g.unmarked (sub hc) ha)
  · rfl
  · exact False.elim ha

/-- Inside this gap only the unchosen hub names still need pinning. All
other named coordinates are read from the bin itself. -/
theorem coord_freeze (g : Gap M B) (sub : C ⊆ B.inside) (L : Legal M lab) (v : Role a k)
    (ha : Anchor (M ∪ C) v) : coord B hk C lab v ∈ B.frozen hk ∨
      ∃ i ∈ B.inside, i ∉ C ∧ coord B hk C lab v = hub i := by
  rcases v with r|i|⟨l,j⟩
  · exact Or.inl (update_frozen g sub L ha)
  · by_cases hi : i ∈ B.inside
    · exact Or.inr ⟨i,hi,fun hc ↦ ha (mem_union_right _ hc),rfl⟩
    · have outs : i < B.l ∨ B.r < i := by simpa only [Interval.mem_inside,not_and_or,not_le] using hi
      exact Or.inl ((B.mem_frozen hk).mpr (Or.inr outs))
  · exact False.elim ha

theorem coord_free (g : Gap M B) (sub : C ⊆ B.inside) (v : Role a k)
    (hn : Priv (M ∪ C) v) (ho : ¬Priv M v) : (B.shape hk).Private (C.image hub) (coord B hk C lab v) := by
  apply (B.private_iff hk _ _).mpr
  rcases v with r|i|⟨l,j⟩
  · exact False.elim hn
  · have hc : i ∈ C := (mem_union.mp hn).resolve_left ho
    exact Or.inl (mem_image_of_mem _ hc)
  · obtain ⟨w,_,hw,inc⟩ := new_link (k:=k) g sub l hn ho
    exact Or.inr ⟨w,inc,j,congrArg (mid · j) hw.symm⟩

end Erdos571.Hub.Mark.Transition
