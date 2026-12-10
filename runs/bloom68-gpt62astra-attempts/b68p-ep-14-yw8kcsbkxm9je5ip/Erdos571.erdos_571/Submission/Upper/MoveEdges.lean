import Submission.Upper.MoveCoords

/-! Edge coverage: a previously hot link belongs entirely to the old sheet;
an entirely new path is traced along its actual, possibly substituted wire. -/

namespace Erdos571.Hub.Mark.Transition
open Finset
variable {h k : ℕ} {a : Hubs h → ℕ} {M C : Finset (Hubs h)} {B : Interval h}
variable {lab : Root a → Role a k} {hk : 2 ≤ k}

/-- The coordinate map commutes with *every* position of a newly hot link,
including the far endpoint of a borrowed terminal. -/
theorem coord_pos (l : Link a) (hn : hot (M ∪ C) l) (ho : ¬hot M l) (n : ℕ) :
    coord B hk C lab (atPos l n) = atPos (relink B C l) n := by
  rcases l with e|t
  · unfold atPos; split
    · rfl
    · split <;> rfl
  · have hc : t.1 ∈ C := (mem_union.mp hn).resolve_left ho
    have hw : relink B C (.inr t) = B.termWire t := if_pos hc
    rw [hw]
    by_cases h₀ : n = 0
    · subst n; rw [atPos_zero,atPos_zero,B.src_termWire]; rfl
    by_cases hj : n < k
    · simp only [atPos,dif_neg h₀,dif_pos hj,coord,hw]
    · simp only [atPos,dif_neg h₀,dif_neg hj]
      change (if t.1 ∈ C then B.termName t else _) = B.termName t
      exact if_pos hc

theorem coord_edges (g : Gap M B) (sub : C ⊆ B.inside) (x y : Role a k) (he : Need (M ∪ C) x y) :
    Need M x y ∨ (Base M C x ∧ Base M C y ∧ (B.graph hk).Adj (coord B hk C lab x) (coord B hk C lab y)) := by
  rcases he with ⟨i,hi,rfl,rfl⟩|⟨l,hl,j,rfl,rfl⟩
  · by_cases hm : i ∈ M
    · exact Or.inl (Or.inl ⟨i,hm,rfl,rfl⟩)
    · have hc := (mem_union.mp hi).resolve_left hm
      refine Or.inr ⟨(base_hub i).mpr hm,(base_root (.inl i)).mpr hi,?_⟩
      exact Or.inl (Or.inl ⟨⟨i,sub hc⟩,rfl,if_pos hc⟩)
  · by_cases hm : hot M l
    · exact Or.inl (Or.inr ⟨l,hm,j,rfl,rfl⟩)
    · obtain ⟨w,_,hw,_⟩ := new_link (k:=k) g sub l hl hm
      refine Or.inr ⟨base_pos l hl hm _,base_pos l hl hm _,Or.inl (Or.inr ⟨w,j,?_,?_⟩)⟩ <;>
        rw [coord_pos l hl hm,hw]

end Erdos571.Hub.Mark.Transition
