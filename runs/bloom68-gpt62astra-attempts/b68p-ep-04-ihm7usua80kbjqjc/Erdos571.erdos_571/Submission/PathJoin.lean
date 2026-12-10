import Submission.PathBasic

/-! Concatenating flexible links while spending a bounded forbidden set. -/
namespace E571.StringPath
open Finset
variable {V : Type} {G : SimpleGraph V} {n m : ℕ} {x y z : V} {Z : Finset V}

open scoped Classical in
theorem link_edge (h : G.Adj x y) : Link G 1 x y Z := by
  let p : StringPath V 1 := ![x,y]
  refine ⟨p,rfl,rfl, ?_, ?_, fun i hi hj => by omega⟩
  · intro i; fin_cases i; exact h
  · intro i j; fin_cases i <;> fin_cases j <;> simp [p, h.ne, h.ne.symm]

open scoped Classical in
/-- First spend a path from `x` to `y`, keeping the final endpoint `z` fresh, then
ask the tail supplier to avoid the entire first path. -/
theorem link_extend (hxy : Link G n x y (insert z Z)) (hxz : x ≠ z) (hyz : y ≠ z) (hy : y ∉ Z)
    (h : ∀ U : Finset V, U.card ≤ Z.card + (n+1) → Link G m y z U) : Link G (n+m) x z Z := by
  obtain ⟨p,ha,hb,he,hin,hc⟩ := hxy
  obtain ⟨q,hb',hd,he',hin',hc'⟩ := h (Z ∪ verts p) <| (card_union_le ..).trans
    (Nat.add_le_add_left (card_verts_le p) _)
  have hz (i : Fin (n+1)) : p i ≠ z := by
    by_cases hi : i.val = 0
    · rw [show i = 0 from Fin.ext hi]; exact fun e => hxz (ha.symm.trans e)
    by_cases hj : i.val = n
    · rw [show i = Fin.last n from Fin.ext hj]; exact fun e => hyz (hb.symm.trans e)
    intro e; exact hc i (by omega) (by omega) (e ▸ mem_insert_self ..)
  have sep (i : Fin (n+1)) (j : Fin (m+1)) (hj : 0 < j.val) : p i ≠ q j := by
    by_cases hh : j.val = m
    · rw [show j = Fin.last m from Fin.ext hh]; exact fun e => hz i (e.trans hd)
    intro e; apply hc' j hj (by omega); rw [← e]; exact mem_union_right _ (mem_verts.2 ⟨i,rfl⟩)
  let f (i : Fin (n+m+1)) := if hi : i.val ≤ n then p ⟨i, by omega⟩ else q ⟨i-n, by omega⟩
  have cut (i : Fin (n+m+1)) (hi : n ≤ i.val) : f i = q ⟨i-n, by omega⟩ := by
    dsimp [f]; split <;> rename_i hh
    · have h₁ : i.val = n := by omega
      simpa [h₁, first, last, Fin.last] using hb.trans hb'.symm
    · rfl
  refine ⟨f, by simpa [first,f] using ha, ?_, ?_, ?_, ?_⟩
  · exact (cut (Fin.last _) (by simp)).trans (by simpa [last, Fin.last] using hd)
  · intro i; by_cases hi : i.val < n
    · simp only [f, Fin.val_castSucc, Fin.val_succ, dif_pos hi.le, dif_pos (by omega : i.val+1 ≤ n)]; exact he ⟨i,hi⟩
    · rw [cut i.castSucc (by simp; omega), cut i.succ (by simp; omega)]
      have eq : i.val+1-n = i.val-n+1 := by omega
      change G.Adj (q ⟨i.val-n,_⟩) (q ⟨i.val+1-n,_⟩)
      simp only [eq]; exact he' ⟨i.val-n,by omega⟩
  · intro i j e
    dsimp only [f] at e; split at e <;> rename_i h₁ <;> split at e <;> rename_i h₂
    · exact Fin.ext (congrArg (Fin.val (n := n+1)) (hin e))
    · exact (sep _ _ (by change 0 < j.val-n; omega) e).elim
    · exact (sep _ _ (by change 0 < i.val-n; omega) e.symm).elim
    · apply Fin.ext; have := congrArg Fin.val (hin' e); dsimp at this; omega
  · intro i hi hj; dsimp [f]; split <;> rename_i hh
    · by_cases hh' : i.val = n
      · simpa [hh', ←hb, last, Fin.last] using hy
      exact fun hm => hc _ hi (by dsimp; omega) (mem_insert_of_mem hm)
    · exact fun hm => hc' _ (by dsimp; omega) (by dsimp; omega) (mem_union_left _ hm)

end E571.StringPath
