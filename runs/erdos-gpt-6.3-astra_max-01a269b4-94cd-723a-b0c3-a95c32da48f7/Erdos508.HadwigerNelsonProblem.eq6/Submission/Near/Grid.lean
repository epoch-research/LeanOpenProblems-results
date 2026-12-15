import Submission.Near.System

namespace Near508
open Finset
noncomputable section

/-- Two triangles per square, split along the descending diagonal. -/
def verts (x : Face) : Finset Grid :=
  {if x.2 then x.1 + ex + ey else x.1, x.1 + ex, x.1 + ey}

def lab (u : Grid → C) (x : Face) : V := (verts x).image u

def tri (f : ℂ → C) : Face → V := lab (fun p => f (pos p))

theorem card_lab (u : Grid → C) (x : Face) : (lab u x).card ≤ 3 := by
  refine card_image_le.trans ?_
  unfold verts
  exact (card_insert_le _ _).trans <| Nat.succ_le_succ <| card_le_two

theorem pos_face (x : Face) {v : Grid} (h : v ∈ verts x) : dist (pos v) (pos x.1) ≤ 2 := by
  simp only [verts, mem_insert, mem_singleton] at h
  rcases h with (h | h | h) <;> rw [h,dist_eq_norm]
  · split
    · rw [pos_add,pos_add,pos_ey,pos_ex,add_assoc,add_sub_cancel_left]
      exact (norm_add_le ..).trans (by norm_num)
    · simp
  · simp
  · simp

end
end Near508
