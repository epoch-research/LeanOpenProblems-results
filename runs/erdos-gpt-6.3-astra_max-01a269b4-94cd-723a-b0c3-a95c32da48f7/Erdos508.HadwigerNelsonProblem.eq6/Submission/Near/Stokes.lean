import Submission.Near.Grid

namespace Near508
open Finset
noncomputable section

private theorem triangle_inc (a b : C) (h : a ≠ b) (i j k : C) :
    edge a b i j + edge a b i k + edge a b j k =
      if ({i,j,k} : V).card = 3 ∧ a ∈ ({i,j,k} : V) ∧ b ∈ ({i,j,k} : V)
      then 1 else 0 := by
  simp only [edge, card_triple_eq_three_iff, mem_insert, mem_singleton]
  have := twice 1
  split_ifs <;> grind

private theorem edge_swap (a b i j : C) : edge a b i j = edge a b j i := by
  unfold edge
  grind

/-- The base point of a side, shifted by `d` on the upper triangle. -/
private def side (d : Grid) (x : Face) : Grid := if x.2 then x.1 + d else x.1

private theorem face_inc (u : Grid → C) (a b : C) (h : a ≠ b) (x : Face) :
    edge a b (u (side ey x)) (u (side ey x + ex)) +
      edge a b (u (side ex x)) (u (side ex x + ey)) +
      edge a b (u (x.1 + ex)) (u (x.1 + ey)) =
    if (lab u x).card = 3 ∧ a ∈ lab u x ∧ b ∈ lab u x then 1 else 0 := by
  rcases x with ⟨p, _ | _⟩ <;> simp only [lab, verts, side, Bool.false_eq_true, if_false,
    if_true, image_insert, image_singleton]
  · exact triangle_inc a b h ..
  · rw [add_right_comm p ey ex, edge_swap a b (u (p + ey)),
      edge_swap a b (u (p + ex)) (u (p + ex + ey)), add_comm (edge ..)]
    exact triangle_inc a b h ..

theorem cell_inc (u : Grid → C) (a b : C) (h : a ≠ b) (p : Grid) :
    cell (fun x y => edge a b (u x) (u y)) p =
      ∑ i : Bool, if (lab u (p,i)).card = 3 ∧ a ∈ lab u (p,i) ∧ b ∈ lab u (p,i)
        then (1 : K) else 0 := by
  rw [Fintype.sum_bool, ← face_inc u a b h, ← face_inc u a b h]
  simp only [cell, side, Bool.false_eq_true, if_false, if_true]
  rw [add_add_add_comm (_ + _) _ (_ + _), twice, add_zero]
  ac_rfl

/-- Pair the two faces at each side. Only nonzero terms have to stay in `U`. -/
private theorem side_cancel (w : Face → K) (U : Family) (hs : ∀ x ∉ U, w x = 0)
    (d : Grid) (e : Grid → K)
    (he : ∀ p, w (p,true) * e (p + d) = w (p + d,false) * e (p + d)) :
    (∑ x ∈ U, w x * e (side d x)) = 0 := by
  let f (x : Face) := w x * e (side d x)
  let flip (x : Face) : Face := if x.2 then (x.1 + d,false) else (x.1 - d,true)
  have hf : ∀ x, f (flip x) = f x := by
    rintro ⟨p, _ | _⟩
    · simpa [f, flip, side] using he (p - d)
    · simpa [f, flip, side] using (he p).symm
  change ∑ x ∈ U, f x = 0
  rw [← sum_filter_ne_zero]
  refine sum_involution (fun x _ => flip x) (fun x _ => by rw [hf, twice]) ?_ ?_ ?_
  · rintro ⟨p, _ | _⟩ _ _ <;> simp [flip]
  · intro x hx
    have hn : f (flip x) ≠ 0 := by rw [hf]; exact (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨?_, hn⟩
    by_contra hout
    exact hn (by simp [f, hs _ hout])
  · rintro ⟨p, _ | _⟩ _ <;> simp [flip]

theorem sum_inc (u : Grid → C) (a b : C) (h : a ≠ b) (w : Face → K) (U : Family)
    (hs : ∀ x ∉ U, w x = 0)
    (hc : ∀ x y : Face, ∀ v z : Grid, v ∈ verts x → v ∈ verts y →
      z ∈ verts x → z ∈ verts y → u v = a → u z = b → w x = w y) :
    (∑ x ∈ U, if (lab u x).card = 3 ∧ a ∈ lab u x ∧ b ∈ lab u x then w x else 0) = 0 := by
  have match_edge (x y : Face) (v z : Grid) (hv : v ∈ verts x) (hv' : v ∈ verts y)
      (hz : z ∈ verts x) (hz' : z ∈ verts y) :
      w x * edge a b (u v) (u z) = w y * edge a b (u v) (u z) := by
    unfold edge
    split
    · rename_i hab
      rcases hab with ⟨ha,hb⟩ | ⟨hb,ha⟩
      · rw [hc x y v z hv hv' hz hz' ha hb]
      · rw [hc x y z v hz hz' hv hv' ha hb]
    · simp
  have hor := side_cancel w U hs ey (fun p => edge a b (u p) (u (p + ex))) (by
    intro p
    apply match_edge <;> simp [verts, add_right_comm p ey ex])
  have ver := side_cancel w U hs ex (fun p => edge a b (u p) (u (p + ey))) (by
    intro p
    apply match_edge <;> simp [verts])
  have diag := side_cancel w U hs 0 (fun p => edge a b (u (p + ex)) (u (p + ey))) (by
    intro p
    apply match_edge <;> simp [verts])
  simp only [side, add_zero, ite_self] at diag
  conv_lhs =>
    arg 2
    ext x
    rw [← mul_one (w x), ← mul_zero (w x), ← mul_ite, ← face_inc u a b h]
  simp only [mul_add, sum_add_distrib, hor, ver, diag, add_zero]

end
end Near508
