import Submission.Words

/-! At a cut, only the two stride-two comparisons *through* the shared vertex change. -/

namespace EG.SplitTourAux

/-- Count descents between aligned lists; `drops w` uses `w` and its two-step rotation. -/
private def downs (u v : List ℕ) : ℕ :=
  ((u.zip v).filter (fun ab => decide (ab.2 < ab.1))).length

private theorem downs_append {u u' v v' : List ℕ} (h : u.length = v.length) :
    downs (u ++ u') (v ++ v') = downs u v + downs u' v' := by
  simp only [downs, List.zip_append h, List.filter_append, List.length_append]

private def tick (p r : ℕ) : ℕ := if r < p then 1 else 0

/-- Separate the very last comparison, so we can vary its destination. -/
private theorem downs_last (u t : List ℕ) (r : ℕ) (h : u.length = t.length + 1) :
    downs u (t ++ [r]) = downs u.dropLast t + tick (u.getLastD 0) r := by
  induction u using List.reverseRecOn with
  | nil => simp at h
  | append_singleton u p _ =>
    have h' : u.length = t.length := by simpa using h
    rw [downs_append h', List.dropLast_concat, List.getLastD_concat]
    by_cases hp : r < p <;> simp [downs, tick, hp]

private theorem swap_le (p q a b : ℕ) :
    tick p a + tick q b ≤ tick p b + tick q a + 1 := by
  unfold tick
  split_ifs <;> omega

private theorem rotate_two (x a : ℕ) (l : List ℕ) :
    (x :: a :: l).rotate 2 = (l ++ [x]) ++ [a] := by
  rw [List.rotate_eq_drop_append_take (by simp)]
  simp

/-- Before cutting, the last vertices of the two words see `b,a` two steps later;
after cutting, they see `a,b`. The total number of descents increases by at most one. -/
theorem drops_cut (x a b : ℕ) (l r : List ℕ) :
    drops (x :: a :: l) + drops (x :: b :: r) ≤ drops ((x :: a :: l) ++ (x :: b :: r)) + 1 := by
  let u := x :: a :: l
  let v := x :: b :: r
  have rot : (u ++ v).rotate 2 = ((l ++ [x]) ++ [b]) ++ ((r ++ [x]) ++ [a]) := by
    change (x :: a :: (l ++ (x :: b :: r))).rotate 2 = _
    rw [rotate_two]
    simp
  change downs u (u.rotate 2) + downs v (v.rotate 2) ≤ downs (u ++ v) ((u ++ v).rotate 2) + 1
  rw [rot, rotate_two x a l, rotate_two x b r, downs_append (by simp [u])]
  have hu : u.length = (l ++ [x]).length + 1 := by simp [u]
  have hv : v.length = (r ++ [x]).length + 1 := by simp [v]
  rw [downs_last u _ _ hu, downs_last v _ _ hv, downs_last u _ _ hu, downs_last v _ _ hv]
  have := swap_le (u.getLastD 0) (v.getLastD 0) a b
  omega

end EG.SplitTourAux
