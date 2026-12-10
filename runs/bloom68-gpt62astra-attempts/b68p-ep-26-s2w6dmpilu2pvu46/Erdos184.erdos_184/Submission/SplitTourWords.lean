import Submission.Words

/-! Cyclic reindexing and edge lists at a repeated vertex of a trail word. -/

namespace EG.SplitTourAux

/-- The consecutive edges of the closed word, in the order in which the word uses them. -/
theorem pel_close_zip (w : List ℕ) : pel (closeW w) = List.zipWith ed w (w.rotate 1) := by
  cases w with
  | nil => rfl
  | cons x l =>
    have hh := List.zipWith_append (f := ed) (l₁ := x :: l) (l₁' := [x])
      (l₂ := l ++ [x]) (l₂' := []) (by simp)
    simpa [pel, closeW] using hh

/-- Reindexing the word just reindexes a list of fixed-stride comparisons. -/
private theorem zip_stride_rotate {β : Type*} (f : ℕ → ℕ → β) (w : List ℕ) (d k : ℕ) :
    List.zipWith f (w.rotate k) ((w.rotate k).rotate d) =
      (List.zipWith f w (w.rotate d)).rotate k := by
  rw [List.zipWith_rotate_distrib _ _ _ _ (by simp), List.rotate_rotate, List.rotate_rotate,
    Nat.add_comm k d]

theorem pel_rotate (w : List ℕ) (k : ℕ) :
    pel (closeW (w.rotate k)) = (pel (closeW w)).rotate k := by
  simpa only [pel_close_zip] using zip_stride_rotate ed w 1 k

theorem we_rotate (w : List ℕ) (k : ℕ) : we (w.rotate k) = we w := by
  ext e
  simp only [we, pe, List.mem_toFinset, pel_rotate, List.mem_rotate]

theorem trail_rotate {w : List ℕ} (hw : TrailW w) (k : ℕ) : TrailW (w.rotate k) := by
  simpa only [TrailW, List.length_rotate, pel_rotate, List.nodup_rotate] using hw

/-- These are exactly the pairs counted in `EG.drops`, with their multiplicities. -/
def falls (w : List ℕ) : List (ℕ × ℕ) :=
  (w.zip (w.rotate 2)).filter (fun ab => decide (ab.2 < ab.1))

theorem falls_rotate (w : List ℕ) (k : ℕ) : (falls (w.rotate k)).Perm (falls w) := by
  unfold falls
  simp only [List.zip_eq_zipWith, zip_stride_rotate Prod.mk w 2 k]
  exact (List.rotate_perm _ _).filter _

theorem drops_rotate (w : List ℕ) (k : ℕ) : drops (w.rotate k) = drops w :=
  (falls_rotate w k).length_eq

/-- When both pieces start at `x`, the old edge that returns to the first `x` (resp. the
second `x`) now closes the second (resp. first) word. No edge changes. -/
theorem pel_cut (x : ℕ) (l r : List ℕ) :
    pel (closeW ((x :: l) ++ (x :: r))) = pel (closeW (x :: l)) ++ pel (closeW (x :: r)) := by
  have hr : ((x :: l) ++ (x :: r)).rotate 1 = (l ++ [x]) ++ (r ++ [x]) := by
    simp [List.append_assoc]
  rw [pel_close_zip, hr, List.zipWith_append (by simp : (x :: l).length = (l ++ [x]).length)]
  simp [pel_close_zip]

theorem we_cut (x : ℕ) (l r : List ℕ) :
    we ((x :: l) ++ (x :: r)) = we (x :: l) ∪ we (x :: r) := by
  simp only [we, pe, pel_cut, List.toFinset_append]

/-- For a nonempty closed edge list, legality rules out length one, and edge simplicity
rules out length two (the two opposite steps would use the same unordered edge). -/
theorem cut_length {E : ES} {S : VS} (h : On E S) {x : ℕ} {l : List ℕ}
    (hn : (pel (closeW (x :: l))).Nodup) (he : we (x :: l) ⊆ E) : 3 ≤ (x :: l).length := by
  cases l with
  | nil =>
    have hloop : ed x x ∈ we [x] := by simp [we, pe, pel, closeW]
    exact ((h.ed (he hloop)).1 rfl).elim
  | cons y l =>
    cases l with
    | nil =>
      change [ed x y, ed y x].Nodup at hn
      simp [ed_comm y x] at hn
    | cons z l => simp

private theorem repeat_decomp {w : List ℕ} (hn : ¬w.Nodup) :
    ∃ s x l r, w = s ++ x :: (l ++ x :: r) := by
  induction w with
  | nil => simp at hn
  | cons a w ih =>
    by_cases ha : a ∈ w
    · obtain ⟨l, r, rfl⟩ := List.append_of_mem ha
      exact ⟨[], a, l, r, rfl⟩
    · obtain ⟨s, x, l, r, hs⟩ := ih (fun hw => hn (List.nodup_cons.mpr ⟨ha, hw⟩))
      exact ⟨a :: s, x, l, r, congrArg (a :: ·) hs⟩

/-- Rotate to the first of two occurrences of the same vertex. -/
theorem rotate_to_cut {w : List ℕ} (hn : ¬w.Nodup) :
    ∃ k x l r, w.rotate k = (x :: l) ++ (x :: r) := by
  obtain ⟨s, x, l, r, rfl⟩ := repeat_decomp hn
  exact ⟨s.length, x, l, r ++ s, by rw [List.rotate_append_length_eq]; simp⟩

end EG.SplitTourAux
