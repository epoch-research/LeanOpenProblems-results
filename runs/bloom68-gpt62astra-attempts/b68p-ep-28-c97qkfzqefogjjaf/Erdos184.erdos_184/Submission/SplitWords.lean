import Submission.Basic

/-! # Cutting a circular word at two occurrences of a vertex

Rotation only permutes each list of circular chords. After rotating to put
one occurrence first, the two shorter rings concatenate to give the old ring.
Only the two chords across the cut can change their descent indicators.
-/

namespace EG.Split

variable {V T : Type*}

/-- Chords from every position to the position `k` steps later. -/
def chords (f : V → V → T) (w : List V) (k : ℕ) : List T :=
  w.zipWith f (w.rotate k)

theorem chords_rotate (f : V → V → T) (w : List V) (k n : ℕ) :
    chords f (w.rotate n) k = (chords f w k).rotate n := by
  rw [chords, chords, List.zipWith_rotate_distrib _ _ _ _ (by simp)]
  simp only [List.rotate_rotate, Nat.add_comm n k]

theorem chords_perm {u v : List V} (h : u.IsRotated v) (f : V → V → T) (k : ℕ) :
    (chords f u k).Perm (chords f v k) := by
  obtain ⟨n, rfl⟩ := h
  rw [chords_rotate]
  exact (List.rotate_perm _ _).symm

private theorem ring_chords (w : List V) : ring w = chords Sym2.mk w 1 := by
  have aux (a b : V) (l : List V) : links ((b :: l) ++ [a]) =
      (b :: l).zipWith Sym2.mk (l ++ [a]) := by
    induction l generalizing b with
    | nil => rfl
    | cons c l ih => exact congrArg (s(b,c) :: ·) (ih c)
  cases w with
  | nil => rfl
  | cons a l => simpa [ring, chords] using aux a a l

theorem ring_perm {u v : List V} (h : u.IsRotated v) : (ring u).Perm (ring v) := by
  simpa only [ring_chords] using chords_perm h Sym2.mk 1

/-- Two nonempty words starting at the same vertex can be joined without
changing the edge list (including the two closing edges). -/
theorem ring_join (v : V) (l r : List V) :
    ring ((v :: l) ++ (v :: r)) = ring (v :: l) ++ ring (v :: r) := by
  have hr : ((v :: l) ++ (v :: r)).rotate 1 = (l ++ [v]) ++ (r ++ [v]) := by
    simp [List.append_assoc]
  simp only [ring_chords, chords, hr]
  rw [List.zipWith_append (by simp)]
  simp

/-- Description of a repeated vertex by cutting and rerooting the word. -/
theorem repeated_cut {w : List V} (h : ¬w.Nodup) :
    ∃ (v : V) (l r : List V), w.IsRotated ((v :: l) ++ (v :: r)) := by
  classical
  have dup (u : List V) (hu : ¬u.Nodup) :
      ∃ (p : List V) (v : V) (l r : List V), u = p ++ v :: (l ++ v :: r) := by
    induction u with
    | nil => simp at hu
    | cons a t ih =>
      by_cases hm : a ∈ t
      · obtain ⟨l, r, ht⟩ := List.append_of_mem hm
        exact ⟨[], a, l, r, by simp [ht]⟩
      · obtain ⟨p, v, l, r, ht⟩ := ih (fun hh => hu (List.nodup_cons.mpr ⟨hm, hh⟩))
        exact ⟨a :: p, v, l, r, congrArg (a :: ·) ht⟩
  obtain ⟨p, v, l, r, rfl⟩ := dup w h
  exact ⟨v, l, r ++ p, p.length, by simp [List.append_assoc]⟩

private theorem rotateLeft_eq_rotate (w : List V) (k : ℕ) : w.rotateLeft k = w.rotate k := by
  rw [List.rotateLeft]
  split_ifs with h
  · rcases w with _ | ⟨x, _ | ⟨y, t⟩⟩
    · simp
    · simp
    · simp at h
  · exact List.rotate_eq_drop_append_take_mod.symm

variable [LinearOrder V]

def down (p : V × V) : Bool := decide (p.2 < p.1)

private theorem desc_zip (w : List V) : desc w = (w.zip (w.rotate 2)).countP down := by
  rw [desc, rotateLeft_eq_rotate]
  rfl

theorem desc_chords (w : List V) : desc w = (chords Prod.mk w 2).countP down := by
  rw [desc_zip, List.zip_eq_zipWith, chords]

theorem desc_rot {u v : List V} (h : u.IsRotated v) : desc u = desc v := by
  rw [desc_chords, desc_chords]
  exact (chords_perm h Prod.mk 2).countP_eq _

private def bit (x y : V) : ℕ := if y < x then 1 else 0

/-- The switch cannot create two new drops without destroying a drop:
`y < x ≤ z` forces `y < z`, and likewise with the roles reversed. -/
private theorem switch_bits (x z y b : V) :
    bit x y + bit z b ≤ bit x b + bit z y + 1 := by
  unfold bit
  split_ifs <;> first | decide | (exfalso; order)

private theorem count_last (a t : List V) (y : V) (hn : a ≠ [])
    (hlen : a.length = t.length + 1) :
    (a.zip (t ++ [y])).countP down =
      (a.dropLast.zip t).countP down + bit (a.getLast hn) y := by
  conv_lhs => rw [← List.dropLast_append_getLast hn]
  rw [List.zip_append (by simp [hlen]), List.countP_append]
  simp [down, bit, List.countP_cons]

/-- Splitting replaces the jumps from the two last vertices across `v` by
jumps to the opposite first neighbors. All other jump counts cancel. -/
theorem desc_cut (v y b : V) (s t : List V) :
    desc (v :: y :: s) + desc (v :: b :: t) ≤ desc ((v :: y :: s) ++ (v :: b :: t)) + 1 := by
  let A := v :: y :: s
  let B := v :: b :: t
  let C := s ++ [v]
  let D := t ++ [v]
  have ra : A.rotate 2 = C ++ [y] := by simp [A, C, List.append_assoc, List.rotate_cons_succ]
  have rb : B.rotate 2 = D ++ [b] := by simp [B, D, List.append_assoc, List.rotate_cons_succ]
  have rab : (A ++ B).rotate 2 = (C ++ [b]) ++ (D ++ [y]) := by
    simp [A, B, C, D, List.append_assoc, List.rotate_cons_succ]
  have la : A.length = C.length + 1 := by simp [A, C]
  have lb : B.length = D.length + 1 := by simp [B, D]
  have na : A ≠ [] := List.cons_ne_nil _ _
  have nb' : B ≠ [] := List.cons_ne_nil _ _
  change desc A + desc B ≤ desc (A ++ B) + 1
  simp only [desc_zip, ra, rb, rab, List.zip_append (show A.length = (C ++ [b]).length by simp [la]),
    List.countP_append, count_last A C _ na la, count_last B D _ nb' lb]
  have := switch_bits (A.getLast na) (B.getLast nb') y b
  omega

end EG.Split
