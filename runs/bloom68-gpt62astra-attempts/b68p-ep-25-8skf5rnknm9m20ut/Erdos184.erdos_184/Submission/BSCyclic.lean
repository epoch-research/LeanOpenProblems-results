import Submission.BipInterface

/-! Rotation and cutting identities for the two cyclic zips. -/
namespace EG184.BS

private theorem zip_rotate {α : Type*} (f : ℕ → ℕ → α) (w : List ℕ) (k d : ℕ) :
    List.zipWith f (w.rotate k) ((w.rotate k).rotate d) =
      (List.zipWith f w (w.rotate d)).rotate k := by
  rw [List.zipWith_rotate_distrib _ _ _ _ (by simp), List.rotate_rotate,
    List.rotate_rotate, Nat.add_comm k d]

theorem edges_rotate (w : List ℕ) (k : ℕ) :
    cyclicEdges (w.rotate k) = (cyclicEdges w).rotate k :=
  zip_rotate _ w k 1

theorem desc_rotate (w : List ℕ) (k : ℕ) : desc (w.rotate k) = desc w := by
  unfold desc
  rw [zip_rotate]
  exact (List.rotate_perm _ _).count_eq _

theorem edges_eq_ce (w : List ℕ) : (cyclicEdges w).toFinset = ce w := by
  cases w with
  | nil => rfl
  | cons x a =>
    have h := List.zipWith_append (f := fun p q : ℕ => s(p,q))
      (l₁ := x :: a) (l₁' := [x]) (l₂ := a ++ [x]) (l₂' := []) (by simp)
    simpa [ce, pe, cyclicEdges] using congrArg List.toFinset h.symm

/-- Cutting the word at two occurrences of `x` does not even change its
ordered edge list, when the first occurrence is at the head. -/
theorem edges_cut (x : ℕ) (a b : List ℕ) :
    cyclicEdges ((x :: a) ++ (x :: b)) = cyclicEdges (x :: a) ++ cyclicEdges (x :: b) := by
  have h := List.zipWith_append (f := fun p q : ℕ => s(p,q))
    (l₁ := x :: a) (l₁' := x :: b) (l₂ := a ++ [x]) (l₂' := b ++ [x]) (by simp)
  simpa [cyclicEdges, List.append_assoc] using h

private def score (p t : List ℕ) : ℕ :=
  (List.zipWith (fun a b : ℕ => decide (b < a)) p t).count true

private theorem score_append {p q t s : List ℕ} (hl : p.length = t.length) :
    score (p ++ q) (t ++ s) = score p t + score q s := by
  simp [score, List.zipWith_append hl]

private theorem score_snoc (p t : List ℕ) (hl : p.length = t.length + 1) (v : ℕ) :
    score p (t ++ [v]) = score p.dropLast t + (if v < p.getLastD 0 then 1 else 0) := by
  induction p using List.reverseRecOn with
  | nil => simp at hl
  | append_singleton p u _ =>
    have h : p.length = t.length := by simpa using hl
    rw [score_append h]
    simp [score, List.count_cons]

/-- Only the two comparisons centered at `x` change. Swapping their
right-hand entries can create one extra descent, but cannot create two. -/
theorem desc_cut (x u v : ℕ) (a b : List ℕ) :
    desc (x :: u :: a) + desc (x :: v :: b) ≤ desc ((x :: u :: a) ++ (x :: v :: b)) + 1 := by
  let p := x :: u :: a
  let q := x :: v :: b
  let t := a ++ [x]
  let s := b ++ [x]
  have hp : p.rotate 2 = t ++ [u] := by simp [p, t, List.append_assoc]
  have hq : q.rotate 2 = s ++ [v] := by simp [q, s, List.append_assoc]
  have hrot : (p ++ q).rotate 2 = (t ++ [v]) ++ (s ++ [u]) := by
    simp [p, q, t, s, List.append_assoc]
  have hpt : p.length = t.length + 1 := by simp [p, t]
  have hqs : q.length = s.length + 1 := by simp [q, s]
  change score p (p.rotate 2) + score q (q.rotate 2) ≤ score (p ++ q) ((p ++ q).rotate 2) + 1
  rw [hp, hq, hrot, score_append (by simpa using hpt : p.length = (t ++ [v]).length)]
  simp only [score_snoc p t hpt, score_snoc q s hqs]
  split_ifs <;> omega

private theorem repeat_parts (w : List ℕ) (h : ¬ w.Nodup) :
    ∃ (r : List ℕ) (x : ℕ) (a b : List ℕ), w = r ++ ((x :: a) ++ (x :: b)) := by
  induction w with
  | nil => simp at h
  | cons y w ih =>
    by_cases hy : y ∈ w
    · obtain ⟨a, b, rfl⟩ := List.append_of_mem hy
      exact ⟨[], y, a, b, rfl⟩
    · obtain ⟨r, x, a, b, hr⟩ := ih (fun hn => h (hn.cons hy))
      exact ⟨y :: r, x, a, b, congrArg (y :: ·) hr⟩

theorem rotate_to_cut {w : List ℕ} (h : ¬ w.Nodup) :
    ∃ (k x : ℕ) (a b : List ℕ), w.rotate k = (x :: a) ++ (x :: b) := by
  obtain ⟨r, x, a, b, rfl⟩ := repeat_parts w h
  exact ⟨r.length, x, a, b ++ r, by simp [List.append_assoc]⟩

end EG184.BS
