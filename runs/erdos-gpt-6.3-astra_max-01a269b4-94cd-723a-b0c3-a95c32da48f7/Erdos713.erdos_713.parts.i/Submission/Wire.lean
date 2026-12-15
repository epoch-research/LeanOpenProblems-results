import Submission.Trace

namespace EP713
open Finset
open scoped Classical
variable {V : Type} {F : Canvas V}

private lemma pts_explicit (s : Stroke V) :
    s.pts = {s.p 0, s.p 1, s.p 2, s.p 3, s.p 4, s.p 5, s.p 6, s.p 7,
      s.p 8, s.p 9, s.p 10, s.p 11, s.p 12} := by
  unfold Stroke.pts
  rw [@range_add_one 12, @range_add_one 11, @range_add_one 10, @range_add_one 9,
    @range_add_one 8, @range_add_one 7, @range_add_one 6, @range_add_one 5,
    @range_add_one 4, @range_add_one 3, @range_add_one 2, @range_add_one 1,
    @range_add_one 0, range_zero]
  dnorm

/-- Read the six forks in order, traversing every other fork backwards. -/
theorem Puzzle.stroke (H : Puzzle F) : ∃ s : Stroke V, s.Good F := by
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12,
    a, b, c, e, f, g, h0, h1, h2, h3, h4, h5, hr⟩ := H
  let s : Stroke V := {
    p := fun
      | 0 => p0
      | 1 => p1
      | 2 => p2
      | 3 => p3
      | 4 => p4
      | 5 => p5
      | 6 => p6
      | 7 => p7
      | 8 => p8
      | 9 => p9
      | 10 => p10
      | 11 => p11
      | _ => p12
    label := fun k => match k.1.val, k.2 with
      | 0, false => a
      | 0, true => b
      | 1, false => c
      | 1, true => e
      | _, false => f
      | _, true => g }
  have ht : s.Trace F := by
    intro i hi
    interval_cases i
    · exact h0.left
    · exact h0.right
    · exact h1.right
    · exact h1.left
    · exact h2.left
    · exact h2.right
    · exact h3.right
    · exact h3.left
    · exact h4.left
    · exact h4.right
    · exact h5.right
    · exact h5.left
  refine ⟨s, ht, ?_⟩
  rw [pts_explicit]
  exact hr

end EP713
