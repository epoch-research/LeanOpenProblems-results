import Submission.Basic

/-! # Edges and descents of circular vertex words -/

namespace EG.Tours

variable {V I : Type*}

private theorem ring_zip (w : List V) : ring w = w.zipWith Sym2.mk (w.rotate 1) := by
  have aux (a b : V) (l : List V) : links ((b :: l) ++ [a]) =
      (b :: l).zipWith Sym2.mk (l ++ [a]) := by
    induction l generalizing b with
    | nil => rfl
    | cons c l ih => exact congrArg (s(b,c) :: ·) (ih c)
  cases w with
  | nil => rfl
  | cons a l => simpa [ring] using aux a a l

private theorem rotateLeft_eq_rotate (l : List I) (n : ℕ) : l.rotateLeft n = l.rotate n := by
  rw [List.rotateLeft]
  split_ifs with h
  · rcases l with _ | ⟨x, _ | ⟨y, t⟩⟩
    · simp
    · simp
    · simp at h
  · exact List.rotate_eq_drop_append_take_mod.symm

/-- Projecting an orbit to source vertices gives exactly the consecutive
source-successor edges, including the closing edge. -/
theorem word_ring (src : I → V) (p : I → I) {l : List I} (h : l.rotate 1 = l.map p) :
    ring (l.map src) = l.map fun i => s(src i, src (p i)) := by
  rw [ring_zip, ← List.map_rotate, h, List.map_map, List.zipWith_map, List.zipWith_self]
  rfl

/-- Two-place descents of the projected orbit are counted on its indices. -/
theorem word_desc [LinearOrder V] (src : I → V) (p : I → I) {l : List I}
    (h : l.rotate 1 = l.map p) :
    desc (l.map src) = l.countP fun i => decide (src (p (p i)) < src i) := by
  have h2 : (l.map src).rotate 2 = l.map (fun i => src (p (p i))) := calc
    _ = ((l.rotate 1).rotate 1).map src := by rw [List.rotate_rotate, List.map_rotate]
    _ = _ := by rw [h, ← List.map_rotate, h]; simp only [List.map_map, Function.comp_def]
  rw [desc, rotateLeft_eq_rotate, h2]
  change ((l.map src).zipWith Prod.mk _).countP _ = _
  rw [List.zipWith_map, List.zipWith_self, List.countP_map]
  rfl

end EG.Tours
