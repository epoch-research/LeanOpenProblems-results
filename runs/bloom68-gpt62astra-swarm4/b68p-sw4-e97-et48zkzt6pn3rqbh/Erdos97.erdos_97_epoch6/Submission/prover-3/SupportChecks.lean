import Submission.SupportData
import Submission.SupportGeometry

/-! Per-row checks giving enclosure, inter-packet strict support, and adjacent
comparisons with a common margin. All tests are integer comparisons. -/

namespace E97.Packet

def xx (c : Fin 4) (k : Fin 1024) : ℤ := XYx (label c k)
def yy (c : Fin 4) (k : Fin 1024) : ℤ := XYy (label c k)

def Box.has (t : Box) (x y : ℤ) := t.xl ≤ x ∧ x ≤ t.xr ∧ t.yb ≤ y ∧ y ≤ t.yt
instance (t : Box) (x y : ℤ) : Decidable (t.has x y) := by unfold Box.has; infer_instance

def Box.upper (t : Box) (a b : ℤ) := (a * (if 0 ≤ a then t.xr else t.xl)) + (b * (if 0 ≤ b then t.yt else t.yb))

theorem Box.upper_bound (t : Box) {x y : ℤ} (h : t.has x y) (a b : ℤ) : score a b x y ≤ t.upper a b := by
  apply add_le_add
  · split_ifs with ha
    · exact mul_le_mul_of_nonneg_left h.2.1 ha
    · exact mul_le_mul_of_nonpos_left h.1 (le_of_not_ge ha)
  · split_ifs with hb
    · exact mul_le_mul_of_nonneg_left h.2.2.2 hb
    · exact mul_le_mul_of_nonpos_left h.2.2.1 (le_of_not_ge hb)

def adj (c : Fin 4) (k l : Fin 1024) := xx c k ≤ xx c l ∧ horiz c k ≤ horiz c l ∧
  score (horiz c k) (vert c) (xx c l) (yy c l) + margin < score (horiz c k) (vert c) (xx c k) (yy c k) ∧
  score (horiz c l) (vert c) (xx c k) (yy c k) + margin < score (horiz c l) (vert c) (xx c l) (yy c l)
instance (c : Fin 4) (k l : Fin 1024) : Decidable (adj c k l) := by unfold adj; infer_instance

def chk (c : Fin 4) (k : Fin 1024) :=
  (box c).has (xx c k) (yy c k) ∧ 2*(|horiz c k| + |vert c|) ≤ margin ∧
  (∀ d : Fin 4, d ≠ c → (box d).upper (horiz c k) (vert c) + margin < score (horiz c k) (vert c) (xx c k) (yy c k)) ∧
  (k.val+1 < 1024 → adj c k (k+1))
instance (c : Fin 4) (k : Fin 1024) : Decidable (chk c k) := by unfold chk; infer_instance

def slot (j k : Fin 32) : Fin 1024 := ⟨32*j.val+k.val, by omega⟩

end E97.Packet
