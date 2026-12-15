import Submission.Route

namespace EP713.Route
open Finset
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {L M : V} {k m n i : ℕ} {r : Route V}

@[simp] lemma shift_zero (r : Route V) : r.shift 0 = r := by
  simp [shift]

@[simp] lemma shift_shift (r : Route V) (i j : ℕ) : (r.shift i).shift j = r.shift (i+j) := by
  simp [shift, Nat.add_assoc]

@[simp] lemma shift_p (r : Route V) (i j : ℕ) : (r.shift i).p j = r.p (i+j) := rfl
@[simp] lemma shift_c (r : Route V) (i j : ℕ) : (r.shift i).c j = r.c (i+j) := rfl
@[simp] lemma shift_t (r : Route V) (i j : ℕ) : (r.shift i).t j = r.t (i+j) := rfl

@[simp] lemma colors_zero (r : Route V) : r.colors 0 = ∅ := by
  simp [colors]

@[simp] lemma boxes_zero (r : Route V) : r.boxes 0 = ∅ := by
  simp [boxes]

@[simp] lemma positions_zero (r : Route V) : r.positions 0 = {r.p 0} := by
  rw [positions, range_one, image_singleton]

@[simp] lemma support_zero (r : Route V) : r.support 0 = {r.p 0} := by
  simp [support, body]

-- The two ranges overlap by one for positions (d = 1), and not at all for steps (d = 0).
private lemma image_range_split (f : ℕ → V) (m n d : ℕ) :
    (range (m+n+d)).image f = (range (m+d)).image f ∪ (range (n+d)).image (fun j => f (m+j)) := by
  ext v
  simp only [mem_union, mem_image, mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    by_cases hm : j < m
    · exact Or.inl ⟨j, by omega, rfl⟩
    · exact Or.inr ⟨j-m, by omega, congrArg f (Nat.add_sub_of_le (by omega))⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨j, by omega, rfl⟩
    · exact ⟨m+j, by omega, rfl⟩

lemma colors_add (r : Route V) (m n : ℕ) : r.colors (m+n) = r.colors m ∪ (r.shift m).colors n := by
  exact image_range_split r.c m n 0

lemma boxes_add (r : Route V) (m n : ℕ) : r.boxes (m+n) = r.boxes m ∪ (r.shift m).boxes n := by
  exact image_range_split r.t m n 0

lemma positions_add (r : Route V) (m n : ℕ) : r.positions (m+n) = r.positions m ∪ (r.shift m).positions n := by
  exact image_range_split r.p m n 1

lemma body_add (r : Route V) (m n : ℕ) : r.body (m+n) = r.body m ∪ (r.shift m).body n := by
  unfold body
  rw [positions_add, boxes_add, union_union_union_comm]

lemma support_add (r : Route V) (m n : ℕ) : r.support (m+n) = r.support m ∪ (r.shift m).support n := by
  unfold support
  rw [body_add, colors_add, union_union_union_comm]

@[simp] lemma colors_one (r : Route V) : r.colors 1 = {r.c 0} := by
  rw [colors, range_one, image_singleton]

@[simp] lemma boxes_one (r : Route V) : r.boxes 1 = {r.t 0} := by
  rw [boxes, range_one, image_singleton]

@[simp] lemma positions_one (r : Route V) : r.positions 1 = {r.p 0, r.p 1} := by
  rw [positions, range_add_one, range_one, image_insert, image_singleton]
  ext v
  simp [or_comm]

@[simp] lemma support_one (r : Route V) : r.support 1 = {r.p 0, r.p 1, r.t 0, r.c 0} := by
  rw [support, body, positions_one, boxes_one, colors_one]
  ext v
  simp

lemma Neat.sub (h : r.Neat G L M k) (hi : i+n ≤ k) :
    (r.shift i).Neat G (carrier L M i) (carrier M L i) n := by
  have le {j : ℕ} (hj : j ≤ n) : i+j ≤ k := (Nat.add_le_add_left hj i).trans hi
  have lt {j : ℕ} (hj : j < n) : i+j < k := (Nat.add_lt_add_left hj i).trans_le hi
  constructor
  · intro j hj
    have e : carrier (carrier L M i) (carrier M L i) j = carrier L M (i+j) := by
      unfold carrier
      split_ifs <;> first | rfl | omega
    rw [e]
    exact h.on_car _ (le hj)
  · exact fun j hj => h.left _ (lt hj)
  · exact fun j hj => h.right _ (lt hj)
  · exact fun j hj => h.center _ (lt hj)
  · exact fun j l hj hl e => Nat.add_left_cancel (h.pp _ _ (le hj) (le hl) e)
  · exact fun j l hj hl e => Nat.add_left_cancel (h.tt _ _ (lt hj) (lt hl) e)
  · exact fun j l hj hl e => Nat.add_left_cancel (h.cc _ _ (lt hj) (lt hl) e)
  · exact fun j l hj hl => h.pt _ _ (le hj) (lt hl)
  · exact fun j l hj hl => h.pc _ _ (le hj) (lt hl)
  · exact fun j l hj hl => h.tc _ _ (lt hj) (lt hl)
  · intro v hv
    have hvk : v ∈ r.support k := by
      rw [← Nat.add_sub_of_le hi, support_add, support_add r i n]
      exact mem_union_left _ (mem_union_right _ hv)
    obtain ⟨hL, hM⟩ := h.avoid v hvk
    unfold carrier
    split
    · exact ⟨hL, hM⟩
    · exact ⟨hM, hL⟩

end EP713.Route
