import Submission.PathState

/-! # Rotation of the prefix of a simple path -/

namespace E184

/-- Joining two nonempty words adds just the edge between their abutting endpoints. -/
private theorem rotate_join (b : List ℕ) (x : ℕ) (a : List ℕ) {w : ℕ}
    (hw : b.getLast? = some w) :
    pedges (b ++ x :: a) = insert s(x,w) (pedges b ∪ pedges (x :: a)) := by
  induction b with
  | nil => simp at hw
  | cons v b ih =>
    cases b with
    | nil =>
      obtain rfl : v = w := by simpa using hw
      simp [Sym2.eq_swap (a := v) (b := x)]
    | cons u b =>
      have h := ih (by simpa only [List.getLast?_cons_cons] using hw)
      simp only [List.cons_append, pedges_cons_cons, Finset.insert_union] at h ⊢
      rw [h, Finset.insert_comm]

private theorem rotate_reverse (b : List ℕ) : pedges b.reverse = pedges b := by
  induction b with
  | nil => rfl
  | cons v b ih =>
    cases b with
    | nil => rfl
    | cons u b =>
      rw [List.reverse_cons, rotate_join _ v [] (w := u) (by simp)]
      simp only [ih, pedges_singleton, Finset.union_empty, pedges_cons_cons]

private theorem rotate_endpoints {p : List ℕ} {x y : ℕ} (he : s(x,y) ∈ pedges p) :
    x ∈ p ∧ y ∈ p := by
  induction p with
  | nil => simp at he
  | cons u p ih =>
    cases p with
    | nil => simp at he
    | cons v p =>
      rw [pedges_cons_cons, Finset.mem_insert] at he
      rcases he with h | h
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · exact ⟨List.mem_cons_of_mem _ (ih h).1, List.mem_cons_of_mem _ (ih h).2⟩

theorem pathRotate : PathRotate := by
  intro p x z hp hz hx hxz hmissing
  obtain ⟨b, a, rfl⟩ := List.append_of_mem hx
  have hb : b ≠ [] := by
    rintro rfl
    exact hxz (by simpa using hz)
  rw [List.head?_append_of_ne_nil _ hb] at hz
  let w := b.getLast hb
  have hw : b.getLast? = some w := List.getLast?_eq_some_getLast hb
  have hwb : w ∈ b := List.getLast_mem hb
  have hxr : x ∈ x :: a := List.mem_cons_self
  have dis := (List.nodup_append.mp hp).2.2
  -- The joining edge cannot already occur inside either of the two pieces.
  have hfresh : s(x,w) ∉ pedges b ∪ pedges (x :: a) := by
    intro he
    rcases Finset.mem_union.mp he with he | he
    · exact dis x (rotate_endpoints he).1 x hxr rfl
    · exact dis w hwb w (rotate_endpoints he).2 rfl
  have hold := rotate_join b x a hw
  have hedge : s(x,w) ∈ pedges (b ++ x :: a) := by
    rw [hold]
    exact Finset.mem_insert_self ..
  refine ⟨b.reverse ++ x :: a, w, (List.reverse_perm b).append_right _, ?_, ?_,
    dis w hwb x hxr, ?_, hedge, ?_⟩
  · simp [hw]
  · simp only [List.getLast?_append_cons]
  · intro hwz
    exact hmissing (hwz ▸ hedge)
  · rw [rotate_join b.reverse x a (w := z) (by simpa using hz), rotate_reverse, hold,
      Finset.erase_insert hfresh]

end E184
