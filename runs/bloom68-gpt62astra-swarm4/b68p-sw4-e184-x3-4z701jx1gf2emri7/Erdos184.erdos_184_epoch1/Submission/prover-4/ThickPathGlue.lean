import Submission.Base

/-! # Edge bounds and gluing for path words -/

namespace E184.Thick

/-- Both endpoints of any edge traversed by a word occur in that word. -/
theorem endpoints_of_mem_pedges {x y : ℕ} {p : List ℕ} (he : s(x,y) ∈ pedges p) :
    x ∈ p ∧ y ∈ p := by
  induction p with
  | nil => simp at he
  | cons a p ih =>
    cases p with
    | nil => simp at he
    | cons b p =>
      rw [pedges_cons_cons, Finset.mem_insert] at he
      rcases he with h | h
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · exact ⟨List.mem_cons_of_mem _ (ih h).1, List.mem_cons_of_mem _ (ih h).2⟩

private theorem nbrs_head_le_one (W : Nodes) {a : ℕ} {p : List ℕ} (hn : (a :: p).Nodup) :
    (nbrs W (pedges (a :: p)) a).card ≤ 1 := by
  cases p with
  | nil => simp [nbrs]
  | cons b p =>
    suffices hs : nbrs W (pedges (a :: b :: p)) a ⊆ {b} by simpa using Finset.card_le_card hs
    intro z hz
    have he := (Finset.mem_filter.mp hz).2
    rw [pedges_cons_cons, Finset.mem_insert] at he
    rcases he with h | h
    · exact Finset.mem_singleton.mpr (Sym2.congr_right.mp h)
    · exact ((List.nodup_cons.mp hn).1 (endpoints_of_mem_pedges h).1).elim

/-- A simple path contributes at most two neighbors at any vertex, even if `W`
is not the vertex set of the path. -/
theorem nbrs_pedges_le_two (W : Nodes) {p : List ℕ} (hn : p.Nodup) (x : ℕ) :
    (nbrs W (pedges p) x).card ≤ 2 := by
  induction p with
  | nil => simp [nbrs]
  | cons a p ih =>
    cases p with
    | nil => simp [nbrs]
    | cons b p =>
      by_cases hxa : x = a
      · subst x
        exact (nbrs_head_le_one W hn).trans (by decide)
      have ht := (List.nodup_cons.mp hn).2
      -- Away from `a`, the only new adjacency relative to the tail is `b` to `a`.
      have cover {z : ℕ} (hz : z ∈ nbrs W (pedges (a :: b :: p)) x) :
          (x = b ∧ z = a) ∨ z ∈ nbrs W (pedges (b :: p)) x := by
        obtain ⟨hzW, he⟩ := Finset.mem_filter.mp hz
        rw [pedges_cons_cons, Finset.mem_insert] at he
        rcases he with h | h
        · rcases Sym2.eq_iff.mp h with h | h
          · exact (hxa h.1).elim
          · exact Or.inl h
        · exact Or.inr (Finset.mem_filter.mpr ⟨hzW, h⟩)
      by_cases hxb : x = b
      · subst x
        have hs : nbrs W (pedges (a :: b :: p)) b ⊆ insert a (nbrs W (pedges (b :: p)) b) :=
          fun _ hz => Finset.mem_insert.mpr ((cover hz).imp And.right id)
        exact (Finset.card_le_card hs).trans ((Finset.card_insert_le ..).trans
          (Nat.add_le_add_right (nbrs_head_le_one W ht) 1))
      · have hs : nbrs W (pedges (a :: b :: p)) x ⊆ nbrs W (pedges (b :: p)) x :=
          fun _ hz => (cover hz).resolve_left (fun h => hxb h.1)
        exact (Finset.card_le_card hs).trans (ih ht)

private theorem length_wordEdges : ∀ p : List ℕ, (wordEdges p).length = p.length - 1
  | [] => rfl
  | [_] => rfl
  | a :: b :: p => by simp [length_wordEdges (b :: p)]

/-- A word traverses at most one distinct edge per consecutive pair. -/
theorem pedges_card_length {p : List ℕ} : (pedges p).card ≤ p.length - 1 :=
  (List.toFinset_card_le (wordEdges p)).trans_eq (length_wordEdges p)

private theorem split_ends {p : List ℕ} {x y : ℕ} (hx : p.head? = some x)
    (hy : p.getLast? = some y) (hxy : x ≠ y) : ∃ m, p = (x :: m) ++ [y] := by
  obtain ⟨u, rfl⟩ := List.getLast?_eq_some_iff.mp hy
  cases u with
  | nil => exact (hxy (Option.some.inj hx).symm).elim
  | cons a u => exact ⟨u, by rw [show a = x from Option.some.inj hx]⟩

/-- Splitting a word at a joint preserves every traversed edge. -/
private theorem pedges_joint (u : List ℕ) (z : ℕ) (v : List ℕ) :
    pedges (u ++ z :: v) = pedges (u ++ [z]) ∪ pedges (z :: v) := by
  suffices h : wordEdges (u ++ z :: v) = wordEdges (u ++ [z]) ++ wordEdges (z :: v) by
    simp only [pedges, h, List.toFinset_append]
  induction u with
  | nil => rfl
  | cons a u ih =>
    cases u with
    | nil => rfl
    | cons b u => exact congrArg (s(a,b) :: ·) ih

/-- Two simple paths in opposite directions form a cycle when they meet only
at their ends and have disjoint edge sets. -/
theorem close_two_words {p q : List ℕ} {x y : ℕ} (hp : p.Nodup) (hq : q.Nodup)
    (hx : p.head? = some x) (hy : p.getLast? = some y)
    (hz : q.head? = some y) (hw : q.getLast? = some x) (hxy : x ≠ y)
    (hd : Disjoint (pedges p) (pedges q))
    (hinter : ∀ z ∈ p, z ∈ q → z = x ∨ z = y) : CyclePiece (pedges p ∪ pedges q) := by
  obtain ⟨m, rfl⟩ := split_ends hx hy hxy
  obtain ⟨n, rfl⟩ := split_ends hz hw hxy.symm
  refine ⟨(x :: m) ++ (y :: n), ?_, ?_, ?_⟩
  · apply List.nodup_append'.mpr
    refine ⟨hp.of_append_left, hq.of_append_left, ?_⟩
    intro z hm hn
    rcases hinter z (List.mem_append_left _ hm) (List.mem_append_left _ hn) with rfl | rfl
    · exact (List.nodup_append'.mp hq).2.2 hn (by simp)
    · exact (List.nodup_append'.mp hp).2.2 hm (by simp)
  · -- If both interiors were empty, the two words would use the same undirected edge.
    by_contra! h
    simp only [List.length_append, List.length_cons] at h
    obtain rfl : m = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : n = [] := List.length_eq_zero_iff.mp (by omega)
    have hmem : s(x,y) ∈ pedges [x,y] := by simp
    exact Finset.disjoint_left.mp hd hmem (by rw [Sym2.eq_swap]; simp)
  · change _ = pedges (((x :: m) ++ (y :: n)) ++ [x])
    rw [List.append_assoc]
    exact (pedges_joint (x :: m) y (n ++ [x])).symm

/-- A piece is itself a one-element partition. -/
theorem hasParts_of_piece {e : Edges} (h : Piece e) : HasParts e 1 :=
  ⟨[e], ⟨by simp, by simp⟩, by simpa using h, le_rfl⟩

end E184.Thick
