import Submission.Basic

/-! # A chord at the end of a simple path

The common path lemma for the separator and the elementary density bound.
If all cycles have fewer than `k` edges (`k ≥ 2`), a neighbor of the first
vertex of a path cannot be far down the path. All graphs here are finsets
of unordered edges; no finiteness of the ambient vertex type is needed.
-/

namespace EG.Sparse

open Finset
variable {V : Type*} [DecidableEq V]

abbrev Adj (E : Edges V) (x y : V) := s(x,y) ∈ E

omit [DecidableEq V] in
theorem adj_symm {E : Edges V} {x y : V} (h : Adj E x y) : Adj E y x := by
  simpa only [Adj, Sym2.eq_swap (a := x) (b := y)] using h

/-- For `2 ≤ k` this forbids precisely the long simple cycles. -/
def Short (E : Edges V) (k : ℕ) : Prop := ∀ C ⊆ E, Good C → C.card < k

theorem Short.mono {E F : Edges V} {k : ℕ} (h : Short E k) (hs : F ⊆ E) : Short F k :=
  fun C hc => h C (hc.trans hs)

private theorem step_edges (x y : V) (l : List V) :
    pedges (x::y::l) = insert s(x,y) (pedges (y::l)) := by simp [pedges]

private theorem ends_mem {x y : V} {l : List V} (h : s(x,y) ∈ pedges l) : x ∈ l ∧ y ∈ l := by
  induction l with
  | nil => simp [pedges] at h
  | cons a t ih =>
    cases t with
    | nil => simp [pedges] at h
    | cons b t =>
      rw [step_edges, mem_insert] at h
      rcases h with he | h
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · exact ⟨List.mem_cons_of_mem _ (ih h).1, List.mem_cons_of_mem _ (ih h).2⟩

private theorem path_card {x : V} {l : List V} (h : (x::l).Nodup) :
    (pedges (x::l)).card = l.length := by
  induction l generalizing x with
  | nil => simp [pedges]
  | cons y l ih =>
    have hn : s(x,y) ∉ pedges (y::l) := fun hm => (List.nodup_cons.mp h).1 (ends_mem hm).1
    rw [step_edges, card_insert_of_notMem hn, ih (List.nodup_cons.mp h).2, List.length_cons]

private theorem path_edges {E : Edges V} {l : List V} (h : l.IsChain (Adj E)) : pedges l ⊆ E := by
  induction l with
  | nil => simp [pedges]
  | cons x l ih =>
    cases l with
    | nil => simp [pedges]
    | cons y t => exact step_edges x y t ▸ insert_subset h.rel (ih h.of_cons)

private theorem path_prefix (l t : List V) : pedges l ⊆ pedges (l++t) := by
  induction l with
  | nil => simp [pedges]
  | cons x l ih =>
    cases l with
    | nil => simp [pedges]
    | cons y l =>
      simp only [List.cons_append, step_edges]
      exact insert_subset_insert _ ih

private theorem chord_distance {E : Edges V} {k : ℕ} (hs : Short E k) (hk : 2 ≤ k)
    {x y : V} {a b : List V} (hd : (x::(a++y::b)).Nodup)
    (hc : (x::(a++y::b)).IsChain (Adj E)) (he : Adj E x y) : a.length + 1 < k := by
  by_contra! h
  let l := a ++ [y]
  have hpre : (x::l) <+: (x::(a++y::b)) := ⟨b, by simp [l]⟩
  have hn := hpre.nodup hd
  have hlen : l.length = a.length+1 := by simp [l]
  have hl : (x::l).getLast? = some y := by
    exact List.getLast?_concat (l := x::a)
  have hchain : ((x::l) ++ [x]).IsChain (Adj E) := (hc.prefix hpre).append (.singleton _) (by
    simpa [hl] using adj_symm he)
  have hg : Good (pedges ((x::l)++[x])) := Or.inr ⟨x, l, hn, by omega, rfl⟩
  have hlt := hs _ (path_edges hchain) hg
  have hle := card_le_card (path_prefix (x::l) [x])
  rw [path_card hn] at hle
  omega

/-- On a simple path `x::(q++t)`, every neighbor of `x` occurring in the
suffix `t` already occurs among its first `k` vertices. -/
theorem short_chord {E : Edges V} {k : ℕ} (hs : Short E k) (hk : 2 ≤ k)
    {x y : V} {q t : List V} (hd : (x::(q++t)).Nodup)
    (hc : (x::(q++t)).IsChain (Adj E)) (he : Adj E x y) (hy : y ∈ t) : y ∈ t.take k := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hy
  have h := chord_distance hs hk (a := q++a) (b := b) (by simpa using hd) (by simpa using hc) he
  simp only [List.length_append] at h
  obtain ⟨j, hj⟩ : ∃ j, k = a.length + (j+1) := ⟨k-a.length-1, by omega⟩
  rw [hj, List.take_length_add_append]; simp

end EG.Sparse
