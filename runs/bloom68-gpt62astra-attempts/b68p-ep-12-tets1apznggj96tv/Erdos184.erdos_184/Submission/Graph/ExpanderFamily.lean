import Submission.Graph.Basic

/-! # Bookkeeping for partial path partitions

A `Cover` remembers a bound on the number of *edges* not yet covered. These
may be paid for at the very end using singleton pieces.
-/

namespace CyclePartition.Expander

open Finset

variable {α β : Type*}

/-- The edges occupied by a family, without multiplicities. -/
def gather (f : α → Edges) : List α → Edges
  | [] => ∅
  | p :: ps => f p ∪ gather f ps

@[simp] theorem gather_nil (f : α → Edges) : gather f [] = ∅ := rfl
@[simp] theorem gather_cons (f : α → Edges) (p : α) (ps : List α) :
    gather f (p :: ps) = f p ∪ gather f ps := rfl

@[simp] theorem gather_append (f : α → Edges) (l m : List α) :
    gather f (l ++ m) = gather f l ∪ gather f m := by
  induction l with
  | nil => simp
  | cons p ps ih => simp [ih, union_assoc]

theorem mem_gather {f : α → Edges} {l : List α} {e : Sym2 ℕ} :
    e ∈ gather f l ↔ ∃ p ∈ l, e ∈ f p := by
  induction l with
  | nil => simp
  | cons p ps ih => simp [ih]

theorem gather_of_splits {E : Edges} {f : α → Edges} {l : List α}
    (h : Splits E (l.map f)) : gather f l = E := by
  ext e
  simp only [mem_gather, h.2 e, List.mem_map]
  constructor
  · rintro ⟨p, hp, he⟩; exact ⟨_, ⟨p,hp,rfl⟩, he⟩
  · rintro ⟨_, ⟨p,hp,rfl⟩, he⟩; exact ⟨p,hp,he⟩

/-- The members use disjoint edges in `E`, missing at most `j` edges. -/
structure Cover (f : α → Edges) (E : Edges) (l : List α) (j : ℕ) : Prop where
  disj : l.Pairwise fun a b => Disjoint (f a) (f b)
  sub : gather f l ⊆ E
  miss : (E \ gather f l).card ≤ j

theorem Cover.member {f : α → Edges} {E l j} (h : Cover f E l j) {p} (hp : p ∈ l) :
    f p ⊆ E := fun _ he => h.sub (mem_gather.mpr ⟨p,hp,he⟩)

theorem Cover.mono {f : α → Edges} {E l j k} (h : Cover f E l j) (hjk : j ≤ k) :
    Cover f E l k := { h with miss := h.miss.trans hjk }

theorem Cover.empty (f : α → Edges) (E : Edges) {j : ℕ} (h : E.card ≤ j) : Cover f E [] j :=
  ⟨.nil, empty_subset _, by simpa using h⟩

theorem Cover.one (f : α → Edges) (a : α) : Cover f (f a) [a] 0 := by
  exact ⟨by simp, by simp, by simp⟩

private theorem union_miss (E F A B : Edges) :
    ((E ∪ F) \ (A ∪ B)).card ≤ (E \ A).card + (F \ B).card := by
  apply le_trans (b := ((E \ A) ∪ (F \ B)).card) _ (card_union_le ..)
  apply card_le_card
  intro e he
  simp only [mem_sdiff, mem_union] at he ⊢
  tauto

theorem Cover.append {f : α → Edges} {E F l m j k} (h : Cover f E l j) (g : Cover f F m k)
    (hd : Disjoint E F) : Cover f (E ∪ F) (l ++ m) (j + k) := by
  refine ⟨List.pairwise_append.mpr ⟨h.disj, g.disj, fun a ha b hb =>
    hd.mono (h.member ha) (g.member hb)⟩, ?_, ?_⟩
  · rw [gather_append]; exact union_subset_union h.sub g.sub
  · rw [gather_append]; exact (union_miss ..).trans (Nat.add_le_add h.miss g.miss)

private theorem gather_map_sub (f : α → Edges) (g : β → Edges) (t : α → β)
    (hs : ∀ a, g (t a) ⊆ f a) (l : List α) : gather g (l.map t) ⊆ gather f l := by
  intro e he
  obtain ⟨_, hm, he⟩ := mem_gather.mp he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
  exact mem_gather.mpr ⟨p,hp,hs p he⟩

private theorem trimmed_miss (f : α → Edges) (g : β → Edges) (t : α → β) (b : ℕ)
    (ht : ∀ p, (f p \ g (t p)).card ≤ b) (l : List α) :
    (gather f l \ gather g (l.map t)).card ≤ b*l.length := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons, gather_cons, gather_cons, List.length_cons, Nat.mul_succ]
    exact (union_miss ..).trans ((Nat.add_le_add (ht p) ih).trans_eq (Nat.add_comm ..))

/-- Trimming at most `b` edges per member increases the uncovered edge budget
by at most `b` times the size of the family. -/
theorem Cover.trim {f : α → Edges} {E l j} (h : Cover f E l j) (g : β → Edges) (t : α → β)
    (b : ℕ) (hs : ∀ a, g (t a) ⊆ f a) (ht : ∀ a, (f a \ g (t a)).card ≤ b) :
    Cover g E (l.map t) (j + b*l.length) := by
  refine ⟨List.pairwise_map.mpr (h.disj.imp fun {a b} hd => hd.mono (hs a) (hs b)),
    (gather_map_sub f g t hs l).trans h.sub, ?_⟩
  have hsub : E \ gather g (l.map t) ⊆ (E \ gather f l) ∪ (gather f l \ gather g (l.map t)) := by
    intro e he
    simp only [mem_sdiff, mem_union] at he ⊢
    tauto
  exact (card_le_card hsub).trans ((card_union_le ..).trans
    (Nat.add_le_add h.miss (trimmed_miss f g t b ht l)))

/-- A common vertex at which two lists of consecutive edges are concatenated. -/
theorem edges_glue (p : List ℕ) (x : ℕ) (q : List ℕ) :
    pathEdges (p ++ x :: q) = pathEdges (p ++ [x]) ∪ pathEdges (x :: q) := by
  induction p with
  | nil => simp [pathEdges]
  | cons a p ih =>
    cases p with
    | nil => simp [pathEdges]
    | cons b p =>
      have hcons (z w : ℕ) (l : List ℕ) : pathEdges (z :: w :: l) = insert s(z,w) (pathEdges (w :: l)) := by
        simp [pathEdges]
      simp only [List.cons_append, hcons] at ih ⊢
      rw [ih, insert_union]

end CyclePartition.Expander
