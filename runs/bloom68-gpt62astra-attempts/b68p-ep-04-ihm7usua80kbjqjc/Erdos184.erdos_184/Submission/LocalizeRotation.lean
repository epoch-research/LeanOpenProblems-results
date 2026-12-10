import Submission.Interface

/-! Longest simple paths and fixed-end Pósa rotations. Lists are written with the
*moving* end first, so one rotation reverses the part strictly before the pivot. -/

namespace EG.Localization
open SimpleGraph Finset
variable {V : Type*} {G : SimpleGraph V} {P Q : List V}

/-- A simple path of maximum length in a graph with at least one edge. Lengths
here count vertices, not edges. -/
structure Longest (G : SimpleGraph V) (P : List V) : Prop where
  nodup : P.Nodup
  chain : P.IsChain G.Adj
  two_le : 2 ≤ P.length
  maximal : ∀ Q : List V, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ P.length

theorem exists_longest [Fintype V] [Fintype G.edgeSet] (hE : G.edgeFinset.Nonempty) : ∃ P, Longest G P := by
  classical
  obtain ⟨a, b, hab⟩ := ne_bot_iff_exists_adj.mp (edgeFinset_nonempty.mp hE)
  let good (n : ℕ) := ∃ L : List V, L.Nodup ∧ L.IsChain G.Adj ∧ L.length = n
  have nd : [a, b].Nodup := by simp [hab.ne]
  have bot : good 2 := ⟨[a, b], nd, List.isChain_pair.mpr hab, rfl⟩
  have bound : 2 ≤ Fintype.card V := nd.length_le_card
  obtain ⟨P, hd, hc, he⟩ := Nat.findGreatest_spec (P := good) bound bot
  refine ⟨P, hd, hc, ?_, ?_⟩
  · rw [he]; exact Nat.le_findGreatest bound bot
  · intro Q hQ hQ'; rw [he]
    exact Nat.le_findGreatest hQ.length_le_card ⟨Q, hQ, hQ', rfl⟩

/-- Paths obtained by finitely many rotations of `P`, fixing its last vertex.
Reversing a singleton prefix is allowed (it gives back the same path). -/
inductive Reach (G : SimpleGraph V) (P : List V) : List V → Prop
  | start : Reach G P P
  | turn {L : List V} {b : V} {T : List V} (h : Reach G P (L ++ b :: T))
      (hne : L ≠ []) (hb : G.Adj (L.head hne) b) : Reach G P (L.reverse ++ b :: T)

theorem Reach.perm (h : Reach G P Q) : Q.Perm P := by
  induction h with
  | start => rfl
  | @turn L b T _ _ _ ih => exact ((L.reverse_perm).append_right (b :: T)).trans ih

/-- All edges within either piece persist. To obtain a chain after a rotation
we need only check the new junction between the old head and the pivot. -/
theorem chain_turn {R : V → V → Prop} (sym : ∀ ⦃a b⦄, R a b → R b a)
    {L : List V} {b : V} {T : List V} (h : (L ++ b :: T).IsChain R) (hne : L ≠ [])
    (hb : R (L.head hne) b) : (L.reverse ++ b :: T).IsChain R := by
  apply (List.isChain_reverse.mpr (h.left_of_append.imp fun {_ _} hh => sym hh)).append h.right_of_append
  simpa [List.head?_eq_some_head hne] using hb

theorem Reach.chain (h : Reach G P Q) (hp : P.IsChain G.Adj) : Q.IsChain G.Adj := by
  induction h with
  | start => exact hp
  | turn _ hne hb ih => exact chain_turn (fun {_ _} hh => G.adj_symm hh) ih hne hb

theorem Reach.longest (h : Reach G P Q) (hp : Longest G P) : Longest G Q := by
  refine ⟨h.perm.nodup_iff.mpr hp.nodup, h.chain hp.chain, ?_, ?_⟩
  · rw [h.perm.length_eq]; exact hp.two_le
  · rw [h.perm.length_eq]; exact hp.maximal

/-- Maximality forbids any neighbor of the head off the path. Looplessness
then puts every such neighbor in the tail, so it can be used as a pivot. -/
theorem Longest.neighbor_in_tail {a b : V} {l : List V} (hp : Longest G (a :: l))
    (hab : G.Adj a b) : b ∈ l := by
  by_contra hn
  have hout : b ∉ a :: l := by simp [hab.ne.symm, hn]
  have := hp.maximal (b :: a :: l) (List.nodup_cons.mpr ⟨hout, hp.nodup⟩)
    (.cons_cons hab.symm hp.chain)
  simp at this

variable [Fintype V]

open scoped Classical in
/-- The heads reachable from the original path. -/
noncomputable def ends (G : SimpleGraph V) (P : List V) : Finset V :=
  univ.filter fun a => ∃ l, Reach G P (a :: l)

@[simp] theorem mem_ends {a : V} : a ∈ ends G P ↔ ∃ l, Reach G P (a :: l) := by simp [ends]

theorem Reach.head_mem (h : Reach G P Q) (hn : Q ≠ []) : Q.head hn ∈ ends G P := by
  exact mem_ends.mpr ⟨Q.tail, by rwa [List.cons_head_tail]⟩

theorem Longest.ends_nonempty (hp : Longest G P) : (ends G P).Nonempty := by
  have hn : P ≠ [] := by intro he; simpa [he] using hp.two_le
  exact ⟨_, (Reach.start (G := G) (P := P)).head_mem hn⟩

theorem Longest.end_has_neighbor (hp : Longest G P) {a : V} (ha : a ∈ ends G P) :
    ∃ b, G.Adj a b := by
  obtain ⟨l, hr⟩ := mem_ends.mp ha
  have hQ := hr.longest hp
  cases l with
  | nil => simpa using hQ.two_le
  | cons b l => exact ⟨b, hQ.chain.rel⟩

/-- Both vertices at the moving ends before and after a rotation belong to `ends`. -/
theorem turn_ends {L : List V} {b : V} {T : List V} (h : Reach G P (L ++ b :: T))
    (hn : L ≠ []) (hb : G.Adj (L.head hn) b) :
    L.head hn ∈ ends G P ∧ L.getLast hn ∈ ends G P := by
  have hn' : L.reverse ≠ [] := by simpa using hn
  constructor
  · simpa only [List.head_append_left hn] using h.head_mem (by simp)
  · simpa only [List.head_append_left hn', List.head_reverse] using
      (h.turn hn hb).head_mem (by simp)

end EG.Localization
