import FormalConjecturesUtil

/-!
# Finite counting for a scanner with a reserved neighbor

A `State G` consists of a missing root and a word of the other vertices cut at
an adjacent marker. Its `left` field is in **scan order** (nearest first);
`State.word` restores the original word order. Transition proofs need only
preserve adjacency, distinctness and length, not a particular enumeration.
-/

namespace ScannerCount

variable {V : Type*} [Fintype V]

/-- A permutation of the non-root vertices, cut at a neighbor of the root. -/
@[ext] structure State (G : SimpleGraph V) where
  root : V
  left : List V
  mark : V
  right : List V
  adj : G.Adj root mark
  nodup : (root :: (left.reverse ++ mark :: right)).Nodup
  length_eq : (root :: (left.reverse ++ mark :: right)).length = Fintype.card V

variable {G : SimpleGraph V}

/-- The original word, excluding the root, in ordinary (not scan) order. -/
def State.word (s : State G) : List V := s.left.reverse ++ s.mark :: s.right

/-- No neighbor of the root precedes the marker in the word. -/
def State.FirstFail (s : State G) : Prop := ∀ x ∈ s.left, ¬ G.Adj s.root x

/-- Distinctness and the right length characterize full enumeration. -/
theorem perm_univ_iff {w : List V} :
    w.Perm Finset.univ.toList ↔ w.Nodup ∧ w.length = Fintype.card V := by
  classical
  constructor
  · intro h
    exact ⟨h.nodup_iff.mpr (Finset.nodup_toList _), h.length_eq.trans (by simp)⟩
  · rintro ⟨hn, hl⟩
    apply List.perm_of_nodup_nodup_toFinset_eq hn (Finset.nodup_toList _)
    rw [Finset.toList_toFinset, ← Finset.card_eq_iff_eq_univ, List.toFinset_card_of_nodup hn]
    exact hl

/-- An ordinary permutation of the vertices other than `u`, without a cut. -/
abbrev RootWord (u : V) :=
  {w : List V // (u :: w).Nodup ∧ (u :: w).length = Fintype.card V}

/-- Exactly the non-root vertices occur in a `RootWord`. -/
theorem RootWord.mem_iff_ne {u v : V} (w : RootWord u) : v ∈ w.val ↔ v ≠ u := by
  constructor
  · rintro h rfl
    exact w.property.1.notMem h
  · intro h
    have hm : v ∈ u :: w.val := (perm_univ_iff.mpr w.property).mem_iff.mpr (by simp)
    exact (List.mem_cons.mp hm).resolve_left h

/-- Equivalently, a state's full list permutes any fixed enumeration `univ.toList`. -/
theorem State.perm (s : State G) : (s.root :: s.word).Perm Finset.univ.toList :=
  perm_univ_iff.mpr ⟨s.nodup, s.length_eq⟩

/-- Forget the cut but keep the missing root. -/
def State.rootWord (s : State G) : RootWord s.root := ⟨s.word, s.nodup, s.length_eq⟩

theorem State.mem_word_iff {v : V} (s : State G) : v ∈ s.word ↔ v ≠ s.root :=
  RootWord.mem_iff_ne s.rootWord

/-- The word and the two endpoints determine the cut uniquely. -/
theorem State.ext_of_root_mark_word {s t : State G} (hr : s.root = t.root)
    (hm : s.mark = t.mark) (hw : s.word = t.word) : s = t := by
  have hn : t.mark ∉ s.left.reverse ++ s.right :=
    hm ▸ (List.nodup_middle.mp s.nodup.of_cons).notMem
  have parts := (List.append_cons_inj_of_notMem
    (fun h => hn (List.mem_append_left _ h)) (fun h => hn (List.mem_append_right _ h))).mp hw
  exact State.ext hr (List.reverse_inj.mp parts.1) hm parts.2.2

/-- An oriented edge selects both the missing root and the marker; only the
order of the remaining word needs to be recorded. -/
def State.dartWord (s : State G) : Σ d : G.Dart, RootWord d.fst :=
  ⟨⟨(s.root, s.mark), s.adj⟩, s.rootWord⟩

/-- Encode the state as an oriented edge and an arbitrary unmarked word at its
root. To decode, cut the word at the unique occurrence of the other endpoint. -/
noncomputable def stateEquivDartWord (G : SimpleGraph V) :
    State G ≃ Σ d : G.Dart, RootWord d.fst := by
  apply Equiv.ofBijective State.dartWord
  constructor
  · intro s t h
    exact State.ext_of_root_mark_word
      (congrArg (fun p => p.1.fst) h) (congrArg (fun p => p.1.snd) h)
      (congrArg (fun p => p.2.val) h)
  · rintro ⟨d, w⟩
    obtain ⟨pre, post, hw, -⟩ := List.eq_append_cons_of_mem
      ((RootWord.mem_iff_ne w).mpr d.snd_ne_fst)
    let s : State G := {
      root := d.fst, left := pre.reverse, mark := d.snd, right := post, adj := d.adj
      nodup := by simpa only [List.reverse_reverse, ← hw] using w.property.1
      length_eq := by simpa only [List.reverse_reverse, ← hw] using w.property.2 }
    refine ⟨s, Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))⟩
    simpa only [s, State.dartWord, State.rootWord, State.word, List.reverse_reverse] using hw.symm

/-- A root word permutes the enumeration obtained by erasing its root. -/
theorem rootWord_iff_perm_erase [DecidableEq V] (u : V) (w : List V) :
    (u :: w).Nodup ∧ (u :: w).length = Fintype.card V ↔
      w.Perm (Finset.univ.erase u).toList := by
  have hp : (Finset.univ : Finset V).toList.Perm (u :: (Finset.univ.erase u).toList) := by
    simpa only [Finset.insert_erase (Finset.mem_univ u)] using
      (Finset.toList_insert (s := Finset.univ.erase u) (a := u) (by simp))
  rw [← perm_univ_iff]
  exact ⟨fun h => (h.trans hp).cons_inv, fun h => (h.cons u).trans hp.symm⟩

noncomputable instance (u : V) : Fintype (RootWord u) := by
  classical
  refine Fintype.subtype (Finset.univ.erase u).toList.permutations.toFinset ?_
  intro w
  simp only [List.mem_toFinset, List.mem_permutations, rootWord_iff_perm_erase]

noncomputable instance (G : SimpleGraph V) : Fintype (State G) := by
  classical
  exact Fintype.ofEquiv _ (stateEquivDartWord G).symm

/-- A nodup word of length `m` has exactly `m!` different permutations. -/
theorem card_permLists {α : Type*} (l : List α) (hl : l.Nodup) :
    Nat.card {w : List α // w.Perm l} = l.length.factorial := by
  classical
  calc
    _ = l.permutations.toFinset.card := Nat.subtype_card _ (by simp)
    _ = _ := by rw [List.toFinset_card_of_nodup (l.nodup_permutations hl), List.length_permutations]

/-- A fixed root leaves `(n-1)!` possible words; this only uses that the root exists. -/
theorem card_rootWord (u : V) : Nat.card (RootWord u) = (Fintype.card V - 1).factorial := by
  classical
  calc
    _ = Nat.card {w : List V // w.Perm (Finset.univ.erase u).toList} :=
      Nat.card_congr (Equiv.subtypeEquivRight (rootWord_iff_perm_erase u))
    _ = _ := by rw [card_permLists _ (Finset.nodup_toList _)]; simp

/-- Count a root together with an unmarked word. This form also works for an
empty vertex type: there is no root, hence the count is zero, not `0!`. -/
theorem card_rootedWords (V : Type*) [Fintype V] :
    Nat.card (Σ u : V, RootWord u) = Fintype.card V * (Fintype.card V - 1).factorial := by
  rw [Nat.card_sigma]
  simp only [card_rootWord, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]

/-- Two orientations per edge, and one free permutation at each oriented edge. -/
theorem card_state (G : SimpleGraph V) [DecidableRel G.Adj] :
    Nat.card (State G) = 2 * G.edgeFinset.card * (Fintype.card V - 1).factorial := by
  rw [Nat.card_congr (stateEquivDartWord G), Nat.card_sigma]
  simp only [card_rootWord, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul,
    G.dart_card_eq_twice_card_edges]

instance (s : State G) [DecidableRel G.Adj] : Decidable s.FirstFail := by
  unfold State.FirstFail
  infer_instance

/-- At first failure the marker is recovered from just the root and word. -/
theorem State.find?_word_of_firstFail [DecidableRel G.Adj] (s : State G) (h : s.FirstFail) :
    s.word.find? (fun x => decide (G.Adj s.root x)) = some s.mark := by
  apply List.find?_eq_some_iff_append.mpr
  refine ⟨by simpa using s.adj, s.left.reverse, s.right, rfl, ?_⟩
  intro x hx
  simpa using h x (List.mem_reverse.mp hx)

/-- Forgetting the marker is injective on first-fail states. -/
def firstFailEmbedding (G : SimpleGraph V) :
    {s : State G // s.FirstFail} ↪ Σ u : V, RootWord u where
  toFun s := ⟨s.val.root, s.val.rootWord⟩
  inj' := by
    classical
    intro s t h
    have hr : s.val.root = t.val.root := congrArg Sigma.fst h
    have hw : s.val.word = t.val.word := congrArg (fun p : Σ u : V, RootWord u => p.2.val) h
    apply Subtype.ext
    apply State.ext_of_root_mark_word hr _ hw
    have hs := s.val.find?_word_of_firstFail s.property
    rw [hw, hr, t.val.find?_word_of_firstFail t.property] at hs
    exact Option.some.inj hs.symm

/-- For each root and each word at most one adjacent marker is first. -/
theorem card_firstFail_le (G : SimpleGraph V) :
    Nat.card {s : State G // s.FirstFail} ≤ Fintype.card V * (Fintype.card V - 1).factorial :=
  (Finite.card_le_of_embedding (firstFailEmbedding G)).trans_eq (card_rootedWords V)

/-- A `Nat.card` union bound for predicate-defined classes. -/
theorem card_subtype_or_le {α : Type*} [Finite α] (p q : α → Prop) :
    Nat.card {x // p x ∨ q x} ≤ Nat.card {x // p x} + Nat.card {x // q x} := by
  classical
  let := Fintype.ofFinite α
  simpa only [Nat.card_eq_fintype_card] using Fintype.card_subtype_or p q

/-- A class covered by two (not necessarily disjoint) classes costs at most
the sum of their cardinalities. Use `Nat.card_le_card_of_injective` to charge
each class through a scanner transition. -/
theorem card_subtype_le_of_cover {α : Type*} [Finite α] {p q r : α → Prop}
    (cover : ∀ x, p x → q x ∨ r x) :
    Nat.card {x // p x} ≤ Nat.card {x // q x} + Nat.card {x // r x} := by
  apply le_trans _ (card_subtype_or_le q r)
  exact Nat.card_le_card_of_injective (fun x => ⟨x.val, cover x.val x.property⟩)
    (fun _ _ h => Subtype.ext (congrArg (fun z : {x // q x ∨ r x} => z.val) h))

end ScannerCount
