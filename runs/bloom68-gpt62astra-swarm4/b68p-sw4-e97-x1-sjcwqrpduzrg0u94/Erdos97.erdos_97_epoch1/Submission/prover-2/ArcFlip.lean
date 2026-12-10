import Submission.ArcDefs

/-!
# A finite lift by flipping incoming edges

The quota of a vertex is its seed indegree, less one at the seed mark. A state
has exactly its quota of incoming edges everywhere, plus one at its mark.
-/

namespace Arc97

noncomputable section

variable {V E : Type} {G : Base V E}

private def tail (G : Base V E) (o : E → Bool) (e : E) : V :=
  if o e then G.left e else G.right e

open scoped Classical in
private def toggle (o : E → Bool) (e f : E) : Bool :=
  if f = e then !(o e) else o f

private theorem head_toggle (G : Base V E) (o : E → Bool) (e : E) :
    G.head (toggle o e) e = tail G o e := by
  cases h : o e <;> simp [Base.head, toggle, tail, h]

/-- On edges with a fixed head the tail determines the edge: the side of
that head determines which endpoint is left and which is right. -/
private theorem eq_of_head_tail_eq (G : Base V E) (o : E → Bool) {e f : E}
    (hh : G.head o e = G.head o f) (ht : tail G o e = tail G o f) : e = f := by
  have hs (x : E) : G.side (G.head o x) = o x := by
    cases h : o x <;> simp [Base.head, h, G.sideL, G.sideR]
  have same : o f = o e := by simpa only [hs] using congrArg G.side hh.symm
  cases he : o e <;> simp [Base.head, tail, same, he] at hh ht
  · exact G.simple e f hh ht
  · exact G.simple e f ht hh

variable [Fintype E]

open scoped Classical in
private def incoming (G : Base V E) (o : E → Bool) (u : V) : Finset E :=
  Finset.univ.filter fun e ↦ G.head o e = u

private theorem mem_incoming {o : E → Bool} {u : V} {e : E} :
    e ∈ incoming G o u ↔ G.head o e = u := by simp [incoming]

open scoped Classical in
private def bonus (u v : V) : ℕ := if u = v then 1 else 0

private def quota (I : Seed G) (u : V) : ℕ :=
  (incoming G I.ori u).card - bonus u I.mark

private abbrev State (I : Seed G) :=
  {p : V × (E → Bool) // ∀ u, (incoming G p.2 u).card = quota I u + bonus u p.1}

private theorem seed_four (I : Seed G) (u : V) : 4 ≤ (incoming G I.ori u).card := by
  obtain ⟨f, hf, hhead⟩ := I.incoming u
  let g : Fin 4 → ↥(incoming G I.ori u) := fun i ↦ ⟨f i, mem_incoming.mpr (hhead i)⟩
  have hg : Function.Injective g := fun _ _ hij ↦ hf (congrArg Subtype.val hij)
  simpa using Fintype.card_le_of_injective g hg

private theorem quota_three (I : Seed G) (u : V) : 3 ≤ quota I u := by
  have h := seed_four I u
  unfold quota bonus
  split <;> omega

private def initialState (I : Seed G) : State I :=
  ⟨(I.mark, I.ori), by
    intro u
    change (incoming G I.ori u).card = quota I u + bonus u I.mark
    have h := seed_four I u
    unfold quota bonus
    split <;> omega⟩

private theorem mark_four {I : Seed G} (s : State I) :
    4 ≤ (incoming G s.val.2 s.val.1).card := by
  have h := quota_three I s.val.1
  rw [s.property, bonus, if_pos rfl]
  omega

/-- Separate the contribution of one edge from the rest of the indegree. -/
private theorem indegree_split [DecidableEq E] (G : Base V E) (o : E → Bool) (u : V) (e : E) :
    (incoming G o u).card = ((incoming G o u).erase e).card + bonus u (G.head o e) := by
  by_cases h : G.head o e = u
  · rw [h, bonus, if_pos rfl]
    exact (Finset.card_erase_add_one (mem_incoming.mpr h)).symm
  · have he : e ∉ incoming G o u := fun he ↦ h (mem_incoming.mp he)
    simp [Finset.erase_eq_of_notMem he, bonus, Ne.symm h]

private theorem erase_incoming_toggle [DecidableEq E] (G : Base V E) (o : E → Bool) (u : V) (e : E) :
    (incoming G (toggle o e) u).erase e = (incoming G o u).erase e := by
  ext f
  by_cases h : f = e
  · simp [h]
  · simp [Finset.mem_erase, h, mem_incoming, Base.head, toggle]

/-- After erasing the incoming edge of the mark, precisely the quotas remain.
Toggling the edge then adds the bonus at its old tail instead. -/
private def flipState {I : Seed G} (s : State I) (e : E) (he : G.head s.val.2 e = s.val.1) :
    State I :=
  ⟨(tail G s.val.2 e, toggle s.val.2 e), by
    classical
    intro u
    have old := indegree_split G s.val.2 u e
    rw [he, s.property u] at old
    have core := Nat.add_right_cancel old
    change (incoming G (toggle s.val.2 e) u).card = quota I u + bonus u (tail G s.val.2 e)
    rw [indegree_split G (toggle s.val.2 e) u e, erase_incoming_toggle, head_toggle, ← core]⟩

private def decoration (I : Seed G) : Deco (State I) G where
  typ s := s.val.1
  c s e := if s.val.2 e then 1 else 0

private theorem flip_move {I : Seed G} (s : State I) (e : E) (he : G.head s.val.2 e = s.val.1) :
    (decoration I).Move s (flipState s e he) e ∨ (decoration I).Move (flipState s e he) s e := by
  cases h : s.val.2 e with
  | false =>
    left
    refine ⟨?_, ?_, ?_⟩
    · simpa [decoration, Base.head, h] using he.symm
    · simp [decoration, flipState, tail, h]
    · intro f
      by_cases hf : f = e <;> simp [decoration, flipState, toggle, hf, h]
  | true =>
    right
    refine ⟨?_, ?_, ?_⟩
    · simp [decoration, flipState, tail, h]
    · simpa [decoration, Base.head, h] using he.symm
    · intro f
      by_cases hf : f = e <;> simp [decoration, flipState, toggle, hf, h]

/-- A seed with four incoming edges at each vertex gives a finite closed lift. -/
theorem liftOf {V E : Type} [Fintype V] [Fintype E] {G : Base V E} (I : Seed G) :
    ∃ (S : Type) (_ : Fintype S), Nonempty (Lift S G) := by
  classical
  refine ⟨State I, inferInstance, ⟨{
    toDeco := decoration I
    start := initialState I
    closedMoves := ?_
  }⟩⟩
  intro s
  let A := incoming G s.val.2 s.val.1
  obtain ⟨p⟩ : Nonempty (Fin 4 ↪ ↥A) :=
    Function.Embedding.nonempty_of_card_le (by simpa [A] using mark_four s)
  have hp (i : Fin 4) : G.head s.val.2 (p i).val = s.val.1 := mem_incoming.mp (p i).property
  refine ⟨fun i ↦ flipState s (p i).val (hp i), ?_, ?_⟩
  · intro i j hij
    apply p.injective
    apply Subtype.ext
    exact eq_of_head_tail_eq G s.val.2 ((hp i).trans (hp j).symm) hij
  · intro i
    exact ⟨(p i).val, flip_move s _ (hp i)⟩

end

end Arc97
