import Submission.JobDefs
import Submission.Pack184Channels

/-! # Trimming one path

Split the word at the first and last available terminals. The two joins of
these three disjoint lists contribute at most two single edges. Every edge
strictly within either outer list meets an unavailable terminal.
-/

namespace EG184.Routing.Trimming

variable {V : Type*}

private theorem first_hit (F : Finset V) (p : List V) :
    (∀ x ∈ p, x ∉ F) ∨ ∃ l a r, p = l ++ a :: r ∧ (∀ x ∈ l, x ∉ F) ∧ a ∈ F := by
  classical
  induction p with
  | nil => exact Or.inl (by simp)
  | cons x p ih =>
    by_cases hx : x ∈ F
    · exact Or.inr ⟨[], x, p, rfl, by simp, hx⟩
    rcases ih with hn | ⟨l, a, r, he, hl, ha⟩
    · exact Or.inl (List.forall_mem_cons.mpr ⟨hx, hn⟩)
    · exact Or.inr ⟨x :: l, a, r, congrArg (x :: ·) he, List.forall_mem_cons.mpr ⟨hx, hl⟩, ha⟩

private theorem span_hits (F : Finset V) (p : List V) :
    ∃ l m r, p = (l ++ m) ++ r ∧ (∀ x ∈ l, x ∉ F) ∧ terminalIn F m ∧ (∀ x ∈ r, x ∉ F) := by
  rcases first_hit F p with hn | ⟨l, a, rest, he, hl, ha⟩
  · exact ⟨p, [], [], by simp, hn, by simp [terminalIn], by simp⟩
  rcases first_hit F rest.reverse with hn | ⟨r, b, inside, hr, hnr, hb⟩
  · exact ⟨l, [a], rest, by simpa using he, hl, by simpa [terminalIn] using ha,
      fun x hx ↦ hn x (List.mem_reverse.mpr hx)⟩
  have hrest := congrArg List.reverse hr
  simp only [List.reverse_reverse, List.reverse_append, List.reverse_cons] at hrest
  refine ⟨l, (a :: inside.reverse) ++ [b], r.reverse, ?_, hl, ?_,
    fun x hx ↦ hnr x (List.mem_reverse.mp hx)⟩
  · simp only [he, hrest, List.append_assoc, List.cons_append]
  · constructor
    · simpa using ha
    · rw [List.getLast?_concat]; simpa using hb

/-- Only the last and first vertices of adjacent nonempty lists contribute
an edge that neither list contains internally. -/
private def bridge (l r : List V) : Multiset (Sym2 V) :=
  match l.getLast?, r.head? with
  | some a, some b => {s(a,b)}
  | _, _ => 0

private theorem card_bridge (l r : List V) : (bridge l r).card ≤ 1 := by
  cases h : l.getLast? <;> cases k : r.head? <;> simp [bridge, h, k]

private theorem wordEdges_cons (a b : V) (r : List V) :
    wordEdges (a :: b :: r) = {s(a,b)} + wordEdges (b :: r) := by
  rw [Multiset.singleton_add]; rfl

private theorem wordEdges_append (l r : List V) :
    wordEdges (l ++ r) = wordEdges l + wordEdges r + bridge l r := by
  induction l with
  | nil => simp [wordEdges, edges, bridge]
  | cons a l ih =>
    cases l with
    | nil =>
      cases r with
      | nil => rfl
      | cons b r =>
        change wordEdges (a :: b :: r) = 0 + wordEdges (b :: r) + {s(a,b)}
        rw [wordEdges_cons, zero_add, add_comm]
    | cons b l =>
      simp only [List.cons_append, wordEdges_cons, bridge, List.getLast?_cons_cons] at ih ⊢
      rw [ih]; ac_rfl

private theorem keep_middle (E : Finset (Sym2 V)) (lab : V → Label) (F : Finset V)
    (c : Col) (m : List V) (hn : m.Nodup) (he : footprint m ⊆ E)
    (ha : ∀ x ∈ m, (lab x).1 ≠ c) (ht : terminalIn F m) :
    ∃ Q : Multiset (Colored V), coloredSum Q = wordEdges m ∧
      (∀ cp ∈ Q, Clean E lab cp ∧ terminalIn F cp.2) ∧ Q.card ≤ 1 := by
  by_cases h : 2 ≤ m.length
  · exact ⟨{(c,m)}, Multiset.singleton_bind .., fun cp hc ↦ Multiset.mem_singleton.mp hc ▸
        ⟨⟨⟨hn, h⟩, he, ha⟩, ht⟩, by simp⟩
  · refine ⟨0, ?_, by simp, by simp⟩
    cases m with
    | nil => rfl
    | cons a l => cases l with
      | nil => rfl
      | cons b l => simp at h

/-- `X` collects edges covered by unavailable terminals; `B` holds the at
most two boundary edges. Keeping nothing also works for a one-vertex middle. -/
theorem split_segment (E : Finset (Sym2 V)) (lab : V → Label) (S F : Finset V)
    (cp : Colored V) (hc : Clean E lab cp) (hS : ∀ e ∈ E, ∃ x ∈ e, x ∈ S) :
    ∃ (Q : Multiset (Colored V)) (X B : Multiset (Sym2 V)),
      coloredSum Q + X + B = wordEdges cp.2 ∧
      (∀ q ∈ Q, Clean E lab q ∧ terminalIn F q.2) ∧ Q.card ≤ 1 ∧ B.card ≤ 2 ∧
      (∀ e ∈ X, ∃ v ∈ e, v ∈ S ∧ v ∉ F) := by
  classical
  obtain ⟨l, m, r, hp, hl, ht, hr⟩ := span_hits F cp.2
  let X := wordEdges l + wordEdges r
  let B := bridge l m + bridge (l ++ m) r
  have account : wordEdges m + X + B = wordEdges cp.2 := by
    rw [hp, wordEdges_append (l ++ m), wordEdges_append l m]
    dsimp only [X, B]; ac_rfl
  have toE {e : Sym2 V} (he : e ∈ wordEdges m + X + B) : e ∈ E :=
    hc.2.1 (List.mem_toFinset.mpr (show e ∈ wordEdges cp.2 from account ▸ he))
  have msub : footprint m ⊆ E := fun e he ↦ toE <|
    Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (List.mem_toFinset.mp he))))
  have nd := hc.1.1
  rw [hp] at nd
  obtain ⟨Q, hQ, hq, hnQ⟩ := keep_middle E lab F cp.1 m nd.of_append_left.of_append_right msub
    (fun x hx ↦ hc.2.2 x (hp ▸ List.mem_append_left _ (List.mem_append_right _ hx))) ht
  refine ⟨Q, X, B, hQ ▸ account, hq, hnQ, ?_, ?_⟩
  · exact (Multiset.card_add ..).le.trans (Nat.add_le_add (card_bridge l m) (card_bridge (l ++ m) r))
  · intro e he
    obtain ⟨v, hve, hvs⟩ := hS e (toE (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr he)))))
    refine ⟨v, hve, hvs, ?_⟩
    rcases Multiset.mem_add.mp he with h | h
    · exact hl v (mem_word_of_mem_footprint (p := l) (List.mem_toFinset.mpr h) hve)
    · exact hr v (mem_word_of_mem_footprint (p := r) (List.mem_toFinset.mpr h) hve)

end EG184.Routing.Trimming
