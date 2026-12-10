import Submission.Stages

/-! # Trimming rods and charging newly exposed ends

For a fixed vertex `v`, the credit on a word is the number of its original
edges of the form `{v,b}` with `b ∈ B`. Peeling off an end in `B` can
increase the terminal count at `v` only by consuming one such edge. This
accounting adds over lists and does not require choosing an occurrence
index or orienting the global set of unordered edges.
-/

namespace EG.Route.Trimming

variable {V : Type*} [DecidableEq V]

def fan (B : Finset V) (v : V) : ES V := B.image (fun b => s(v,b))

/-- Occurrence-sensitive edge and endpoint accounting (old and new lists). -/
structure Account (B : Finset V) (es fs : List (Sym2 V)) (ts us : List V) : Prop where
  edges : fs.Sublist es
  cover : ∀ e ∈ es, e ∈ fs ∨ ∃ b ∈ B, b ∈ e
  light : ∀ v ∈ us, v ∉ B
  charge : ∀ v, us.count v ≤ ts.count v + es.countP (fun e => decide (e ∈ fan B v))

protected theorem Account.nil (B : Finset V) : Account B [] [] [] [] :=
  ⟨.refl _, by simp, by simp, by simp⟩

protected theorem Account.append {B : Finset V} {es fs gs hs : List (Sym2 V)}
    {ts us vs ws : List V} (h : Account B es fs ts us) (h' : Account B gs hs vs ws) :
    Account B (es ++ gs) (fs ++ hs) (ts ++ vs) (us ++ ws) := by
  refine ⟨h.edges.append h'.edges, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact (h.cover e he).imp_left (List.mem_append_left _)
    · exact (h'.cover e he).imp_left (List.mem_append_right _)
  · intro v hv
    exact (List.mem_append.mp hv).elim (h.light v) (h'.light v)
  · intro v
    simp only [List.count_append, List.countP_append]
    have := h.charge v
    have := h'.charge v
    omega

/-- The exposed end `b` replacing `a ∈ B` is paid for by the removed edge
`{a,b}`. This includes the case where the other end is also at `v`. -/
private theorem peel_budget (B : Finset V) {a : V} (ha : a ∈ B) (b z v : V)
    (es : List (Sym2 V)) :
    [b,z].count v + es.countP (fun e => decide (e ∈ fan B v)) ≤
      [a,z].count v + (s(a,b) :: es).countP (fun e => decide (e ∈ fan B v)) := by
  by_cases hb : b = v
  · subst v
    have hm : s(a,b) ∈ fan B b := Finset.mem_image.mpr ⟨a, ha, Sym2.eq_swap⟩
    simp only [List.count_cons_self, List.countP_cons, hm, decide_true, if_true]
    have := List.count_le_count_cons (a := b) (b := a) (l := [z])
    omega
  · simp only [List.count_cons_of_ne hb, List.countP_cons]
    have := List.count_le_count_cons (a := v) (b := a) (l := [z])
    omega

/-- Pull the certificate for a smaller rod back across a single peel.
Permutations allow the same argument at the left and the right end. -/
private theorem Account.peel {B : Finset V} {fs es ds : List (Sym2 V)} {ts us vs : List V}
    (h : Account B ds fs vs us) {a b z : V} (ha : a ∈ B) (sub : ds.Sublist es)
    (he : es.Perm (s(a,b) :: ds)) (ht : ts.Perm [a,z]) (hv : vs.Perm [b,z]) :
    Account B es fs ts us := by
  refine ⟨h.edges.trans sub, ?_, h.light, ?_⟩
  · intro e hm
    rcases List.mem_cons.mp (he.subset hm) with rfl | hm
    · exact Or.inr ⟨a, ha, Sym2.mem_mk_left ..⟩
    · exact h.cover e hm
  · intro v
    refine (h.charge v).trans ?_
    rw [hv.count_eq, ht.count_eq, he.countP_eq]
    exact peel_budget B ha b z v ds

/-- The desired output of a *single* rod is a list of length at most one. -/
private def RodResult (B : Finset V) (p : Rod V) : Prop :=
  ∃ c : Batch V, c.length ≤ 1 ∧ (c.flatMap Rod.word).Sublist p.word ∧
    Account B p.edgeList (c.flatMap Rod.edgeList) p.ends (c.flatMap Rod.ends)

private theorem erase_single (B : Finset V) (a z : V) (h : a ∈ B ∨ z ∈ B) :
    RodResult B ⟨a, [], z⟩ := by
  refine ⟨[], by simp, List.nil_sublist _, List.nil_sublist _, ?_, by simp, by simp⟩
  intro e he
  obtain rfl : e = s(a,z) := List.mem_singleton.mp he
  exact Or.inr (h.elim (fun ha => ⟨a, ha, Sym2.mem_mk_left ..⟩)
    (fun hz => ⟨z, hz, Sym2.mem_mk_right ..⟩))

omit [DecidableEq V] in
private theorem links_snoc (a : V) (m : List V) (b z : V) :
    links (a :: (m ++ [b,z])) = links (a :: (m ++ [b])) ++ [s(b,z)] := by
  induction m generalizing a with
  | nil => rfl
  | cons x m ih => exact congrArg (s(a,x) :: ·) (ih x)

/-- Peel overloaded ends until both ends are light, or the last edge is
removed. The number of internal vertices strictly decreases at every step. -/
private theorem trimRod (B : Finset V) (a : V) (m : List V) (z : V) :
    RodResult B ⟨a, m, z⟩ := by
  by_cases ha : a ∈ B
  · cases m with
    | nil => exact erase_single B a z (Or.inl ha)
    | cons b t =>
      obtain ⟨c, hc, hw, h⟩ := trimRod B b t z
      exact ⟨c, hc, hw.cons a, h.peel ha (List.sublist_cons_self _ _) (.refl _) (.refl _) (.refl _)⟩
  · by_cases hz : z ∈ B
    · rcases List.eq_nil_or_concat' m with rfl | ⟨t, b, rfl⟩
      · exact erase_single B a z (Or.inr hz)
      · obtain ⟨c, hc, hw, h⟩ := trimRod B a t b
        let q : Rod V := ⟨a,t,b⟩
        let p : Rod V := ⟨a,t ++ [b],z⟩
        have word : p.word = q.word ++ [z] := by simp [p, q, Rod.word, List.append_assoc]
        have edges : p.edgeList = q.edgeList ++ [s(z,b)] := by
          simpa [p, q, Rod.edgeList, Rod.word, List.append_assoc, Sym2.eq_swap (a := z) (b := b)]
            using links_snoc a t b z
        refine ⟨c, hc, show (c.flatMap Rod.word).Sublist p.word from word ▸
          hw.trans (List.sublist_append_left _ _), ?_⟩
        apply h.peel (b := b) (z := a) hz
        · change q.edgeList.Sublist p.edgeList
          rw [edges]; exact List.sublist_append_left _ _
        · change p.edgeList.Perm (s(z,b) :: q.edgeList)
          rw [edges]; exact List.perm_append_comm (l₂ := [s(z,b)])
        · exact .swap _ _ _
        · exact .swap _ _ _
    · let p : Rod V := ⟨a,m,z⟩
      refine ⟨[p], by simp, by simp [p], ?_⟩
      simp only [List.flatMap_singleton]
      exact ⟨.refl _, fun _ he => Or.inl he, by simpa [p, Rod.ends] using And.intro ha hz,
        fun _ => Nat.le_add_right ..⟩
termination_by m.length
decreasing_by all_goals simp_all

/-- Trim each rod without moving any vertex occurrence to a different batch. -/
theorem trimBatch (B : Finset V) (b : Batch V) :
    ∃ c : Batch V, c.length ≤ b.length ∧ (c.flatMap Rod.word).Sublist (b.flatMap Rod.word) ∧
      Account B (b.flatMap Rod.edgeList) (c.flatMap Rod.edgeList)
        (b.flatMap Rod.ends) (c.flatMap Rod.ends) := by
  induction b with
  | nil => exact ⟨[], by simp, .refl _, .nil _⟩
  | cons p ps ih =>
    obtain ⟨c, hc, hw, h⟩ := trimRod B p.a p.mid p.z
    obtain ⟨cs, hcs, hws, hs⟩ := ih
    refine ⟨c ++ cs, by simp only [List.length_append, List.length_cons]; omega, ?_, ?_⟩
    · simpa only [List.flatMap_append, List.flatMap_cons] using hw.append hws
    · simpa only [List.flatMap_append, List.flatMap_cons] using h.append hs

end EG.Route.Trimming
