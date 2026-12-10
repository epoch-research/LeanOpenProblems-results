import Submission.GraphCore

/-!
# Short odd obstructions after edge deletions

A radius cover of the nonisolated vertices gives a short odd closed walk whenever the graph
is not two-colorable.  We use the two lifts of each center implicitly: a vertex on a shortest
odd closed walk is labeled by a nearby center and the parity of its index plus the length of
the walk to that center.  Repeated labels allow a parity-preserving shortcut.

After deleting edges, stopping before the first deleted edge enlarges the set of centers only
by the endpoints of the deleted edges.
-/

namespace Erdos74Counterexample

open SimpleGraph

universe u
variable {V : Type u}

noncomputable section

/-- Stop a walk before its first deleted edge, if it has one. -/
theorem near_deleteEdges_of_walk [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (E : Finset (Sym2 V)) {v s : V} (p : G.Walk v s) (hs : s ∈ S) :
    Near (G.deleteEdges (E : Set (Sym2 V))) (S ∪ ends E) p.length v := by
  classical
  induction p with
  | nil =>
      exact ⟨_, Finset.mem_union_left _ hs, .nil, by simp⟩
  | @cons a b c hab p ih =>
      by_cases he : s(a, b) ∈ E
      · exact ⟨a, Finset.mem_union_right _ (left_mem_ends he), .nil, by simp⟩
      · obtain ⟨z, hz, q, hq⟩ := ih hs
        exact ⟨z, hz, .cons (by simpa using And.intro hab he) q, by simpa using hq⟩

/-- Deletions preserve the radius bound when their endpoints are added as centers. -/
theorem Near.deleteEdges [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {r : ℕ} {v : V} (h : Near G S r v) (E : Finset (Sym2 V)) :
    Near (G.deleteEdges (E : Set (Sym2 V))) (S ∪ ends E) r v := by
  obtain ⟨s, hs, p, hp⟩ := h
  obtain ⟨z, hz, q, hq⟩ := near_deleteEdges_of_walk G S E p hs
  exact ⟨z, hz, q, hq.trans hp⟩

/-- Only nonisolated vertices need to be covered, before or after deletion. -/
theorem cover_deleteEdges [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (r : ℕ)
    (cover : ∀ v, (∃ w, G.Adj v w) → Near G S r v) (E : Finset (Sym2 V)) :
    ∀ v, (∃ w, (G.deleteEdges (E : Set (Sym2 V))).Adj v w) →
      Near (G.deleteEdges (E : Set (Sym2 V))) (S ∪ ends E) r v := by
  rintro v ⟨w, hw⟩
  exact (cover v ⟨w, hw.1⟩).deleteEdges E

/-- Non-two-colorability supplies an odd closed walk of minimum length. -/
private theorem exists_minimal_odd_closedWalk (G : SimpleGraph V) (hG : ¬ G.Colorable 2) :
    ∃ (v : V) (p : G.Walk v v), Odd p.length ∧
      ∀ {w : V} (q : G.Walk w w), Odd q.length → p.length ≤ q.length := by
  classical
  have hex : ∃ n : ℕ, ∃ (v : V) (p : G.Walk v v), Odd p.length ∧ p.length = n := by
    by_contra hn
    apply hG
    rw [two_colorable_iff_forall_loop_even]
    intro v p
    apply Nat.not_odd_iff_even.mp
    intro hp
    exact hn ⟨p.length, v, p, hp, rfl⟩
  obtain ⟨v, p, hp, hlen⟩ := Nat.find_spec hex
  refine ⟨v, p, hp, ?_⟩
  intro w q hq
  rw [hlen]
  exact Nat.find_min' hex ⟨w, q, hq, rfl⟩

/-- Equal center/parity labels in a shortest odd closed walk cannot be far apart. -/
private theorem odd_closedWalk_shortcut_bound {G : SimpleGraph V} {v : V}
    (p : G.Walk v v) (hp : Odd p.length)
    (hmin : ∀ q : G.Walk v v, Odd q.length → p.length ≤ q.length)
    {a b : ℕ} (ha : a ≤ p.length) (hb : b ≤ p.length)
    {c d : V} (qa : G.Walk (p.getVert a) c) (qb : G.Walk (p.getVert b) d)
    (hc : c = d) (hpar : (a + qa.length) % 2 = (b + qb.length) % 2) :
    b ≤ a + qa.length + qb.length := by
  let q : G.Walk v v :=
    (((p.take a).append qa).append (qb.reverse.copy hc.symm rfl)).append (p.drop b)
  have hlen : q.length = a + qa.length + qb.length + (p.length - b) := by
    simp [q, inf_eq_left.mpr ha]
  have hodd : Odd q.length := by
    rw [Nat.odd_iff, hlen]
    rw [Nat.odd_iff] at hp
    omega
  have := hmin q hodd
  omega

/-- A radius cover with `S.card` centers gives an odd closed walk of length at most
`2 * S.card * (2 * r + 1)`.  Isolated vertices need not be covered. -/
theorem exists_short_odd_closedWalk_of_near (G : SimpleGraph V) (S : Finset V) (r : ℕ)
    (cover : ∀ v, (∃ w, G.Adj v w) → Near G S r v) (hG : ¬ G.Colorable 2) :
    ∃ (v : V) (p : G.Walk v v), Odd p.length ∧ p.length ≤ 2 * S.card * (2 * r + 1) := by
  classical
  obtain ⟨v, p, hp, hmin⟩ := exists_minimal_odd_closedWalk G hG
  refine ⟨v, p, hp, ?_⟩
  by_contra hlen
  have hlong : 2 * S.card * (2 * r + 1) < p.length := Nat.lt_of_not_ge hlen
  let I := Fin (2 * S.card + 1)
  let idx : I → ℕ := fun i => i.val * (2 * r + 1)
  have hidx : ∀ i : I, idx i < p.length := by
    intro i
    calc
      idx i ≤ 2 * S.card * (2 * r + 1) :=
        Nat.mul_le_mul_right _ (by have := i.isLt; omega)
      _ < p.length := hlong
  have hnear : ∀ i : I, ∃ c : {s // s ∈ S},
      ∃ q : G.Walk (p.getVert (idx i)) c.val, q.length ≤ r := by
    intro i
    obtain ⟨c, hc, q, hq⟩ := cover (p.getVert (idx i))
      ⟨p.getVert (idx i + 1), p.adj_getVert_succ (hidx i)⟩
    exact ⟨⟨c, hc⟩, q, hq⟩
  choose c q hq using hnear
  let label : I → {s // s ∈ S} × Fin 2 := fun i =>
    (c i, ⟨(idx i + (q i).length) % 2, Nat.mod_lt _ (by decide)⟩)
  have no_pair (i j : I) (hij : i.val < j.val) (heq : label i = label j) : False := by
    have hc : (c i).val = (c j).val :=
      congrArg (fun z : {s // s ∈ S} × Fin 2 => z.1.val) heq
    have hpar : (idx i + (q i).length) % 2 = (idx j + (q j).length) % 2 :=
      congrArg (fun z : {s // s ∈ S} × Fin 2 => z.2.val) heq
    have hbound := odd_closedWalk_shortcut_bound p hp (fun q h => hmin q h)
      (hidx i).le (hidx j).le (q i) (q j) hc hpar
    have hgap : idx i + (2 * r + 1) ≤ idx j := by
      have h := Nat.mul_le_mul_right (2 * r + 1) (Nat.succ_le_of_lt hij)
      simpa [idx, Nat.add_mul] using h
    have hi := hq i
    have hj := hq j
    omega
  have hcard : Fintype.card ({s // s ∈ S} × Fin 2) < Fintype.card I := by
    simp [I, Nat.mul_comm]
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt label hcard
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact no_pair i j hlt heq
  · exact no_pair j i hlt heq.symm

/-- The finite support of an odd closed walk is a non-two-colorable restriction. -/
theorem not_colorable_onSet_support [DecidableEq V] {G : SimpleGraph V} {v : V}
    (p : G.Walk v v) (hp : Odd p.length) :
    ¬ (onSet G p.support.toFinset).Colorable 2 := by
  let q : (onSet G p.support.toFinset).Walk v v := p.transfer _ (by
    intro e he
    induction e using Sym2.inductionOn with
    | hf a b =>
        change G.Adj a b ∧ a ∈ p.support.toFinset ∧ b ∈ p.support.toFinset
        exact ⟨p.edges_subset_edgeSet he,
          List.mem_toFinset.mpr (p.fst_mem_support_of_mem_edges he),
          List.mem_toFinset.mpr (p.snd_mem_support_of_mem_edges he)⟩)
  intro hcolor
  have heven := two_colorable_iff_forall_loop_even.mp hcolor v q
  have : Even p.length := by simpa [q] using heven
  exact Nat.not_even_iff_odd.mpr hp this

/-- A bounded-radius cover yields a finite non-two-colorable induced restriction.
The ambient vertex type need not itself be finite. -/
theorem exists_small_noncolorable_onSet_of_near (G : SimpleGraph V) (S : Finset V) (r : ℕ)
    (cover : ∀ v, (∃ w, G.Adj v w) → Near G S r v) (hG : ¬ G.Colorable 2) :
    ∃ T : Finset V, T.card ≤ 2 * S.card * (2 * r + 1) + 1 ∧
      ¬ (onSet G T).Colorable 2 := by
  classical
  obtain ⟨v, p, hp, hlen⟩ := exists_short_odd_closedWalk_of_near G S r cover hG
  refine ⟨p.support.toFinset, ?_, not_colorable_onSet_support p hp⟩
  calc
    p.support.toFinset.card ≤ p.support.length := p.support.toFinset_card_le
    _ = p.length + 1 := p.length_support
    _ ≤ 2 * S.card * (2 * r + 1) + 1 := Nat.add_le_add_right hlen 1

/-- The enlarged center set has at most two additional vertices per deleted edge. -/
theorem card_union_ends_le [DecidableEq V] (S : Finset V) (E : Finset (Sym2 V)) :
    (S ∪ ends E).card ≤ S.card + 2 * E.card := by
  calc
    (S ∪ ends E).card ≤ S.card + (ends E).card := Finset.card_union_le _ _
    _ ≤ S.card + 2 * E.card := Nat.add_le_add_left (card_ends_le E) _

/-- Quantitative deletion version, retaining the precise dependence on the numbers of
centers and deleted edges. -/
theorem exists_small_noncolorable_onSet_after_deleteEdges_bound
    (G : SimpleGraph V) (S : Finset V) (r : ℕ)
    (cover : ∀ v, (∃ w, G.Adj v w) → Near G S r v)
    (E : Finset (Sym2 V)) (hG : ¬ (G.deleteEdges (E : Set (Sym2 V))).Colorable 2) :
    ∃ T : Finset V, T.card ≤ 2 * (S.card + 2 * E.card) * (2 * r + 1) + 1 ∧
      ¬ (onSet (G.deleteEdges (E : Set (Sym2 V))) T).Colorable 2 := by
  classical
  obtain ⟨T, hT, hnot⟩ := exists_small_noncolorable_onSet_of_near
    (G.deleteEdges (E : Set (Sym2 V))) (S ∪ ends E) r (cover_deleteEdges G S r cover E) hG
  refine ⟨T, hT.trans ?_, hnot⟩
  have hc := card_union_ends_le S E
  gcongr

/-- A short odd obstruction remains after fewer than `t` edge deletions.

This uses the nonisolated-vertex cover hypothesis.  In particular, vertices isolated by
`onSet` cause no problem.  The result holds even without a `Fintype V` assumption. -/
theorem exists_small_noncolorable_onSet_after_deleteEdges
    (G : SimpleGraph V) (S : Finset V) (r t : ℕ)
    (cover : ∀ v, (∃ w, G.Adj v w) → Near G S r v) (hS : S.card ≤ 2 * t)
    (E : Finset (Sym2 V)) (hE : E.card < t)
    (hG : ¬ (G.deleteEdges (E : Set (Sym2 V))).Colorable 2) :
    ∃ T : Finset V, T.card ≤ 1000 * (t + 1) * (r + 1) ∧
      ¬ (onSet (G.deleteEdges (E : Set (Sym2 V))) T).Colorable 2 := by
  obtain ⟨T, hT, hnot⟩ :=
    exists_small_noncolorable_onSet_after_deleteEdges_bound G S r cover E hG
  refine ⟨T, hT.trans ?_, hnot⟩
  have hc : S.card + 2 * E.card ≤ 4 * t := by omega
  calc
    2 * (S.card + 2 * E.card) * (2 * r + 1) + 1 ≤ 2 * (4 * t) * (2 * r + 1) + 1 := by
      gcongr
    _ ≤ 1000 * (t + 1) * (r + 1) := by nlinarith [Nat.zero_le (t * r)]

end
end Erdos74Counterexample
