import FormalConjecturesUtil

/-!
# Repairing finitely many bad edges

This file is independent of `Submission.Spec`. A shortest odd closed walk is
an odd cycle. Consequently a finite graph with no odd closed walk of length
at most its number of vertices is bipartite.

If deleting at most `s` edges makes a graph bipartite, the set of endpoints
has at most `2 * s` vertices. Absence of odd closed walks up to length `2 * s`
makes its induced graph bipartite, giving a three-color repair. Without any
odd-girth assumption, there is an `(s + 2)`-coloring, and in particular a
three-coloring when `s ≤ 1`.

Only the set of deleted edges is finite; the ambient vertex type may be
infinite. Both `Finset` and finite `Set` interfaces are provided, together
with induced-graph wrappers that retain edge sets in the ambient vertex type.
-/

namespace Erdos74Aux

open SimpleGraph

universe u

/-- An odd closed walk guarantees an odd cycle no longer than that walk.
The cycle is not asserted to be a subwalk of the original walk. -/
theorem exists_odd_cycle_length_le_of_odd_closedWalk
    {V : Type u} {G : SimpleGraph V} {x : V} (p : G.Walk x x)
    (hp : Odd p.length) :
    ∃ y, ∃ q : G.Walk y y, q.IsCycle ∧ Odd q.length ∧ q.length ≤ p.length := by
  classical
  let P : ℕ → Prop := fun n => ∃ y, ∃ q : G.Walk y y, Odd q.length ∧ q.length = n
  have hex : ∃ n, P n := ⟨p.length, x, p, hp, rfl⟩
  obtain ⟨y, q, hodd, hlen⟩ := Nat.find_spec hex
  have hmin : ∀ z (r : G.Walk z z), Odd r.length → q.length ≤ r.length := by
    intro z r hr
    rw [hlen]
    exact Nat.find_min' hex ⟨z, r, hr, rfl⟩
  have hle : q.length ≤ p.length := hmin x p hp
  cases q with
  | nil => simp at hodd
  | @cons y z _ h q =>
      have hpath : q.IsPath := by
        apply Walk.isPath_iff_isSubwalk_imp_nil.mpr
        intro w r hr
        by_contra hnil
        obtain ⟨a, b, hdecomp⟩ := hr
        have hpos : 0 < r.length := Walk.not_nil_iff_lt_length.mp hnil
        have heven : Even r.length := by
          apply Nat.not_odd_iff_even.mp
          intro hro
          have h := hmin w r hro
          simp only [hdecomp, Walk.length_cons, Walk.length_append] at h
          omega
        have hnew : Odd ((a.append b).cons h).length := by
          have hold := Nat.odd_iff.mp hodd
          have hrem := Nat.even_iff.mp heven
          simp only [hdecomp, Walk.length_cons, Walk.length_append] at hold
          simp only [Walk.length_cons, Walk.length_append, Nat.odd_iff]
          omega
        have hshort := hmin y ((a.append b).cons h) hnew
        simp only [hdecomp, Walk.length_cons, Walk.length_append] at hshort
        omega
      have hne : (q.cons h).length ≠ 1 := by
        intro h1
        exact G.irrefl (Walk.adj_of_length_eq_one h1)
      have hthree : 3 ≤ (q.cons h).length := by
        have := Nat.odd_iff.mp hodd
        omega
      refine ⟨y, q.cons h, ?_, hodd, hle⟩
      apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      exact ⟨by simpa using hpath, hthree⟩

/-- Every cycle in a finite graph has length at most the number of vertices. -/
theorem cycle_length_le_natCard
    {V : Type u} [Finite V] {G : SimpleGraph V} {x : V}
    {p : G.Walk x x} (hp : p.IsCycle) : p.length ≤ Nat.card V := by
  classical
  let := Fintype.ofFinite V
  simpa [List.length_tail, Walk.length_support, Nat.card_eq_fintype_card] using
    hp.support_nodup.length_le_card

/-- The exact finite-vertex odd-walk criterion. Walks may repeat edges or vertices. -/
theorem isBipartite_of_no_short_odd_closedWalk
    {V : Type u} [Finite V] (G : SimpleGraph V)
    (hnoOdd : ∀ x (p : G.Walk x x), p.length ≤ Nat.card V → ¬ Odd p.length) :
    G.IsBipartite := by
  apply two_colorable_iff_forall_loop_even.mpr
  intro x p
  apply Nat.not_odd_iff_even.mp
  intro hp
  obtain ⟨y, q, hcycle, hodd, _⟩ := exists_odd_cycle_length_le_of_odd_closedWalk p hp
  exact hnoOdd y q (cycle_length_le_natCard hcycle) hodd

/-- The same exact finite-vertex criterion, with only cycles in the hypothesis. -/
theorem isBipartite_of_no_short_odd_cycle
    {V : Type u} [Finite V] (G : SimpleGraph V)
    (hnoOdd : ∀ x (p : G.Walk x x),
      p.IsCycle → p.length ≤ Nat.card V → ¬ Odd p.length) :
    G.IsBipartite := by
  apply two_colorable_iff_forall_loop_even.mpr
  intro x p
  apply Nat.not_odd_iff_even.mp
  intro hp
  obtain ⟨y, q, hcycle, hodd, _⟩ := exists_odd_cycle_length_le_of_odd_closedWalk p hp
  exact hnoOdd y q hcycle (cycle_length_le_natCard hcycle) hodd

/-- A nonbipartite finite graph has an odd cycle of length at most its vertex count. -/
theorem exists_short_odd_cycle_of_not_isBipartite
    {V : Type u} [Finite V] (G : SimpleGraph V) (hG : ¬ G.IsBipartite) :
    ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ Odd p.length ∧ p.length ≤ Nat.card V := by
  classical
  by_contra h
  apply hG
  apply isBipartite_of_no_short_odd_cycle G
  intro x p hp hlen hodd
  exact h ⟨x, p, hp, hodd, hlen⟩

/-- A finite induced graph is bipartite when the ambient graph has no odd closed
walk up to the size of its vertex set. -/
theorem isBipartite_induce_of_no_short_odd_closedWalk
    {V : Type u} (G : SimpleGraph V) (T : Set V) (hT : T.Finite)
    (N : ℕ) (hcard : T.ncard ≤ N)
    (hnoOdd : ∀ x (p : G.Walk x x), p.length ≤ N → ¬ Odd p.length) :
    (G.induce T).IsBipartite := by
  classical
  let := hT.fintype
  let f : G.induce T →g G := ⟨Subtype.val, fun h => h⟩
  apply isBipartite_of_no_short_odd_closedWalk
  intro x p hp
  have hlen : (p.map f).length ≤ N := by
    simpa only [Walk.length_map] using hp.trans hcard
  simpa only [Walk.length_map] using hnoOdd x.val (p.map f) hlen

/-- Two induced pieces can be colored using disjoint palettes. -/
theorem colorable_add_of_induce_compl
    {V : Type u} (G : SimpleGraph V) (T : Set V) {m n : ℕ}
    (hT : (G.induce T).Colorable m) (hC : (G.induce Tᶜ).Colorable n) :
    G.Colorable (m + n) := by
  classical
  obtain ⟨cT⟩ := hT
  obtain ⟨cC⟩ := hC
  let c : G.Coloring (Fin m ⊕ Fin n) := Coloring.mk
    (fun x => if hx : x ∈ T then Sum.inl (cT ⟨x, hx⟩) else Sum.inr (cC ⟨x, hx⟩))
    (by
      intro a b hab
      by_cases ha : a ∈ T <;> by_cases hb : b ∈ T
      · simpa only [dif_pos ha, dif_pos hb, ne_eq, Sum.inl.injEq] using
          cT.valid (show (G.induce T).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)
      · simp only [dif_pos ha, dif_neg hb, ne_eq, Sum.inl_ne_inr, not_false_eq_true]
      · simp only [dif_neg ha, dif_pos hb, ne_eq, Sum.inr_ne_inl, not_false_eq_true]
      · simpa only [dif_neg ha, dif_neg hb, ne_eq, Sum.inr.injEq] using
          cC.valid (show (G.induce Tᶜ).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab))
  simpa using c.colorable

/-- Deleting a vertex set meeting every deleted edge leaves a bipartite induced graph. -/
theorem isBipartite_induce_compl_of_deleteEdges
    {V : Type u} (G : SimpleGraph V) (E : Set (Sym2 V)) (T : Set V)
    (hcover : ∀ {a b}, G.Adj a b → s(a, b) ∈ E → a ∈ T ∨ b ∈ T)
    (hdel : (G.deleteEdges E).IsBipartite) :
    (G.induce Tᶜ).IsBipartite := by
  let f : G.induce Tᶜ →g G.deleteEdges E := {
    toFun := Subtype.val
    map_rel' := by
      intro a b hab
      apply deleteEdges_adj.mpr
      refine ⟨hab, ?_⟩
      intro he
      exact (hcover hab he).elim a.property b.property }
  exact Colorable.of_hom f hdel

/-- A bipartition of the endpoints of the bad edges yields a three-coloring:
one independent class gets a new color, and the complement keeps the two
colors of the edge-deleted graph. No finiteness hypothesis is needed here. -/
theorem colorable_three_of_bipartite_endpoints
    {V : Type u} (G : SimpleGraph V) (E : Set (Sym2 V)) (T : Set V)
    (hends : ∀ {a b}, s(a, b) ∈ E → a ∈ T ∧ b ∈ T)
    (hdel : (G.deleteEdges E).IsBipartite)
    (hT : (G.induce T).IsBipartite) : G.Colorable 3 := by
  classical
  obtain ⟨cT⟩ := hT
  let I : Set V := {x | ∃ hx : x ∈ T, cT ⟨x, hx⟩ = 0}
  have hI : (G.induce I).Colorable 1 := by
    refine ⟨Coloring.mk (fun _ => 0) ?_⟩
    intro a b hab _
    obtain ⟨ha, hca⟩ := a.property
    obtain ⟨hb, hcb⟩ := b.property
    exact cT.valid (show (G.induce T).Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩ from hab)
      (hca.trans hcb.symm)
  have hcover : ∀ {a b}, G.Adj a b → s(a, b) ∈ E → a ∈ I ∨ b ∈ I := by
    intro a b hab he
    obtain ⟨ha, hb⟩ := hends he
    by_cases hca : cT ⟨a, ha⟩ = 0
    · exact Or.inl ⟨ha, hca⟩
    · right
      refine ⟨hb, ?_⟩
      have hne := cT.valid (show (G.induce T).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)
      simp only [ne_eq, Fin.ext_iff, Fin.val_zero] at hne hca
      apply Fin.ext
      have ha2 := (cT ⟨a, ha⟩).isLt
      have hb2 := (cT ⟨b, hb⟩).isLt
      change (cT ⟨b, hb⟩).val = 0
      omega
  exact colorable_add_of_induce_compl G I hI
    (isBipartite_induce_compl_of_deleteEdges G E I hcover hdel)

/-- The finite set of all endpoints of a finite set of unordered pairs. -/
noncomputable def edgeEndpoints {V : Type u} (E : Finset (Sym2 V)) : Finset V := by
  classical
  exact E.biUnion Sym2.toFinset

@[simp] theorem mem_edgeEndpoints
    {V : Type u} (E : Finset (Sym2 V)) (x : V) :
    x ∈ edgeEndpoints E ↔ ∃ e ∈ E, x ∈ e := by
  classical
  simp [edgeEndpoints]

/-- A set of `s` edges has at most `2 * s` endpoints. -/
theorem card_edgeEndpoints_le
    {V : Type u} (E : Finset (Sym2 V)) : (edgeEndpoints E).card ≤ 2 * E.card := by
  classical
  calc
    (edgeEndpoints E).card ≤ E.card * 2 :=
      Finset.card_biUnion_le_card_mul E Sym2.toFinset 2 (by
        intro e _
        rw [Sym2.card_toFinset]
        split_ifs <;> omega)
    _ = 2 * E.card := Nat.mul_comm _ _

theorem pair_mem_edgeEndpoints
    {V : Type u} (E : Finset (Sym2 V)) {a b : V} (h : s(a, b) ∈ E) :
    a ∈ edgeEndpoints E ∧ b ∈ edgeEndpoints E := by
  constructor
  · exact (mem_edgeEndpoints E a).mpr ⟨s(a, b), h, by simp⟩
  · exact (mem_edgeEndpoints E b).mpr ⟨s(a, b), h, by simp⟩

/-- Finite bad-edge repair with the exact `2 * s` closed-walk threshold.
The ambient graph may be infinite. The deleted pairs need not all be edges. -/
theorem colorable_three_of_deleteEdges_of_no_short_odd_closedWalk
    {V : Type u} (G : SimpleGraph V) (E : Finset (Sym2 V)) (s : ℕ)
    (hcard : E.card ≤ s) (hdel : (G.deleteEdges (E : Set (Sym2 V))).IsBipartite)
    (hnoOdd : ∀ x (p : G.Walk x x), p.length ≤ 2 * s → ¬ Odd p.length) :
    G.Colorable 3 := by
  classical
  let T := edgeEndpoints E
  have hTcard : (T : Set V).ncard ≤ 2 * s := by
    simpa only [Set.ncard_coe_finset] using
      (card_edgeEndpoints_le E).trans (Nat.mul_le_mul_left 2 hcard)
  apply colorable_three_of_bipartite_endpoints G (E : Set (Sym2 V)) (T : Set V)
    (fun he => pair_mem_edgeEndpoints E he) hdel
  exact isBipartite_induce_of_no_short_odd_closedWalk G (T : Set V) T.finite_toSet
    (2 * s) hTcard hnoOdd

/-- Cycle-only version of the finite bad-edge repair theorem, with the same
exact threshold. -/
theorem colorable_three_of_deleteEdges_of_no_short_odd_cycle
    {V : Type u} (G : SimpleGraph V) (E : Finset (Sym2 V)) (s : ℕ)
    (hcard : E.card ≤ s) (hdel : (G.deleteEdges (E : Set (Sym2 V))).IsBipartite)
    (hnoOdd : ∀ x (p : G.Walk x x),
      p.IsCycle → p.length ≤ 2 * s → ¬ Odd p.length) :
    G.Colorable 3 := by
  apply colorable_three_of_deleteEdges_of_no_short_odd_closedWalk G E s hcard hdel
  intro x p hlen hp
  obtain ⟨y, q, hcycle, hodd, hle⟩ := exists_odd_cycle_length_le_of_odd_closedWalk p hp
  exact hnoOdd y q hcycle (hle.trans hlen) hodd

/-- Set-finite interface to the bad-edge repair theorem. No assumption that
`E ⊆ G.edgeSet` is needed, so in particular the result applies to such edge sets. -/
theorem colorable_three_of_deleteEdges_finite_of_no_short_odd_closedWalk
    {V : Type u} (G : SimpleGraph V) (E : Set (Sym2 V)) (hfinite : E.Finite)
    (s : ℕ) (hcard : E.ncard ≤ s) (hdel : (G.deleteEdges E).IsBipartite)
    (hnoOdd : ∀ x (p : G.Walk x x), p.length ≤ 2 * s → ¬ Odd p.length) :
    G.Colorable 3 := by
  apply colorable_three_of_deleteEdges_of_no_short_odd_closedWalk G hfinite.toFinset s
  · simpa only [← Set.ncard_eq_toFinset_card E hfinite] using hcard
  · simpa only [hfinite.coe_toFinset] using hdel
  · exact hnoOdd

/-- Without any odd-girth assumption, deleting at most `s` edges to a bipartite
graph gives an `(s + 2)`-coloring. Pick one endpoint per deleted edge, give those
vertices distinct new colors, and keep the two-coloring on the complement. -/
theorem colorable_add_two_of_deleteEdges
    {V : Type u} (G : SimpleGraph V) (E : Finset (Sym2 V)) (s : ℕ)
    (hcard : E.card ≤ s) (hdel : (G.deleteEdges (E : Set (Sym2 V))).IsBipartite) :
    G.Colorable (s + 2) := by
  classical
  let pick : Sym2 V → V := fun e => e.out.1
  let T : Finset V := E.image pick
  have hTcard : T.card ≤ s := (Finset.card_image_le).trans hcard
  have hcover : ∀ {a b}, G.Adj a b → s(a, b) ∈ (E : Set (Sym2 V)) →
      a ∈ (T : Set V) ∨ b ∈ (T : Set V) := by
    intro a b _ he
    have hmem : pick s(a, b) ∈ T := Finset.mem_image_of_mem pick he
    rcases Sym2.mem_iff.mp (Sym2.out_fst_mem s(a, b)) with ha | hb
    · exact Or.inl (ha ▸ hmem)
    · exact Or.inr (hb ▸ hmem)
  have hT : (G.induce (T : Set V)).Colorable T.card := by
    simpa using colorable_of_fintype (G.induce (T : Set V))
  exact Colorable.mono (Nat.add_le_add_right hTcard 2)
    (colorable_add_of_induce_compl G (T : Set V) hT
      (isBipartite_induce_compl_of_deleteEdges G (E : Set (Sym2 V)) (T : Set V)
        hcover hdel))

/-- Set-finite interface to the unconditional `(s + 2)` bound. -/
theorem colorable_add_two_of_deleteEdges_finite
    {V : Type u} (G : SimpleGraph V) (E : Set (Sym2 V)) (hfinite : E.Finite)
    (s : ℕ) (hcard : E.ncard ≤ s) (hdel : (G.deleteEdges E).IsBipartite) :
    G.Colorable (s + 2) := by
  apply colorable_add_two_of_deleteEdges G hfinite.toFinset s
  · simpa only [← Set.ncard_eq_toFinset_card E hfinite] using hcard
  · simpa only [hfinite.coe_toFinset] using hdel

/-- The initial small-bad-edge case needs no odd-girth assumption. -/
theorem colorable_three_of_deleteEdges_card_le_one
    {V : Type u} (G : SimpleGraph V) (E : Finset (Sym2 V))
    (hcard : E.card ≤ 1) (hdel : (G.deleteEdges (E : Set (Sym2 V))).IsBipartite) :
    G.Colorable 3 :=
  colorable_add_two_of_deleteEdges G E 1 hcard hdel

/-- Restricting an ambient edge-deletion set to an induced graph does not
increase its cardinality. The resulting deletion graph is exactly the induced
part of the ambient deletion graph. Neither vertex set needs to be finite. -/
theorem exists_finset_deleteEdges_induce
    {V : Type u} (G : SimpleGraph V) (A : Set V) (E : Finset (Sym2 V)) :
    ∃ F : Finset (Sym2 A), F.card ≤ E.card ∧
      (G.induce A).deleteEdges (F : Set (Sym2 A)) =
        (G.deleteEdges (E : Set (Sym2 V))).induce A := by
  classical
  let f : Sym2 A → Sym2 V := Sym2.map Subtype.val
  have hf : Function.Injective f := Sym2.map.injective Subtype.val_injective
  let F : Set (Sym2 A) := f ⁻¹' (E : Set (Sym2 V))
  have hF : F.Finite := E.finite_toSet.preimage hf.injOn
  refine ⟨hF.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card F hF, ← Set.ncard_coe_finset E]
    exact Set.ncard_le_ncard_of_injOn f (fun _ he => he) hf.injOn E.finite_toSet
  · ext a b
    simp only [hF.coe_toFinset, deleteEdges_adj, induce_adj, F, Set.mem_preimage,
      f, Sym2.map_mk]

/-- Annulus-ready repair: the finite bad-edge set still has the ambient type
`Finset (Sym2 V)`, while both hypotheses are local to the induced graph on `A`. -/
theorem colorable_three_induce_of_deleteEdges_of_no_short_odd_closedWalk
    {V : Type u} (G : SimpleGraph V) (A : Set V) (E : Finset (Sym2 V)) (s : ℕ)
    (hcard : E.card ≤ s)
    (hdel : ((G.deleteEdges (E : Set (Sym2 V))).induce A).IsBipartite)
    (hnoOdd : ∀ x (p : (G.induce A).Walk x x),
      p.length ≤ 2 * s → ¬ Odd p.length) :
    (G.induce A).Colorable 3 := by
  obtain ⟨F, hF, hEq⟩ := exists_finset_deleteEdges_induce G A E
  exact colorable_three_of_deleteEdges_of_no_short_odd_closedWalk (G.induce A) F s
    (hF.trans hcard) (by simpa only [hEq] using hdel) hnoOdd

/-- The unconditional initial-piece bound, retaining ambient edge sets. -/
theorem colorable_add_two_induce_of_deleteEdges
    {V : Type u} (G : SimpleGraph V) (A : Set V) (E : Finset (Sym2 V)) (s : ℕ)
    (hcard : E.card ≤ s)
    (hdel : ((G.deleteEdges (E : Set (Sym2 V))).induce A).IsBipartite) :
    (G.induce A).Colorable (s + 2) := by
  obtain ⟨F, hF, hEq⟩ := exists_finset_deleteEdges_induce G A E
  exact colorable_add_two_of_deleteEdges (G.induce A) F s
    (hF.trans hcard) (by simpa only [hEq] using hdel)

end Erdos74Aux
