import Submission.LargeIndependence

/-!
# Triangle-free graphs with no induced matching of size two

This file proves a sparse-half theorem without importing the problem
specification.  The proof uses an edge-neighborhood dichotomy rather than the
odd-cycle characterization of bipartite graphs: in the absence of a 5-cycle,
an edge and its two neighborhoods give a cover by two independent sets.  In
the presence of a 5-cycle, its five neighborhoods (with the isolated vertices
added) cover every vertex at least twice.
-/

namespace NoTwoMatching

open Finset
open scoped BigOperators

variable {V : Type*}

/-- No two edges induce a `2K2`: among their four cross-pairs at least one
is adjacent.  The formulation also works when the two edges share an endpoint. -/
def InducedTwoK2Free (G : SimpleGraph V) : Prop :=
  ∀ ⦃a b c d : V⦄, G.Adj a b → G.Adj c d →
    G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d

/-- A `2K2` is exactly two edges with no cross-edge.  Four distinct vertices
need not be stipulated separately: the two edges and the cross-nonedges force
them to be distinct. -/
def HasInducedTwoK2 (G : SimpleGraph V) : Prop :=
  ∃ a b c d : V, G.Adj a b ∧ G.Adj c d ∧
    ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d

theorem inducedTwoK2Free_iff (G : SimpleGraph V) :
    InducedTwoK2Free G ↔ ¬ HasInducedTwoK2 G := by
  classical
  constructor
  · intro h ⟨a, b, c, d, hab, hcd, hac, had, hbc, hbd⟩
    rcases h hab hcd with hac' | had' | hbc' | hbd'
    · exact hac hac'
    · exact had had'
    · exact hbc hbc'
    · exact hbd hbd'
  · intro h a b c d hab hcd
    by_contra hn
    push Not at hn
    exact h ⟨a, b, c, d, hab, hcd, hn⟩

/-- A length-five closed walk.  In a triangle-free graph it is necessarily an
induced 5-cycle; we do not need to make injectivity part of this definition. -/
def FiveCycle (G : SimpleGraph V) (c : Fin 5 → V) : Prop :=
  ∀ i : Fin 5, G.Adj (c i) (c (i + 1))

theorem no_triangle (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) : ¬ G.Adj a c := by
  classical
  intro hac
  exact hfree {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

/-- The five successive edges suffice to construct a 5-cycle witness. -/
theorem fiveCycle_of_edges (G : SimpleGraph V) {a b c d e : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hea : G.Adj e a) :
    ∃ f : Fin 5 → V, FiveCycle G f := by
  refine ⟨![a, b, c, d, e], ?_⟩
  intro i
  fin_cases i
  · simpa using hab
  · simpa using hbc
  · simpa using hcd
  · simpa using hde
  · simpa using hea

/-- In a triangle-free graph the two vertices opposite a cycle vertex are
non-neighbors of it. -/
theorem cycle_no_chord (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    {c : Fin 5 → V} (hc : FiveCycle G c) (i : Fin 5) :
    ¬ G.Adj (c i) (c (i + 2)) ∧ ¬ G.Adj (c i) (c (i + 3)) := by
  have h12 : G.Adj (c (i + 1)) (c (i + 2)) := by
    simpa [add_assoc] using hc (i + 1)
  have h04 : G.Adj (c i) (c (i + 4)) := by
    simpa [add_assoc] using (hc (i + 4)).symm
  have h43 : G.Adj (c (i + 4)) (c (i + 3)) := by
    simpa [add_assoc] using (hc (i + 3)).symm
  exact ⟨no_triangle G hfree (hc i) h12, no_triangle G hfree h04 h43⟩

/-- A vertex meeting the cycle has at least two distinct cycle-neighbors:
otherwise its edge to the cycle and the opposite cycle edge induce `2K2`. -/
theorem cycle_trace_has_second (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (h2 : InducedTwoK2Free G) {c : Fin 5 → V} (hc : FiveCycle G c)
    {x : V} (i : Fin 5) (hxi : G.Adj x (c i)) :
    ∃ j : Fin 5, j ≠ i ∧ G.Adj x (c j) := by
  have hedge : G.Adj (c (i + 2)) (c (i + 3)) := by
    simpa [add_assoc] using hc (i + 2)
  have hnc := cycle_no_chord G hfree hc i
  rcases h2 hxi hedge with h | h | h | h
  · exact ⟨i + 2, by fin_cases i <;> decide, h⟩
  · exact ⟨i + 3, by fin_cases i <;> decide, h⟩
  · exact False.elim (hnc.1 h)
  · exact False.elim (hnc.2 h)

/-- A vertex missing the whole cycle is isolated.  Otherwise every cycle edge
would have to meet its neighbor's cycle-neighborhood; triangle-freeness then
forces an impossible alternating pattern around the odd cycle. -/
theorem cycle_zero_trace_is_isolated (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (h2 : InducedTwoK2Free G) {c : Fin 5 → V} (hc : FiveCycle G c)
    {x : V} (hx : ∀ i, ¬ G.Adj x (c i)) : ∀ y, ¬ G.Adj x y := by
  intro y hxy
  have hhit (i : Fin 5) : G.Adj y (c i) ∨ G.Adj y (c (i + 1)) := by
    rcases h2 hxy (hc i) with h | h | h | h
    · exact False.elim (hx i h)
    · exact False.elim (hx (i + 1) h)
    · exact Or.inl h
    · exact Or.inr h
  have hnot (i : Fin 5) : ¬ (G.Adj y (c i) ∧ G.Adj y (c (i + 1))) := by
    rintro ⟨h1, h2⟩
    exact no_triangle G hfree h1.symm h2 (hc i)
  have e0 := hhit 0
  have e1 := hhit 1
  have e2 := hhit 2
  have e3 := hhit 3
  have e4 := hhit 4
  have t0 := hnot 0
  have t1 := hnot 1
  have t2 := hnot 2
  have t3 := hnot 3
  have t4 := hnot 4
  simp only [Fin.isValue, Fin.reduceAdd] at e0 e1 e2 e3 e4 t0 t1 t2 t3 t4
  tauto

/-- If there is no 5-cycle, two independent sets cover the graph.  For an
edge `uv`, vertices outside `N(u) ∪ N(v)` are independent (by 2K2-freeness).
Such a vertex cannot have neighbors in both `N(u)` and `N(v)`, because these
would give a five-cycle through `uv`. -/
theorem independent_double_cover_without_cycle (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (h2 : InducedTwoK2Free G)
    (hno : ¬ ∃ c : Fin 5 → V, FiveCycle G c) :
    ∃ A B : Set V, G.IsIndepSet A ∧ G.IsIndepSet B ∧ A ∪ B = Set.univ := by
  classical
  by_cases hedge : ∃ u v, G.Adj u v
  · obtain ⟨u, v, huv⟩ := hedge
    have hR {x y : V} (hx : ¬ G.Adj u x ∧ ¬ G.Adj v x)
        (hy : ¬ G.Adj u y ∧ ¬ G.Adj v y) : ¬ G.Adj x y := by
      intro hxy
      rcases h2 huv hxy with h | h | h | h
      · exact hx.1 h
      · exact hy.1 h
      · exact hx.2 h
      · exact hy.2 h
    have hcross (x b : V) (ha : ∃ a, G.Adj u a ∧ G.Adj x a)
        (hb : G.Adj v b) : ¬ G.Adj x b := by
      intro hxb
      obtain ⟨a, hua, hxa⟩ := ha
      apply hno
      exact fiveCycle_of_edges G hua hxa.symm hxb hb.symm huv.symm
    let A : Set V := {x | G.Adj u x ∨
      ((¬ G.Adj u x ∧ ¬ G.Adj v x) ∧ ¬ ∃ a, G.Adj u a ∧ G.Adj x a)}
    let B : Set V := {x | G.Adj v x ∨
      ((¬ G.Adj u x ∧ ¬ G.Adj v x) ∧ ∃ a, G.Adj u a ∧ G.Adj x a)}
    have hA : G.IsIndepSet A := by
      intro x hx y hy hne hxy
      change G.Adj u x ∨
        ((¬ G.Adj u x ∧ ¬ G.Adj v x) ∧ ¬ ∃ a, G.Adj u a ∧ G.Adj x a) at hx
      change G.Adj u y ∨
        ((¬ G.Adj u y ∧ ¬ G.Adj v y) ∧ ¬ ∃ a, G.Adj u a ∧ G.Adj y a) at hy
      rcases hx with hx | ⟨hxR, hxno⟩ <;> rcases hy with hy | ⟨hyR, hyno⟩
      · exact no_triangle G hfree hx.symm hy hxy
      · exact hyno ⟨x, hx, hxy.symm⟩
      · exact hxno ⟨y, hy, hxy⟩
      · exact hR hxR hyR hxy
    have hB : G.IsIndepSet B := by
      intro x hx y hy hne hxy
      change G.Adj v x ∨
        ((¬ G.Adj u x ∧ ¬ G.Adj v x) ∧ ∃ a, G.Adj u a ∧ G.Adj x a) at hx
      change G.Adj v y ∨
        ((¬ G.Adj u y ∧ ¬ G.Adj v y) ∧ ∃ a, G.Adj u a ∧ G.Adj y a) at hy
      rcases hx with hx | ⟨hxR, hxhas⟩ <;> rcases hy with hy | ⟨hyR, hyhas⟩
      · exact no_triangle G hfree hx.symm hy hxy
      · exact hcross y x hyhas hx hxy.symm
      · exact hcross x y hxhas hy hxy
      · exact hR hxR hyR hxy
    refine ⟨A, B, hA, hB, ?_⟩
    ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    change (G.Adj u x ∨
        ((¬ G.Adj u x ∧ ¬ G.Adj v x) ∧ ¬ ∃ a, G.Adj u a ∧ G.Adj x a)) ∨
      (G.Adj v x ∨
        ((¬ G.Adj u x ∧ ¬ G.Adj v x) ∧ ∃ a, G.Adj u a ∧ G.Adj x a))
    by_cases hux : G.Adj u x
    · exact Or.inl (Or.inl hux)
    by_cases hvx : G.Adj v x
    · exact Or.inr (Or.inl hvx)
    by_cases hx : ∃ a, G.Adj u a ∧ G.Adj x a
    · exact Or.inr (Or.inr ⟨⟨hux, hvx⟩, hx⟩)
    · exact Or.inl (Or.inr ⟨⟨hux, hvx⟩, hx⟩)
  · refine ⟨Set.univ, ∅, ?_, ?_, by simp⟩
    · intro x hx y hy hne hxy
      exact hedge ⟨x, y, hxy⟩
    · simp [SimpleGraph.IsIndepSet]

/-- A five-step closed walk in a triangle-free graph is an induced copy of
`C5`.  This also proves that the walk's five vertices are distinct. -/
theorem fiveCycle_isIndContained (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    {c : Fin 5 → V} (hc : FiveCycle G c) :
    SimpleGraph.IsIndContained (SimpleGraph.cycleGraph 5) G := by
  have hcases (i j : Fin 5) : j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 := by
    fin_cases i <;> fin_cases j <;> decide
  have hrel (i j : Fin 5) : G.Adj (c i) (c j) ↔ (SimpleGraph.cycleGraph 5).Adj i j := by
    have h1 : (SimpleGraph.cycleGraph 5).Adj i (i + 1) := by fin_cases i <;> decide
    have h2 : ¬ (SimpleGraph.cycleGraph 5).Adj i (i + 2) := by fin_cases i <;> decide
    have h3 : ¬ (SimpleGraph.cycleGraph 5).Adj i (i + 3) := by fin_cases i <;> decide
    have h4 : (SimpleGraph.cycleGraph 5).Adj i (i + 4) := by fin_cases i <;> decide
    have hg4 : G.Adj (c i) (c (i + 4)) := by
      simpa [add_assoc] using (hc (i + 4)).symm
    rcases hcases i j with rfl | rfl | rfl | rfl | rfl
    · simp
    · exact iff_of_true (hc i) h1
    · exact iff_of_false (cycle_no_chord G hfree hc i).1 h2
    · exact iff_of_false (cycle_no_chord G hfree hc i).2 h3
    · exact iff_of_true hg4 h4
  have hsep : ∀ i j : Fin 5,
      (∀ k, (SimpleGraph.cycleGraph 5).Adj i k ↔ (SimpleGraph.cycleGraph 5).Adj j k) →
        i = j := by
    decide +kernel
  have hinj : Function.Injective c := by
    intro i j hij
    apply hsep i j
    intro k
    rw [← hrel i k, ← hrel j k, hij]
  exact ⟨{ toFun := c, inj' := hinj, map_rel_iff' := fun {i j} => hrel i j }⟩

/-- A triangle-free graph has such a five-step walk exactly when it contains
an induced copy of the five-cycle. -/
theorem fiveCycle_iff_isIndContained (G : SimpleGraph V) (hfree : G.CliqueFree 3) :
    (∃ c : Fin 5 → V, FiveCycle G c) ↔
      SimpleGraph.IsIndContained (SimpleGraph.cycleGraph 5) G := by
  constructor
  · rintro ⟨c, hc⟩
    exact fiveCycle_isIndContained G hfree hc
  · rintro ⟨f⟩
    refine ⟨fun i => f i, ?_⟩
    intro i
    rw [f.map_rel_iff]
    fin_cases i <;> decide

/-- The two-set cover in the cycle-free case really is a bipartition, even
for infinite graphs. -/
theorem bipartite_without_five_cycle (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (h2 : InducedTwoK2Free G) (hno : ¬ ∃ c : Fin 5 → V, FiveCycle G c) :
    G.IsBipartite := by
  classical
  obtain ⟨A, B, hA, hB, hcover⟩ := independent_double_cover_without_cycle G hfree h2 hno
  refine ⟨SimpleGraph.Coloring.mk (fun x => if x ∈ A then (0 : Fin 2) else 1) ?_⟩
  intro x y hxy
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
  · exact False.elim (hA hx hy hxy.ne hxy)
  · simp [hx, hy]
  · simp [hx, hy]
  · have hxB : x ∈ B := by
      have hc : x ∈ A ∪ B := by rw [hcover]; exact Set.mem_univ x
      have hc' : x ∈ A ∨ x ∈ B := hc
      exact hc'.resolve_left hx
    have hyB : y ∈ B := by
      have hc : y ∈ A ∪ B := by rw [hcover]; exact Set.mem_univ y
      have hc' : y ∈ A ∨ y ∈ B := hc
      exact hc'.resolve_left hy
    exact False.elim (hB hxB hyB hxy.ne hxy)

/-- In the triangle-free, induced-`2K2`-free class, absence of an induced
5-cycle forces bipartiteness. -/
theorem bipartite_of_no_induced_cycle5 (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (h2 : InducedTwoK2Free G)
    (hno : ¬ SimpleGraph.IsIndContained (SimpleGraph.cycleGraph 5) G) : G.IsBipartite := by
  apply bipartite_without_five_cycle G hfree h2
  intro h
  exact hno ((fiveCycle_iff_isIndContained G hfree).mp h)

section Finite

variable [Fintype V]

/-- A neighborhood together with all the isolated vertices. -/
noncomputable def neighborhoodPlusIsolates (G : SimpleGraph V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => G.Adj v x ∨ ∀ y, ¬ G.Adj x y)

@[simp] theorem mem_neighborhoodPlusIsolates (G : SimpleGraph V) (v x : V) :
    x ∈ neighborhoodPlusIsolates G v ↔ G.Adj v x ∨ ∀ y, ¬ G.Adj x y := by
  classical
  simp [neighborhoodPlusIsolates]

/-- In a triangle-free graph this augmented neighborhood is independent. -/
theorem neighborhoodPlusIsolates_independent (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (v : V) :
    G.IsIndepSet (neighborhoodPlusIsolates G v : Set V) := by
  intro x hx y hy hne hxy
  change x ∈ neighborhoodPlusIsolates G v at hx
  change y ∈ neighborhoodPlusIsolates G v at hy
  rcases (mem_neighborhoodPlusIsolates G v x).mp hx with hx | hx
  · rcases (mem_neighborhoodPlusIsolates G v y).mp hy with hy | hy
    · exact no_triangle G hfree hx.symm hy hxy
    · exact hy x hxy.symm
  · exact hx y hxy

open Classical in
/-- Every vertex belongs to at least two of the five independent augmented
neighborhoods of a 5-cycle. -/
theorem cycle_augmented_double_cover (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (h2 : InducedTwoK2Free G) {c : Fin 5 → V} (hc : FiveCycle G c) (x : V) :
    2 ≤ (Finset.univ.filter (fun i : Fin 5 =>
      x ∈ neighborhoodPlusIsolates G (c i))).card := by
  classical
  let I : Finset (Fin 5) := Finset.univ.filter
    (fun i => x ∈ neighborhoodPlusIsolates G (c i))
  change 2 ≤ I.card
  have hi (i : Fin 5) (h : G.Adj x (c i)) : i ∈ I := by
    simp [I, h.symm]
  by_cases h : ∃ i, G.Adj x (c i)
  · obtain ⟨i, hxi⟩ := h
    obtain ⟨j, hji, hxj⟩ := cycle_trace_has_second G hfree h2 hc i hxi
    have hsub : ({i, j} : Finset (Fin 5)) ⊆ I := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hi i hxi, hi j hxj⟩
    have hcard := Finset.card_le_card hsub
    have hpair : ({i, j} : Finset (Fin 5)).card = 2 := by simp [Ne.symm hji]
    omega
  · have hx : ∀ i, ¬ G.Adj x (c i) := by simpa using h
    have hiso := cycle_zero_trace_is_isolated G hfree h2 hc hx
    have hI : I = Finset.univ := by
      ext i
      simp [I, hiso]
    rw [hI]
    simp

/-- Double-count the five augmented cycle neighborhoods and take a largest
independent set.  This gives the sharp lower bound `alpha ≥ 2n/5`. -/
theorem large_independent_of_cycle (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (h2 : InducedTwoK2Free G) {c : Fin 5 → V} (hc : FiveCycle G c) :
    ∃ A : Finset V, G.IsIndepSet (A : Set V) ∧ 2 * Fintype.card V ≤ 5 * A.card := by
  classical
  obtain ⟨A, hA, hmax⟩ := LargeIndependence.exists_maximum_independent_set G
  let N : Fin 5 → Finset V := fun i => neighborhoodPlusIsolates G (c i)
  have hN (i : Fin 5) : (N i).card ≤ A.card :=
    hmax (N i) (neighborhoodPlusIsolates_independent G hfree (c i))
  have hpoint (x : V) : 2 ≤ ∑ i : Fin 5, if x ∈ N i then (1 : ℕ) else 0 := by
    have h := cycle_augmented_double_cover G hfree h2 hc x
    change 2 ≤ (Finset.univ.filter (fun i => x ∈ N i)).card at h
    simpa only [Finset.card_eq_sum_ones, Finset.sum_filter] using h
  have hsum : (∑ x : V, (2 : ℕ)) ≤
      ∑ x : V, ∑ i : Fin 5, if x ∈ N i then (1 : ℕ) else 0 := by
    exact Finset.sum_le_sum (fun x _ => hpoint x)
  have hrewrite (i : Fin 5) :
      (∑ x : V, if x ∈ N i then (1 : ℕ) else 0) = (N i).card := by
    rw [Finset.sum_ite_mem]
    simp
  have hsum' : 2 * Fintype.card V ≤ ∑ i : Fin 5, (N i).card := by
    rw [Finset.sum_comm] at hsum
    simp only [hrewrite] at hsum
    simpa [Nat.mul_comm] using hsum
  have hsummax : (∑ i : Fin 5, (N i).card) ≤ ∑ _i : Fin 5, A.card := by
    exact Finset.sum_le_sum (fun i _ => hN i)
  refine ⟨A, hA, ?_⟩
  simpa using hsum'.trans hsummax

/-- Two independent sets covering the graph yield an independent half. -/
theorem large_independent_of_no_cycle (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (h2 : InducedTwoK2Free G) (hno : ¬ ∃ c : Fin 5 → V, FiveCycle G c) :
    ∃ A : Finset V, G.IsIndepSet (A : Set V) ∧ Fintype.card V ≤ 2 * A.card := by
  classical
  obtain ⟨A, B, hA, hB, hcover⟩ := independent_double_cover_without_cycle G hfree h2 hno
  let A' := A.toFinset
  let B' := B.toFinset
  have hA' : G.IsIndepSet (A' : Set V) := by simpa [A'] using hA
  have hB' : G.IsIndepSet (B' : Set V) := by simpa [B'] using hB
  have hcover' : A' ∪ B' = Finset.univ := by
    ext x
    have hx : x ∈ A ∪ B := by rw [hcover]; exact Set.mem_univ x
    simpa [A', B'] using hx
  have hcards := Finset.card_union_le A' B'
  rw [hcover', Finset.card_univ] at hcards
  by_cases hAB : A'.card ≤ B'.card
  · exact ⟨B', hB', by omega⟩
  · exact ⟨A', hA', by omega⟩

/-- The main structural conclusion.  The constant `2/5` is attained by a
5-cycle, while in the 5-cycle-free case an independent half exists. -/
theorem exists_large_independent (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (h2 : InducedTwoK2Free G) :
    ∃ A : Finset V, G.IsIndepSet (A : Set V) ∧ 2 * Fintype.card V ≤ 5 * A.card := by
  classical
  by_cases h : ∃ c : Fin 5 → V, FiveCycle G c
  · obtain ⟨c, hc⟩ := h
    exact large_independent_of_cycle G hfree h2 hc
  · obtain ⟨A, hA, hsize⟩ := large_independent_of_no_cycle G hfree h2 h
    exact ⟨A, hA, by omega⟩

/-- Every finite triangle-free, induced-`2K2`-free graph has a floor half
inducing at most `n²/50` edges.  The statement includes the empty graph and
requires no parity assumption on `n`. -/
theorem exists_sparse_floor_half (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (h2 : InducedTwoK2Free G) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  obtain ⟨A, hA, hsize⟩ := exists_large_independent G hfree h2
  exact LargeIndependence.exists_sparse_floor_half_of_large_independence G hfree A hA hsize

/-- The same theorem with the hypothesis written literally as the absence of
an induced matching of size two. -/
theorem sparse_half_of_no_induced_twoK2 (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (h2 : ¬ HasInducedTwoK2 G) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 :=
  exists_sparse_floor_half G hfree ((inducedTwoK2Free_iff G).mpr h2)

omit [Fintype V] in
/-- Duplicating every vertex preserves the absence of an induced `2K2`. -/
theorem twinGraph_inducedTwoK2Free (G : SimpleGraph V) (h2 : InducedTwoK2Free G) :
    InducedTwoK2Free (LargeIndependence.twinGraph G) := by
  intro a b c d hab hcd
  change G.Adj a.1 b.1 at hab
  change G.Adj c.1 d.1 at hcd
  exact h2 hab hcd

/-- An exact half-mass version, valid also in odd order: every vertex receives
a weight in `[0,1]`, the weights sum to `n/2`, and the weighted edge count is
at most `n²/50`.  Apply the floor-half theorem to the two-twin blow-up and
project back to weights `0`, `1/2`, `1`. -/
theorem exists_fractional_sparse_half (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (h2 : InducedTwoK2Free G) :
    ∃ f : V → ℝ, FractionalRounding.InUnitCube f ∧
      (∑ x, f x) = (Fintype.card V : ℝ) / 2 ∧
      50 * FractionalRounding.edgeCost G f ≤ (Fintype.card V : ℝ) ^ 2 := by
  classical
  let G' := LargeIndependence.twinGraph G
  have hfree' : G'.CliqueFree 3 := LargeIndependence.twinGraph_triangleFree G hfree
  have h2' : InducedTwoK2Free G' := twinGraph_inducedTwoK2Free G h2
  obtain ⟨S, hS, hcost⟩ := exists_sparse_floor_half G' hfree' h2'
  let T : Finset (V × Fin 2) := S.toFinset
  have hT : (T : Set (V × Fin 2)) = S := by simp [T]
  have hcard : Fintype.card (V × Fin 2) = 2 * Fintype.card V := by
    simp [Fintype.card_prod, Nat.mul_comm]
  have hTsize : T.card = Fintype.card V := by
    have hTS : T.card = S.ncard := by rw [← Set.ncard_coe_finset T, hT]
    rw [hcard] at hS
    omega
  refine ⟨LargeIndependence.twinWeight T, LargeIndependence.twinWeight_cube T, ?_, ?_⟩
  · rw [LargeIndependence.twinWeight_sum, hTsize]
  · have hcostR : (50 : ℝ) * ((G'.induce S).edgeSet.ncard : ℝ) ≤
        (2 * (Fintype.card V : ℝ)) ^ 2 := by
      have h : (50 : ℝ) * ((G'.induce S).edgeSet.ncard : ℝ) ≤
          (Fintype.card (V × Fin 2) : ℝ) ^ 2 := by exact_mod_cast hcost
      simpa [hcard] using h
    rw [LargeIndependence.twinWeight_edgeCost, hT]
    change 50 * (((G'.induce S).edgeSet.ncard : ℝ) / 4) ≤ _
    nlinarith only [hcostR]

/-- Contrapositive in the form of the floor-half density hypothesis. -/
theorem triangle_of_floor_half_dense (G : SimpleGraph V) (h2 : InducedTwoK2Free G)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2) :
    ¬ G.CliqueFree 3 := by
  intro hfree
  obtain ⟨S, hS, hedge⟩ := exists_sparse_floor_half G hfree h2
  have hsize : 2 * S.ncard + 1 ≥ Fintype.card V := by rw [hS]; omega
  have hcontra := hdense S hsize
  omega

end Finite

end NoTwoMatching

namespace NoTwoMatching

/-- The standard `2K2`, presented as the complement of a four-cycle. -/
def twoK2Graph : SimpleGraph (Fin 4) := (SimpleGraph.cycleGraph 4)ᶜ

instance : DecidableRel twoK2Graph.Adj := by
  unfold twoK2Graph
  infer_instance

/-- The endpoint formulation above is exactly mathlib's induced-containment
relation for the graph `2K2`. -/
theorem hasInducedTwoK2_iff_isIndContained {V : Type*} (G : SimpleGraph V) :
    HasInducedTwoK2 G ↔ SimpleGraph.IsIndContained twoK2Graph G := by
  classical
  constructor
  · rintro ⟨a, b, c, d, hab, hcd, hac, had, hbc, hbd⟩
    have hac' : a ≠ c := by intro h; subst c; exact hbc hab.symm
    have had' : a ≠ d := by intro h; subst d; exact hbd hab.symm
    have hbc' : b ≠ c := by intro h; subst c; exact hac hab
    have hbd' : b ≠ d := by intro h; subst d; exact had hab
    let f : Fin 4 → V := ![a, c, b, d]
    have hinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [f, hab.ne, hcd.ne]
    refine ⟨{ toFun := f, inj' := hinj, map_rel_iff' := ?_ }⟩
    intro i j
    have hba := hab.symm
    have hdc := hcd.symm
    have hca : ¬ G.Adj c a := fun h => hac h.symm
    have hda : ¬ G.Adj d a := fun h => had h.symm
    have hcb : ¬ G.Adj c b := fun h => hbc h.symm
    have hdb : ¬ G.Adj d b := fun h => hbd h.symm
    fin_cases i <;> fin_cases j <;>
      simp [f, twoK2Graph, SimpleGraph.compl_adj, SimpleGraph.cycleGraph_adj,
        hab, hba, hcd, hdc, hac, had, hbc, hbd, hca, hda, hcb, hdb] <;> decide
  · rintro ⟨f⟩
    refine ⟨f 0, f 2, f 1, f 3, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [f.map_rel_iff]; decide

/-- The endpoint condition agrees with the standard induced-subgraph API. -/
theorem inducedTwoK2Free_iff_not_isIndContained {V : Type*} (G : SimpleGraph V) :
    InducedTwoK2Free G ↔ ¬ SimpleGraph.IsIndContained twoK2Graph G := by
  rw [inducedTwoK2Free_iff, hasInducedTwoK2_iff_isIndContained]

/-- The `2n/5` independent-set bound, stated with mathlib induced containment. -/
theorem exists_large_independent_of_no_induced_copy {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (h2 : ¬ SimpleGraph.IsIndContained twoK2Graph G) :
    ∃ A : Finset V, G.IsIndepSet (A : Set V) ∧ 2 * Fintype.card V ≤ 5 * A.card :=
  exists_large_independent G hfree ((inducedTwoK2Free_iff_not_isIndContained G).mpr h2)

/-- Sparse halves, stated directly using mathlib induced containment. -/
theorem sparse_half_of_no_induced_copy {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (h2 : ¬ SimpleGraph.IsIndContained twoK2Graph G) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 :=
  exists_sparse_floor_half G hfree ((inducedTwoK2Free_iff_not_isIndContained G).mpr h2)

/-- Restricted Erdős-128 form: floor-half density forces a triangle when no
induced `2K2` is present. -/
theorem triangle_of_floor_half_dense_no_induced_copy {V : Type*} [Fintype V]
    (G : SimpleGraph V) (h2 : ¬ SimpleGraph.IsIndContained twoK2Graph G)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2) : ¬ G.CliqueFree 3 :=
  triangle_of_floor_half_dense G ((inducedTwoK2Free_iff_not_isIndContained G).mpr h2) hdense

open scoped BigOperators in
/-- The exact half-mass form with mathlib's induced-containment hypothesis. -/
theorem fractional_sparse_half_of_no_induced_copy {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hfree : G.CliqueFree 3)
    (h2 : ¬ SimpleGraph.IsIndContained twoK2Graph G) :
    ∃ f : V → ℝ, FractionalRounding.InUnitCube f ∧
      (∑ x, f x) = (Fintype.card V : ℝ) / 2 ∧
      50 * FractionalRounding.edgeCost G f ≤ (Fintype.card V : ℝ) ^ 2 :=
  exists_fractional_sparse_half G hfree ((inducedTwoK2Free_iff_not_isIndContained G).mpr h2)

/-- The forbidden graph consists exactly of the disjoint edges `0-2` and
`1-3`. -/
theorem twoK2Graph_adj (i j : Fin 4) :
    twoK2Graph.Adj i j ↔ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
      (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) := by
  fin_cases i <;> fin_cases j <;> decide

/-- The pentagon is triangle-free. -/
theorem cycle5_triangle_free : (SimpleGraph.cycleGraph 5).CliqueFree 3 := by
  apply SimpleGraph.cliqueFinset_eq_empty_iff.mp
  decide +kernel

/-- The pentagon has no induced matching of size two. -/
theorem cycle5_inducedTwoK2Free : InducedTwoK2Free (SimpleGraph.cycleGraph 5) := by
  unfold InducedTwoK2Free
  decide +kernel

/-- No independent set in a pentagon has more than two vertices. -/
theorem cycle5_independent_card_le_two :
    ∀ A : Finset (Fin 5), (SimpleGraph.cycleGraph 5).IsIndepSet (A : Set (Fin 5)) →
      A.card ≤ 2 := by
  decide +kernel

/-- The pentagon attains the `2n/5` independence bound. -/
theorem cycle5_sharp_independence :
    ∃ A : Finset (Fin 5), (SimpleGraph.cycleGraph 5).IsIndepSet (A : Set (Fin 5)) ∧
      A.card = 2 ∧ ∀ B : Finset (Fin 5),
        (SimpleGraph.cycleGraph 5).IsIndepSet (B : Set (Fin 5)) → B.card ≤ A.card := by
  refine ⟨{0, 2}, ?_, by decide, ?_⟩
  · decide +kernel
  · intro B hB
    have h := cycle5_independent_card_le_two B hB
    simpa using h

/-- The balanced two-fold blow-up of `C5`, a ten-vertex extremal example. -/
def doubledFiveCycle : SimpleGraph (Fin 5 × Fin 2) :=
  (SimpleGraph.cycleGraph 5).comap Prod.fst

instance : DecidableRel doubledFiveCycle.Adj := by
  change DecidableRel (fun x y : Fin 5 × Fin 2 => (SimpleGraph.cycleGraph 5).Adj x.1 y.1)
  infer_instance

theorem doubledFiveCycle_triangle_free : doubledFiveCycle.CliqueFree 3 :=
  LargeIndependence.twinGraph_triangleFree (SimpleGraph.cycleGraph 5) cycle5_triangle_free

theorem doubledFiveCycle_inducedTwoK2Free : InducedTwoK2Free doubledFiveCycle :=
  twinGraph_inducedTwoK2Free (SimpleGraph.cycleGraph 5) cycle5_inducedTwoK2Free

/-- A computable edge count for the ten-vertex example. -/
private def doubledFiveCycleEdgeCount (S : Finset (Fin 5 × Fin 2)) : ℕ :=
  (doubledFiveCycle.edgeFinset.filter fun e => e.toFinset ⊆ S).card

private theorem doubledFiveCycleEdgeCount_eq_induced (S : Finset (Fin 5 × Fin 2)) :
    (doubledFiveCycle.induce (S : Set (Fin 5 × Fin 2))).edgeSet.ncard =
      doubledFiveCycleEdgeCount S := by
  unfold doubledFiveCycleEdgeCount
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    SimpleGraph.card_filter_edgeFinset_toFinset_subset]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- Kernel-checked enumeration of all five-vertex subsets of the ten-vertex
example: each induces at least two edges. -/
private theorem doubledFiveCycle_half_count_check :
    ∀ S : Finset (Fin 5 × Fin 2), S.card = 5 → 2 ≤ doubledFiveCycleEdgeCount S := by
  decide +kernel

/-- Every half of the ten-vertex example induces at least two edges. -/
theorem doubledFiveCycle_half_lower (S : Set (Fin 5 × Fin 2)) (hS : S.ncard = 5) :
    2 ≤ (doubledFiveCycle.induce S).edgeSet.ncard := by
  classical
  let T := S.toFinset
  have hT : (T : Set (Fin 5 × Fin 2)) = S := by simp [T]
  have hcard : T.card = 5 := by rw [← Set.ncard_coe_finset T, hT, hS]
  have hcount := doubledFiveCycle_half_count_check T hcard
  rw [← doubledFiveCycleEdgeCount_eq_induced, hT] at hcount
  exact hcount

/-- The constant `1/50` is attained: this triangle-free induced-`2K2`-free
10-vertex graph has a half with exactly two edges, and no half has fewer. -/
theorem doubledFiveCycle_bound_sharp :
    doubledFiveCycle.CliqueFree 3 ∧ InducedTwoK2Free doubledFiveCycle ∧
    (∃ S : Set (Fin 5 × Fin 2), S.ncard = Fintype.card (Fin 5 × Fin 2) / 2 ∧
      50 * (doubledFiveCycle.induce S).edgeSet.ncard = (Fintype.card (Fin 5 × Fin 2)) ^ 2) ∧
    (∀ S : Set (Fin 5 × Fin 2), S.ncard = Fintype.card (Fin 5 × Fin 2) / 2 →
      (Fintype.card (Fin 5 × Fin 2)) ^ 2 ≤ 50 * (doubledFiveCycle.induce S).edgeSet.ncard) := by
  have hcard : Fintype.card (Fin 5 × Fin 2) = 10 := by decide
  refine ⟨doubledFiveCycle_triangle_free, doubledFiveCycle_inducedTwoK2Free, ?_, ?_⟩
  · let T : Finset (Fin 5 × Fin 2) := {(0, 0), (0, 1), (2, 0), (2, 1), (3, 0)}
    refine ⟨(T : Set (Fin 5 × Fin 2)), ?_, ?_⟩
    · rw [Set.ncard_coe_finset, hcard]
      decide +kernel
    · rw [hcard, doubledFiveCycleEdgeCount_eq_induced]
      decide +kernel
  · intro S hS
    have hsize : S.ncard = 5 := by rw [hcard] at hS; omega
    have h := doubledFiveCycle_half_lower S hsize
    rw [hcard]
    norm_num
    omega

end NoTwoMatching
