import Submission.Graph.Basic

/-!
# Small separators for graphs of bounded circumference

We explore a normal DFS forest implicitly. A live region attaches to a stack
(a simple path, nearest ancestor first); each of its vertices has a simple
path extending that stack. On pushing a root, the vertices reachable through
it are the child region, and the other vertices are the sibling region. No
edges run between those regions. By descending into a sufficiently large
region we can prune a block with between `b` and `2*b` vertices. Its exterior
neighbors are on the stack, and a back edge to a distant ancestor would give
a long cycle (`small_boundary_block`).

Keep the block together with its guard as a bag, but delete only the block
before recursing. Each pruning step removes at least `b` vertices and incurs
at most `t+1` extra vertices of bag order. `small_separator` partitions the
vertices outside all overlaps. `bounded_circumference_division` also assigns
each edge to a bag and controls the sum of the orders of the bags.
-/

namespace CyclePartition

/-- There is no simple cycle of length strictly greater than `t` in `E`. -/
def NoLongCycle (E : Edges) (t : ℕ) : Prop :=
  ¬ ∃ (a : ℕ) (l : List ℕ), (a :: l).Nodup ∧ 2 ≤ l.length ∧
    t < (a :: l).length ∧ cycleEdges a l ⊆ E

/-- Bounded circumference is hereditary under taking edge subsets. -/
theorem NoLongCycle.mono {E F : Edges} {t : ℕ} (ht : NoLongCycle E t) (hF : F ⊆ E) :
    NoLongCycle F t := by
  rintro ⟨a, l, hn, h₂, hlen, he⟩
  exact ht ⟨a, l, hn, h₂, hlen, he.trans hF⟩

namespace Separator

/-- Adjacency in the undirected edge finset. -/
abbrev Adj (E : Edges) (x y : ℕ) : Prop := s(x,y) ∈ E

private theorem adj_symm {E : Edges} {x y : ℕ} (h : Adj E x y) : Adj E y x := by
  simpa only [Adj, Sym2.eq_swap (a := y) (b := x)] using h

/-- Translate chains for the adjacency relation to the edge lists of `Basic`. -/
theorem pathEdges_subset_of_chain {E : Edges} {l : List ℕ} (h : l.IsChain (Adj E)) :
    pathEdges l ⊆ E := by
  induction h with
  | nil => simp [pathEdges]
  | singleton => simp [pathEdges]
  | cons_cons he _ ih =>
    simpa [pathEdges, Finset.insert_subset_iff] using And.intro he ih

/-- `x` can be reached by extending the stack `p` using only vertices of `U`.
Lists run from the reached vertex back towards the root. -/
def Reached (E : Edges) (U : Vertices) (p : List ℕ) (x : ℕ) : Prop :=
  ∃ m : List ℕ, (∀ z ∈ x :: m, z ∈ U) ∧ ((x :: m) ++ p).Nodup ∧
    ((x :: m) ++ p).IsChain (Adj E)

/-- A back edge from a reached vertex can land only on a recent ancestor. -/
theorem back_edge_mem_take {E : Edges} {U : Vertices} {p : List ℕ} {x y t : ℕ}
    (ht : NoLongCycle E t) (hx : Reached E U p x) (hy : y ∈ p) (he : Adj E x y) :
    y ∈ p.take (t + 1) := by
  obtain ⟨m, _, hn, hc⟩ := hx
  obtain ⟨u, v, rfl, hyu⟩ := List.eq_append_cons_of_mem hy
  rw [List.mem_take_iff_idxOf_lt hy, List.idxOf_append_of_notMem hyu]
  simp only [List.idxOf_cons_self, Nat.add_zero]
  by_contra! hlen
  apply ht
  have hn' : ((((x :: m) ++ u) ++ [y]) ++ v).Nodup := by
    simpa only [List.append_assoc, List.singleton_append] using hn
  have hc' : (((x :: m) ++ u) ++ y :: v).IsChain (Adj E) := by
    simpa only [List.append_assoc] using hc
  have hclose : (((x :: m) ++ u) ++ y :: [x]).IsChain (Adj E) :=
    List.isChain_split.mpr ⟨(List.isChain_split.mp hc').1, List.isChain_pair.mpr (adj_symm he)⟩
  refine ⟨x, m ++ u ++ [y], ?_, ?_, ?_, ?_⟩
  · simpa only [List.cons_append, List.append_assoc] using hn'.of_append_left
  · simp only [List.length_append, List.length_singleton]; omega
  · simp only [List.length_cons, List.length_append]; omega
  · apply pathEdges_subset_of_chain
    simpa only [List.cons_append, List.append_assoc, List.nil_append] using hclose

private theorem reached_of_mem {E : Edges} {U : Vertices} {q p : List ℕ} {y : ℕ}
    (hU : ∀ z ∈ q, z ∈ U) (hn : (q ++ p).Nodup) (hc : (q ++ p).IsChain (Adj E))
    (hy : y ∈ q) : Reached E U p y := by
  obtain ⟨i, j, rfl, _⟩ := List.eq_append_cons_of_mem hy
  rw [List.append_assoc] at hn hc
  exact ⟨j, fun z hz => hU z (List.mem_append_right _ hz),
    hn.of_append_right, hc.right_of_append⟩

private theorem Reached.exists_root {E : Edges} {U : Vertices} {p : List ℕ} {x : ℕ}
    (h : Reached E U p x) : ∃ r ∈ U, (r :: p).Nodup ∧ (r :: p).IsChain (Adj E) := by
  obtain ⟨m, hm, hn, hc⟩ := h
  obtain hnil | ⟨q, r, heq⟩ := List.eq_nil_or_concat' (x :: m)
  · cases hnil
  rw [heq] at hm hn hc
  rw [List.append_assoc, List.singleton_append] at hn hc
  exact ⟨r, hm r (by simp), hn.of_append_right, hc.right_of_append⟩

/-- `A` is a union of components in the graph restricted to `U`. -/
private def ClosedIn (E : Edges) (U A : Vertices) : Prop :=
  ∀ ⦃x y⦄, x ∈ A → y ∈ U → Adj E x y → y ∈ A

private theorem Reached.restrict {E : Edges} {U A : Vertices} {p : List ℕ} {x : ℕ}
    (h : Reached E U p x) (hA : ClosedIn E U A) (hx : x ∈ A) : Reached E A p x := by
  obtain ⟨m, hm, hn, hc⟩ := h
  have hch : (x :: m).IsChain (fun a b => Adj E a b ∧ b ∈ U) :=
    hc.left_of_append.imp_of_mem_imp (fun _ b _ hb he => ⟨he, hm b hb⟩)
  exact ⟨m, hch.induction (· ∈ A) _ (fun {_ _} he ha => hA ha he.2 he.1) (fun _ => hx), hn, hc⟩

/-- The union of the components of `U` reachable from the tip of `p`. -/
private noncomputable def region (E : Edges) (U : Vertices) (p : List ℕ) : Vertices :=
  open scoped Classical in U.filter (Reached E U p)

private theorem mem_region {E : Edges} {U : Vertices} {p : List ℕ} {x : ℕ} :
    x ∈ region E U p ↔ Reached E U p x := by
  classical
  rw [region, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨h.choose_spec.1 x List.mem_cons_self, h⟩⟩

private theorem region_subset (E : Edges) (U : Vertices) (p : List ℕ) : region E U p ⊆ U := by
  classical
  exact Finset.filter_subset ..

private theorem region_closed {E : Edges} {U : Vertices} {p : List ℕ}
    (hf : ∀ z ∈ U, z ∉ p) : ClosedIn E U (region E U p) := by
  intro x y hx hy he
  obtain ⟨m, hm, hn, hc⟩ := mem_region.mp hx
  apply mem_region.mpr
  by_cases hym : y ∈ x :: m
  · exact reached_of_mem hm hn hc hym
  · refine ⟨x :: m, ?_, List.nodup_cons.mpr ⟨?_, hn⟩, .cons_cons (adj_symm he) hc⟩
    · exact List.forall_mem_cons.mpr ⟨hy, hm⟩
    · change y ∉ (x :: m) ++ p
      simpa only [List.mem_append, not_or] using And.intro hym (hf y hy)

/-- A live region in the DFS. Its exterior neighbors in `S` can only be on
its stack, and every vertex in it attaches to the tip of that stack. -/
private structure Frontier (S : Vertices) (E : Edges) (U : Vertices) (p : List ℕ) : Prop where
  sub : U ⊆ S
  stack : ∀ z ∈ p, z ∈ S
  fresh : ∀ z ∈ U, z ∉ p
  boundary : ∀ ⦃x y⦄, x ∈ U → y ∈ S → y ∉ U → Adj E x y → y ∈ p
  reached : ∀ x ∈ U, Reached E U p x

/-- The DFS fork: push `r` to explore its descendants, or skip its entire
component and continue with the remaining siblings. Both regions inherit all
the frontier invariants; their orders add up to `U.card - 1`. -/
private theorem Frontier.fork {S U : Vertices} {E : Edges} {p : List ℕ}
    (f : Frontier S E U p) (hne : U.Nonempty) :
    ∃ r ∈ U, ∃ C R : Vertices, C.card + R.card + 1 = U.card ∧
      Frontier S E C (r :: p) ∧ Frontier S E R p := by
  classical
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hn, hc⟩ := (f.reached x hx).exists_root
  let D := U.erase r
  let C := region E D (r :: p)
  let R := D \ C
  have hD : D ⊆ U := Finset.erase_subset ..
  have hC : C ⊆ D := region_subset ..
  have hR : R ⊆ D := Finset.sdiff_subset
  have hf (z : ℕ) (hz : z ∈ D) : z ∉ r :: p := by
    simpa only [List.mem_cons, not_or] using And.intro (Finset.ne_of_mem_erase hz) (f.fresh z (hD hz))
  have hcC : ClosedIn E D C := region_closed hf
  have hrC {z : ℕ} (hz : z ∈ D) (he : Adj E z r) : z ∈ C :=
    mem_region.mpr ⟨[], by simpa using hz, List.nodup_cons.mpr ⟨hf z hz, hn⟩, .cons_cons he hc⟩
  have hcR : ClosedIn E U R := by
    intro a z ha hz he
    obtain ⟨haD, haC⟩ := Finset.mem_sdiff.mp ha
    have hzr : z ≠ r := by rintro rfl; exact haC (hrC haD he)
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzr, hz⟩, fun hzC => ?_⟩
    exact haC (hcC hzC haD (adj_symm he))
  refine ⟨r, hr, C, R, ?_, ?_, ?_⟩
  · have h₁ : R.card + C.card = D.card := Finset.card_sdiff_add_card_eq_card hC
    have h₂ : D.card + 1 = U.card := Finset.card_erase_add_one hr
    omega
  · refine ⟨hC.trans (hD.trans f.sub), List.forall_mem_cons.mpr ⟨f.sub hr, f.stack⟩,
      fun z hz => hf z (hC hz), ?_, ?_⟩
    · intro a y ha hyS hyn he
      by_cases hyr : y = r
      · simp [hyr]
      by_cases hyU : y ∈ U
      · exact (hyn (hcC ha (Finset.mem_erase.mpr ⟨hyr, hyU⟩) he)).elim
      · exact List.mem_cons_of_mem _ (f.boundary (hD (hC ha)) hyS hyU he)
    · intro a ha
      exact (mem_region.mp ha).restrict hcC ha
  · refine ⟨hR.trans (hD.trans f.sub), f.stack, fun z hz => f.fresh z (hD (hR hz)), ?_, ?_⟩
    · intro a y ha hyS hyn he
      exact f.boundary (hD (hR ha)) hyS (fun hyU => hyn (hcR ha hyU he)) he
    · intro a ha
      exact (f.reached a (hD (hR ha))).restrict hcR ha

/-- All neighbors in `S` of `A` that do not lie in `A` belong to `B`. -/
def Guards (S : Vertices) (E : Edges) (A B : Vertices) : Prop :=
  ∀ ⦃x y⦄, x ∈ A → y ∈ S → y ∉ A → s(x,y) ∈ E → y ∈ B

private theorem Frontier.prune {S : Vertices} {E : Edges} {t b : ℕ}
    (ht : NoLongCycle E t) (U : Vertices) (p : List ℕ) (f : Frontier S E U p)
    (hbig : b ≤ U.card) : ∃ A B : Vertices, A ⊆ S ∧ B ⊆ S \ A ∧
      b ≤ A.card ∧ A.card ≤ 2 * b ∧ B.card ≤ t + 1 ∧ Guards S E A B := by
  classical
  by_cases hsmall : U.card ≤ 2 * b
  · refine ⟨U, (p.take (t + 1)).toFinset, f.sub, ?_, hbig, hsmall,
      (List.toFinset_card_le _).trans (List.length_take_le ..), ?_⟩
    · intro z hz
      have hz' := List.mem_of_mem_take (List.mem_toFinset.mp hz)
      exact Finset.mem_sdiff.mpr ⟨f.stack z hz', fun h => f.fresh z h hz'⟩
    · intro x y hx hyS hyn he
      exact List.mem_toFinset.mpr (back_edge_mem_take ht (f.reached x hx) (f.boundary hx hyS hyn he) he)
  · have hne : U.Nonempty := Finset.card_pos.mp (by omega)
    -- The two smaller regions total `U.card - 1 ≥ 2*b`, so one suffices.
    obtain ⟨r, _, C, R, hsum, fc, fr⟩ := f.fork hne
    by_cases h : b ≤ C.card
    · exact Frontier.prune ht C (r :: p) fc h
    · exact Frontier.prune ht R p fr (by omega)
termination_by U.card
decreasing_by all_goals omega

end Separator

/-- A single greedy pruning step in the graph induced on `S`: obtain a block
of order in `[b, 2*b]` with at most `t+1` exterior neighbors. -/
theorem small_boundary_block (S : Vertices) (E : Edges) {t b : ℕ}
    (ht : NoLongCycle E t) (hbig : b ≤ S.card) :
    ∃ A B : Vertices, A ⊆ S ∧ B ⊆ S \ A ∧ b ≤ A.card ∧ A.card ≤ 2 * b ∧
      B.card ≤ t + 1 ∧ Separator.Guards S E A B := by
  have f : Separator.Frontier S E S [] :=
    ⟨Finset.Subset.rfl, by simp, by simp, fun {_ _} _ hy hn _ => (hn hy).elim,
      fun x hx => ⟨[], by simpa using hx, by simp, .singleton x⟩⟩
  exact f.prune ht _ _ hbig

namespace Separator

/-- A vertex-bag cover of the induced graph on `S`. It includes isolated
vertices. Overlaps are confined to `Z`, and every vertex of `Z` really is in
two distinct bags. Each edge has **both** endpoints in a single bag. -/
structure BagCover (S : Vertices) (E : Edges) (Z : Vertices) (bags : List Vertices) : Prop where
  sub : Z ⊆ S
  bag_sub : ∀ P ∈ bags, P ⊆ S
  cover : ∀ x ∈ S, ∃ P ∈ bags, x ∈ P
  overlaps : bags.Pairwise (fun P Q => P ∩ Q ⊆ Z)
  shared : ∀ z ∈ Z, ∃ P ∈ bags, ∃ Q ∈ bags, P ≠ Q ∧ z ∈ P ∧ z ∈ Q
  edges : ∀ ⦃x y⦄, x ∈ S → y ∈ S → s(x,y) ∈ E → ∃ P ∈ bags, x ∈ P ∧ y ∈ P

private theorem BagCover.one (S : Vertices) (E : Edges) : BagCover S E ∅ [S] :=
  ⟨Finset.empty_subset _, by simp, fun x hx => ⟨S, by simp, hx⟩, by simp,
    by simp, fun {_ _} hx hy _ => ⟨S, by simp, hx, hy⟩⟩

/-- Peel `A` but do not delete its guard `B` from the recursive instance.
Thus `A ∪ B` covers all edges of the induced graph incident to `A`; the
extra order used is only `B.card`. -/
private theorem BagCover.prepend {S A B Z : Vertices} {E : Edges} {bags : List Vertices}
    (h : BagCover (S \ A) E Z bags) (hA : A ⊆ S) (hne : A.Nonempty)
    (hB : B ⊆ S \ A) (hg : Guards S E A B) :
    BagCover S E (B ∪ Z) ((A ∪ B) :: bags) := by
  have hT : S \ A ⊆ S := Finset.sdiff_subset
  refine ⟨Finset.union_subset (hB.trans hT) (h.sub.trans hT), ?_, ?_, ?_, ?_, ?_⟩
  · exact List.forall_mem_cons.mpr ⟨Finset.union_subset hA (hB.trans hT),
      fun P hP => (h.bag_sub P hP).trans hT⟩
  · intro x hx
    by_cases ha : x ∈ A
    · exact ⟨_, List.mem_cons_self, Finset.mem_union_left _ ha⟩
    · obtain ⟨P, hp, hxP⟩ := h.cover x (Finset.mem_sdiff.mpr ⟨hx, ha⟩)
      exact ⟨P, List.mem_cons_of_mem _ hp, hxP⟩
  · refine List.pairwise_cons.mpr ⟨?_, h.overlaps.imp (fun {P Q} hPQ => hPQ.trans Finset.subset_union_right)⟩
    intro Q hQ z hz
    obtain ⟨hzAB, hzQ⟩ := Finset.mem_inter.mp hz
    exact Finset.mem_union_left _ ((Finset.mem_union.mp hzAB).resolve_left
      (Finset.mem_sdiff.mp (h.bag_sub Q hQ hzQ)).2)
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨Q, hQ, hzQ⟩ := h.cover z (hB hz)
      refine ⟨A ∪ B, List.mem_cons_self, Q, List.mem_cons_of_mem _ hQ, ?_, Finset.mem_union_right _ hz, hzQ⟩
      obtain ⟨a, ha⟩ := hne
      intro heq
      have haQ : a ∈ Q := heq ▸ Finset.mem_union_left B ha
      exact (Finset.mem_sdiff.mp (h.bag_sub Q hQ haQ)).2 ha
    · obtain ⟨P, hp, Q, hq, hne', hzP, hzQ⟩ := h.shared z hz
      exact ⟨P, List.mem_cons_of_mem _ hp, Q, List.mem_cons_of_mem _ hq, hne', hzP, hzQ⟩
  · intro x y hx hy he
    have near {u v : ℕ} (hu : u ∈ A) (hv : v ∈ S) (huv : Adj E u v) : v ∈ A ∪ B := by
      by_cases ha : v ∈ A
      · exact Finset.mem_union_left _ ha
      · exact Finset.mem_union_right _ (hg hu hv ha huv)
    by_cases hxA : x ∈ A
    · exact ⟨_, List.mem_cons_self, Finset.mem_union_left _ hxA, near hxA hy he⟩
    by_cases hyA : y ∈ A
    · exact ⟨_, List.mem_cons_self, near hyA hx (adj_symm he), Finset.mem_union_left _ hyA⟩
    obtain ⟨P, hp, hxP, hyP⟩ := h.edges (Finset.mem_sdiff.mpr ⟨hx, hxA⟩)
      (Finset.mem_sdiff.mpr ⟨hy, hyA⟩) he
    exact ⟨P, List.mem_cons_of_mem _ hp, hxP, hyP⟩

end Separator

open Separator in
/-- Division with little excess order. At scale `b > 0` there are at most
`⌊n/b⌋ + 1` bags, with at most `2*b` private vertices each. Both the excess
of the sum of orders over `n` and the number of shared vertices are at most
`(t+1)*⌊n/b⌋`. Edges are localized even if incident to shared vertices. -/
theorem bounded_circumference_bags (S : Vertices) (E : Edges) {t b : ℕ}
    (ht : NoLongCycle E t) (hb : 0 < b) :
    ∃ (Z : Vertices) (bags : List Vertices), BagCover S E Z bags ∧
      Z.card ≤ (t + 1) * (S.card / b) ∧
      (∀ P ∈ bags, P.card ≤ 2 * b + (t + 1) ∧ (P \ Z).card ≤ 2 * b) ∧
      (bags.map Finset.card).sum ≤ S.card + (t + 1) * (S.card / b) ∧
      bags.length ≤ S.card / b + 1 := by
  classical
  by_cases hsmall : S.card ≤ 2 * b
  · exact ⟨∅, [S], BagCover.one .., by simp, by simpa using And.intro (by omega : S.card ≤ _) hsmall,
      by simp, by simp⟩
  obtain ⟨A, B, hA, hB, hlo, hhi, hcost, hg⟩ := small_boundary_block S E ht (b := b) (by omega)
  let T := S \ A
  have hsum : T.card + A.card = S.card := Finset.card_sdiff_add_card_eq_card hA
  have hdiv : T.card / b + 1 ≤ S.card / b := by
    rw [← Nat.add_div_right _ hb]
    exact Nat.div_le_div_right (by omega)
  have hcharge : (t + 1) + (t + 1) * (T.card / b) ≤ (t + 1) * (S.card / b) := by
    simpa only [Nat.mul_add, Nat.mul_one, Nat.add_comm] using Nat.mul_le_mul_left (t + 1) hdiv
  obtain ⟨Z, ps, hc, hz, hsize, htot, hnum⟩ := bounded_circumference_bags T E ht hb
  have hAB := Finset.card_union_le A B
  refine ⟨B ∪ Z, (A ∪ B) :: ps, hc.prepend hA (Finset.card_pos.mp (by omega)) hB hg, ?_, ?_, ?_, ?_⟩
  · have := Finset.card_union_le B Z; omega
  · rw [List.forall_mem_cons]
    constructor
    · have hsub : (A ∪ B) \ (B ∪ Z) ⊆ A := by
        intro x hx
        obtain ⟨hx₁, hx₂⟩ := Finset.mem_sdiff.mp hx
        exact (Finset.mem_union.mp hx₁).resolve_right (fun h => hx₂ (Finset.mem_union_left _ h))
      exact ⟨by omega, (Finset.card_le_card hsub).trans hhi⟩
    · intro P hp
      exact ⟨(hsize P hp).1, (Finset.card_le_card (Finset.sdiff_subset_sdiff_right P
        (show Z ⊆ B ∪ Z from Finset.subset_union_right))).trans (hsize P hp).2⟩
  · simp only [List.map_cons, List.sum_cons]; omega
  · simp only [List.length_cons]; omega
termination_by S.card
decreasing_by
  change T.card < S.card
  omega

namespace Separator

/-- Nonempty groups partition `T`, with no edge between distinct groups. -/
structure SeparatedGroups (T : Vertices) (E : Edges) (groups : List Vertices) : Prop where
  nonempty : ∀ P ∈ groups, P.Nonempty
  disjoint : groups.Pairwise Disjoint
  cover : ∀ x, x ∈ T ↔ ∃ P ∈ groups, x ∈ P
  no_cross : ∀ ⦃P Q⦄, P ∈ groups → Q ∈ groups → P ≠ Q →
    ∀ ⦃x y⦄, x ∈ P → y ∈ Q → s(x,y) ∉ E

/-- Delete shared vertices from the bags, and discard empty parts. -/
def privateGroups (Z : Vertices) (bags : List Vertices) : List Vertices :=
  (bags.map (· \ Z)).filter (fun P => decide P.Nonempty)

theorem mem_privateGroups {Z P : Vertices} {bags : List Vertices} :
    P ∈ privateGroups Z bags ↔ (∃ Q ∈ bags, Q \ Z = P) ∧ P.Nonempty := by simp [privateGroups]

theorem privateGroups_length_le (Z : Vertices) (bags : List Vertices) :
    (privateGroups Z bags).length ≤ bags.length := by
  simpa only [privateGroups, List.length_map] using List.length_filter_le (fun P : Vertices => decide P.Nonempty)
    (bags.map (· \ Z))

/-- Forgetting the shared vertices of a bag cover gives an anticomplete partition. -/
theorem BagCover.separated {S Z : Vertices} {E : Edges} {bags : List Vertices}
    (h : BagCover S E Z bags) : SeparatedGroups (S \ Z) E (privateGroups Z bags) := by
  have hd₀ : (bags.map (· \ Z)).Pairwise Disjoint := by
    apply List.pairwise_map.mpr
    refine h.overlaps.imp fun {P Q} hPQ => Finset.disjoint_left.mpr fun {x} hx hy => ?_
    exact (Finset.mem_sdiff.mp hx).2 (hPQ (Finset.mem_inter.mpr
      ⟨(Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hy).1⟩))
  have hd : (privateGroups Z bags).Pairwise Disjoint := hd₀.filter _
  have hcov (x : ℕ) : x ∈ S \ Z ↔ ∃ P ∈ privateGroups Z bags, x ∈ P := by
    constructor
    · intro hx
      obtain ⟨hxS, hxZ⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨Q, hQ, hxQ⟩ := h.cover x hxS
      have hm := Finset.mem_sdiff.mpr ⟨hxQ, hxZ⟩
      exact ⟨Q \ Z, mem_privateGroups.mpr ⟨⟨Q, hQ, rfl⟩, ⟨x, hm⟩⟩, hm⟩
    · rintro ⟨P, hP, hx⟩
      obtain ⟨⟨Q, hQ, rfl⟩, _⟩ := mem_privateGroups.mp hP
      obtain ⟨hxQ, hxZ⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨h.bag_sub Q hQ hxQ, hxZ⟩
  refine ⟨fun _ hP => (mem_privateGroups.mp hP).2, hd, hcov, ?_⟩
  intro P Q hP hQ hne x y hx hy he
  obtain ⟨hxS, hxZ⟩ := Finset.mem_sdiff.mp ((hcov x).2 ⟨P, hP, hx⟩)
  obtain ⟨hyS, hyZ⟩ := Finset.mem_sdiff.mp ((hcov y).2 ⟨Q, hQ, hy⟩)
  obtain ⟨K, hK, hxK, hyK⟩ := h.edges hxS hyS he
  have hx' := Finset.mem_sdiff.mpr ⟨hxK, hxZ⟩
  have hy' := Finset.mem_sdiff.mpr ⟨hyK, hyZ⟩
  have hK' : K \ Z ∈ privateGroups Z bags := mem_privateGroups.mpr ⟨⟨K, hK, rfl⟩, ⟨x, hx'⟩⟩
  have eq_of_common {U V : Vertices} {a : ℕ} (hu : U ∈ privateGroups Z bags) (hv : V ∈ privateGroups Z bags)
      (ha : a ∈ U) (ha' : a ∈ V) : U = V := by
    by_contra huv
    exact Finset.disjoint_left.mp (hd.forall hu hv huv) ha ha'
  exact hne ((eq_of_common hP hK' hx hx').trans (eq_of_common hK' hQ hy' hy))

end Separator

/-- Small separator for a finite graph of bounded circumference. No logarithmic
loss is necessary. The theorem holds for every `b > 0`, and only edges inside
`S` matter (so in particular it applies when `On S E`). For `b < S.card` the
last bound is at most `2 * (S.card / b)`. -/
theorem small_separator (S : Vertices) (E : Edges) {t b : ℕ} (ht : NoLongCycle E t) (hb : 0 < b) :
    ∃ (Z : Vertices) (groups : List Vertices), Z ⊆ S ∧ Z.card ≤ (t + 1) * (S.card / b) ∧
      Separator.SeparatedGroups (S \ Z) E groups ∧ (∀ P ∈ groups, P.card ≤ 2 * b) ∧
      groups.length ≤ S.card / b + 1 := by
  obtain ⟨Z, ps, h, hz, hsize, _, hn⟩ := bounded_circumference_bags S E ht hb
  refine ⟨Z, Separator.privateGroups Z ps, h.sub, hz, h.separated, ?_,
    (Separator.privateGroups_length_le ..).trans hn⟩
  intro P hp
  obtain ⟨⟨Q, hQ, rfl⟩, _⟩ := Separator.mem_privateGroups.mp hp
  exact (hsize Q hQ).2

namespace Separator

/-- Given bags localizing both ends of each edge, assign edges to the first
bag containing them. Empty edge sets are allowed (a bag can be edgeless). -/
theorem split_local_edges (bags : List Vertices) (E : Edges)
    (hs : ∀ ⦃x y : ℕ⦄, s(x,y) ∈ E → x ≠ y)
    (hc : ∀ ⦃x y : ℕ⦄, s(x,y) ∈ E → ∃ P ∈ bags, x ∈ P ∧ y ∈ P) :
    ∃ fs : List Edges, Splits E fs ∧ List.Forall₂ On bags fs := by
  classical
  induction bags generalizing E with
  | nil =>
    refine ⟨[], ⟨.nil, fun e => ?_⟩, .nil⟩
    induction e using Sym2.ind with
    | h x y =>
      constructor
      · intro he; obtain ⟨P, hp, _⟩ := hc he; cases hp
      · simp
  | cons Q qs ih =>
    let A := ins Q E
    have hm {x y : ℕ} : s(x,y) ∈ A ↔ s(x,y) ∈ E ∧ x ∈ Q ∧ y ∈ Q := by simp [A, ins]
    have ha : On Q A := fun {_ _} he => ⟨hs (hm.mp he).1, (hm.mp he).2⟩
    have haE : A ⊆ E := Finset.filter_subset ..
    have htail : ∀ ⦃x y : ℕ⦄, s(x,y) ∈ E \ A → ∃ P ∈ qs, x ∈ P ∧ y ∈ P := by
      intro x y he
      obtain ⟨heE, heA⟩ := Finset.mem_sdiff.mp he
      exact (List.or_exists_of_exists_mem_cons (hc heE)).resolve_left fun h => heA (hm.mpr ⟨heE, h⟩)
    obtain ⟨fs, hf, hqs⟩ := ih (E \ A) (fun {_ _} he => hs (Finset.mem_sdiff.mp he).1) htail
    refine ⟨A :: fs, ⟨List.pairwise_cons.mpr ⟨?_, hf.1⟩, ?_⟩, .cons ha hqs⟩
    · intro F hF
      exact Finset.disjoint_left.mpr fun {e} heA heF =>
        (Finset.mem_sdiff.mp ((hf.2 e).mpr ⟨F, hF, heF⟩)).2 heA
    · intro e
      rw [List.exists_mem_cons_iff, ← hf.2 e]
      by_cases he : e ∈ A
      · simp [he, haE he]
      · simp [he]

/-- A `BagCover` of a graph on `S` yields an actual partition of all of `E`,
aligned with the given bag list. -/
theorem BagCover.split_edges {S Z : Vertices} {E : Edges} {bags : List Vertices}
    (h : BagCover S E Z bags) (hE : On S E) :
    ∃ fs : List Edges, Splits E fs ∧ List.Forall₂ On bags fs :=
  split_local_edges bags E (fun {_ _} he => (hE he).1)
    (fun {_ _} he => h.edges (hE he).2.1 (hE he).2.2 he)

end Separator

/-- The maximum-order formulation for induction: if `b ≥ 8*(t+1)`, the
**whole** bags can be taken of order at most `b`. They cover `S`, carry an
edge-disjoint partition, and have total order at most `n + 3*(t+1)*n/b`.
The same additive term bounds the set of all vertices shared between bags. -/
theorem bounded_circumference_division (S : Vertices) (E : Edges) {t b : ℕ}
    (hE : On S E) (ht : NoLongCycle E t) (hb : 8 * (t + 1) ≤ b) :
    ∃ (Z : Vertices) (bags : List Vertices) (fs : List Edges), Separator.BagCover S E Z bags ∧
      Splits E fs ∧ List.Forall₂ On bags fs ∧ (∀ P ∈ bags, P.card ≤ b) ∧
      (bags.map Finset.card).sum ≤ S.card + 3 * (t + 1) * S.card / b ∧
      Z.card ≤ 3 * (t + 1) * S.card / b ∧ bags.length ≤ 3 * S.card / b + 1 := by
  let k := (b + 2) / 3
  have hk : 0 < k := by dsimp [k]; omega
  have hscale : b ≤ 3 * k := by dsimp [k]; omega
  have hfit : 2 * k + (t + 1) ≤ b := by dsimp [k]; omega
  have hquot : S.card / k * b ≤ 3 * S.card := calc
    _ ≤ S.card / k * (3 * k) := Nat.mul_le_mul_left _ hscale
    _ = 3 * (S.card / k * k) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
  have hbpos : 0 < b := by omega
  have hcost : (t + 1) * (S.card / k) ≤ 3 * (t + 1) * S.card / b := by
    apply (Nat.le_div_iff_mul_le hbpos).mpr
    calc
      _ = (t + 1) * (S.card / k * b) := Nat.mul_assoc ..
      _ ≤ (t + 1) * (3 * S.card) := Nat.mul_le_mul_left _ hquot
      _ = _ := by ac_rfl
  obtain ⟨Z, ps, hc, hz, hsize, htot, hnum⟩ := bounded_circumference_bags S E ht hk
  obtain ⟨fs, hf, hps⟩ := hc.split_edges hE
  exact ⟨Z, ps, fs, hc, hf, hps, fun P hp => (hsize P hp).1.trans hfit,
    htot.trans (Nat.add_le_add_left hcost _), hz.trans hcost,
    hnum.trans (Nat.add_le_add_right ((Nat.le_div_iff_mul_le hbpos).mpr hquot) 1)⟩

end CyclePartition
