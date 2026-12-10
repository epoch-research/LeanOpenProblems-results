import FormalConjecturesUtil

/-!
# Erdős Problem 74

*Reference:* [erdosproblems.com/74](https://www.erdosproblems.com/74)
-/

open Filter SimpleGraph

open scoped Topology Real

namespace Erdos74

open Erdos74

universe u
variable {V : Type u}

/--
For a given subgraph `A`, this is the set of all numbers `k` such that `A` can be made
bipartite by deleting `k` edges.
-/
def SimpleGraph.edgeDistancesToBipartite {G : SimpleGraph V} (A : G.Subgraph) : Set ℕ :=
  { (E.ncard) | (E : Set (Sym2 V)) (_ : E ⊆ A.edgeSet) (_ : IsBipartite (A.deleteEdges E).coe)}

/--
The minimum number of edges that must be deleted from a subgraph `A` to make it bipartite.
-/
noncomputable def SimpleGraph.minEdgeDistToBipartite {G : SimpleGraph V} (A : G.Subgraph) : ℕ :=
  sInf <| SimpleGraph.edgeDistancesToBipartite A

/--
For a graph `G` and a number `n`, this is the set of `minEdgeDistToBipartite A` for all
induced subgraphs `A` of `G` on `n` vertices.
-/
def SimpleGraph.subgraphEdgeDistsToBipartite (G : SimpleGraph V) (n : ℕ) : Set ℕ :=
  { (SimpleGraph.minEdgeDistToBipartite A) |
    (A : Subgraph G) (_ : A.verts.ncard = n) (_ : A.verts.Finite) }

/--
For a given graph $G$ and size $n$, this defines the smallest number $k$
such that any subgraph of $G$ on $n$ vertices can be made bipartite by deleting
at most $k$ edges.

This value is optimal because it is the maximum of `minEdgeDistToBipartite` taken
over all $n$-vertex subgraphs. This means there exists at least one $n$-vertex
subgraph that requires exactly this many edge deletions.
This is Definition 3.1 in [EHS82].

[EHS82] Erdős, P. and Hajnal, A. and Szemerédi, E.,
  *On almost bipartite large chromatic graphs* Theory and practice of combinatorics (1982), 117-123.
-/
noncomputable def SimpleGraph.maxSubgraphEdgeDistToBipartite
    (G : SimpleGraph V) (n : ℕ) : ℕ := sSup <| SimpleGraph.subgraphEdgeDistsToBipartite G n

/--
Let $f(n)\to \infty$ possibly very slowly.
Is there a graph of infinite chromatic number such that every finite subgraph on $n$
vertices can be made bipartite by deleting at most $f(n)$ edges?
-/
theorem erdos_74 : ∀ f : ℕ → ℕ, Tendsto f atTop atTop →
    (∃ (V : Type u) (G : SimpleGraph V), G.chromaticNumber = ⊤ ∧
    ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) := by
  sorry

-- TODO(firsching): add the remaining statements/comments

end Erdos74

/-
## A slowly growing bound that forces four-colorability

At scale `i`, use a finite witness argument to find at most `i` edges whose removal
kills all sufficiently short odd closed walks. The endpoints of all exceptional
edges up to scale `i` serve as centers for a growing sequence of neighborhoods.
Each new shell is bipartite, and an edge cannot skip a shell. Thus two pairs of
colors suffice, even if the graph is infinite.
-/

namespace Erdos74.Obstruction

universe u
variable {α V : Type u} {G : SimpleGraph V} {A : G.Subgraph}

/- ### Extracting finite deletion witnesses from the extremal bound -/

lemma full_mem (A : G.Subgraph) : A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ?_, rfl⟩
  refine ⟨Coloring.mk (fun _ => (0 : Fin 2)) (fun {v w} h => ?_)⟩
  exact False.elim (h.2 h.1)

lemma attained (A : G.Subgraph) : SimpleGraph.minEdgeDistToBipartite A ∈
    SimpleGraph.edgeDistancesToBipartite A := Nat.sInf_mem ⟨_, full_mem A⟩

lemma finite_edges (h : A.verts.Finite) : A.edgeSet.Finite := by
  have := h.to_subtype
  rw [← A.image_coe_edgeSet_coe]
  exact (Set.toFinite _).image _

lemma edgeBound (h : A.verts.Finite) : A.edgeSet.ncard ≤ A.verts.ncard.choose 2 := by
  classical
  let := h.fintype
  calc
    A.edgeSet.ncard ≤ A.coe.edgeSet.ncard := by
      rw [← A.image_coe_edgeSet_coe]
      exact Set.ncard_image_le (Set.toFinite _)
    _ = A.coe.edgeFinset.card := by rw [← A.coe.coe_edgeFinset, Set.ncard_coe_finset]
    _ ≤ (Fintype.card A.verts).choose 2 := SimpleGraph.card_edgeFinset_le_card_choose_two
    _ = A.verts.ncard.choose 2 := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

lemma bdd (G : SimpleGraph V) (n : ℕ) :
    BddAbove (SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  refine ⟨n.choose 2, ?_⟩
  rintro x ⟨A, rfl, hA, rfl⟩
  exact (csInf_le' (full_mem A)).trans (edgeBound hA)

lemma max_le_iff (G : SimpleGraph V) (n k : ℕ) : SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ k ↔
    ∀ A : G.Subgraph, A.verts.ncard = n → A.verts.Finite →
    ∃ E ⊆ A.edgeSet, E.ncard ≤ k ∧ (A.deleteEdges E).coe.IsBipartite := by
  rw [SimpleGraph.maxSubgraphEdgeDistToBipartite, csSup_le_iff' (bdd G n)]
  constructor
  · intro h A hc hA
    obtain ⟨E, he, hb, hk⟩ := attained A
    exact ⟨E, he, hk.le.trans (h _ ⟨A, hc, hA, rfl⟩), hb⟩
  · rintro h x ⟨A, hc, hA, rfl⟩
    obtain ⟨E, he, hk, hb⟩ := h A hc hA
    exact (csInf_le' (s := SimpleGraph.edgeDistancesToBipartite A) ⟨E, he, hb, rfl⟩).trans hk

/- ### Hitting all short odd walks at a given scale -/

/-- No short odd closed walk. -/
def ShortEven (G : SimpleGraph V) (L : ℕ) := ∀ x (w : G.Walk x x), w.length ≤ L → Even w.length

/-- Size bound from branching on one of at most `L` elements at each of `k` steps. -/
def branch (L : ℕ) : ℕ → ℕ
  | 0 => L
  | k + 1 => L + L * branch L k

/-- No set of at most `k` elements hits every member of the family `P`. -/
def Avoid (P : Finset α → Prop) (k : ℕ) :=
  ∀ E : Finset α, E.card ≤ k → ∃ t, P t ∧ Disjoint t E

/-- Failure of a `k`-element hitting set has a bounded witness. Start with `t₀ ∈ P`.
For each `e ∈ t₀`, the sets avoiding `e` cannot be hit by `k - 1` other elements;
include a witness for each such subproblem. -/
lemma avoid_small {L k : ℕ} (P : Finset α → Prop) (bound : ∀ t, P t → t.card ≤ L)
    (h : Avoid P k) : ∃ U : Finset α, U.card ≤ branch L k ∧
      Avoid (fun t => P t ∧ t ⊆ U) k := by
  classical
  induction k generalizing P with
  | zero =>
    obtain ⟨t, ht, _⟩ := h ∅ (by simp)
    refine ⟨t, bound _ ht, ?_⟩
    intro E hE
    have : E = ∅ := Finset.card_eq_zero.1 (by omega)
    exact ⟨t, ⟨ht, Finset.Subset.rfl⟩, this ▸ Finset.disjoint_empty_right t⟩
  | succ k ih =>
    obtain ⟨t₀, h₀, _⟩ := h ∅ (by simp)
    have aux (e : α) : Avoid (fun t => P t ∧ e ∉ t) k := by
      intro E hE
      obtain ⟨t, ht, hd⟩ := h (insert e E) ((Finset.card_insert_le _ _).trans (by omega))
      have := Finset.disjoint_insert_right.mp hd
      exact ⟨t, ⟨ht, this.1⟩, this.2⟩
    choose U hU hp using (fun e : α => ih _ (fun t ht => bound t ht.1) (aux e))
    refine ⟨t₀ ∪ t₀.biUnion U, ?_, ?_⟩
    · apply (Finset.card_union_le _ _).trans
      exact Nat.add_le_add (bound _ h₀) ((Finset.card_biUnion_le_card_mul _ _ _ (fun e _ => hU e)).trans
        (Nat.mul_le_mul_right _ (bound _ h₀)))
    · intro E he
      by_cases hd : Disjoint t₀ E
      · exact ⟨t₀, ⟨h₀, Finset.subset_union_left⟩, hd⟩
      · obtain ⟨e, he₀, heE⟩ := Finset.not_disjoint_iff.mp hd
        obtain ⟨t, ⟨⟨ht, hn⟩, htu⟩, hdis⟩ := hp e (E.erase e)
          (by rw [Finset.card_erase_of_mem heE]; omega)
        refine ⟨t, ⟨ht, fun a ha => Finset.mem_union_right _ <| Finset.mem_biUnion.2 ⟨e, he₀, htu ha⟩⟩, ?_⟩
        rw [← Finset.insert_erase heE, Finset.disjoint_insert_right]
        exact ⟨hn, hdis⟩

noncomputable def ends (E : Finset (Sym2 V)) : Finset V := by
  classical
  exact E.biUnion Sym2.toFinset

lemma mem_ends {E : Finset (Sym2 V)} {e : Sym2 V} (he : e ∈ E) {v : V} (hv : v ∈ e) :
    v ∈ ends E := by
  classical
  exact Finset.mem_biUnion.2 ⟨e, he, Sym2.mem_toFinset.2 hv⟩

lemma card_ends (E : Finset (Sym2 V)) : (ends E).card ≤ E.card * 2 := by
  classical
  apply Finset.card_biUnion_le_card_mul
  intro e _
  rw [Sym2.card_toFinset]
  split <;> decide

/-- If the finite witness could be repaired with at most `k` deletions, one of its
short odd walks would survive in a bipartite graph. Thus a repair bound on all
small vertex sets yields a single set of deletions valid for all short odd walks. -/
lemma short_hit (k L : ℕ)
    (h : ∀ n ≤ branch L k * 2, SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ k) :
    ∃ E : Finset (Sym2 V), E.card ≤ k ∧ ShortEven (G.deleteEdges E) L := by
  classical
  let P (t : Finset (Sym2 V)) := ∃ (x : V) (w : G.Walk x x),
    w.length ≤ L ∧ ¬ Even w.length ∧ t = w.edges.toFinset
  by_contra hno
  have bad : Avoid P k := by
    intro E hk
    have hnog : ¬ ShortEven (G.deleteEdges (↑E)) L := fun hh => hno ⟨E, hk, hh⟩
    simp only [ShortEven, not_forall] at hnog
    obtain ⟨x, w, hw, ho⟩ := hnog
    let p := w.mapLe (G.deleteEdges_le (↑E))
    refine ⟨p.edges.toFinset, ⟨x, p, by simpa [p] using hw, by simpa [p] using ho, rfl⟩, ?_⟩
    apply Finset.disjoint_left.2
    intro e he heE
    have hw' : e ∈ w.edges := by simpa [p, Walk.edges_mapLe_eq_edges] using he
    have hhe := w.edges_subset_edgeSet hw'
    rw [edgeSet_deleteEdges] at hhe
    exact hhe.2 heE
  have bound (t : Finset (Sym2 V)) (ht : P t) : t.card ≤ L := by
    obtain ⟨x, w, hw, _, rfl⟩ := ht
    exact w.edges.toFinset_card_le.trans (w.length_edges ▸ hw)
  obtain ⟨U, hU, hbad⟩ := avoid_small P bound bad
  let W : Set V := ↑(ends U)
  let A : G.Subgraph := (⊤ : G.Subgraph).induce W
  have hA : A.verts.Finite := (ends U).finite_toSet
  have hcard : A.verts.ncard = (ends U).card := Set.ncard_coe_finset _
  obtain ⟨E, he, hc, hb⟩ := (max_le_iff G _ _).1
    (h _ ((card_ends U).trans (Nat.mul_le_mul_right _ hU))) A hcard hA
  have hE := (finite_edges hA).subset he
  obtain ⟨t, ⟨⟨x, w, hw, ho, ht⟩, htu⟩, hd⟩ := hbad hE.toFinset
    (by rwa [← Set.ncard_eq_toFinset_card E hE])
  subst t
  have havoid : ∀ e ∈ w.edges, e ∉ E := fun e he' heE =>
    Finset.disjoint_left.mp hd (List.mem_toFinset.mpr he') (hE.mem_toFinset.mpr heE)
  have inW : ∀ v ∈ w.support, v ∈ W := by
    intro v hv
    have hnil : ¬ w.Nil := fun hn => ho (hn.length_eq_zero ▸ (by decide : Even (0 : ℕ)))
    obtain ⟨e, hew, hve⟩ := (w.mem_support_iff_exists_mem_edges_of_not_nil hnil).mp hv
    exact mem_ends (htu (List.mem_toFinset.mpr hew)) hve
  let q := w.toDeleteEdges E havoid
  have qW : ∀ v ∈ q.support, v ∈ W := by
    simpa only [q, Walk.toDeleteEdges, Walk.support_transfer] using inW
  have hb' : ((G.deleteEdges E).induce W).IsBipartite := by
    apply Colorable.of_hom _ hb
    exact ⟨fun a => ⟨a.val, a.property⟩, fun {a b} hxy =>
      ⟨⟨a.property, b.property, (deleteEdges_adj.mp hxy).1⟩, (deleteEdges_adj.mp hxy).2⟩⟩
  have heven := two_colorable_iff_forall_loop_even.mp hb' _ (q.induce W qW)
  have hlen : (q.induce W qW).length = q.length := by
    rw [← Walk.length_map (Embedding.induce W).toHom (q.induce W qW), Walk.map_induce]
    rfl
  rw [hlen] at heven
  exact ho (by simpa only [q, Walk.toDeleteEdges, Walk.length_transfer] using heven)

/- ### Coloring a union of a bounded number of balls -/

/-- A partial 2-coloring in ambient-vertex language. -/
def BipOn (G : SimpleGraph V) (s : Set V) :=
  ∃ c : V → Fin 2, ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → c x ≠ c y

lemma bipOn_iff_induce (G : SimpleGraph V) (s : Set V) : BipOn G s ↔ (G.induce s).IsBipartite := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨Coloring.mk (fun x => c x) (fun {x y} h => hc _ x.property _ y.property h)⟩
  · rintro ⟨c⟩
    refine ⟨fun x => if hx : x ∈ s then c ⟨x, hx⟩ else 0, ?_⟩
    intro x hx y hy hxy
    simpa [hx, hy] using c.valid (show (G.induce s).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)

def Near (G : SimpleGraph V) (r : ℕ) (c x : V) := ∃ w : G.Walk c x, w.length ≤ r

def Zone (G : SimpleGraph V) (C : Finset V) (r : ℕ) : Set V := {x | ∃ c ∈ C, Near G r c x}

lemma Near.refl (r : ℕ) (x : V) : Near G r x x := ⟨.nil, by simp⟩

lemma Near.symm {r : ℕ} {x y : V} (h : Near G r x y) : Near G r y x := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, by simpa using hp⟩

lemma Near.tr {r s : ℕ} {x y z : V} (h : Near G r x y) (h' : Near G s y z) : Near G (r + s) x z := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  exact ⟨p.append q, by simpa using Nat.add_le_add hp hq⟩

lemma Near.step {r : ℕ} {x y z : V} (h : Near G r x y) (h' : G.Adj y z) : Near G (r + 1) x z := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.concat h', by simpa using hp⟩

lemma Near.mono {r s : ℕ} (h : r ≤ s) {x y : V} : Near G r x y → Near G s x y :=
  fun ⟨p, hp⟩ => ⟨p, hp.trans h⟩

lemma ball_bip {r L : ℕ} (h : ShortEven G L) (hm : 2 * r + 1 ≤ L) (c : V) :
    BipOn G {x | Near G r c x} := by
  refine ⟨fun x => ⟨G.dist c x % 2, Nat.mod_lt _ (by decide)⟩, ?_⟩
  rintro x ⟨p, hp⟩ y ⟨q, hq⟩ hadj heq
  obtain ⟨p', hp'⟩ := (show G.Reachable c x from ⟨p⟩).exists_walk_length_eq_dist
  obtain ⟨q', hq'⟩ := (show G.Reachable c y from ⟨q⟩).exists_walk_length_eq_dist
  have hx := (dist_le p).trans hp
  have hy := (dist_le q).trans hq
  let w := (p'.concat hadj).append q'.reverse
  have hh : w.length = G.dist c x + 1 + G.dist c y := by simp [w, hp', hq']
  have hev := Nat.even_iff.mp (h c w (hh ▸ by omega))
  have hv := congrArg Fin.val heq
  change G.dist c x % 2 = G.dist c y % 2 at hv
  omega

/-- More than enough radius to merge `p` possibly touching balls of radius `r`. -/
def cap : ℕ → ℕ → ℕ
  | 0, r => 2 * r + 1
  | p + 1, r => cap p (3 * r + 1) + (2 * r + 1) + cap p r

lemma cap_count_mono (r : ℕ) : Monotone (fun p => cap p r) := by
  apply monotone_nat_of_le_succ
  intro p
  simp [cap]

/-- A close pair of centers can be merged by enlarging the radius. Otherwise
the ball being inserted has no edges to the remaining balls. -/
lemma balls_bip (C : Finset V) (r L : ℕ) (h : ShortEven G L) (hm : cap C.card r ≤ L) :
    BipOn G (Zone G C r) := by
  classical
  induction C using Finset.induction_on generalizing r with
  | empty =>
    refine ⟨fun _ => 0, ?_⟩
    simp [Zone]
  | @insert c C hc ih =>
    rw [Finset.card_insert_of_notMem hc] at hm
    simp only [cap] at hm
    by_cases close : ∃ d ∈ C, Near G (2 * r + 1) d c
    · obtain ⟨d, hd, hnear⟩ := close
      obtain ⟨b, hb⟩ := ih (3 * r + 1) (by omega)
      have inc : Zone G (insert c C) r ⊆ Zone G C (3 * r + 1) := by
        rintro x ⟨a, ha, hn⟩
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact ⟨d, hd, (hnear.tr hn).mono (by omega)⟩
        · exact ⟨a, ha, hn.mono (by omega)⟩
      exact ⟨b, fun x hx y hy => hb x (inc hx) y (inc hy)⟩
    · obtain ⟨b, hb⟩ := ih r (by omega)
      obtain ⟨a, ha⟩ := ball_bip h (r := r) (by omega) c
      have rest {x} (hx : x ∈ Zone G (insert c C) r) (hn : ¬ Near G r c x) : x ∈ Zone G C r := by
        obtain ⟨d, hd, hdx⟩ := hx
        rcases Finset.mem_insert.mp hd with rfl | hd
        · exact (hn hdx).elim
        · exact ⟨d, hd, hdx⟩
      have sep {x y} (hx : Near G r c x) (hy : y ∈ Zone G C r) (hxy : G.Adj x y) : False := by
        obtain ⟨d, hd, hdy⟩ := hy
        exact close ⟨d, hd, ((hdy.step hxy.symm).tr hx.symm).mono (by omega)⟩
      refine ⟨fun x => if Near G r c x then a x else b x, ?_⟩
      intro x hx y hy hxy
      by_cases hx' : Near G r c x <;> by_cases hy' : Near G r c y <;> simp [hx', hy']
      · exact ha x hx' y hy' hxy
      · exact (sep hx' (rest hy hy') hxy).elim
      · exact (sep hy' (rest hx hx') hxy.symm).elim
      · exact hb x (rest hx hx') y (rest hy hy') hxy

/- ### Bipartite shells around the exceptional edges -/

/-- Deleting edges between centers does not shrink their joint neighborhood:
a walk reaching a vertex can be restarted just after its last deleted edge. -/
lemma zone_del {D : Finset (Sym2 V)} {C : Finset V} (hD : ends D ⊆ C) (r : ℕ) :
    Zone G C r ⊆ Zone (G.deleteEdges D) C r := by
  classical
  have aux {x y : V} (w : G.Walk x y) (hx : x ∈ C) : y ∈ Zone (G.deleteEdges D) C w.length := by
    induction w using Walk.concatRec with
    | Hnil => exact ⟨_, hx, Near.refl _ _⟩
    | @Hconcat u v t p h ih =>
      by_cases last : s(v, t) ∈ D
      · exact ⟨t, hD (mem_ends last (Sym2.mem_iff.mpr (Or.inr rfl))), Near.refl _ _⟩
      · obtain ⟨c, hc, hn⟩ := ih hx
        have hadj : (G.deleteEdges D).Adj v t := deleteEdges_adj.mpr ⟨h, last⟩
        exact ⟨c, hc, by simpa only [Walk.length_concat] using hn.step hadj⟩
  rintro x ⟨a, ha, p, hp⟩
  obtain ⟨d, hd, hn⟩ := aux p ha
  exact ⟨d, hd, hn.mono hp⟩

noncomputable def centers (E : ℕ → Finset (Sym2 V)) (i : ℕ) : Finset V := by
  classical
  exact (Finset.range (i + 1)).biUnion (fun j => ends (E j))

lemma center_mem (E : ℕ → Finset (Sym2 V)) {i j : ℕ} (h : j ≤ i) : ends (E j) ⊆ centers E i := by
  classical
  intro x hx
  exact Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 (by omega), hx⟩

lemma centers_mono (E : ℕ → Finset (Sym2 V)) {i j : ℕ} (h : i ≤ j) : centers E i ⊆ centers E j := by
  classical
  intro x hx
  obtain ⟨k, hk, hkx⟩ := Finset.mem_biUnion.1 (show x ∈ (Finset.range (i + 1)).biUnion (fun k => ends (E k)) from hx)
  exact center_mem E (show k ≤ j by have := Finset.mem_range.mp hk; omega) hkx

lemma card_centers (E : ℕ → Finset (Sym2 V)) (he : ∀ j, (E j).card ≤ j) (i : ℕ) :
    (centers E i).card ≤ (i + 1) * (i * 2) := by
  classical
  calc
    _ ≤ (Finset.range (i + 1)).card * (i * 2) := by
      apply Finset.card_biUnion_le_card_mul
      intro j hj
      exact (card_ends (E j)).trans <| Nat.mul_le_mul_right _ ((he _).trans (by simpa using hj))
    _ = _ := by simp

/-- Large enough for the next-scale balls, and at least i + 1. -/
def radiusLimit (i : ℕ) : ℕ := cap ((i + 2) * ((i + 1) * 2)) (i + 1) + (i + 1)

def regions (G : SimpleGraph V) (E : ℕ → Finset (Sym2 V)) (i : ℕ) : Set V := Zone G (centers E i) i

def shell (G : SimpleGraph V) (E : ℕ → Finset (Sym2 V)) (i : ℕ) : Set V :=
  {x | x ∈ regions G E i ∧ ∀ j < i, x ∉ regions G E j}

lemma region_step (E : ℕ → Finset (Sym2 V)) {i : ℕ} {x y : V} (hx : x ∈ regions G E i)
    (hxy : G.Adj x y) : y ∈ regions G E (i + 1) := by
  obtain ⟨a, ha, hn⟩ := hx
  exact ⟨a, centers_mono E (Nat.le_succ i) ha, hn.step hxy⟩

lemma end_region (E : ℕ → Finset (Sym2 V)) {i : ℕ} {x y : V} (hd : s(x, y) ∈ E i) : x ∈ regions G E i :=
  ⟨x, center_mem E le_rfl <| mem_ends hd (Sym2.mem_iff.mpr (Or.inl rfl)), Near.refl _ _⟩

/-- The next shell is in a union of boundedly many balls in `G` minus `E i`.
Moreover none of the edges of `E i` touch it, since their endpoints have
already appeared by scale `i`. -/
lemma shell_bip (E : ℕ → Finset (Sym2 V)) (he : ∀ i, (E i).card ≤ i)
    (ho : ∀ i, ShortEven (G.deleteEdges (↑(E i))) (radiusLimit i)) (i : ℕ) : BipOn G (shell G E i) := by
  classical
  cases i with
  | zero =>
    have hC : centers E 0 = ∅ := Finset.card_eq_zero.mp <| by simpa using card_centers E he 0
    refine ⟨fun _ => 0, fun x hx => ?_⟩
    rcases hx.1 with ⟨a, ha, hn⟩
    simp [hC] at ha
  | succ i =>
    let C := centers E (i + 1)
    have hcard := card_centers E he (i + 1)
    have hcap : cap C.card (i + 1) ≤ radiusLimit i := by
      apply (cap_count_mono _ hcard).trans
      simp [radiusLimit]
    let H := G.deleteEdges (↑(E i))
    obtain ⟨c, hc⟩ := balls_bip C (i + 1) (radiusLimit i) (ho i) hcap
    have sub : shell G E (i + 1) ⊆ Zone H C (i + 1) := fun _ hx =>
      zone_del (center_mem E (Nat.le_succ i)) _ hx.1
    refine ⟨c, fun x hx y hy hxy => hc _ (sub hx) _ (sub hy) (deleteEdges_adj.mpr ⟨hxy, fun hd => ?_⟩)⟩
    exact hx.2 i (Nat.lt_succ_self i) (end_region E hd)

/-- Vertices in no shell induce a bipartite graph: a closed walk of length `m`
there survives deletion of `E m`, so is even. Color the shells by two alternating
pairs of colors; no edges join them to the uncovered vertices. -/
lemma colorable_four (E : ℕ → Finset (Sym2 V)) (he : ∀ i, (E i).card ≤ i)
    (ho : ∀ i, ShortEven (G.deleteEdges (↑(E i))) (radiusLimit i)) : G.Colorable 4 := by
  classical
  let Cov (x : V) := ∃ i, x ∈ regions G E i
  let out : Set V := {x | ¬ Cov x}
  have hout : BipOn G out := by
    apply (bipOn_iff_induce G out).2
    apply two_colorable_iff_forall_loop_even.2
    intro u w
    let m := w.length
    let φ : (G.induce out) →g (G.deleteEdges (↑(E m))) :=
      ⟨Subtype.val, fun {v t} h => deleteEdges_adj.mpr ⟨h, fun hd => v.property ⟨m, end_region E hd⟩⟩⟩
    have hlen : (w.map φ).length ≤ radiusLimit m := by
      simp only [Walk.length_map, radiusLimit, m]
      omega
    simpa only [Walk.length_map] using ho m _ (w.map φ) hlen
  obtain ⟨b₀, hb₀⟩ := hout
  choose b hb using (fun i => shell_bip E he ho i)
  have mkShell (x : V) (hx : Cov x) : x ∈ shell G E (Nat.find hx) :=
    ⟨Nat.find_spec hx, fun _ hj hh => (Nat.not_le.mpr hj) (Nat.find_min' hx hh)⟩
  have adjLev {x y : V} (hx : Cov x) (hy : Cov y) (hxy : G.Adj x y) : Nat.find hy ≤ Nat.find hx + 1 :=
    Nat.find_min' hy (region_step E (Nat.find_spec hx) hxy)
  have adjCov {x y : V} (hx : Cov x) (hxy : G.Adj x y) : Cov y :=
    ⟨Nat.find hx + 1, region_step E (Nat.find_spec hx) hxy⟩
  let col (x : V) : Fin 2 × Fin 2 := if hx : Cov x then
      (⟨Nat.find hx % 2, Nat.mod_lt _ (by decide)⟩, b (Nat.find hx) x) else (0, b₀ x)
  have valid {x y : V} (hxy : G.Adj x y) : col x ≠ col y := by
    intro eq
    by_cases hx : Cov x <;> by_cases hy : Cov y
    · have hL := adjLev hx hy hxy
      have hR := adjLev hy hx hxy.symm
      have hmod : Nat.find hx % 2 = Nat.find hy % 2 := by
        simpa only [col, dif_pos hx, dif_pos hy] using congrArg (fun p : Fin 2 × Fin 2 => (p.1 : ℕ)) eq
      have hind : Nat.find hx = Nat.find hy := by omega
      have hco : b (Nat.find hx) x = b (Nat.find hx) y := by
        simpa only [col, dif_pos hx, dif_pos hy, ← hind] using congrArg Prod.snd eq
      exact hb _ _ (mkShell x hx) _ (hind ▸ mkShell y hy) hxy hco
    · exact hy (adjCov hx hxy)
    · exact hx (adjCov hy hxy.symm)
    · exact hb₀ x hx y hy hxy (by simpa only [col, dif_neg hx, dif_neg hy] using congrArg Prod.snd eq)
  simpa using (Coloring.mk col (@valid)).colorable

/- ### The divergent counterexample function -/

def cutoff (i : ℕ) : ℕ := branch (radiusLimit i) i * 2

/-- Stay at most `i` through `cutoff i`. Only finitely many cutoffs
come before any given index, so this budget still tends to infinity. -/
noncomputable def slow (n : ℕ) : ℕ := Nat.find (show ∃ i, n ≤ i ∨ n ≤ cutoff i from ⟨n, Or.inl le_rfl⟩)

lemma slow_le (i n : ℕ) (h : n ≤ cutoff i) : slow n ≤ i := Nat.find_min' _ (Or.inr h)

lemma slow_tendsto : Tendsto slow atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨(Finset.range b).sup cutoff + b + 1, ?_⟩
  intro n hn
  by_contra! hlt
  have hu := Finset.le_sup (f := cutoff) (Finset.mem_range.2 hlt)
  have hs : n ≤ slow n ∨ n ≤ cutoff (slow n) :=
    Nat.find_spec (p := fun i => n ≤ i ∨ n ≤ cutoff i) ⟨n, Or.inl le_rfl⟩
  omega

/-- A graph satisfying the repair bound for `slow` has a proper four-coloring. -/
theorem colorable_of_slow_bound (G : SimpleGraph V)
    (hf : ∀ n, SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ slow n) : G.Colorable 4 := by
  choose E he ho using (fun i => short_hit (G := G) i (radiusLimit i)
    (fun n h => (hf n).trans (slow_le i n h)))
  exact colorable_four E he ho

end Erdos74.Obstruction

open Erdos74.Obstruction in
theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨V, G, hχ, hf⟩ := h slow slow_tendsto
  exact (chromaticNumber_ne_top_iff_exists.mpr ⟨4, colorable_of_slow_bound G hf⟩) hχ
