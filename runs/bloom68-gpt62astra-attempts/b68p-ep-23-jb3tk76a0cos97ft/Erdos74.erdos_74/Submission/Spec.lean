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
## An obstruction from short odd closed walks

We construct a budget tending to infinity for which the local deletion bound implies
4-colorability. At scale `i`, a finite branching argument produces at most `i` edges
meeting every odd closed walk of length at most `10 * (i+2)^3`. Taking expanding
neighborhoods of their endpoints gives layers: each layer is bipartite, and no edge
can skip a layer. Thus two alternating pairs of colors suffice.
-/

/- ## Interpreting the specification on finite vertex sets -/

open SimpleGraph Filter
open Erdos74.SimpleGraph
open scoped BigOperators

namespace Edge74
variable {V : Type*} {G : SimpleGraph V} {A : G.Subgraph}

lemma deleteAll_mem (A : G.Subgraph) : A.edgeSet.ncard ∈ edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, (fun _ h ↦ h), ⟨Coloring.mk (fun _ ↦ 0) ?_⟩, rfl⟩
  intro u v h
  exact (h.2 h.1).elim

lemma min_le_iff (A : G.Subgraph) (k : ℕ) : minEdgeDistToBipartite A ≤ k ↔
    ∃ E ⊆ A.edgeSet, E.ncard ≤ k ∧ (A.deleteEdges E).coe.IsBipartite := by
  constructor
  · intro h
    have hh := Nat.sInf_mem (⟨_, deleteAll_mem A⟩ : (edgeDistancesToBipartite A).Nonempty)
    obtain ⟨E, hE, hb, heq⟩ := hh
    exact ⟨E, hE, heq ▸ h, hb⟩
  · rintro ⟨E, hE, hn, hb⟩
    exact le_trans (Nat.sInf_le (show E.ncard ∈ edgeDistancesToBipartite A from ⟨_, hE, hb, rfl⟩)) hn

lemma finite_edges (hA : A.verts.Finite) : A.edgeSet.Finite := by
  classical
  let := hA.fintype
  rw [← A.image_coe_edgeSet_coe]
  exact (Set.toFinite _).image _

lemma card_edges_le (hA : A.verts.Finite) : A.edgeSet.ncard ≤ A.verts.ncard.choose 2 := by
  classical
  let := hA.fintype
  calc
    A.edgeSet.ncard ≤ A.coe.edgeSet.ncard := by
      conv_lhs => rw [← A.image_coe_edgeSet_coe]
      exact Set.ncard_image_le (Set.toFinite _)
    _ = A.coe.edgeFinset.card := by rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_edgeSet]
    _ ≤ (Fintype.card A.verts).choose 2 := card_edgeFinset_le_card_choose_two
    _ = _ := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

lemma dists_bdd (G : SimpleGraph V) (n : ℕ) : BddAbove (subgraphEdgeDistsToBipartite G n) := by
  refine ⟨n.choose 2, ?_⟩
  rintro _ ⟨A, rfl, hA, rfl⟩
  exact (Nat.sInf_le (deleteAll_mem A)).trans (card_edges_le hA)

/-- No nonemptiness assumption on the set of `n`-vertex subgraphs is needed. -/
lemma max_le_iff (G : SimpleGraph V) (n k : ℕ) : maxSubgraphEdgeDistToBipartite G n ≤ k ↔
    ∀ A : G.Subgraph, A.verts.ncard = n → A.verts.Finite →
      ∃ E ⊆ A.edgeSet, E.ncard ≤ k ∧ (A.deleteEdges E).coe.IsBipartite := by
  rw [maxSubgraphEdgeDistToBipartite, csSup_le_iff' (dists_bdd G n)]
  constructor
  · intro h A hn hA
    exact (min_le_iff A k).mp (h _ ⟨_, hn, hA, rfl⟩)
  · rintro h _ ⟨A, hn, hA, rfl⟩
    exact (min_le_iff A k).mpr (h A hn hA)

/-- An ambient (not necessarily proper) two-coloring; use of `V` makes restrictions easy. -/
def monoEdges (A : G.Subgraph) (c : V → Fin 2) : Set (Sym2 V) :=
  {e ∈ A.edgeSet | (Sym2.map c e).IsDiag}

lemma delete_mono_bip (A : G.Subgraph) (c : V → Fin 2) :
    (A.deleteEdges (monoEdges A c)).coe.IsBipartite := by
  refine ⟨Coloring.mk (fun v ↦ c v.val) ?_⟩
  intro u v h heq
  exact h.2 ⟨h.1, by simpa using heq⟩

lemma mono_le_iff (hA : A.verts.Finite) (k : ℕ) : minEdgeDistToBipartite A ≤ k ↔
    ∃ c : V → Fin 2, (monoEdges A c).ncard ≤ k := by
  classical
  rw [min_le_iff]
  constructor
  · rintro ⟨E, hE, hn, ⟨C⟩⟩
    let c : V → Fin 2 := fun v ↦ if hv : v ∈ A.verts then C ⟨v, hv⟩ else 0
    refine ⟨c, le_trans (Set.ncard_le_ncard ?_ ((finite_edges hA).subset hE)) hn⟩
    intro e
    induction e using Sym2.ind with | h u v =>
      intro hh
      have hadj : A.Adj u v := hh.1
      have hu := A.edge_vert hadj
      have hv := A.edge_vert hadj.symm
      by_contra he
      apply C.valid (show (A.deleteEdges E).coe.Adj ⟨u,hu⟩ ⟨v,hv⟩ from ⟨hadj,he⟩)
      simpa [c, hu, hv] using hh.2
  · rintro ⟨c, hc⟩
    exact ⟨_, Set.sep_subset _ _, hc, delete_mono_bip A c⟩
end Edge74

/- ## Finite certificates for bounded-rank hitting sets -/

namespace Edge74

/-- Upper bound for the number of elements in the branching certificate. -/
def treeSize (L : ℕ) : ℕ → ℕ
  | 0 => L
  | k+1 => L + L * treeSize L k

def hits {α : Type*} (P : Finset α → Prop) (F : Finset α) :=
  ∀ E, P E → ∃ a ∈ E, a ∈ F

/-- If a family of sets of size at most `L` has no transversal of size `k`, a small
finite ground set already supports a counterexample. No finiteness of the ambient type is needed. -/
lemma hit_certificate {α : Type*} (L k : ℕ) (P : Finset α → Prop)
    (rank : ∀ E, P E → E.card ≤ L)
    (nohit : ¬ ∃ F : Finset α, F.card ≤ k ∧ hits P F) :
    ∃ U : Finset α, U.card ≤ treeSize L k ∧
        ¬ ∃ F : Finset α, F.card ≤ k ∧ hits (fun E ↦ P E ∧ E ⊆ U) F := by
  classical
  have rootExists {Q : Finset α → Prop} {j : ℕ}
      (nh : ¬ ∃ F : Finset α, F.card ≤ j ∧ hits Q F) : ∃ E, Q E := by
    by_contra! hn
    exact nh ⟨∅, by simp, fun E h ↦ (hn E h).elim⟩
  induction k generalizing P with
  | zero =>
    obtain ⟨E,hE⟩ := rootExists nohit
    refine ⟨E, rank E hE, ?_⟩
    rintro ⟨F,hF,h⟩
    have hem : F = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨a,_,ha⟩ := h E ⟨hE, Finset.Subset.rfl⟩
    simp [hem] at ha
  | succ k ih =>
    obtain ⟨E,hE⟩ := rootExists nohit
    have branch (a : α) : ¬ ∃ F : Finset α, F.card ≤ k ∧ hits (fun e ↦ P e ∧ a ∉ e) F := by
      rintro ⟨F,hF,hit⟩
      apply nohit
      refine ⟨insert a F, (Finset.card_insert_le ..).trans (Nat.succ_le_succ hF), ?_⟩
      intro e he
      by_cases ha : a ∈ e
      · exact ⟨a,ha,Finset.mem_insert_self ..⟩
      · obtain ⟨b,hb,hb'⟩ := hit e ⟨he,ha⟩
        exact ⟨b,hb,Finset.mem_insert_of_mem hb'⟩
    choose U hcard hbad using fun a ↦ ih (fun e ↦ P e ∧ a ∉ e) (fun e h ↦ rank e h.1) (branch a)
    refine ⟨E ∪ E.biUnion U, ?_, ?_⟩
    · calc
        _ ≤ E.card + (E.biUnion U).card := Finset.card_union_le ..
        _ ≤ E.card + ∑ a ∈ E, (U a).card := Nat.add_le_add_left (Finset.card_biUnion_le ..) _
        _ ≤ L + ∑ _a ∈ E, treeSize L k := Nat.add_le_add (rank _ hE) (Finset.sum_le_sum fun a _ ↦ hcard a)
        _ ≤ treeSize L (k+1) := by simpa [treeSize] using Nat.mul_le_mul_right (treeSize L k) (rank E hE)
    · rintro ⟨F,hF,hit⟩
      obtain ⟨a,ha,ha'⟩ := hit E ⟨hE, Finset.subset_union_left⟩
      apply hbad a
      refine ⟨F.erase a, by rw [Finset.card_erase_of_mem ha']; omega, ?_⟩
      intro e he
      have hsub : e ⊆ E ∪ E.biUnion U := fun b hb ↦ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,ha,he.2 hb⟩)
      obtain ⟨b,hb,hb'⟩ := hit e ⟨he.1.1,hsub⟩
      exact ⟨b,hb,Finset.mem_erase.mpr ⟨(fun hh ↦ he.1.2 (hh ▸ hb)),hb'⟩⟩

end Edge74

/- Short odd closed walks admit a common small edge transversal. -/
open SimpleGraph
open Erdos74.SimpleGraph
namespace Edge74
variable {V : Type*} {G : SimpleGraph V}

noncomputable def ends (F : Finset (Sym2 V)) : Finset V := by classical exact F.biUnion Sym2.toFinset

lemma mem_ends {F : Finset (Sym2 V)} {e : Sym2 V} {x : V} (he : e ∈ F) (hx : x ∈ e) : x ∈ ends F := by
  classical
  exact Finset.mem_biUnion.mpr ⟨e,he,Sym2.mem_toFinset.mpr hx⟩

lemma card_ends (F : Finset (Sym2 V)) : (ends F).card ≤ 2 * F.card := by
  classical
  rw [Nat.mul_comm]
  exact Finset.card_biUnion_le_card_mul _ _ _ (fun e _ ↦ by rw [Sym2.card_toFinset]; split <;> decide)

def ShortEven (G : SimpleGraph V) (L : ℕ) := ∀ u, ∀ p : G.Walk u u, p.length ≤ L → Even p.length

lemma short_hits (G : SimpleGraph V) (L k : ℕ)
    (small : ∀ n ≤ 2 * treeSize L k, maxSubgraphEdgeDistToBipartite G n ≤ k) :
    ∃ F : Finset (Sym2 V), F.card ≤ k ∧ ShortEven (G.deleteEdges (F : Set _)) L := by
  classical
  let P (E : Finset (Sym2 V)) := ∃ u, ∃ p : G.Walk u u, ¬ Even p.length ∧ p.length ≤ L ∧ p.edges.toFinset = E
  have hrank : ∀ E, P E → E.card ≤ L := by
    rintro E ⟨u,p,_,hp,rfl⟩
    exact p.edges.toFinset_card_le.trans (p.length_edges ▸ hp)
  have has : ∃ F : Finset (Sym2 V), F.card ≤ k ∧ hits P F := by
    by_contra hn
    obtain ⟨U,hU,hbad⟩ := hit_certificate L k P hrank hn
    let S := ends U
    let A := (⊤ : G.Subgraph).induce (S : Set V)
    have hsize : A.verts.ncard ≤ 2 * treeSize L k := by
      simpa [A] using (card_ends U).trans (Nat.mul_le_mul_left 2 hU)
    have hFin : A.verts.Finite := S.finite_toSet
    have hcand := (max_le_iff G _ _).mp (small _ hsize) A rfl hFin
    obtain ⟨c,hc⟩ := (mono_le_iff hFin k).mp ((min_le_iff _ _).mpr hcand)
    have hM : (monoEdges A c).Finite := (finite_edges hFin).subset (Set.sep_subset _ _)
    apply hbad
    refine ⟨hM.toFinset, by rwa [← Set.ncard_eq_toFinset_card _ hM], ?_⟩
    rintro E ⟨⟨u,p,ho,_,rfl⟩,hsub⟩
    by_contra! avoid
    let H := (⊤ : SimpleGraph (Fin 2)).comap c
    have hbip : H.Colorable 2 := ⟨Coloring.mk c fun _h ↦ _h⟩
    have keep : ∀ e, e ∈ p.edges → e ∈ H.edgeSet := by
      intro e
      induction e using Sym2.ind with | h a b =>
        intro he
        change c a ≠ c b
        intro heq
        have he' : s(a,b) ∈ p.edges.toFinset := List.mem_toFinset.mpr he
        have hS1 : a ∈ S := mem_ends (hsub he') (Sym2.mem_mk_left a b)
        have hS2 : b ∈ S := mem_ends (hsub he') (Sym2.mem_mk_right a b)
        exact avoid _ he' (hM.mem_toFinset.mpr ⟨⟨hS1,hS2,p.adj_of_mem_edges he⟩, by simpa using heq⟩)
    exact ho (by simpa using two_colorable_iff_forall_loop_even.mp hbip u (p.transfer H keep))
  obtain ⟨F,hF,hHit⟩ := has
  refine ⟨F,hF,?_⟩
  intro u p hp
  by_contra ho
  let q := p.mapLe (G.deleteEdges_le (F : Set _))
  obtain ⟨e,he,he'⟩ := hHit p.edges.toFinset ⟨u,q,by simpa [q] using ho,by simpa [q] using hp,by simp [q]⟩
  have hmem := p.edges_subset_edgeSet (List.mem_toFinset.mp he)
  rw [edgeSet_deleteEdges] at hmem
  exact hmem.2 he'

end Edge74

/- A slowly diverging integer budget, with explicit cutoffs. -/
open Filter
namespace Edge74

def len (i : ℕ) := 10*(i+2)^3
def cutoff (i : ℕ) := (len i)^(i+2)
lemma len_large (i : ℕ) : i+3 ≤ len i := by dsimp [len]; nlinarith [Nat.le_self_pow (by decide : 3 ≠ 0) (i+2)]
lemma tree_at_cutoff {L : ℕ} (h : 3 ≤ L) (k : ℕ) : 2*treeSize L k+3 ≤ L^(k+2) := by
  induction k with
  | zero => simp [treeSize]; nlinarith [Nat.mul_le_mul_left L h]
  | succ k ih =>
    rw [show k+1+2 = (k+2)+1 by omega, pow_succ]
    simp only [treeSize]
    nlinarith [Nat.mul_le_mul_right L ih]
lemma cutoff_for_tree (i : ℕ) : 2*treeSize (len i) i ≤ cutoff i := by
  have := tree_at_cutoff (L := len i) (by have := len_large i; omega) i
  dsimp [cutoff]; omega
lemma cutoff_exists (n : ℕ) : ∃ i, n ≤ cutoff i := by
  refine ⟨n, ?_⟩
  calc
    n ≤ len n := by have := len_large n; omega
    _ ≤ cutoff n := Nat.le_self_pow (by omega : n+2 ≠ 0) _
noncomputable def budget (n : ℕ) := Nat.find (cutoff_exists n)
lemma budget_le {n i : ℕ} (h : n ≤ cutoff i) : budget n ≤ i := Nat.find_min' _ h
lemma budget_tendsto : Tendsto budget atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro k
  refine ⟨(Finset.range k).sup cutoff + 1, fun n hn ↦ ?_⟩
  by_contra! h
  have hi := Finset.le_sup (f := cutoff) (Finset.mem_range.mpr h)
  have hcut : n ≤ cutoff (budget n) := Nat.find_spec (cutoff_exists n)
  omega

lemma radius_bound (i : ℕ) {s : ℕ} (hs : s ≤ (i+1)*(i+2)) :
    2*((2*(i+1)+1)*s+(i+1))+1 ≤ len i := by
  have := Nat.mul_le_mul_left (2*(i+1)+1) hs
  dsimp [len]; nlinarith [Nat.le_self_pow (by decide : 3 ≠ 0) (i+2)]

end Edge74

/- A union of boundedly many bounded-radius balls in a graph with no short odd loops
is two-colorable.  We use lengths of walks rather than the junk value of `dist` for
unreachable pairs. -/
open SimpleGraph
namespace Edge74
variable {V W : Type*} {H : SimpleGraph V}

def Within (H : SimpleGraph V) (a b : V) (r : ℕ) := ∃ p : H.Walk a b, p.length ≤ r

lemma Within.refl (a : V) (r : ℕ) : Within H a a r := ⟨.nil, by simp⟩
lemma Within.symm {a b : V} {r : ℕ} (h : Within H a b r) : Within H b a r := by
  obtain ⟨p,hp⟩ := h; exact ⟨p.reverse, by simpa⟩
lemma Within.mono {a b : V} {r s : ℕ} (h : Within H a b r) (hle : r ≤ s) : Within H a b s := by
  obtain ⟨p,hp⟩ := h; exact ⟨p,hp.trans hle⟩
lemma Within.trans {a b c : V} {r s : ℕ} (h : Within H a b r) (h' : Within H b c s) :
    Within H a c (r+s) := by
  obtain ⟨p,hp⟩ := h; obtain ⟨q,hq⟩ := h'
  exact ⟨p.append q, by simpa using Nat.add_le_add hp hq⟩
lemma within_one {a b : V} (h : H.Adj a b) : Within H a b 1 := ⟨h.toWalk, by simp⟩

def centerGraph (H : SimpleGraph V) (X : Finset V) (d : ℕ) : SimpleGraph X where
  Adj a b := a ≠ b ∧ Within H a.val b.val d
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

lemma lift_centers {X : Finset V} {d : ℕ} {a b : X} (p : (centerGraph H X d).Walk a b) :
    Within H a.val b.val (d*p.length) := by
  induction p with
  | nil => exact Within.refl ..
  | @cons a b c h p ih =>
    have hh : Within H a.val b.val d := h.2
    exact (hh.trans ih).mono (by simp [Nat.mul_add, Nat.add_comm])

/-- The graph `K` is covered in an ambient graph `H` by `X.card` closed radius-`r` balls.
If its edges survive in `H` and every sufficiently short closed walk of `H` is even,
then `K` is bipartite. -/
lemma ball_cover_bip (K : SimpleGraph W) (H : SimpleGraph V) (φ : K →g H) (X : Finset V)
    (r L : ℕ) (cover : ∀ v, ∃ x ∈ X, Within H x (φ v) r) (short : ShortEven H L)
    (hr : 2*((2*r+1)*X.card+r)+1 ≤ L) : K.Colorable 2 := by
  classical
  let d := 2*r+1
  let J := centerGraph H X d
  have anch (v : W) : ∃ a : X, Within H a.val (φ v) r := by
    obtain ⟨x,hx,h⟩ := cover v; exact ⟨⟨x,hx⟩,h⟩
  choose a ha using anch
  let comp (v : W) := J.connectedComponentMk (a v)
  have comp_eq {u v : W} (h : K.Adj u v) : comp u = comp v := by
    apply ConnectedComponent.sound
    by_cases he : a u = a v
    · rw [he]
    · apply Adj.reachable
      refine ⟨he, ?_⟩
      exact (((ha u).trans (within_one (φ.map_adj h))).trans (ha v).symm).mono (by dsimp [d]; omega)
  let base (v : W) : X := (comp v).out
  have anchorBound (v : W) : Within H (base v).val (φ v) (d*X.card+r) := by
    have hreach : J.Reachable (base v) (a v) := ConnectedComponent.exact (comp v).out_eq
    obtain ⟨path,hpath,-⟩ := hreach.exists_path_of_dist
    have hlen : path.length ≤ X.card := by simpa using hpath.length_lt.le
    exact ((lift_centers path).mono (Nat.mul_le_mul_left d hlen)).trans (ha v)
  choose p hp using anchorBound
  let c (v : W) : Fin 2 := ⟨(p v).length % 2, by omega⟩
  refine ⟨Coloring.mk c ?_⟩
  intro u v h heq
  have same : (base u).val = (base v).val := by simp only [base, comp_eq h]
  let q := (p v).copy same.symm rfl
  let loop := ((p u).concat (φ.map_adj h)).append q.reverse
  have hlen : loop.length = (p u).length + 1 + (p v).length := by simp [loop, q]
  have hu := hp u
  have hv := hp v
  change 2*(d*X.card+r)+1 ≤ L at hr
  have hEven := short _ loop (by omega)
  have hpar : (p u).length % 2 = (p v).length % 2 := congrArg Fin.val heq
  rw [Nat.even_iff] at hEven
  omega

end Edge74

/- The first occupied neighborhood layer supplies two pairs of colors. -/
open SimpleGraph
namespace Edge74
variable {V : Type*}

noncomputable def level (A : ℕ → Set V) (v : V) : ℕ := by
  classical exact if h : ∃ i, v ∈ A i then Nat.find h else 0

lemma level_le {A : ℕ → Set V} {v : V} {i : ℕ} (hm : v ∈ A i) : level A v ≤ i := by
  classical
  have h : ∃ j, v ∈ A j := ⟨i,hm⟩
  simpa [level, h] using Nat.find_min' h hm

lemma mem_level {A : ℕ → Set V} {v : V} (hp : level A v ≠ 0) : v ∈ A (level A v) := by
  classical
  by_cases h : ∃ i, v ∈ A i
  · simpa [level,h] using Nat.find_spec h
  · simp [level, h] at hp

lemma no_level_of_zero {A : ℕ → Set V} (hstart : A 0 = ∅) {v : V}
    (hz : level A v = 0) (i : ℕ) : v ∉ A i := by
  classical
  intro hm
  have h : ∃ j, v ∈ A j := ⟨i,hm⟩
  have h' : v ∈ A (level A v) := by simpa [level, h] using Nat.find_spec h
  simp [hz, hstart] at h'

lemma level_lip {G : SimpleGraph V} {A : ℕ → Set V} (hstart : A 0 = ∅)
    (next : ∀ i ⦃u v⦄, G.Adj u v → u ∈ A i → v ∈ A (i+1)) {u v : V} (h : G.Adj u v) :
    level A v ≤ level A u + 1 := by
  by_cases hz : level A u = 0
  · by_contra! hn
    have hv : level A v ≠ 0 := by omega
    exact no_level_of_zero hstart hz _ (next _ h.symm (mem_level hv))
  · exact level_le (next _ h (mem_level hz))

lemma four_of_layers (G : SimpleGraph V) (idx : V → ℕ)
    (lip : ∀ {u v}, G.Adj u v → idx v ≤ idx u + 1)
    (layer : ∀ i, (G.induce {v | idx v = i}).Colorable 2) : G.Colorable 4 := by
  classical
  let col (i : ℕ) (v : V) := if hv : idx v = i then (layer i).some ⟨v,hv⟩ else 0
  have hproper {u v : V} {i : ℕ} (hu : idx u = i) (hv : idx v = i) (ha : G.Adj u v) :
      col i u ≠ col i v := by
    simpa [col, hu, hv] using (layer i).some.valid (show (G.induce {x | idx x = i}).Adj ⟨u,hu⟩ ⟨v,hv⟩ from ha)
  let color (v : V) : Fin 2 × Fin 2 := (⟨idx v % 2, by omega⟩, col (idx v) v)
  have c : G.Coloring (Fin 2 × Fin 2) := Coloring.mk color (by
    intro u v h heq
    have hpar : idx u % 2 = idx v % 2 := congrArg (fun w : Fin 2 × Fin 2 ↦ w.1.val) heq
    have hl := lip h
    have hl' := lip h.symm
    have hidx : idx u = idx v := by omega
    apply hproper rfl hidx.symm h
    simpa [color, ← hidx] using congrArg Prod.snd heq)
  simpa using c.colorable

end Edge74

/- A hereditary edge budget ruling out infinite chromatic number, including for countable graphs. -/
open SimpleGraph Erdos74.SimpleGraph
namespace Edge74
variable {V : Type*} {G : SimpleGraph V}

noncomputable def centers (F : ℕ → Finset (Sym2 V)) : ℕ → Finset V := by
  classical exact Nat.rec (ends (F 0)) (fun i s ↦ s ∪ ends (F (i+1)))

lemma ends_sub (F : ℕ → Finset (Sym2 V)) (i : ℕ) : ends (F i) ⊆ centers F i := by
  classical
  cases i with
  | zero => exact Finset.Subset.rfl
  | succ i => exact Finset.subset_union_right

lemma centers_next (F : ℕ → Finset (Sym2 V)) (i : ℕ) : centers F i ⊆ centers F (i+1) := by
  classical exact Finset.subset_union_left

lemma centers_card {F : ℕ → Finset (Sym2 V)} (hf : ∀ i, (F i).card ≤ i) (i : ℕ) :
    (centers F i).card ≤ i*(i+1) := by
  classical
  induction i with
  | zero => exact (card_ends _).trans (Nat.mul_le_mul_left 2 (hf 0))
  | succ i ih =>
    change (centers F i ∪ ends (F (i+1))).card ≤ (i+1)*(i+1+1)
    calc
      _ ≤ (centers F i).card + (ends (F (i+1))).card := Finset.card_union_le ..
      _ ≤ i*(i+1) + 2*(i+1) := Nat.add_le_add ih ((card_ends _).trans (Nat.mul_le_mul_left _ (hf _)))
      _ = _ := by ring

/-- Follow a walk towards its center until the first deleted edge, if any.  Its near endpoint
is a new center; this is the place where the argument requires **edge** deletion. -/
lemma restart {F : Finset (Sym2 V)} {X : Finset V} (hX : ends F ⊆ X)
    {u v : V} (p : G.Walk u v) (hv : v ∈ X) :
    ∃ x ∈ X, Within (G.deleteEdges (F : Set _)) u x p.length := by
  classical
  induction p with
  | nil => exact ⟨_,hv,Within.refl ..⟩
  | @cons u v w h p ih =>
    by_cases he : s(u,v) ∈ F
    · exact ⟨u,hX (mem_ends he (Sym2.mem_mk_left u v)), Within.refl ..⟩
    · obtain ⟨x,hx,q,hq⟩ := ih hv
      refine ⟨x,hx,.cons (deleteEdges_adj.mpr ⟨h,he⟩) q, ?_⟩
      simpa using hq

/-- This specific budget forces every graph obeying the exact specification to be 4-colorable. -/
theorem obstruction (G : SimpleGraph V) (hb : ∀ n, maxSubgraphEdgeDistToBipartite G n ≤ budget n) :
    G.Colorable 4 := by
  classical
  choose F hcard hshort using fun i ↦ short_hits G (len i) i (fun n hn ↦
    (hb n).trans (budget_le (hn.trans (cutoff_for_tree i))))
  let X := centers F
  let A (i : ℕ) : Set V := {v | ∃ x ∈ X i, Within G v x i}
  have hx0 : X 0 = ∅ := Finset.card_eq_zero.mp (by simpa [X] using centers_card hcard 0)
  have hstart : A 0 = ∅ := by simp [A,hx0]
  have endA {e : Sym2 V} {v : V} {i : ℕ} (he : e ∈ F i) (hv : v ∈ e) : v ∈ A i :=
    ⟨v, ends_sub F i (mem_ends he hv), Within.refl ..⟩
  have next (i : ℕ) {u v : V} (ha : G.Adj u v) (hu : u ∈ A i) : v ∈ A (i+1) := by
    obtain ⟨x,hx,p,hp⟩ := hu
    exact ⟨x,centers_next F i hx, .cons ha.symm p, by simpa using hp⟩
  apply four_of_layers G (level A) (level_lip hstart next)
  intro i
  cases i with
  | zero =>
    let S : Set V := {v | level A v = 0}
    let φ (i : ℕ) : G.induce S →g G.deleteEdges (F i : Set _) :=
      ⟨Subtype.val, fun {u v} h ↦ deleteEdges_adj.mpr ⟨h, fun he ↦
        no_level_of_zero hstart u.property i (endA he (Sym2.mem_mk_left u.val v.val))⟩⟩
    apply two_colorable_iff_forall_loop_even.mpr
    intro u p
    have hh := hshort p.length _ (p.map (φ p.length)) (by
      rw [Walk.length_map]; have := len_large p.length; omega)
    simpa using hh
  | succ i =>
    let S : Set V := {v | level A v = i+1}
    let H := G.deleteEdges (F i : Set _)
    have hidx (v : S) : level A v.val = i+1 := v.property
    have hin (v : S) : v.val ∈ A (i+1) := by
      rw [← hidx v]; exact mem_level (by rw [hidx]; omega)
    have hout (v : S) : v.val ∉ A i := fun hh ↦ by
      have := level_le hh; have := hidx v; omega
    let φ : G.induce S →g H := ⟨Subtype.val, fun {u v} h ↦ deleteEdges_adj.mpr ⟨h,fun he ↦
      hout u (endA he (Sym2.mem_mk_left u.val v.val))⟩⟩
    apply ball_cover_bip (G.induce S) H φ (X (i+1)) (i+1) (len i) _ (hshort i)
      (radius_bound i (centers_card hcard (i+1)))
    intro v
    obtain ⟨x,hx,p,hp⟩ := hin v
    obtain ⟨z,hz,hz'⟩ := restart ((ends_sub F i).trans (centers_next F i)) p hx
    exact ⟨z,hz,hz'.symm.mono hp⟩

end Edge74

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨V, G, htop, hb⟩ := h Edge74.budget Edge74.budget_tendsto
  exact (chromaticNumber_ne_top_iff_exists.mpr ⟨4, Edge74.obstruction G hb⟩) htop
