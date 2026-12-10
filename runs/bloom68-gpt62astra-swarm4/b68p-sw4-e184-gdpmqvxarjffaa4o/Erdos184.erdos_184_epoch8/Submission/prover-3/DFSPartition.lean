import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Set.Card
import Mathlib.Tactic
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Decomposition

/-!
# Separators and almost-disjoint edge partitions at bounded circumference

We work inside a finite set `U` of vertices of an arbitrary undirected simple graph.
There is no connectedness or minimum-degree assumption. The DFS argument only constructs
the current stack (a simple path) and descends into one large connected region; it does
not need a spanning tree as an input.

* `separator_on`: `⌈k/2⌉ ≤ |S| ≤ k` with boundary at most `b = max 1 (t-1)`.
* `partition_on_of_separators`: generic conversion of hereditary separators to edge partitions.
* `edge_partition_sharp`: order at most `k + b`, total order at most `(1 + 2b/k)n`.
* `edge_partition`: the real-valued `(1 + 2t/k)n` conclusion for positive `t,k`.
* `edge_partition_nonempty`: the sharp bounds with every edge part nonempty.
* `zero_threshold_obstruction`: the correction at `t = 0` is necessary, even for trees.
-/

namespace DFSPartition
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} (G : SimpleGraph V)

/-- Every simple cycle has length at most `t`. In particular this holds in a forest
for all `t`, even `t = 0`. -/
def CircumferenceLE (t : ℕ) : Prop :=
  ∀ ⦃v : V⦄ (p : G.Walk v v), p.IsCycle → p.length ≤ t

/-- External neighbors of `S` among the available vertices `U`. -/
noncomputable def boundary (U S : Finset V) : Finset V :=
  U.filter fun y ↦ y ∉ S ∧ ∃ x ∈ S, G.Adj x y

@[simp] theorem mem_boundary {U S : Finset V} {y : V} :
    y ∈ boundary G U S ↔ y ∈ U ∧ y ∉ S ∧ ∃ x ∈ S, G.Adj x y := by
  classical
  exact mem_filter

/-- A union of connected components relative to `R`: no edge from `S` to `R \ S`. -/
private def ClosedIn (R S : Finset V) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ R → G.Adj x y → y ∈ S

/-- Ambient walk staying inside `R`, with no changes of vertex type. -/
private def Joined (R : Finset V) (x y : V) : Prop :=
  ∃ p : G.Walk x y, ∀ z ∈ p.support, z ∈ R

private def InternallyConnected (R : Finset V) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, Joined G R x y

/-- Either take a union of components of the desired size, or take a large single
component. Split at a component as long as the present set is too large and disconnected. -/
private lemma find_region (R : Finset V) (k : ℕ) (hsize : k ≤ 2 * R.card) :
    ∃ S ⊆ R, ClosedIn G R S ∧ k ≤ 2 * S.card ∧
      (S.card ≤ k ∨ InternallyConnected G S) := by
  classical
  by_cases h : R.card ≤ k ∨ InternallyConnected G R
  · exact ⟨R, Subset.rfl, fun {_ _} _ hy _ ↦ hy, hsize, h⟩
  obtain ⟨hbig, hconn⟩ := not_or.mp h
  simp only [InternallyConnected, not_forall] at hconn
  obtain ⟨x, hx, y, hy, hxy⟩ := hconn
  let A := R.filter fun z ↦ Joined G R z y
  have hAR : A ⊆ R := filter_subset ..
  have hyA : y ∈ A := mem_filter.mpr ⟨hy, .intro .nil (by simpa using hy)⟩
  have hxA : x ∉ A := fun hx' ↦ hxy (mem_filter.mp hx').2
  have hA : ClosedIn G R A := by
    intro u v hu hv huv
    obtain ⟨p, hp⟩ := (mem_filter.mp hu).2
    refine mem_filter.mpr ⟨hv, p.cons huv.symm, ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hv
    · exact hp _ hz
  have hB : ClosedIn G R (R \ A) := by
    intro u v hu hv huv
    exact mem_sdiff.mpr ⟨hv, fun hv' ↦ (mem_sdiff.mp hu).2 (hA hv' (mem_sdiff.mp hu).1 huv.symm)⟩
  have hsum := card_sdiff_add_card_eq_card hAR
  have hApos := card_pos.mpr ⟨y, hyA⟩
  have hBpos := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨hx, hxA⟩⟩
  suffices ∃ T ⊆ R, ClosedIn G R T ∧ k ≤ 2 * T.card ∧ T.card < R.card by
    obtain ⟨T, hTR, hT, hsz, hlt⟩ := this
    obtain ⟨S, hST, hS, hlow, hor⟩ := find_region T k hsz
    exact ⟨S, hST.trans hTR, fun {_ _} hx' hy' he ↦ hS hx' (hT (hST hx') hy' he) he, hlow, hor⟩
  by_cases hle : k ≤ 2 * A.card
  · exact ⟨A, hAR, hA, hle, by omega⟩
  · exact ⟨R \ A, sdiff_subset, hB, by omega, by omega⟩
termination_by R.card

/-- A walk leaving `D` witnesses a first edge of the cut. -/
private lemma first_exit {D : Finset V} {x y : V} (p : G.Walk x y) (hx : x ∈ D) (hy : y ∉ D) :
    ∃ u ∈ D, ∃ v ∈ p.support, v ∉ D ∧ G.Adj u v := by
  induction p with
  | nil => exact (hy hx).elim
  | @cons x w y h q ih =>
    by_cases hw : w ∈ D
    · obtain ⟨u, hu, v, hv, hv', he⟩ := ih hw hy
      exact ⟨u, hu, v, List.mem_cons_of_mem _ hv, hv', he⟩
    · exact ⟨x, hx, w, List.mem_cons_of_mem _ q.start_mem_support, hw, h⟩

/-- An edge from an accessible unvisited vertex `x` to the stack can see only a
short initial segment of the stack. At positive stack index `i` the closing edge
yields a simple cycle of length at least `i + 2`. -/
private lemma back_edge_index {a b x : V} {R : Finset V} (p : G.Walk a b) (hp : p.IsPath)
    (havoid : ∀ z ∈ R, z ∉ p.support) (hx : x ∈ R) (hjoin : Joined G (insert a R) x a)
    {t : ℕ} (hc : CircumferenceLE G t) {i : ℕ} (hi : i ≤ p.length)
    (he : G.Adj x (p.getVert i)) : i < max 1 (t - 1) := by
  classical
  obtain ⟨q, hq⟩ := hjoin
  let r := q.bypass
  have hr : r.IsPath := q.bypass_isPath
  have hrmem (z : V) (hz : z ∈ r.support) : z ∈ insert a R :=
    hq _ (q.support_bypass_subset_support hz)
  have hr' : (r.support.dropLast ++ [a]).Nodup := by
    rw [r.dropLast_support_concat]; exact hr.support_nodup
  have hpath : (r.append (p.take i)).IsPath := by
    apply Walk.IsPath.mk'
    rw [Walk.support_append_eq_support_dropLast_append, List.nodup_append']
    refine ⟨(List.nodup_append'.mp hr').1, (hp.take i).support_nodup, ?_⟩
    intro z hz hz'
    have hzr : z ∈ r.support := by
      rw [← r.dropLast_support_concat]; exact List.mem_append_left _ hz
    rcases mem_insert.mp (hrmem z hzr) with rfl | hR
    · exact (List.nodup_append'.mp hr').2.2 hz (by simp)
    · apply havoid _ hR
      rw [Walk.support_take] at hz'; exact List.mem_of_mem_take hz'
  by_cases hzero : i = 0
  · omega
  have hxa : x ≠ a := fun h ↦ havoid x hx (h ▸ p.start_mem_support)
  have hlen : r.length ≠ 0 := fun h ↦ hxa (Walk.eq_of_length_eq_zero h)
  let c := Walk.cons he.symm (r.append (p.take i))
  have hclen : c.length = r.length + i + 1 := by
    simp [c, Walk.take_length, min_eq_left hi]
  have hcycle : c.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simpa [c] using hpath, by omega⟩
  have := hc c hcycle
  omega

private def HasSeparator (U : Finset V) (k t : ℕ) : Prop :=
  ∃ S ⊆ U, k ≤ 2 * S.card ∧ S.card ≤ k ∧ (boundary G U S).card ≤ max 1 (t - 1)

/-- The stack starts at `a`. `R` is disjoint from it, all edges leaving `R` within
`U` go to the stack, and every vertex of `R` can reach `a` inside `R ∪ {a}`. -/
private lemma descend {U : Finset V} {k t : ℕ} (hc : CircumferenceLE G t)
    {a b : V} (p : G.Walk a b) (hp : p.IsPath) (R : Finset V) (hRU : R ⊆ U)
    (hsize : k ≤ 2 * R.card) (havoid : ∀ z ∈ R, z ∉ p.support)
    (hfront : ∀ ⦃x y⦄, x ∈ R → y ∈ U → G.Adj x y → y ∈ R ∨ y ∈ p.support)
    (hjoin : ∀ x ∈ R, Joined G (insert a R) x a) : HasSeparator G U k t := by
  classical
  obtain ⟨D, hDR, hD, hlo, hor⟩ := find_region G R k hsize
  by_cases hsmall : D.card ≤ k
  · refine ⟨D, hDR.trans hRU, hlo, hsmall, ?_⟩
    have hsub : boundary G U D ⊆ (range (max 1 (t - 1))).image p.getVert := by
      intro y hy
      obtain ⟨hyU, hyD, x, hx, he⟩ := (mem_boundary G).mp hy
      have hyP := (hfront (hDR hx) hyU he).resolve_left (fun hyR ↦ hyD (hD hx hyR he))
      obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hyP
      exact mem_image.mpr ⟨i, mem_range.mpr (back_edge_index G p hp havoid (hDR hx)
        (hjoin _ (hDR hx)) hc hi he), rfl⟩
    exact (card_le_card hsub).trans (card_image_le.trans (card_range _).le)
  · have hconn := hor.resolve_left hsmall
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < D.card by omega)
    obtain ⟨q, hq⟩ := hjoin x (hDR hx)
    have haD : a ∉ D := fun ha ↦ havoid _ (hDR ha) p.start_mem_support
    obtain ⟨w, hw, v, hv, hvD, hwv⟩ := first_exit G q hx haD
    have hva : v = a := (mem_insert.mp (hq v hv)).resolve_right (fun hvR ↦ hvD (hD hw hvR hwv))
    subst v
    have hB (z : V) (hz : z ∈ D.erase w) := (mem_erase.mp hz).2
    have hcard := card_erase_add_one hw
    refine descend hc (p.cons hwv) (hp.cons (havoid _ (hDR hw))) (D.erase w)
      ((erase_subset ..).trans (hDR.trans hRU)) (by omega) ?_ ?_ ?_
    · intro z hz hh
      exact (List.mem_cons.mp hh).elim (mem_erase.mp hz).1 (havoid _ (hDR (hB _ hz)))
    · intro z y hz hy he
      by_cases hyw : y = w
      · exact Or.inr (List.mem_cons.mpr (.inl hyw))
      rcases hfront (hDR (hB _ hz)) hy he with hyR | hyP
      · exact Or.inl (mem_erase.mpr ⟨hyw, hD (hB _ hz) hyR he⟩)
      · exact Or.inr (List.mem_cons_of_mem _ hyP)
    · intro z hz
      rw [insert_erase hw]
      exact hconn z (hB _ hz) w hw
termination_by R.card
decreasing_by have := card_le_card hDR; omega

/-- The hereditary DFS separator. For **any** finite available set `U` with
`k ≤ 2|U|`, take between `⌈k/2⌉` and `k` vertices. Their external neighborhood
in `U` has size at most `max 1 (t-1)`. In particular the bound is `≤ t` for
positive `t`. No connectedness, positivity of `k`, or spanning-tree input is needed. -/
theorem separator_on (U : Finset V) {k t : ℕ} (hc : CircumferenceLE G t)
    (hsize : k ≤ 2 * U.card) :
    ∃ S ⊆ U, k ≤ 2 * S.card ∧ S.card ≤ k ∧ (boundary G U S).card ≤ max 1 (t - 1) := by
  classical
  obtain ⟨D, hDU, hD, hlo, hor⟩ := find_region G U k hsize
  by_cases hsmall : D.card ≤ k
  · refine ⟨D, hDU, hlo, hsmall, ?_⟩
    have hempty : boundary G U D = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro y hy
      obtain ⟨hyU, hyD, x, hx, he⟩ := (mem_boundary G).mp hy
      exact hyD (hD hx hyU he))
    simp [hempty]
  · have hconn := hor.resolve_left hsmall
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < D.card by omega)
    have hcard := card_erase_add_one hw
    apply descend G hc (Walk.nil : G.Walk w w) Walk.IsPath.nil (D.erase w)
      ((erase_subset ..).trans hDU) (by omega)
    · intro z hz; simpa using (mem_erase.mp hz).1
    · intro x y hx hy he
      by_cases hyw : y = w
      · exact Or.inr (by simpa using hyw)
      · exact Or.inl (mem_erase.mpr ⟨hyw, hD (mem_erase.mp hx).2 hy he⟩)
    · intro x hx
      rw [insert_erase hw]
      exact hconn x (mem_erase.mp hx).2 w hw

/-- Whole-graph form in the usual positive-threshold regime. -/
theorem separator [Fintype V] {k t : ℕ} (ht : 0 < t) (hc : CircumferenceLE G t)
    (hn : k < Fintype.card V) :
    ∃ S : Finset V, k ≤ 2 * S.card ∧ S.card ≤ k ∧ (boundary G univ S).card ≤ t := by
  obtain ⟨S, _, hlo, hhi, hb⟩ := separator_on G univ hc (k := k) (by rw [card_univ]; omega)
  exact ⟨S, hlo, hhi, by omega⟩

/-! ## Peeling and the edge partition -/

/-- A partition of the edges induced on `U`, recorded in the original ambient graph.
The vertex sets cover exactly `U` (including isolated vertices). -/
structure PartitionOn (U : Finset V) (D : Finset G.Subgraph) : Prop where
  verts : (⋃ H ∈ D, H.verts) = (U : Set V)
  disj : (D : Set G.Subgraph).PairwiseDisjoint (·.edgeSet)
  edges : (⋃ H ∈ D, H.edgeSet) = ((⊤ : G.Subgraph).induce (U : Set V)).edgeSet

/-- Take all edges of `G[U]` incident to `S`; do **not** take edges with both
ends in the boundary. Those edges belong to the recursive remainder. -/
private noncomputable def peelPiece (U S : Finset V) : G.Subgraph where
  verts := ↑(S ∪ boundary G U S)
  Adj x y := x ∈ U ∧ y ∈ U ∧ G.Adj x y ∧ (x ∈ S ∨ y ∈ S)
  adj_sub h := h.2.2.1
  edge_vert {x y} h := by
    by_cases hx : x ∈ S
    · exact mem_union_left _ hx
    · exact mem_union_right _ ((mem_boundary G).mpr ⟨h.1, hx, y, h.2.2.2.resolve_left hx,
        h.2.2.1.symm⟩)
  symm.symm x y h := ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩

private lemma peelPiece_order (U S : Finset V) :
    (peelPiece G U S).verts.ncard = S.card + (boundary G U S).card := by
  classical
  change (↑(S ∪ boundary G U S) : Set V).ncard = _
  rw [Set.ncard_coe_finset, card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun _ hx hb ↦ ((mem_boundary G).mp hb).2.1 hx

private lemma insert_peel {U S : Finset V} (hSU : S ⊆ U) {D : Finset G.Subgraph}
    (h : PartitionOn G (U \ S) D) : PartitionOn G U (insert (peelPiece G U S) D) := by
  classical
  constructor
  · simp only [Finset.set_biUnion_insert, h.verts]
    ext x
    change (x ∈ S ∪ boundary G U S ∨ x ∈ U \ S) ↔ x ∈ U
    simp only [mem_union, mem_sdiff, mem_boundary]
    exact ⟨fun hh ↦ hh.elim (fun hh' ↦ hh'.elim (fun hs ↦ hSU hs) And.left) And.left,
      fun hu ↦ (em (x ∈ S)).elim (fun hs ↦ .inl (.inl hs)) (fun hs ↦ .inr ⟨hu, hs⟩)⟩
  · rw [Finset.coe_insert]
    apply h.disj.insert
    intro K hK _
    have hKsub : K.edgeSet ⊆ ((⊤ : G.Subgraph).induce (↑(U \ S) : Set V)).edgeSet := by
      rw [← h.edges]; exact Set.subset_biUnion_of_mem hK
    apply Set.disjoint_left.mpr
    intro e hpeel heK
    have herem := hKsub heK
    induction e using Sym2.ind with
    | h x y =>
      change x ∈ U \ S ∧ y ∈ U \ S ∧ G.Adj x y at herem
      change x ∈ U ∧ y ∈ U ∧ G.Adj x y ∧ (x ∈ S ∨ y ∈ S) at hpeel
      exact hpeel.2.2.2.elim (mem_sdiff.mp herem.1).2 (mem_sdiff.mp herem.2.1).2
  · simp only [Finset.set_biUnion_insert, h.edges]
    ext e
    induction e using Sym2.ind with
    | h x y =>
      change ((x ∈ U ∧ y ∈ U ∧ G.Adj x y ∧ (x ∈ S ∨ y ∈ S)) ∨
        (x ∈ U \ S ∧ y ∈ U \ S ∧ G.Adj x y)) ↔ x ∈ U ∧ y ∈ U ∧ G.Adj x y
      simp only [mem_sdiff]; tauto

/-- Generic peeling lemma, independent of the origin of the separators. If each
large available set admits a half-`k` to `k` core with at most `B` outside neighbors,
the order of a piece is at most `k+B`, and the total order is at most `(1+2B/k)|U|`.
The last inequality is cross-multiplied over naturals, with no division/rounding loss. -/
theorem partition_on_of_separators {k B : ℕ} (hk : 0 < k)
    (hsep : ∀ U : Finset V, k < U.card →
      ∃ S ⊆ U, k ≤ 2 * S.card ∧ S.card ≤ k ∧ (boundary G U S).card ≤ B) (U : Finset V) :
    ∃ D : Finset G.Subgraph, PartitionOn G U D ∧ (∀ H ∈ D, H.verts.ncard ≤ k + B) ∧
      k * (∑ H ∈ D, H.verts.ncard) ≤ (k + 2 * B) * U.card := by
  classical
  by_cases hu : U.card ≤ k
  · let H := (⊤ : G.Subgraph).induce (U : Set V)
    have hord : H.verts.ncard = U.card := Set.ncard_coe_finset U
    refine ⟨{H}, ⟨by simp [H], by simp, by simp [H]⟩, ?_, ?_⟩
    · simpa [hord] using (show U.card ≤ k + B by omega)
    · simpa [hord] using (Nat.mul_le_mul_right U.card (by omega : k ≤ k + 2*B))
  · obtain ⟨S, hSU, hlo, hhi, hB⟩ := hsep U (by omega)
    have hdiff := card_sdiff_add_card_eq_card hSU
    obtain ⟨D, hD, hord, htot⟩ := partition_on_of_separators hk hsep (U \ S)
    let H := peelPiece G U S
    have hH : H.verts.ncard = S.card + (boundary G U S).card := peelPiece_order G U S
    refine ⟨insert H D, insert_peel G hSU hD, ?_, ?_⟩
    · intro K hK
      rcases mem_insert.mp hK with rfl | hK
      · omega
      · exact hord K hK
    · have hsum : (∑ K ∈ insert H D, K.verts.ncard) ≤ H.verts.ncard + ∑ K ∈ D, K.verts.ncard := by
        by_cases hmem : H ∈ D
        · rw [insert_eq_of_mem hmem]; omega
        · rw [sum_insert hmem]
      have hcharge : k * (boundary G U S).card ≤ 2 * B * S.card := calc
        _ ≤ k * B := Nat.mul_le_mul_left _ hB
        _ ≤ (2 * S.card) * B := Nat.mul_le_mul_right _ hlo
        _ = _ := by ac_rfl
      calc k * (∑ K ∈ insert H D, K.verts.ncard)
          ≤ k * (H.verts.ncard + ∑ K ∈ D, K.verts.ncard) := Nat.mul_le_mul_left _ hsum
        _ = k * S.card + k * (boundary G U S).card + k * (∑ K ∈ D, K.verts.ncard) := by
          rw [hH]; ring
        _ ≤ k * S.card + 2 * B * S.card + (k + 2 * B) * (U \ S).card := by omega
        _ = (k + 2 * B) * U.card := by rw [← hdiff]; ring
termination_by U.card
decreasing_by omega

/-- The separator partition inside an arbitrary finite region. -/
theorem partition_on (U : Finset V) {k t : ℕ} (hk : 0 < k) (hc : CircumferenceLE G t) :
    ∃ D : Finset G.Subgraph, PartitionOn G U D ∧
      (∀ H ∈ D, H.verts.ncard ≤ k + max 1 (t - 1)) ∧
      k * (∑ H ∈ D, H.verts.ncard) ≤ (k + 2 * max 1 (t - 1)) * U.card :=
  partition_on_of_separators G hk (fun T hT ↦ separator_on G T hc (by omega)) U

/-- On the whole vertex set this is precisely the usual edge decomposition. -/
theorem PartitionOn.isDecomposition [Fintype V] {D : Finset G.Subgraph}
    (h : PartitionOn G univ D) : IsDecomposition G D := by
  refine ⟨h.disj, h.edges.trans ?_⟩
  ext e
  induction e using Sym2.ind with
  | h x y => change (x ∈ univ ∧ y ∈ univ ∧ G.Adj x y) ↔ G.Adj x y; simp

/-- No asymptotic notation: `b = max 1 (t-1)` works as the additive order cost,
and the multiplicative vertex budget is `(1+2b/k)n`. All vertices, including
isolated ones, are covered. This even works for forests with threshold `t = 0`. -/
theorem edge_partition_sharp [Fintype V] {k t : ℕ} (hk : 0 < k) (hc : CircumferenceLE G t) :
    ∃ D : Finset G.Subgraph, IsDecomposition G D ∧ (⋃ H ∈ D, H.verts) = Set.univ ∧
      (∀ H ∈ D, H.verts.ncard ≤ k + max 1 (t - 1)) ∧
      k * (∑ H ∈ D, H.verts.ncard) ≤ (k + 2 * max 1 (t - 1)) * Fintype.card V := by
  obtain ⟨D, hD, ho, hs⟩ := partition_on G univ hk hc
  exact ⟨D, PartitionOn.isDecomposition G hD, by simpa using hD.verts, ho, by simpa using hs⟩

/-- The requested positive-threshold estimate, in real-valued ratio form. It
holds for *every* positive `k,t`, in particular when `2*t ≤ k`. -/
theorem edge_partition [Fintype V] {k t : ℕ} (hk : 0 < k) (ht : 0 < t)
    (hc : CircumferenceLE G t) :
    ∃ D : Finset G.Subgraph, IsDecomposition G D ∧
      (∀ H ∈ D, H.verts.ncard ≤ k + t) ∧
      (∑ H ∈ D, (H.verts.ncard : ℝ)) ≤ (1 + 2 * (t : ℝ) / k) * (Fintype.card V : ℝ) := by
  obtain ⟨D, hD, _, ho, hs⟩ := edge_partition_sharp G hk hc
  refine ⟨D, hD, fun H hH ↦ (ho H hH).trans (by omega), ?_⟩
  have hnat := hs.trans (Nat.mul_le_mul_right (Fintype.card V)
    (show k + 2 * max 1 (t-1) ≤ k + 2 * t by omega))
  have hreal : (k : ℝ) * (∑ H ∈ D, (H.verts.ncard : ℝ)) ≤
      ((k : ℝ) + 2 * (t : ℝ)) * (Fintype.card V : ℝ) := by exact_mod_cast hnat
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  calc (∑ H ∈ D, (H.verts.ncard : ℝ))
      ≤ ((k : ℝ) + 2 * t) * (Fintype.card V : ℝ) / k :=
          (le_div_iff₀ hk').mpr (by simpa only [mul_comm (a := (k:ℝ))] using hreal)
    _ = _ := by field_simp

/-- Strict edge-partition convention: every part contains an edge. Filtering out
edgeless pieces preserves both sharp bounds (but need not cover isolated vertices). -/
theorem edge_partition_nonempty [Fintype V] {k t : ℕ} (hk : 0 < k) (hc : CircumferenceLE G t) :
    ∃ D : Finset G.Subgraph, IsDecomposition G D ∧
      (∀ H ∈ D, H.edgeSet.Nonempty ∧ H.verts.ncard ≤ k + max 1 (t - 1)) ∧
      k * (∑ H ∈ D, H.verts.ncard) ≤ (k + 2 * max 1 (t - 1)) * Fintype.card V := by
  classical
  obtain ⟨D, hD, _, ho, hs⟩ := edge_partition_sharp G hk hc
  let D' := D.filter fun H ↦ H.edgeSet.Nonempty
  have hsub : D' ⊆ D := filter_subset ..
  refine ⟨D', ⟨hD.1.subset hsub, ?_⟩, fun H hH ↦ ⟨(mem_filter.mp hH).2, ho H (hsub hH)⟩,
    (Nat.mul_le_mul_left k (sum_le_sum_of_subset hsub)).trans hs⟩
  rw [← hD.2]
  ext e
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨H, hH, he⟩; exact ⟨H, hsub hH, he⟩
  · rintro ⟨H, hH, he⟩; exact ⟨H, mem_filter.mpr ⟨hH, e, he⟩, he⟩

/-! ## Why the boundary allowance cannot be zero for forests -/

/-- On a nontrivial connected finite graph, an edge partition with total order at
most `n` necessarily has one piece containing every vertex. Indeed the incidence
projection from (piece, vertex in that piece) onto the vertex set has to be injective. -/
theorem spanning_piece_of_no_overlap [Fintype V] [Nontrivial V] (hc : G.Connected)
    {D : Finset G.Subgraph} (hD : IsDecomposition G D)
    (htot : (∑ H ∈ D, H.verts.ncard) ≤ Fintype.card V) :
    ∃ H ∈ D, H.verts = Set.univ := by
  classical
  have hcov {x y : V} (he : G.Adj x y) : ∃ H ∈ D, H.Adj x y := by
    have h : s(x,y) ∈ ⋃ H ∈ D, H.edgeSet := by rw [hD.2]; exact he
    simpa only [Set.mem_iUnion, exists_prop, Subgraph.mem_edgeSet] using h
  let I := (H : D) × H.val.verts
  let f : I → V := fun i ↦ i.2.val
  have hsur : Function.Surjective f := by
    intro x
    obtain ⟨y, he⟩ := hc.preconnected.exists_adj_of_nontrivial x
    obtain ⟨H, hH, heH⟩ := hcov he
    exact ⟨⟨⟨H, hH⟩, ⟨x, H.edge_vert heH⟩⟩, rfl⟩
  have hcard : Fintype.card I = ∑ H ∈ D, H.verts.ncard := by
    dsimp only [I]; rw [Fintype.card_sigma]; simp_rw [Set.fintypeCard_eq_ncard]
    exact sum_coe_sort D (fun H ↦ H.verts.ncard)
  have hinj : Function.Injective f := by
    by_contra hn
    have := Fintype.card_lt_of_surjective_not_injective f hsur hn
    omega
  obtain ⟨⟨⟨H, hH⟩, ⟨x, hx⟩⟩, _⟩ := hsur (Classical.arbitrary V)
  have hclosed {u v : V} (hu : u ∈ H.verts) (he : G.Adj u v) : v ∈ H.verts := by
    obtain ⟨K, hK, heK⟩ := hcov he
    have hHK : H = K := congrArg (fun i : I ↦ i.1.val)
      (hinj (a₁ := ⟨⟨H,hH⟩,⟨u,hu⟩⟩) (a₂ := ⟨⟨K,hK⟩,⟨u,K.edge_vert heK⟩⟩) rfl)
    subst K
    exact H.edge_vert heK.symm
  have along {u v : V} (p : G.Walk u v) : u ∈ H.verts → v ∈ H.verts := by
    induction p with
    | nil => exact id
    | cons he _ ih => exact fun hu ↦ ih (hclosed hu he)
  exact ⟨H, hH, Set.eq_univ_of_forall (fun v ↦ along (hc.preconnected x v).some hx)⟩

/-- If `t=0` literally, `(1 + C*t/k)n = n`. For every proposed maximum piece
order `K`, a star on `K+2` vertices refutes that total-order bound. This explains
why `edge_partition` assumes `t>0` and `edge_partition_sharp` retains a `1`. -/
theorem zero_threshold_obstruction (K : ℕ) :
    ∃ G : SimpleGraph (Fin (K + 2)), CircumferenceLE G 0 ∧
      ¬ ∃ D : Finset G.Subgraph, IsDecomposition G D ∧
        (∀ H ∈ D, H.verts.ncard ≤ K) ∧ (∑ H ∈ D, H.verts.ncard) ≤ K + 2 := by
  let r : Fin (K+2) := 0
  refine ⟨starGraph r, fun {v} p hp ↦ (isAcyclic_starGraph r p hp).elim, ?_⟩
  rintro ⟨D, hD, horder, htot⟩
  obtain ⟨H, hH, hverts⟩ := spanning_piece_of_no_overlap (starGraph r) (connected_starGraph r)
    hD (by simpa using htot)
  have hlim := horder H hH
  simp [hverts] at hlim

end DFSPartition
