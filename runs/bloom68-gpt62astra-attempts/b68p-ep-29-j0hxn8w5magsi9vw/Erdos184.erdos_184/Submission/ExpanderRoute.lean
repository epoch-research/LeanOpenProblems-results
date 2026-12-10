import Submission.Rich
import Submission.Pack

/-!
# Shortest routes in a depleted cut expander

`shortest_path` gives a shortest permitted path of length at most `6 * |allowed| / u`
after forbidding at most `u / 4` vertices and edges of maximum used degree `u / 4`.
`cut_retained` charges a supported router’s losses on a larger host to the inner cut.

The cut and oracle statements are unbundled so that this module is independent of both
the selector and the sequential router. They match `EG184.CutExpands` and
`EG184.Routing.ShortPathOracle`.
-/

namespace EG184.ExpanderRoute

open Finset SimpleGraph EG184Rich

variable {V : Type*} {G R : SimpleGraph V} {A D : Finset V} {u d : ℕ}

open scoped Classical in
/-- Along a shortest walk, the open neighborhoods of vertices numbered `0,3,6,…`
are disjoint. Only neighbors in `D` count and the degree bound is only needed on the walk.
No connectedness or degree condition elsewhere in the graph is necessary. -/
theorem geodesic_packing {x y : V} (p : G.Walk x y) (hp : p.length = G.dist x y)
    (D : Finset V) {k : ℕ} (hdeg : ∀ v ∈ p.support, k ≤ (D.filter (G.Adj v)).card) :
    p.length * k ≤ 3 * D.card := by
  classical
  let I := range (p.length / 3 + 1)
  let N (i : ℕ) := D.filter (G.Adj (p.getVert (3 * i)))
  have level {i : ℕ} (hi : i ∈ I) : G.dist x (p.getVert (3 * i)) = 3 * i := by
    have h := mem_range.mp hi
    have hle : 3 * i ≤ p.length := by omega
    simpa only [Walk.take_length, inf_eq_left.mpr hle] using
      (length_eq_dist_of_subwalk hp (p.isSubwalk_take (3 * i))).symm
  have disj : (I : Set ℕ).PairwiseDisjoint N := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro w hwi hwj
    have h₁ := ((mem_filter.mp hwi).2 : G.Adj (p.getVert (3 * i)) w).diff_dist_adj (u := x)
    have h₂ := ((mem_filter.mp hwj).2 : G.Adj (p.getVert (3*j)) w).diff_dist_adj (u := x)
    rw [level hi] at h₁
    rw [level hj] at h₂
    omega
  have count : (p.length / 3 + 1) * k ≤ D.card := calc
    _ = ∑ _i ∈ I, k := by simp [I]
    _ ≤ ∑ i ∈ I, (N i).card := sum_le_sum fun i _ => hdeg _ (p.getVert_mem_support _)
    _ = (I.biUnion N).card := (card_biUnion disj).symm
    _ ≤ D.card := card_le_card (biUnion_subset.mpr fun _ _ => filter_subset ..)
  calc p.length * k ≤ (3 * (p.length / 3 + 1)) * k := Nat.mul_le_mul_right _ (by omega)
       _ ≤ 3 * D.card := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ count

variable (expand : open scoped Classical in ∀ X Y : Finset V, Disjoint X Y → X ∪ Y = A →
  u * min X.card Y.card ≤ cut G X Y)

include expand in
private theorem partition_bound [DecidableEq V] {X Y : Finset V} (hd : Disjoint X Y)
    (hU : X ∪ Y = A) : u * min X.card Y.card ≤ cut G X Y := by
  apply expand X Y hd
  ext v
  simpa only [mem_union] using Finset.ext_iff.mp hU v

include expand in
open scoped Classical in
/-- Deleting vertices costs at most one neighbor per missing vertex; deleting an arbitrary
edge graph costs at most its used degree per surviving vertex. Charge both to the *smaller
surviving shore*. `R` need not be a subgraph of `G`. -/
theorem cut_after_deletions [Fintype V] [DecidableEq V] (hDA : D ⊆ A)
    (hR : ∀ v, (univ.filter (R.Adj v)).card ≤ d) (X Y : Finset V)
    (hXY : Disjoint X Y) (hU : X ∪ Y = D) :
    (u - ((A \ D).card + d)) * min X.card Y.card ≤ cut (G \ R) X Y := by
  classical
  let loss := (A \ D).card + d
  have small (S T : Finset V) (hd : Disjoint S T) (hST : S ∪ T = D) (hs : S.card ≤ T.card) :
      (u - loss) * S.card ≤ cut (G \ R) S T := by
    have hSD : S ⊆ D := hST ▸ subset_union_left
    have hTD : T ⊆ D := hST ▸ subset_union_right
    have hSA := hSD.trans hDA
    have hTA : T ⊆ A \ S := fun w hw =>
      mem_sdiff.mpr ⟨hDA (hTD hw), fun h => disjoint_left.mp hd h hw⟩
    have hc := partition_bound expand disjoint_sdiff_self_right (union_sdiff_of_subset hSA)
    rw [min_eq_left (hs.trans (card_le_card hTA))] at hc
    have cost (v : V) : ((A \ S).filter (G.Adj v)).card ≤ (T.filter ((G \ R).Adj v)).card + loss := by
      let alive := T.filter ((G \ R).Adj v)
      let used := univ.filter (R.Adj v)
      have cover : (A \ S).filter (G.Adj v) ⊆ alive ∪ ((A \ D) ∪ used) := by
        intro w hw
        obtain ⟨hwAS, hvw⟩ := mem_filter.mp hw
        obtain ⟨hwA, hnS⟩ := mem_sdiff.mp hwAS
        by_cases hwD : w ∈ D
        · have hwT := (mem_union.mp (hST.symm ▸ hwD)).resolve_left hnS
          by_cases hr : R.Adj v w
          · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hr⟩))
          · exact mem_union_left _ (mem_filter.mpr ⟨hwT, (sdiff_adj ..).mpr ⟨hvw, hr⟩⟩)
        · exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨hwA, hwD⟩))
      calc _ ≤ _ := card_le_card cover
           _ ≤ alive.card + ((A \ D).card + used.card) :=
             (card_union_le ..).trans (Nat.add_le_add_left (card_union_le ..) _)
           _ ≤ _ := Nat.add_le_add_left (Nat.add_le_add_left (hR v) _) _
    have hc' : u * S.card ≤ cut (G \ R) S T + loss * S.card := calc
      _ ≤ cut G S (A \ S) := hc
      _ ≤ ∑ v ∈ S, ((T.filter ((G \ R).Adj v)).card + loss) := sum_le_sum fun v _ => cost v
      _ = _ := by simp [sum_add_distrib, cut, Nat.mul_comm]
    rw [Nat.sub_mul]
    omega
  rcases le_total X.card Y.card with h | h
  · rw [min_eq_left h]; exact small X Y hXY hU h
  · rw [min_eq_right h, cut_comm]; exact small Y X hXY.symm (by rwa [union_comm]) h

open scoped Classical in
/-- Positive expansion implies reachability (apply the cut bound to a reachable set)
and, on a nontrivial vertex type, the singleton cuts give the required minimum degree. -/
private theorem shortest_on_univ [Fintype V] {k : ℕ} (hk : 0 < k)
    (hcut : ∀ X Y : Finset V, Disjoint X Y → X ∪ Y = univ → k * min X.card Y.card ≤ cut G X Y)
    (x y : V) : ∃ p : G.Walk x y, p.IsPath ∧ p.length = G.dist x y ∧
      p.length * k ≤ 3 * Fintype.card V := by
  classical
  obtain rfl | hne := eq_or_ne x y
  · exact ⟨.nil, .nil, by simp, by simp⟩
  have : Nontrivial V := ⟨⟨x, y, hne⟩⟩
  have reach : G.Reachable x y := by
    by_contra hn
    let X := univ.filter (G.Reachable x)
    have hx : x ∈ X := mem_filter.mpr ⟨mem_univ _, Reachable.rfl⟩
    have hy : y ∈ Xᶜ := mem_compl.mpr fun h => hn (mem_filter.mp h).2
    have zero : cut G X Xᶜ = 0 := by
      apply sum_eq_zero
      intro v hv
      apply card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
      intro w hw
      obtain ⟨hw', hvw⟩ := mem_filter.mp hw
      exact mem_compl.mp hw' (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2.trans hvw.reachable⟩)
    have hc := hcut X Xᶜ disjoint_compl_right (union_compl X)
    have pos := Nat.mul_pos hk (lt_min (card_pos.mpr ⟨x, hx⟩) (card_pos.mpr ⟨y, hy⟩))
    omega
  obtain ⟨p, hp, he⟩ := reach.exists_path_of_dist
  refine ⟨p, hp, he, ?_⟩
  rw [← card_univ]
  apply geodesic_packing p he
  intro v _
  obtain ⟨w, hw⟩ := exists_ne v
  have hn : ({v}ᶜ : Finset V).Nonempty := ⟨w, by simpa using hw⟩
  have hc := hcut {v} {v}ᶜ disjoint_compl_right (union_compl _)
  have hcard : 1 ≤ ({v}ᶜ : Finset V).card := card_pos.mpr hn
  simp only [card_singleton, min_eq_left hcard, Nat.mul_one, cut, sum_singleton] at hc
  exact hc.trans (card_le_card (filter_subset_filter _ (subset_univ _)))

include expand in
/-- In the actual induced graph, positive internal expansion alone guarantees a geodesic
of length times expansion at most `3 * A.card`, even on a singleton domain. -/
theorem shortest_in_domain (hu : 0 < u) (x y : A) :
    ∃ p : (G.induce (A : Set V)).Walk x y, p.IsPath ∧
      p.length = (G.induce (A : Set V)).dist x y ∧ p.length * u ≤ 3 * A.card := by
  classical
  have hcard : Fintype.card (A : Set V) = A.card := Fintype.card_coe A
  rw [← hcard]
  apply shortest_on_univ hu
  intro X Y hd hU
  let f : (A : Set V) ↪ V := Function.Embedding.subtype _
  have hA : (univ : Finset (A : Set V)).map f = A := by ext v; simp [f]
  have hU' : X ∪ Y = univ := by ext v; simpa only [mem_union] using Finset.ext_iff.mp hU v
  have hc := expand (X.map f) (Y.map f) ((disjoint_map f).mpr hd) (by rw [← map_union, hU', hA])
  have he : cut G (X.map f) (Y.map f) = cut (G.induce (A : Set V)) X Y := by
    simp only [cut, sum_map, filter_map, card_map, Function.comp_apply]
    rfl
  simpa only [he, card_map] using hc

open scoped Classical in
/-- Allow the two terminals even if they were listed among the forbidden vertices. -/
noncomputable def allowed (A Z : Finset V) (x y : V) : Finset V := A \ (Z \ {x, y})

@[simp] theorem mem_allowed {Z : Finset V} {x y v : V} :
    v ∈ allowed A Z x y ↔ v ∈ A ∧ (v = x ∨ v = y ∨ v ∉ Z) := by
  simp only [allowed, mem_sdiff, mem_insert, mem_singleton]
  tauto

include expand in
open scoped Classical in
/-- A shortest permitted path in the edge difference. Optimality compares with **every
walk** in the difference whose support is allowed, not just simple competitors. The length
bound uses the number of surviving vertices, hence also works with `A.card` or ambient `n`.
No distinctness, lower bound on `A.card`, or disjointness of terminals from `Z` is needed. -/
theorem shortest_path [Fintype V] (hu : 0 < u) {x y : V} (hx : x ∈ A) (hy : y ∈ A)
    (Z : Finset V) (R : SimpleGraph V) (hZ : Z.card ≤ u / 4)
    (hR : ∀ v, (univ.filter (R.Adj v)).card ≤ u / 4) :
    ∃ p : (G \ R).Walk x y, p.IsPath ∧ p.length ≤ 6 * (allowed A Z x y).card / u ∧
      (∀ v ∈ p.support, v ∈ allowed A Z x y) ∧ ∀ q : (G \ R).Walk x y,
        (∀ v ∈ q.support, v ∈ allowed A Z x y) → p.length ≤ q.length := by
  classical
  let D := allowed A Z x y
  let k := u - ((A \ D).card + u / 4)
  have hDA : D ⊆ A := sdiff_subset
  have hloss : (A \ D).card ≤ Z.card := by
    apply card_le_card
    intro v hv
    by_contra hvZ
    exact (mem_sdiff.mp hv).2 (mem_allowed.mpr ⟨(mem_sdiff.mp hv).1, Or.inr (Or.inr hvZ)⟩)
  have half : u ≤ 2 * k := by dsimp [k]; omega
  have hk : 0 < k := by omega
  let a : D := ⟨x, mem_allowed.mpr ⟨hx, Or.inl rfl⟩⟩
  let b : D := ⟨y, mem_allowed.mpr ⟨hy, Or.inr (Or.inl rfl)⟩⟩
  obtain ⟨p, hp, hgeo, hlen⟩ := shortest_in_domain (cut_after_deletions expand hDA hR) hk a b
  let f := (Embedding.induce (G := G \ R) (D : Set V)).toHom
  have hl : p.length * u ≤ 6 * D.card := calc
    _ ≤ p.length * (2 * k) := Nat.mul_le_mul_left _ half
    _ = 2 * (p.length * k) := by ring
    _ ≤ 2 * (3 * D.card) := Nat.mul_le_mul_left 2 hlen
    _ = _ := by ring
  refine ⟨p.map f, hp.map (f := f) Subtype.val_injective, ?_, ?_, ?_⟩
  · exact (Walk.length_map f p).le.trans ((Nat.le_div_iff_mul_le hu).mpr hl)
  · intro v hv
    have hm : v ∈ p.support.map f := (Walk.support_map f p) ▸ hv
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hm
    exact w.property
  · intro q hq
    let q' := q.induce (D : Set V) hq
    have hlen' : q'.length = q.length := calc
      _ = (q'.map f).length := (Walk.length_map ..).symm
      _ = _ := congrArg Walk.length (q.map_induce hq)
    calc (p.map f).length = p.length := Walk.length_map ..
         _ = _ := hgeo
         _ ≤ q'.length := dist_le q'
         _ = q.length := hlen'

open scoped Classical in
/-- Convert mathlib degrees (with the caller's neighbor enumerations) to the degree test
used by the oracle and the retention lemmas. For a `maxDegree` cap, compose
`R.degree_le_maxDegree` with the cap. -/
theorem degree_budget [Fintype V] (R : SimpleGraph V) [∀ v, Fintype (R.neighborSet v)]
    (cap : ∀ v, R.degree v ≤ d) (v : V) : (univ.filter (R.Adj v)).card ≤ d := by
  calc _ ≤ (R.neighborFinset v).card := card_le_card fun w hw =>
         (R.mem_neighborFinset v w).mpr (mem_filter.mp hw).2
       _ ≤ d := cap v

include expand in
open scoped Classical in
/-- Flexible oracle budgets, for instance to use the *same* `h` on several domains of
different sizes. Only the maximum used degree matters, not the total number of used edges. -/
theorem shortPathOracle_of_bounds [Fintype V] (hu : 0 < u) {h F Δ : ℕ}
    (hh : 6 * A.card / u ≤ h) (hF : F ≤ u / 4) (hΔ : Δ ≤ u / 4) :
    ∀ {x y : V}, x ∈ A → y ∈ A → x ≠ y → ∀ (Z : Finset V) (R : SimpleGraph V),
      Z.card ≤ F → (∀ v, (univ.filter (R.Adj v)).card ≤ Δ) →
      ∃ p : (G \ R).Walk x y, p.IsPath ∧ p.length ≤ h ∧
        (∀ v ∈ p.support, v ∈ A) ∧ ∀ v ∈ p.support, v ≠ x → v ≠ y → v ∉ Z := by
  intro x y hx hy _ Z R hZ hR
  obtain ⟨p, hp, hl, hs, _⟩ :=
    shortest_path expand hu hx hy Z R (hZ.trans hF) (fun v => (hR v).trans hΔ)
  have hDA : allowed A Z x y ⊆ A := sdiff_subset
  have hlen := Nat.div_le_div_right (c := u) (Nat.mul_le_mul_left 6 (card_le_card hDA))
  refine ⟨p, hp, hl.trans (hlen.trans hh), fun v hv => hDA (hs v hv), ?_⟩
  intro v hv hvx hvy
  exact (((mem_allowed.mp (hs v hv)).2).resolve_left hvx).resolve_left hvy

include expand in
open scoped Classical in
/-- The unbundled `Routing.ShortPathOracle G A (6 * A.card / u) (u / 4) (u / 4)`. -/
theorem shortPathOracle [Fintype V] (hu : 0 < u) :
    ∀ {x y : V}, x ∈ A → y ∈ A → x ≠ y → ∀ (Z : Finset V) (R : SimpleGraph V),
      Z.card ≤ u / 4 → (∀ v, (univ.filter (R.Adj v)).card ≤ u / 4) →
      ∃ p : (G \ R).Walk x y, p.IsPath ∧ p.length ≤ 6 * A.card / u ∧
        (∀ v ∈ p.support, v ∈ A) ∧ ∀ v ∈ p.support, v ≠ x → v ≠ y → v ∉ Z :=
  shortPathOracle_of_bounds expand hu le_rfl le_rfl le_rfl

/-- The strand representation needs no extra choice of path or orientation. -/
private theorem represent_walk {x y : V} (p : G.Walk x y) :
    ∃ t : Strand V, t.tip = x ∧ t.base = y ∧ t.vertices = p.support ∧
      t.edges = (p.edges : Multiset (Sym2 V)) := by
  induction p with
  | nil => exact ⟨.point _, rfl, rfl, rfl, rfl⟩
  | @cons x v y _ p ih =>
    obtain ⟨t, ht, hb, hv, he⟩ := ih
    exact ⟨.cons x t, rfl, hb, by simp [hv], by simp [ht, he]⟩

include expand in
open scoped Classical in
/-- Finite unordered used-edge ledger, strand output. A vertex is charged once per
incident member of `E`; even non-host pairs may be listed. `tip` is the initial endpoint.
`mem_allowed` projects the support-in-`A` and interior-avoidance assertions. -/
theorem strand_of_edgeFinset [Fintype V] [DecidableEq V] (hu : 0 < u) {x y : V}
    (hx : x ∈ A) (hy : y ∈ A) (Z : Finset V) (E : Finset (Sym2 V)) (hZ : Z.card ≤ u / 4)
    (hE : ∀ v : V, (E.filter (v ∈ ·)).card ≤ u / 4) :
    ∃ t : Strand V, t.tip = x ∧ t.base = y ∧ t.vertices.Nodup ∧
      t.edges.card ≤ 6 * (allowed A Z x y).card / u ∧
      (∀ v ∈ t.vertices, v ∈ allowed A Z x y) ∧ ∀ e ∈ t.edges, e ∈ G.edgeSet ∧ e ∉ E := by
  classical
  let R := fromEdgeSet (E : Set (Sym2 V))
  obtain ⟨p, hp, hl, hs, _⟩ := shortest_path expand hu hx hy Z R hZ (fun v => by
    apply le_trans _ (hE v)
    apply card_le_card_of_injOn (Sym2.mkEmbedding v) _ (Sym2.mkEmbedding v).injective.injOn
    intro w hw
    have hadj : R.Adj v w := by simpa only [mem_coe, mem_filter, mem_univ, true_and] using hw
    exact mem_filter.mpr ⟨hadj.1, Sym2.mem_mk_left ..⟩)
  obtain ⟨t, ht, hb, hv, he⟩ := represent_walk p
  refine ⟨t, ht, hb, hv ▸ hp.support_nodup, ?_, hv ▸ hs, ?_⟩
  · simpa only [he, Multiset.coe_card, Walk.length_edges] using hl
  · intro e het
    have hm : e ∈ (G.deleteEdges E).edgeSet := p.edges_subset_edgeSet (by simpa [he] using het)
    simpa only [edgeSet_deleteEdges, Set.mem_sdiff, mem_coe] using hm

section Retention

variable {P : Finset V}

include expand in
private theorem inner_shores [DecidableEq V] (hAP : A ⊆ P) {X Y : Finset V} (hd : Disjoint X Y)
    (hU : X ∪ Y = P) : u * min (X ∩ A).card (Y ∩ A).card ≤ cut G (X ∩ A) (Y ∩ A) :=
  partition_bound expand (hd.mono inter_subset_left inter_subset_left)
    (by rw [← union_inter_distrib_right, hU, inter_eq_right.mpr hAP])

open scoped Classical in
private theorem supported_loss [Fintype V] [DecidableEq V] (hsupp : ∀ {x y}, R.Adj x y → x ∈ A)
    (hdeg : ∀ v, (univ.filter (R.Adj v)).card ≤ d) (X Y : Finset V) :
    cut R X Y ≤ d * min (X ∩ A).card (Y ∩ A).card := by
  classical
  have bound (S T : Finset V) : cut R S T ≤ d * (S ∩ A).card := calc
    _ ≤ ∑ v ∈ S, if v ∈ A then d else 0 := by
      apply sum_le_sum
      intro v _
      split_ifs with hv
      · exact (card_le_card (filter_subset_filter _ (subset_univ T))).trans (hdeg v)
      · apply le_of_eq (card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_))
        intro w hw
        exact hv (hsupp (mem_filter.mp hw).2)
    _ = _ := by rw [← sum_filter, filter_mem_eq_inter]; simp [Nat.mul_comm]
  rcases le_total (X ∩ A).card (Y ∩ A).card with h | h
  · rw [min_eq_left h]; exact bound X Y
  · rw [min_eq_right h, cut_comm]; exact bound Y X

variable [Fintype V] (hAP : A ⊆ P) (hRG : R ≤ G) (hsupp : ∀ {x y}, R.Adj x y → x ∈ A)
  (hdeg : open scoped Classical in ∀ v, (univ.filter (R.Adj v)).card ≤ d)
include expand hAP hRG hsupp hdeg

open scoped Classical in
/-- For a partition of the *larger* `P`, at most `1/m` of its crossing edges were used
when `m * d ≤ u`. In particular the quarter budgets of the oracle retain three quarters.
The cap is relative to the inner expansion `u`, not to the expansion of `P`. -/
theorem cut_retained [DecidableEq V] {m : ℕ} (hcap : m * d ≤ u) (X Y : Finset V) (hd : Disjoint X Y)
    (hU : X ∪ Y = P) : (m - 1) * cut G X Y ≤ m * cut (G \ R) X Y := by
  have h : m * cut R X Y ≤ cut G X Y := calc
    _ ≤ m * (d * min (X ∩ A).card (Y ∩ A).card) :=
      Nat.mul_le_mul_left _ (supported_loss hsupp hdeg X Y)
    _ ≤ u * min (X ∩ A).card (Y ∩ A).card := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hcap
    _ ≤ _ := (inner_shores expand hAP hd hU).trans (cut_mono G inter_subset_left inter_subset_left)
  have eq := congrArg (m * ·) (cut_sdiff_add G R hRG X Y)
  simp only [Nat.mul_add] at eq
  rw [Nat.sub_mul, Nat.one_mul]
  omega

open scoped Classical in
/-- The `7/8` version, directly discharging the inner-cut premise of `EG184Rich.cut_retention`
for *every* partition of `P`. No expansion hypothesis on `P` itself is needed. -/
theorem cut_retained_eighth [DecidableEq V] (hcap : 8 * d ≤ u) (X Y : Finset V) (hd : Disjoint X Y)
    (hU : X ∪ Y = P) : 7 * cut G X Y ≤ 8 * cut (G \ R) X Y :=
  EG184Rich.cut_retention G R hRG A X Y d hsupp hdeg
    ((Nat.mul_le_mul_right _ hcap).trans (inner_shores expand hAP hd hU))

open scoped Classical in
/-- If the outer domain itself expanded at `w`, keep the corresponding rounded-down
fraction of that expansion after deleting the actual router edge graph. -/
theorem retained_expansion {m w : ℕ} (hm : 0 < m) (hcap : m * d ≤ u)
    (outer : ∀ X Y : Finset V, Disjoint X Y → X ∪ Y = P → w * min X.card Y.card ≤ cut G X Y)
    (X Y : Finset V) (hd : Disjoint X Y) (hU : X ∪ Y = P) :
    ((m - 1) * w / m) * min X.card Y.card ≤ cut (G \ R) X Y := by
  apply Nat.le_of_mul_le_mul_left _ hm
  calc m * (((m - 1) * w / m) * min X.card Y.card) ≤ ((m - 1) * w) * min X.card Y.card := by
         rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_div_le ..)
       _ ≤ (m - 1) * cut G X Y := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (outer X Y hd hU)
       _ ≤ _ := cut_retained expand hAP hRG hsupp hdeg hcap X Y hd hU

end Retention
end EG184.ExpanderRoute
