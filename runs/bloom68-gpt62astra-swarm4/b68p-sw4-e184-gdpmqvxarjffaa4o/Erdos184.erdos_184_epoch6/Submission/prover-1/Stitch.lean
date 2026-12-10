import Submission.Demand

/-!
# Stitching a cyclic batch of disjoint demands

Follow each demand by its connector, in `Fin` order and wrapping at the last port.
Omitting the final return vertex partitions the support into blocks: the *whole*
support of each demand, followed by the interior of its connector. Thus vertex
freshness suffices for simplicity as soon as the total length is at least three.
-/

namespace EG184

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

namespace Demand

open scoped Classical in
/-- The vertices of a demand other than its two ports. -/
noncomputable def interior (p : Demand G) : Finset V := p.verts \ {p.a, p.b}

@[simp] theorem mem_interior (p : Demand G) {x : V} :
    x ∈ p.interior ↔ x ∈ p.verts ∧ x ≠ p.a ∧ x ≠ p.b := by
  classical
  simp [interior, not_or]

/-- A version using a caller's own equality decision procedure. -/
theorem interior_eq_sdiff [DecidableEq V] (p : Demand G) :
    p.interior = p.verts \ {p.a, p.b} := by
  ext x
  simp [not_or]

theorem length_pos (p : Demand G) : 0 < p.walk.length :=
  Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne p.ne)

private theorem tail_ne_nil (p : Demand G) : p.walk.support.tail ≠ [] :=
  List.ne_nil_of_mem (p.walk.end_mem_tail_support_of_ne p.ne)

/-- The ordered interior is the support with its first and last entries removed. -/
theorem mem_interior_iff_mem_middle (p : Demand G) {x : V} :
    x ∈ p.interior ↔ x ∈ p.walk.support.tail.dropLast := by
  let m := p.walk.support.tail.dropLast
  have ht : m ++ [p.b] = p.walk.support.tail := by
    simpa [m] using List.dropLast_append_getLast p.tail_ne_nil
  have hs : p.a :: (m ++ [p.b]) = p.walk.support := by rw [ht, Walk.cons_tail_support]
  have hn := p.simple.support_nodup
  rw [← hs, List.nodup_cons, List.nodup_append'] at hn
  have ha : p.a ∉ m := fun h => hn.1 (List.mem_append_left _ h)
  have hb : p.b ∉ m := fun h => hn.2.2.2 h (by simp)
  change x ∈ p.interior ↔ x ∈ m
  rw [mem_interior, mem_verts, ← hs]
  simp only [List.mem_cons, List.mem_append]
  grind

/-- Router-style support avoidance is exactly disjointness of the interior. -/
theorem interior_disjoint_iff (p : Demand G) (s : Finset V) :
    Disjoint p.interior s ↔ ∀ x ∈ p.walk.support, x = p.a ∨ x = p.b ∨ x ∉ s := by
  simp only [Finset.disjoint_left, mem_interior, mem_verts]
  grind

theorem card_interior (p : Demand G) : p.interior.card = p.walk.length - 1 := by
  classical
  have he : p.interior = p.walk.support.tail.dropLast.toFinset := by
    ext x
    exact p.mem_interior_iff_mem_middle.trans List.mem_toFinset.symm
  rw [he, List.toFinset_card_of_nodup ((List.dropLast_sublist _).nodup p.simple.support_nodup.tail)]
  simp

/-- A connector of length at least two cannot have an edge just between its ports. -/
theorem edge_meets_interior (p : Demand G) (hlen : 2 ≤ p.walk.length)
    {e : Sym2 V} (he : e ∈ p.edges) : ∃ x ∈ p.interior, x ∈ e := by
  induction e using Sym2.ind with
  | h x y =>
    have hxy := p.mem_edges.mp he
    have hx : x ∈ p.verts := p.mem_verts.mpr (p.walk.fst_mem_support_of_mem_edges hxy)
    have hy : y ∈ p.verts := p.mem_verts.mpr (p.walk.snd_mem_support_of_mem_edges hxy)
    by_cases hx' : x ∈ p.interior
    · exact ⟨x, hx', Sym2.mem_mk_left _ _⟩
    by_cases hy' : y ∈ p.interior
    · exact ⟨y, hy', Sym2.mem_mk_right _ _⟩
    have hne := (p.walk.adj_of_mem_edges hxy).ne
    have ee : s(x,y) = s(p.a,p.b) := by
      grind only [mem_interior, Sym2.eq_swap]
    have := p.simple.length_eq_one_of_mem_edges (ee ▸ hxy)
    omega

/-- Useful also across different batches: interior outside a demand's vertex set
implies edge disjointness from that demand, without naming a global forbidden set. -/
theorem edges_disjoint_of_interior_disjoint (p q : Demand G) (hlen : 2 ≤ p.walk.length)
    (hd : Disjoint p.interior q.verts) : Disjoint p.edges q.edges := by
  refine Finset.disjoint_left.mpr fun {e} he hq => ?_
  obtain ⟨x, hx, hxe⟩ := p.edge_meets_interior hlen he
  exact Finset.disjoint_left.mp hd hx (q.mem_verts_iff.mpr ⟨_, hq, hxe⟩)

private theorem port_edge_of_length_one (p : Demand G) (h : p.walk.length = 1) :
    s(p.a,p.b) ∈ p.edges := by
  have ha := Walk.adj_of_length_eq_one h
  have he : p.walk = ha.toWalk := Walk.eq_of_length_le_one h.le (by simp)
  simp [he]

end Demand

/-- The output required from a router for one batch. No choice/order of allocation
is prescribed. Both disjointness fields indexed by `Pairwise` concern *distinct
indices*, including when the family was obtained from occurrences in a list. -/
structure StitchData {k : ℕ} (d c : Fin k → Demand G) : Prop where
  start : ∀ i, (c i).a = (d i).b
  finish : ∀ i, (c i).b = (d (finRotate k i)).a
  demands : Pairwise (fun i j => Disjoint (d i).verts (d j).verts)
  fresh : ∀ i j, Disjoint (c i).interior (d j).verts
  separate : Pairwise (fun i j => Disjoint (c i).interior (c j).interior)

/-- Concatenate dependent walk segments, one per index of `Fin n`. -/
private def appendSegments (x : ℕ → V) : (n : ℕ) →
    (∀ i : Fin n, G.Walk (x i) (x (i.val + 1))) → G.Walk (x 0) (x n)
  | 0, _ => .nil
  | n+1, p => (appendSegments x n (fun i => p i.castSucc)).append (p (Fin.last n))

private theorem appendSegments_spec (x : ℕ → V) (n : ℕ)
    (p : ∀ i : Fin n, G.Walk (x i) (x (i.val + 1))) :
    (appendSegments x n p).edges = (List.ofFn (fun i => (p i).edges)).flatten ∧
    (appendSegments x n p).support.dropLast = (List.ofFn (fun i => (p i).support.dropLast)).flatten ∧
    (appendSegments x n p).length = ∑ i, (p i).length := by
  induction n with
  | zero => simp [appendSegments]
  | succ n ih =>
    obtain ⟨he, hs, hl⟩ := ih (fun i => p i.castSucc)
    simp only [appendSegments, Walk.edges_append, Walk.support_append_eq_support_dropLast_append,
      List.dropLast_append_of_ne_nil (p (Fin.last n)).support_ne_nil, Walk.length_append,
      List.ofFn_succ', List.concat_eq_append, List.flatten_concat,
      Fin.sum_univ_castSucc, he, hs, hl, and_self]

namespace StitchData

open Fin.NatCast

variable {k : ℕ} {d c : Fin k → Demand G}

/-- A single demand followed by its allocated connector. Endpoints use periodically
extended `Fin` indices so that `appendSegments` can append without casts at its joins. -/
private def block [NeZero k] (H : StitchData d c) (i : Fin k) :
    G.Walk (d (i.val : Fin k)).a (d ((i.val + 1 : ℕ) : Fin k)).a :=
  ((d i).walk.append ((c i).walk.copy (H.start i) (H.finish i))).copy (by simp) (by simp)

/-- The actual closed walk, based at the first demand, not a cycle merely extracted
from the covered subgraph. -/
def walk (H : StitchData d c) (hk : 0 < k) :
    G.Walk (d ⟨0, hk⟩).a (d ⟨0, hk⟩).a :=
  letI : NeZero k := ⟨hk.ne'⟩
  let zero_eq : (0 : Fin k) = ⟨0, hk⟩ := Fin.ext (Fin.val_zero k)
  (appendSegments (fun t => (d (t : Fin k)).a) k H.block).copy
    (congrArg (fun i => (d i).a) (Fin.natCast_eq_mk hk))
    (congrArg (fun i => (d i).a) ((Fin.natCast_self k).trans zero_eq))

/-- Exact traversal order, retaining the original orientations (also for a singleton batch). -/
theorem walk_edges (H : StitchData d c) (hk : 0 < k) :
    (H.walk hk).edges = (List.ofFn (fun i => (d i).walk.edges ++ (c i).walk.edges)).flatten := by
  let : NeZero k := ⟨hk.ne'⟩
  obtain ⟨he, _, _⟩ := appendSegments_spec (fun t => (d (t : Fin k)).a) k H.block
  unfold walk
  rw [Walk.edges_copy]
  simpa only [block, Walk.edges_copy, Walk.edges_append] using he

/-- Exactly one occurrence of every demand vertex and every connector interior,
in block order, before the final return to the initial port. -/
theorem walk_support_dropLast (H : StitchData d c) (hk : 0 < k) :
    (H.walk hk).support.dropLast =
      (List.ofFn (fun i => (d i).walk.support ++ (c i).walk.support.tail.dropLast)).flatten := by
  let : NeZero k := ⟨hk.ne'⟩
  obtain ⟨_, hs, _⟩ := appendSegments_spec (fun t => (d (t : Fin k)).a) k H.block
  unfold walk
  rw [Walk.support_copy]
  simpa only [block, Walk.support_copy, Walk.support_append,
    List.dropLast_append_of_ne_nil (Demand.tail_ne_nil _)] using hs

theorem walk_length (H : StitchData d c) (hk : 0 < k) :
    (H.walk hk).length = ∑ i, ((d i).walk.length + (c i).walk.length) := by
  let : NeZero k := ⟨hk.ne'⟩
  obtain ⟨_, _, hl⟩ := appendSegments_spec (fun t => (d (t : Fin k)).a) k H.block
  unfold walk
  rw [Walk.length_copy]
  simpa only [block, Walk.length_copy, Walk.length_append] using hl

theorem nodup_walk_support_dropLast (H : StitchData d c) (hk : 0 < k) :
    (H.walk hk).support.dropLast.Nodup := by
  let B (i : Fin k) := (d i).walk.support ++ (c i).walk.support.tail.dropLast
  have memB (i : Fin k) {v : V} : v ∈ B i ↔ v ∈ (d i).verts ∨ v ∈ (c i).interior := by
    rw [Demand.mem_verts, Demand.mem_interior_iff_mem_middle, ← List.mem_append]
  have nodupB (i : Fin k) : (B i).Nodup := by
    apply (d i).simple.support_nodup.append ((List.dropLast_sublist _).nodup (c i).simple.support_nodup.tail)
    intro v hv hv'
    exact Finset.disjoint_left.mp (H.fresh i i) ((c i).mem_interior_iff_mem_middle.mpr hv')
      ((d i).mem_verts.mpr hv)
  rw [walk_support_dropLast, List.nodup_flatten]
  change (∀ l ∈ List.ofFn B, l.Nodup) ∧ (List.ofFn B).Pairwise List.Disjoint
  refine ⟨fun l hl => ?_, List.pairwise_ofFn.mpr fun {i j} hij v hv hv' => ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact nodupB i
  · obtain ha | ha := (memB i).mp hv <;> obtain hb | hb := (memB j).mp hv'
    · exact Finset.disjoint_left.mp (H.demands hij.ne) ha hb
    · exact Finset.disjoint_left.mp (H.fresh j i) hb ha
    · exact Finset.disjoint_left.mp (H.fresh i j) ha hb
    · exact Finset.disjoint_left.mp (H.separate hij.ne) ha hb

/-- With vertex freshness, total length two (the same edge traversed twice) is
the only possible obstruction. -/
theorem walk_isCycle_iff (H : StitchData d c) (hk : 0 < k) :
    (H.walk hk).IsCycle ↔ 3 ≤ ∑ i, ((d i).walk.length + (c i).walk.length) := by
  rw [← H.walk_length hk, Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨And.right, fun hl => ⟨Walk.IsPath.mk' ?_, hl⟩⟩
  rw [Walk.support_tail_of_not_nil _ (Walk.not_nil_iff_lt_length.mpr (by omega))]
  exact (H.walk hk).tail_support_perm_dropLast_support.nodup_iff.mpr (H.nodup_walk_support_dropLast hk)

/-- One connector of length at least two already rules out the degenerate two-step tour. -/
theorem walk_isCycle_of_long (H : StitchData d c) (hk : 0 < k) (i : Fin k)
    (hlen : 2 ≤ (c i).walk.length) : (H.walk hk).IsCycle := by
  have h : 3 ≤ (d i).walk.length + (c i).walk.length := by
    have := (d i).length_pos
    omega
  exact (H.walk_isCycle_iff hk).mpr (h.trans (Finset.single_le_sum
    (f := fun j => (d j).walk.length + (c j).walk.length) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)))

/-- In a batch of two or more demands even single-edge connectors are fine. -/
theorem walk_isCycle_of_two_le (H : StitchData d c) (hk : 2 ≤ k) : (H.walk (by omega)).IsCycle := by
  apply (H.walk_isCycle_iff _).mpr
  have htwo : 2 * k ≤ ∑ i, ((d i).walk.length + (c i).walk.length) := calc
    2 * k = ∑ _i : Fin k, (2 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      have := (d i).length_pos
      have := (c i).length_pos
      omega
  omega

/-- Alternative that needs no length bound on *any* individual path. It suffices
that each connector avoids the edges of its own preceding demand. -/
theorem walk_isCycle_of_edge_disjoint (H : StitchData d c) (hk : 0 < k)
    (he : ∀ i, Disjoint (c i).edges (d i).edges) : (H.walk hk).IsCycle := by
  by_cases h : k = 1
  · subst k
    apply (H.walk_isCycle_iff hk).mpr
    rw [Fin.sum_univ_one]
    by_contra! ht
    have hd := (d 0).length_pos
    have hc := (c 0).length_pos
    have hed := (d 0).port_edge_of_length_one (by omega)
    have hec := (c 0).port_edge_of_length_one (by omega)
    have hlast : (c 0).b = (d 0).a := by simpa using H.finish 0
    rw [H.start 0, hlast, Sym2.eq_swap] at hec
    exact Finset.disjoint_left.mp (he 0) hec hed
  · exact H.walk_isCycle_of_two_le (by omega)

theorem cycle_edges [DecidableEq (Sym2 V)] (H : StitchData d c) (hk : 0 < k) (hw : (H.walk hk).IsCycle) :
    (Piece.cycle (H.walk hk) hw).edges =
      Finset.univ.biUnion (fun i => (d i).edges) ∪ Finset.univ.biUnion (fun i => (c i).edges) := by
  ext e
  simp only [Piece.edges_cycle, List.mem_toFinset, walk_edges, List.mem_flatten, List.mem_ofFn,
    Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Demand.mem_edges]
  grind

end StitchData

/-- Assembly usable directly with connectors of arbitrary length at least two.
In particular, no separate test of edge-disjointness is needed. -/
theorem stitch_cycle [DecidableEq (Sym2 V)] {k : ℕ} {d c : Fin k → Demand G} (hk : 0 < k) (H : StitchData d c)
    (hlen : ∀ i, 2 ≤ (c i).walk.length) :
    ∃ w : G.Walk (d ⟨0, hk⟩).a (d ⟨0, hk⟩).a, ∃ hw : w.IsCycle,
      (Piece.cycle w hw).edges =
        Finset.univ.biUnion (fun i => (d i).edges) ∪ Finset.univ.biUnion (fun i => (c i).edges) := by
  have hw := H.walk_isCycle_of_long hk ⟨0, hk⟩ (hlen _)
  exact ⟨H.walk hk, hw, H.cycle_edges hk hw⟩

/-- Length-free assembly from the router's edge avoidance. -/
theorem stitch_cycle_of_edge_disjoint [DecidableEq (Sym2 V)] {k : ℕ} {d c : Fin k → Demand G}
    (hk : 0 < k) (H : StitchData d c) (he : ∀ i, Disjoint (c i).edges (d i).edges) :
    ∃ w : G.Walk (d ⟨0, hk⟩).a (d ⟨0, hk⟩).a, ∃ hw : w.IsCycle,
      (Piece.cycle w hw).edges =
        Finset.univ.biUnion (fun i => (d i).edges) ∪ Finset.univ.biUnion (fun i => (c i).edges) := by
  have hw := H.walk_isCycle_of_edge_disjoint hk he
  exact ⟨H.walk hk, hw, H.cycle_edges hk hw⟩

/-- Read a cyclic list-chain hypothesis (in particular, a `LabelCycle`) at a `Fin` request. -/
theorem rel_finRotate_of_isChain {α : Type*} {b : List α} {r : α → α → Prop}
    (h : (b ++ b.take 1).IsChain r) (i : Fin b.length) :
    r (b.get i) (b.get (finRotate b.length i)) := by
  cases b with
  | nil => exact i.elim0
  | cons a l =>
    have ch : ((a :: l) ++ [a]).IsChain r := h
    change r ((a :: l).get i) ((a :: l).get (finRotate (l.length + 1) i))
    by_cases hi : i = Fin.last l.length
    · subst i
      rw [finRotate_last]
      have := ch.rel_getLast_head_of_append (by simp) (by simp)
      simpa only [List.get_eq_getElem, Fin.val_last, List.getElem_cons_length rfl, Fin.val_zero,
        List.getElem_cons_zero, List.head_cons] using this
    · have hi' : i.val + 1 < (a :: l).length := Nat.succ_lt_succ (Fin.val_lt_last hi)
      have adj := List.isChain_iff_getElem.mp ch.left_of_append i.val hi'
      simpa only [List.get_eq_getElem, coe_finRotate_of_ne_last hi] using adj

/-- Read a batch's pairwise disjointness at arbitrary distinct indices. -/
theorem DisjointBatch.pairwise_get {b : List (Demand G)} (hb : DisjointBatch b) :
    Pairwise (fun i j : Fin b.length => Disjoint (b.get i).verts (b.get j).verts) := by
  intro i j h
  obtain h | h := lt_or_gt_of_ne h
  · exact List.Pairwise.rel_get_of_lt hb h
  · exact (List.Pairwise.rel_get_of_lt hb h).symm

/-- Any end-to-start routing request has distinct endpoints, including at wraparound. -/
theorem DisjointBatch.end_ne_start {b : List (Demand G)} (hb : DisjointBatch b)
    (i j : Fin b.length) : (b.get i).b ≠ (b.get j).a := by
  rcases eq_or_ne i j with rfl | hij
  · exact (b.get i).ne.symm
  · intro he
    have h₁ : (b.get i).b ∈ (b.get i).verts := (b.get i).mem_verts.mpr (b.get i).walk.end_mem_support
    have h₂ : (b.get j).a ∈ (b.get j).verts := (b.get j).mem_verts.mpr (b.get j).walk.start_mem_support
    exact Finset.disjoint_left.mp (hb.pairwise_get hij) h₁ (he ▸ h₂)

theorem demandCover_ofFn [DecidableEq (Sym2 V)] {k : ℕ} (d : Fin k → Demand G) :
    demandCover (List.ofFn d) = Finset.univ.biUnion (fun i => (d i).edges) := by
  ext e
  simp only [mem_demandCover, List.mem_ofFn, Finset.mem_biUnion, Finset.mem_univ, true_and]
  grind

/-- Package a sequential allocator's hypotheses once, for any of the cycle criteria. -/
theorem StitchData.ofList {b : List (Demand G)} (hd : DisjointBatch b)
    (c : Fin b.length → Demand G)
    (hstart : ∀ i, (c i).a = (b.get i).b)
    (hfinish : ∀ i, (c i).b = (b.get (finRotate b.length i)).a)
    (hfresh : ∀ i, ∀ p ∈ b, Disjoint (c i).interior p.verts)
    (hearlier : ∀ ⦃i j⦄, i < j → Disjoint (c j).interior (c i).interior) : StitchData b.get c :=
  ⟨hstart, hfinish, hd.pairwise_get, fun i j => hfresh i _ (List.get_mem b j), fun {_ _} hij =>
    (lt_or_gt_of_ne hij).elim (fun h => (hearlier h).symm) (fun h => hearlier h)⟩

/-- A list batch with indexed connectors, as supplied by a sequential allocator.
For connector separation it suffices to check the *earlier* indices of each new connector. -/
theorem stitch_cycle_list [DecidableEq (Sym2 V)] {b : List (Demand G)} (hb : b ≠ []) (hd : DisjointBatch b)
    (c : Fin b.length → Demand G)
    (hstart : ∀ i, (c i).a = (b.get i).b)
    (hfinish : ∀ i, (c i).b = (b.get (finRotate b.length i)).a)
    (hfresh : ∀ i, ∀ p ∈ b, Disjoint (c i).interior p.verts)
    (hearlier : ∀ ⦃i j⦄, i < j → Disjoint (c j).interior (c i).interior)
    (hlen : ∀ i, 2 ≤ (c i).walk.length) :
    ∃ w : G.Walk (b.head hb).a (b.head hb).a, ∃ hw : w.IsCycle,
      (Piece.cycle w hw).edges = demandCover b ∪ demandCover (List.ofFn c) := by
  have H := StitchData.ofList hd c hstart hfinish hfresh hearlier
  rw [← List.get_mk_zero (List.length_pos_iff.mpr hb)]
  simpa only [← demandCover_ofFn, List.ofFn_get] using stitch_cycle (List.length_pos_iff.mpr hb) H hlen

end EG184
