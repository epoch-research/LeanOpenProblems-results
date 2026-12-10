import Submission.Core

/-!
# Division by circumference

A short window of a path suffices to separate a graph of bounded circumference.
If every such deletion left a component larger than half the graph, we could extend
one path, moving into strictly smaller such components. A return edge from the current
component to an old vertex beyond the window would close a long simple cycle.

The division retains isolated vertices and assigns edges internal to a separator
only once, although it copies the separator vertices to both children.
-/

namespace EG

open SimpleGraph

/-- Circumference at most `t`; this formulation includes forests. -/
def NoLongCycle (E : ES) (t : ℕ) : Prop := ∀ C ⊆ E, Cycle C → C.card ≤ t

/-- The two exclusive sides and the separator. The inequalities need no rounding
convention: each exclusive side has at least a quarter of the original order. -/
structure BalancedSplit (S : VS) (E : ES) (t : ℕ) (A B K : VS) : Prop where
  cover : A ∪ B ∪ K = S
  disjointAB : Disjoint A B
  disjointAK : Disjoint A K
  disjointBK : Disjoint B K
  small : K.card ≤ t
  largeA : S.card ≤ 4 * A.card
  largeB : S.card ≤ 4 * B.card
  noCross : ∀ x ∈ A, ∀ y ∈ B, s(x,y) ∉ E

private abbrev EdgeGraph (E : ES) := fromEdgeSet (E : Set (Sym2 ℕ))

private lemma cycle_length_cap {E : ES} {t : ℕ} (h : NoLongCycle E t)
    {v : ℕ} (p : (EdgeGraph E).Walk v v) (hp : p.IsCycle) : p.length ≤ t := by
  have hsub : p.edges.toFinset ⊆ E := by
    intro e he
    have hmem := p.edges_subset_edgeSet (List.mem_toFinset.mp he)
    rw [show (EdgeGraph E).edgeSet = _ from edgeSet_fromEdgeSet _] at hmem
    exact hmem.1
  have hc : Cycle p.edges.toFinset :=
    ⟨v, p.mapLe le_top, (Walk.isCycle_mapLe le_top).2 hp,
      congrArg List.toFinset (p.edges_mapLe_eq_edges le_top)⟩
  simpa [List.toFinset_card_of_nodup hp.isTrail.edges_nodup] using h _ hsub hc

/- ### Closed blocks and the quarter-size grouping argument -/

private def ClosedOn (G : SimpleGraph ℕ) (R H : VS) : Prop :=
  ∀ ⦃a b⦄, a ∈ H → b ∈ R → G.Adj a b → b ∈ H

private def ReachIn (G : SimpleGraph ℕ) (H : VS) (a b : ℕ) : Prop :=
  ∃ p : G.Walk a b, ∀ v ∈ p.support, v ∈ H

private def Linked (G : SimpleGraph ℕ) (H : VS) : Prop :=
  ∀ a ∈ H, ∀ b ∈ H, ReachIn G H a b

private structure Giant (G : SimpleGraph ℕ) (S R H : VS) : Prop where
  sub : H ⊆ R
  large : S.card < 2 * H.card
  closed : ClosedOn G R H
  linked : Linked G H

private lemma closed_walk {G : SimpleGraph ℕ} {R H : VS} (h : ClosedOn G R H)
    {a b : ℕ} (p : G.Walk a b) (hp : ∀ z ∈ p.support, z ∈ R) (ha : a ∈ H) : b ∈ H := by
  induction p with
  | nil => exact ha
  | cons e q ih =>
    apply ih (fun z hz ↦ hp z (List.mem_cons_of_mem _ hz))
    exact h ha (hp _ (List.mem_cons_of_mem _ q.start_mem_support)) e

/-- Minimize the size of a closed block of size at least a quarter. If it is
larger than half, any nontrivial partition into closed blocks contradicts minimality,
so it is itself a giant component. -/
private lemma quarter_block {G : SimpleGraph ℕ} {S R : VS}
    (hR : S.card ≤ 4 * R.card) (hng : ¬∃ H, Giant G S R H) :
    ∃ A ⊆ R, ClosedOn G R A ∧ S.card ≤ 4 * A.card ∧ 2 * A.card ≤ S.card := by
  classical
  let F := R.powerset.filter fun A ↦ ClosedOn G R A ∧ S.card ≤ 4 * A.card
  have hF (A : VS) : A ∈ F ↔ A ⊆ R ∧ ClosedOn G R A ∧ S.card ≤ 4 * A.card := by
    simp [F]
  obtain ⟨A, ha, hmin⟩ := F.exists_min_image Finset.card
    ⟨R, (hF R).2 ⟨Finset.Subset.rfl, fun {_ _} _ hr _ ↦ hr, hR⟩⟩
  obtain ⟨hAR, hclosed, hsize⟩ := (hF A).1 ha
  refine ⟨A, hAR, hclosed, hsize, ?_⟩
  by_contra! hlarge
  apply hng
  refine ⟨A, hAR, hlarge, hclosed, ?_⟩
  intro a ha b hb
  by_contra hn
  let T := A.filter (ReachIn G A a)
  have hTA : T ⊆ A := Finset.filter_subset _ _
  have haT : a ∈ T := Finset.mem_filter.mpr ⟨ha, .intro .nil (by simpa using ha)⟩
  have hbT : b ∉ T := fun h ↦ hn (Finset.mem_filter.mp h).2
  have hcT : ClosedOn G R T := by
    intro z w hz hw he
    obtain ⟨hzA, p, hp⟩ := Finset.mem_filter.mp hz
    have hwA := hclosed hzA hw he
    refine Finset.mem_filter.mpr ⟨hwA, p.concat he, ?_⟩
    intro v hv
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
    exact hv.elim (hp v) (fun h ↦ h ▸ hwA)
  have hcD : ClosedOn G R (A \ T) := by
    intro z w hz hw he
    obtain ⟨hzA, hzT⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_sdiff.mpr ⟨hclosed hzA hw he, fun hwT ↦ hzT (hcT hwT (hAR hzA) he.symm)⟩
  have hs := Finset.card_sdiff_add_card_eq_card hTA
  have hposT := Finset.card_pos.mpr ⟨_, haT⟩
  have hposD := Finset.card_pos.mpr ⟨b, Finset.mem_sdiff.mpr ⟨hb, hbT⟩⟩
  by_cases hT : S.card ≤ 4 * T.card
  · have := hmin T ((hF _).2 ⟨hTA.trans hAR, hcT, hT⟩)
    omega
  · have := hmin (A \ T) ((hF _).2 ⟨Finset.sdiff_subset.trans hAR, hcD, by omega⟩)
    omega

/- ### Following the large component with a path -/

/-- An edge from the current component back to the path must land in its first `t`
vertices (the path is written from its newest end). Close the path prefix by this
edge and a simple path *inside* the component. -/
private lemma near_attachment {G : SimpleGraph ℕ} {t x root : ℕ} {H : VS}
    (ht : 3 ≤ t) (cap : ∀ {v} (w : G.Walk v v), w.IsCycle → w.length ≤ t)
    (p : G.Walk x root) (hp : p.IsPath) (hx : x ∈ H) (hl : Linked G H)
    (hone : ∀ v ∈ p.support, v ∈ H → v = x)
    {a z : ℕ} (ha : a ∈ H) (hz : z ∈ p.support) (hzo : z ∉ H) (e : G.Adj a z) :
    z ∈ p.support.take t := by
  by_contra hn
  let q := p.takeUntil z hz
  have hq : q.IsPath := hp.takeUntil hz
  have hlen : t ≤ q.length := by
    rw [show q.length = _ from p.length_takeUntil hz]
    exact Nat.le_of_not_gt (fun h ↦ hn ((List.mem_take_iff_idxOf_lt hz).2 h))
  obtain ⟨r, hr⟩ := hl a ha x hx
  let back := Walk.cons e.symm r.bypass
  have hrH : ∀ v ∈ r.bypass.support, v ∈ H :=
    fun v hv ↦ hr v (r.support_bypass_subset_support hv)
  have hb : back.IsPath := (Walk.cons_isPath_iff ..).2 ⟨r.bypass_isPath, fun h ↦ hzo (hrH z h)⟩
  have hnq := hq.support_nodup
  rw [← q.cons_tail_support, List.nodup_cons] at hnq
  have hd : q.support.tail.Disjoint back.support.tail := by
    intro v hv hv'
    have h := hone v (p.support_takeUntil_subset_support hz (List.mem_of_mem_tail hv)) (hrH v hv')
    exact hnq.1 (h ▸ hv)
  have hc := cap (q.append back) (hq.isCycle_append hb hd (Or.inl (by omega)))
  simp only [Walk.length_append, back, Walk.length_cons] at hc
  omega

private lemma follow_giant {G : SimpleGraph ℕ} {S : VS} {t : ℕ}
    (ht : 3 ≤ t) (cap : ∀ {v} (w : G.Walk v v), w.IsCycle → w.length ≤ t)
    (allK : ∀ K ⊆ S, K.card ≤ t → ∃ J, Giant G S (S \ K) J)
    (H : VS) (hHS : H ⊆ S) (hbig : S.card < 2 * H.card) (hl : Linked G H)
    {x root : ℕ} (p : G.Walk x root) (hp : p.IsPath) (hx : x ∈ H)
    (hin : ∀ v ∈ p.support, v ∈ S) (hone : ∀ v ∈ p.support, v ∈ H → v = x)
    (hbd : ∀ a ∈ H, ∀ b ∈ S, G.Adj a b → b ∉ H → b ∈ p.support) : False := by
  let K := (p.support.take t).toFinset
  have hk (v) (h : v ∈ K) : v ∈ p.support := List.mem_of_mem_take (List.mem_toFinset.mp h)
  have hxK : x ∈ K := by
    apply List.mem_toFinset.mpr
    apply (List.mem_take_iff_idxOf_lt p.start_mem_support).2
    rw [← p.cons_tail_support]
    simpa only [List.idxOf_cons_self] using (show 0 < t by omega)
  obtain ⟨J, gj⟩ := allK K (fun v hv ↦ hin v (hk v hv))
    ((List.toFinset_card_le _).trans (List.length_take_le t p.support))
  have hJS := gj.sub.trans Finset.sdiff_subset
  obtain ⟨v, hv⟩ := Finset.inter_nonempty_of_card_lt_card_add_card hHS hJS
    (by have := gj.large; omega)
  obtain ⟨hvH, hvJ⟩ := Finset.mem_inter.mp hv
  -- No edge can leave H in S minus the window. Since J meets H, it lies in H.
  have hcl : ClosedOn G (S \ K) H := by
    intro a b ha hb e
    by_contra ho
    obtain ⟨hbS, hbK⟩ := Finset.mem_sdiff.mp hb
    exact hbK (List.mem_toFinset.mpr (near_attachment ht cap p hp hx hl hone ha
      (hbd a ha b hbS e ho) ho e))
  have hJH : J ⊆ H := by
    intro z hz
    obtain ⟨q, hq⟩ := gj.linked v hvJ z hz
    exact closed_walk hcl q (fun w hw ↦ gj.sub (hq w hw)) hvH
  have hxJ : x ∉ J := fun h ↦ (Finset.mem_sdiff.mp (gj.sub h)).2 hxK
  have haway {z} (hz : z ∈ J) : z ∉ p.support := fun h ↦
    hxJ (hone z h (hJH hz) ▸ hz)
  -- The only possible attachment of J in H is x, and H is connected.
  have hnext : ∃ y ∈ J, G.Adj y x := by
    by_contra! hn
    have hcl' : ClosedOn G H J := by
      intro a b ha hb e
      by_cases hbK : b ∈ K
      · exact False.elim (hn a ha (hone b (hk b hbK) hb ▸ e))
      · exact gj.closed ha (Finset.mem_sdiff.mpr ⟨hHS hb, hbK⟩) e
    obtain ⟨q, hq⟩ := hl v hvH x hx
    exact hxJ (closed_walk hcl' q hq hvJ)
  obtain ⟨y, hy, e⟩ := hnext
  have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hJH).2 ⟨x, hx, hxJ⟩)
  apply follow_giant ht cap allK J hJS gj.large gj.linked (Walk.cons e p)
    ((Walk.cons_isPath_iff ..).2 ⟨hp, haway hy⟩) hy
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | h
    · exact hJS hy
    · exact hin w h
  · intro w hw hwJ
    exact (List.mem_cons.mp hw).resolve_right (haway hwJ)
  · intro a ha b hb e' ho
    apply List.mem_cons_of_mem
    apply hk
    by_contra hn
    exact ho (gj.closed ha (Finset.mem_sdiff.mpr ⟨hb, hn⟩) e')
termination_by H.card

/-- A balanced three-way vertex partition with no edges between the exclusive sides. -/
theorem balanced_split {S : VS} {E : ES} {t : ℕ} (hV : Valid S E)
    (hC : NoLongCycle E t) (ht : 3 ≤ t) (hs : 8 * t ≤ S.card) :
    ∃ A B K, BalancedSplit S E t A B K := by
  classical
  let G := EdgeGraph E
  have hwindow : ∃ K ⊆ S, K.card ≤ t ∧ ¬∃ H, Giant G S (S \ K) H := by
    by_contra! hall
    obtain ⟨H, hg⟩ := hall ∅ (Finset.empty_subset _) (by simp)
    have hHS : H ⊆ S := hg.sub.trans Finset.sdiff_subset
    have hpos : 0 < H.card := by have := hg.large; omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    apply follow_giant ht (fun p ↦ cycle_length_cap hC p) hall H hHS hg.large hg.linked
      (.nil : G.Walk x x) (by simp) hx
    · simpa using hHS hx
    · simp
    · intro a ha b hb e ho
      exact (ho (hg.closed ha (by simpa using hb) e)).elim
  obtain ⟨K, hKS, hK, hng⟩ := hwindow
  have hsum := Finset.card_sdiff_add_card_eq_card hKS
  obtain ⟨A, hAR, hcl, hA, hhalf⟩ := quarter_block (by omega) hng
  let B := (S \ K) \ A
  have hBsum : B.card + A.card = (S \ K).card := Finset.card_sdiff_add_card_eq_card hAR
  have hd : Disjoint (S \ K) K := Finset.disjoint_sdiff.symm
  refine ⟨A, B, K, ?_, Finset.disjoint_sdiff, hd.mono_left hAR,
    hd.mono_left Finset.sdiff_subset, hK, hA, by omega, ?_⟩
  · dsimp [B]; rw [Finset.union_sdiff_of_subset hAR, Finset.sdiff_union_of_subset hKS]
  · intro a ha b hb e
    obtain ⟨hbR, hbA⟩ := Finset.mem_sdiff.mp hb
    exact hbA (hcl ha hbR ((fromEdgeSet_adj _).2 ⟨e, fun he ↦ hV.2 _ e (Sym2.mk_isDiag_iff.2 he)⟩))

lemma NoLongCycle.mono {E F : ES} {t : ℕ} (h : NoLongCycle E t) (hs : F ⊆ E) :
    NoLongCycle F t := fun C hC ↦ h C (hC.trans hs)

lemma BalancedSplit.card_eq {S A B K : VS} {E : ES} {t : ℕ}
    (h : BalancedSplit S E t A B K) : A.card + B.card + K.card = S.card := by
  rw [← h.cover, Finset.card_union_of_disjoint (Finset.disjoint_union_left.2
    ⟨h.disjointAK, h.disjointBK⟩), Finset.card_union_of_disjoint h.disjointAB]

/-- Assign an edge to the first child if both ends lie there; in particular this
assigns all separator-internal edges to that child, not to both. -/
theorem BalancedSplit.split_edges {S A B K : VS} {E : ES} {t : ℕ}
    (h : BalancedSplit S E t A B K) (hV : Valid S E) :
    ∃ F G : ES, Disjoint F G ∧ F ∪ G = E ∧ Valid (A ∪ K) F ∧ Valid (B ∪ K) G := by
  classical
  have ends : ∀ e ∈ E, e.toFinset ⊆ S := Finset.biUnion_subset.mp hV.1
  have either : ∀ e ∈ E, e.toFinset ⊆ A ∪ K ∨ e.toFinset ⊆ B ∪ K := by
    intro e
    induction e using Sym2.inductionOn with | hf x y =>
      intro he
      have hs := ends _ he
      rw [← h.cover] at hs
      simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff,
        Finset.mem_union] at hs ⊢
      have hn : ¬(x ∈ A ∧ y ∈ B) := fun h' ↦ h.noCross x h'.1 y h'.2 he
      have hm : ¬(y ∈ A ∧ x ∈ B) := fun h' ↦ h.noCross y h'.1 x h'.2 (Sym2.eq_swap ▸ he)
      tauto
  let F := E.filter fun e ↦ e.toFinset ⊆ A ∪ K
  have hFE : F ⊆ E := Finset.filter_subset _ _
  refine ⟨F, E \ F, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hFE,
    ⟨Finset.biUnion_subset.mpr (fun _ he ↦ (Finset.mem_filter.mp he).2),
      fun e he ↦ hV.2 e (hFE he)⟩,
    Finset.biUnion_subset.mpr ?_, fun e he ↦ hV.2 e (Finset.mem_sdiff.mp he).1⟩
  intro e he
  obtain ⟨heE, hen⟩ := Finset.mem_sdiff.mp he
  exact (either _ heE).resolve_left (fun hl ↦ hen (Finset.mem_filter.mpr ⟨heE, hl⟩))

/- ### Lists of bags and vertex multiplicities -/

abbrev Bag := VS × ES

/-- Union of the bag vertex sets (including any isolated vertices). -/
def bagVerts (bags : List Bag) : VS := bags.toFinset.biUnion Prod.fst

/-- Union of the bag edge sets. -/
def bagEdges (bags : List Bag) : ES := bags.toFinset.biUnion Prod.snd

/-- Sum of bag orders, counting every copy. -/
def bagOrder (bags : List Bag) : ℕ := (bags.map fun b ↦ b.1.card).sum

/-- Number of positions in the bag list whose vertex set contains `v`. -/
def vertexCopies (bags : List Bag) (v : ℕ) : ℕ := bags.countP fun b ↦ v ∈ b.1

/-- The vertices occurring in at least two bag positions (see `mem_overlapVerts`). -/
def overlapVerts : List Bag → VS
  | [] => ∅
  | b :: bs => (b.1 ∩ bagVerts bs) ∪ overlapVerts bs

lemma mem_bagVerts {bags : List Bag} {v : ℕ} : v ∈ bagVerts bags ↔ ∃ b ∈ bags, v ∈ b.1 := by
  simp [bagVerts]

lemma mem_bagEdges {bags : List Bag} {e : Sym2 ℕ} : e ∈ bagEdges bags ↔ ∃ b ∈ bags, e ∈ b.2 := by
  simp [bagEdges]

@[simp] lemma bagVerts_cons (b : Bag) (bs : List Bag) : bagVerts (b :: bs) = b.1 ∪ bagVerts bs := by
  simp [bagVerts]

@[simp] lemma bagVerts_append (bs cs : List Bag) : bagVerts (bs ++ cs) = bagVerts bs ∪ bagVerts cs := by
  simp [bagVerts, Finset.union_biUnion]

@[simp] lemma bagEdges_append (bs cs : List Bag) : bagEdges (bs ++ cs) = bagEdges bs ∪ bagEdges cs := by
  simp [bagEdges, Finset.union_biUnion]

@[simp] lemma bagOrder_cons (b : Bag) (bs : List Bag) : bagOrder (b :: bs) = b.1.card + bagOrder bs := by
  simp [bagOrder]

@[simp] lemma bagOrder_append (bs cs : List Bag) : bagOrder (bs ++ cs) = bagOrder bs + bagOrder cs := by
  simp [bagOrder]

lemma mem_bagVerts_iff_pos {bags : List Bag} {v : ℕ} : v ∈ bagVerts bags ↔ 0 < vertexCopies bags v := by
  simp [mem_bagVerts, vertexCopies]

lemma mem_overlapVerts {bags : List Bag} {v : ℕ} : v ∈ overlapVerts bags ↔ 2 ≤ vertexCopies bags v := by
  induction bags with
  | nil => simp [overlapVerts, vertexCopies]
  | cons b bs ih =>
    simp only [overlapVerts, Finset.mem_union, Finset.mem_inter, ih, mem_bagVerts_iff_pos]
    by_cases hv : v ∈ b.1 <;>
      simp only [vertexCopies, List.countP_cons, decide_eq_true_eq, hv, if_true, if_false,
        true_and, false_and, false_or, Nat.add_zero]
    omega

/-- Every distinct vertex in the overlap costs at least one extra copy. -/
lemma overlap_card_add_le (bags : List Bag) :
    (overlapVerts bags).card + (bagVerts bags).card ≤ bagOrder bags := by
  induction bags with
  | nil => simp [overlapVerts, bagVerts, bagOrder]
  | cons b bs ih =>
    have := Finset.card_union_le (b.1 ∩ bagVerts bs) (overlapVerts bs)
    have := Finset.card_union_add_card_inter b.1 (bagVerts bs)
    simp only [overlapVerts, bagVerts_cons, bagOrder_cons]; omega

/-- A vertex cover by bags and an edge partition at cutoff `u`. Edge disjointness
is pairwise on the *list*, not merely on the set of distinct values in the list. -/
structure BagDivision (S : VS) (E : ES) (u : ℕ) (bags : List Bag) : Prop where
  vertex_cover : bagVerts bags = S
  edge_cover : bagEdges bags = E
  edge_disjoint : bags.Pairwise fun b c ↦ Disjoint b.2 c.2
  valid : ∀ b ∈ bags, Valid b.1 b.2
  small : ∀ b ∈ bags, b.1.card ≤ u

lemma BagDivision.vertex_subset {S : VS} {E : ES} {u : ℕ} {bags : List Bag}
    (d : BagDivision S E u bags) {b : Bag} (hb : b ∈ bags) : b.1 ⊆ S := by
  rw [← d.vertex_cover]; exact fun _ hv ↦ mem_bagVerts.2 ⟨b, hb, hv⟩

lemma BagDivision.edge_subset {S : VS} {E : ES} {u : ℕ} {bags : List Bag}
    (d : BagDivision S E u bags) {b : Bag} (hb : b ∈ bags) : b.2 ⊆ E := by
  rw [← d.edge_cover]; exact fun _ he ↦ mem_bagEdges.2 ⟨b, hb, he⟩

lemma BagDivision.singleton {S : VS} {E : ES} {u : ℕ} (hV : Valid S E) (hs : S.card ≤ u) :
    BagDivision S E u [(S, E)] := by
  exact ⟨by simp [bagVerts], by simp [bagEdges], by simp, by simpa using hV, by simpa using hs⟩

lemma BagDivision.append {S T : VS} {E F : ES} {u : ℕ} {bs cs : List Bag}
    (db : BagDivision S E u bs) (dc : BagDivision T F u cs) (hd : Disjoint E F) :
    BagDivision (S ∪ T) (E ∪ F) u (bs ++ cs) := by
  refine ⟨by rw [bagVerts_append, db.vertex_cover, dc.vertex_cover],
    by rw [bagEdges_append, db.edge_cover, dc.edge_cover],
    List.pairwise_append.mpr ⟨db.edge_disjoint, dc.edge_disjoint, ?_⟩, ?_, ?_⟩
  · intro b hb c hc; exact hd.mono (db.edge_subset hb) (dc.edge_subset hc)
  · intro b hb; exact (List.mem_append.mp hb).elim (db.valid b) (dc.valid b)
  · intro b hb; exact (List.mem_append.mp hb).elim (db.small b) (dc.small b)

/-- Off the overlap, there is exactly one bag containing the vertex and it contains
all incident original edges. This also locates isolated vertices. -/
theorem BagDivision.whole_star {S : VS} {E : ES} {u : ℕ} {bags : List Bag}
    (d : BagDivision S E u bags) {v : ℕ} (hv : v ∈ S) (ho : v ∉ overlapVerts bags) :
    ∃ b ∈ bags, v ∈ b.1 ∧ (∀ c ∈ bags, v ∈ c.1 → c = b) ∧
      ∀ e ∈ E, v ∈ e → e ∈ b.2 := by
  have hpos := mem_bagVerts_iff_pos.mp (d.vertex_cover ▸ hv)
  have hsmall : ¬2 ≤ vertexCopies bags v := fun h ↦ ho (mem_overlapVerts.mpr h)
  have hone : vertexCopies bags v = 1 := by omega
  rw [vertexCopies, List.countP_eq_length_filter, List.length_eq_one_iff] at hone
  obtain ⟨b, hb⟩ := hone
  have hu (c : Bag) : (c ∈ bags ∧ v ∈ c.1) ↔ c = b := by
    simpa only [List.mem_filter, decide_eq_true_eq, List.mem_singleton] using
      (show c ∈ bags.filter (fun z ↦ decide (v ∈ z.1)) ↔ c ∈ [b] by rw [hb])
  obtain ⟨hbm, hbv⟩ := (hu b).2 rfl
  refine ⟨b, hbm, hbv, fun c hc hvc ↦ (hu c).1 ⟨hc, hvc⟩, ?_⟩
  intro e he hve
  obtain ⟨c, hc, hec⟩ := mem_bagEdges.mp (d.edge_cover ▸ he)
  have hvc := (d.valid c hc).1 (Finset.mem_biUnion.mpr ⟨e, hec, Sym2.mem_toFinset.mpr hve⟩)
  exact (hu c).1 ⟨hc, hvc⟩ ▸ hec

/- ### Recursive division and its accounting -/

/-- In a division starting above the lower leaf threshold, keep two independent
accounts: one separator charge per internal node, and at least `u/4` per leaf. -/
private lemma divide_aux {t u : ℕ} (ht : 3 ≤ t) (hu : 8 * t ≤ u) (S : VS) (E : ES)
    (hV : Valid S E) (hC : NoLongCycle E t) (hlo : u ≤ 4 * S.card) :
    ∃ bs, BagDivision S E u bs ∧ bagOrder bs + t ≤ S.card + bs.length * t ∧
      bs.length * u ≤ 4 * bagOrder bs := by
  by_cases hs : S.card ≤ u
  · exact ⟨[(S, E)], .singleton hV hs, by simp [bagOrder], by simpa [bagOrder] using hlo⟩
  obtain ⟨A, B, K, h⟩ := balanced_split hV hC ht (by omega)
  obtain ⟨F, G, hd, he, hF, hG⟩ := h.split_edges hV
  have hc := h.card_eq
  have ha := h.largeA
  have hb := h.largeB
  have hk := h.small
  have hcA := Finset.card_union_of_disjoint h.disjointAK
  have hcB := Finset.card_union_of_disjoint h.disjointBK
  have ltA : (A ∪ K).card < S.card := by omega
  have ltB : (B ∪ K).card < S.card := by omega
  obtain ⟨bs, db, cb, lb⟩ := divide_aux ht hu (A ∪ K) F hF
    (hC.mono (he ▸ Finset.subset_union_left)) (by omega)
  obtain ⟨cs, dc, cc, lc⟩ := divide_aux ht hu (B ∪ K) G hG
    (hC.mono (he ▸ Finset.subset_union_right)) (by omega)
  have cover : (A ∪ K) ∪ (B ∪ K) = S := by
    rw [← h.cover]; ext; simp only [Finset.mem_union]; tauto
  refine ⟨bs ++ cs, cover ▸ he ▸ db.append dc hd, ?_, ?_⟩ <;>
    simp only [bagOrder_append, List.length_append, Nat.add_mul] <;> omega
termination_by S.card

/-- Division at cutoff `u`, with an exact count `extra` of all excess vertex copies.
In particular the conclusion holds for every `u ≥ 10*t`; `8*t` already suffices. -/
theorem bag_division {S : VS} {E : ES} {t u : ℕ} (hV : Valid S E)
    (hC : NoLongCycle E t) (ht : 3 ≤ t) (hu : 8 * t ≤ u) :
    ∃ (bags : List (VS × ES)) (extra : ℕ), BagDivision S E u bags ∧
      bagOrder bags = S.card + extra ∧ (overlapVerts bags).card ≤ extra ∧
      extra * u ≤ 8 * S.card * t := by
  by_cases hs : S.card ≤ u
  · exact ⟨[(S, E)], 0, .singleton hV hs, by simp [bagOrder],
      by simp [overlapVerts, bagVerts], by simp⟩
  obtain ⟨bs, db, charge, leaf⟩ := divide_aux ht hu S E hV hC (by omega)
  have hcost := overlap_card_add_le bs
  rw [db.vertex_cover] at hcost
  have hcount : bs.length * u ≤ 8 * S.card := by
    have hm := Nat.mul_le_mul_left bs.length hu
    rw [show bs.length * (8 * t) = 8 * (bs.length * t) by ac_rfl] at hm
    omega
  refine ⟨bs, bagOrder bs - S.card, db, by omega, by omega, ?_⟩
  calc
    (bagOrder bs - S.card) * u ≤ (bs.length * t) * u := Nat.mul_le_mul_right u (by omega)
    _ = (bs.length * u) * t := by ac_rfl
    _ ≤ 8 * S.card * t := Nat.mul_le_mul_right t hcount

end EG
