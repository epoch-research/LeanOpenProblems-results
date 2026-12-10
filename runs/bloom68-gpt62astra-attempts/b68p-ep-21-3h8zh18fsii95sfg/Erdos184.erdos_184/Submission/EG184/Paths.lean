import FormalConjecturesUtil

/-!
# Edge partition into simple paths with bounded endpoint loads

`exists_subgraph_partition` partitions the edges into at most `Fintype.card V` nontrivial
simple paths, with endpoint multiplicity at most three. `exists_path_partition` gives the
oriented walks themselves, with at most one start and two finishes at each vertex.

Paths are oriented solely for bookkeeping. A one-sided rotation (`absorb_edge`) incorporates
a missing edge by moving a start and leaving all finishes unchanged. Removing a longest
trail isolates its endpoints. To reinsert it, carry a missing start along its edges
(`absorb_walk`), restoring a trivial path at the final vertex. No path decomposition theorem,
Euler tour existence theorem, or connectedness assumption is needed.
-/

namespace Research184.PathPartition

open SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

/-- A simple path with both endpoints packaged. Intermediate families may contain the
length-zero path; the final partition explicitly excludes it. -/
structure Piece (G : SimpleGraph V) where
  start : V
  finish : V
  walk : G.Walk start finish
  simple : walk.IsPath

/-- Edges with multiplicity. For a simple path this multiset is duplicate-free. -/
def Piece.edges (P : Piece G) : Multiset (Sym2 V) := P.walk.edges

/-- The multiset union records edge coverage **and** disjointness in one equality. -/
def used (D : Multiset (Piece G)) : Multiset (Sym2 V) := D.bind Piece.edges

/-- Start vertices, counted with multiplicity. -/
abbrev starts (D : Multiset (Piece G)) : Multiset V := D.map Piece.start

/-- Finish vertices, counted with multiplicity. -/
abbrev finishes (D : Multiset (Piece G)) : Multiset V := D.map Piece.finish

@[simp] theorem used_cons (P : Piece G) (D : Multiset (Piece G)) :
    used (P ::ₘ D) = P.edges + used D := Multiset.cons_bind ..

/-- If a path starts at `v` and encounters `u`, write it as `A w-u B`, where
`A` starts at `v` and ends at `w`. Replace it by `reverse(A) v-u B`.
This frees `uw`, keeps the finish, and merely permutes the vertices. -/
private theorem rotate_start {u v t : V} (h : G.Adj u v) (p : G.Walk v t)
    (hp : p.IsPath) (hm : u ∈ p.support) :
    ∃ (w : V) (_ : G.Adj u w) (q : G.Walk w t), q.IsPath ∧ s(u,w) ∈ p.edges ∧
      (q.edges : Multiset _) + {s(u,w)} = (p.edges : Multiset _) + {s(u,v)} := by
  classical
  obtain ⟨l, r, _, _, rfl⟩ := hp.mem_support_iff_exists_append.mp hm
  have hl : ¬ l.Nil := Walk.not_nil_of_ne h.ne.symm
  let a := l.adj_penultimate hl
  let k := l.dropLast
  have he : k.concat a = l := l.concat_dropLast a
  have he' : k.append (.cons a r) = l.append r := by rw [← Walk.concat_append, he]
  let q := k.reverse.append (.cons h.symm r)
  refine ⟨l.penultimate, a.symm, q, ?_, ?_, ?_⟩
  · have hs := hp.support_nodup
    rw [← he', Walk.support_append] at hs
    change (k.support ++ r.support).Nodup at hs
    apply Walk.IsPath.mk'
    change (k.reverse.append (.cons h.symm r)).support.Nodup
    rw [Walk.support_append, Walk.support_reverse]
    change (k.support.reverse ++ r.support).Nodup
    simpa [List.nodup_append'] using hs
  · rw [← he', Walk.edges_append]
    simp [(Sym2.eq_swap (a := u) (b := l.penultimate))]
  · rw [← he']
    simp only [q, Walk.edges_append, Walk.edges_reverse, Walk.edges_cons, ← Multiset.coe_add,
      Multiset.coe_reverse, ← Multiset.cons_coe, ← Multiset.singleton_add, (Sym2.eq_swap (a := v) (b := u)),
      (Sym2.eq_swap (a := l.penultimate) (b := u))]
    ac_rfl

/-- Absorb the missing edge `uv` by moving one start from `v` to `u`.
The only starts required are at `v` and at the currently used neighbors of `u`.
The paths may be trivial. No finish moves. -/
theorem absorb_edge (D : Multiset (Piece G)) {u v : V} (h : G.Adj u v)
    (hd : (used D).Nodup) (hf : s(u,v) ∉ used D)
    (hs : ∀ x, x = v ∨ s(u,x) ∈ used D → x ∈ starts D) :
    ∃ D' : Multiset (Piece G), used D' = {s(u,v)} + used D ∧
      starts D' + {v} = starts D + {u} ∧ finishes D' = finishes D := by
  classical
  obtain ⟨P, hP, eP⟩ := Multiset.mem_map.mp (hs v (.inl rfl))
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hP
  obtain ⟨v, t, p, hp⟩ := P
  subst_vars
  simp only [used_cons, Multiset.mem_add, not_or, Multiset.nodup_add] at hd hf hs
  by_cases hu : u ∈ p.support
  · obtain ⟨w, huw, q, hq, hw, he⟩ := rotate_start h p hp hu
    have hw' : s(u,w) ∈ (p.edges : Multiset _) := hw
    have hwv : w ≠ v := fun e ↦ hf.1 (e ▸ hw')
    have hwR : s(u,w) ∉ used R := fun heR ↦ Multiset.disjoint_left.mp hd.2.2 hw' heR
    have hcov (x : V) (hx : x = w ∨ s(u,x) ∈ used R) : x ∈ starts R := by
      have hxv : x ≠ v := by rcases hx with rfl | hx; exact hwv; exact fun e ↦ hf.2 (e ▸ hx)
      have hx' := hs x (.inr (hx.elim (fun e ↦ .inl (e ▸ hw')) Or.inr))
      simpa [starts, hxv] using hx'
    obtain ⟨R', hE, hS, hT⟩ := absorb_edge R huw hd.2.1 hwR hcov
    refine ⟨⟨w, t, q, hq⟩ ::ₘ R', ?_, ?_, ?_⟩
    · simp only [used_cons, hE, Piece.edges]
      rw [← add_assoc, he]; ac_rfl
    · simp only [starts, Multiset.map_cons] at hS ⊢
      simp only [← Multiset.singleton_add]
      rw [add_comm ({w} : Multiset V) (R'.map Piece.start), hS]; ac_rfl
    · simpa only [finishes, Multiset.map_cons] using congrArg (Multiset.cons t) hT
  · refine ⟨⟨u, t, .cons h p, hp.cons hu⟩ ::ₘ R, ?_, ?_, ?_⟩
    · simp only [used_cons, Piece.edges, Walk.edges_cons, ← Multiset.cons_coe]
      rw [← Multiset.singleton_add, add_assoc]
    · simp only [starts, Multiset.map_cons]
      simp only [← Multiset.singleton_add]; ac_rfl
    · simp only [finishes, Multiset.map_cons]
termination_by D.card
decreasing_by
  obtain ⟨P, e⟩ : ∃ P, D = P ::ₘ R := ⟨_, by assumption⟩
  simp [e]

theorem mem_used_edgeSet {D : Multiset (Piece G)} {e : Sym2 V} (he : e ∈ used D) :
    e ∈ G.edgeSet := by
  obtain ⟨P, _, h⟩ := Multiset.mem_bind.mp he
  exact P.walk.edges_subset_edgeSet h

/-- Carry a single missing start along an edge-disjoint trail. In `B` every vertex
has a start; the actual family is missing one start at `a`. Absorbing the first edge
moves the missing start to the next vertex. Its used neighbors are not missing any. -/
theorem absorb_walk {a b : V} (p : G.Walk a b) (D : Multiset (Piece G))
    (B : Multiset V) (hB : ∀ x, x ∈ B) (hs : starts D + {a} = B)
    (hn : ((p.edges : Multiset _) + used D).Nodup) :
    ∃ D' : Multiset (Piece G), used D' = (p.edges : Multiset _) + used D ∧
      starts D' + {b} = B ∧ finishes D' = finishes D := by
  classical
  induction p generalizing D with
  | nil => exact ⟨D, by simp, hs, rfl⟩
  | @cons a v b hav p ih =>
    simp only [Walk.edges_cons, ← Multiset.cons_coe, Multiset.cons_add, Multiset.nodup_cons,
      Multiset.mem_add, not_or] at hn
    have hcov (x : V) (hx : x = v ∨ s(a,x) ∈ used D) : x ∈ starts D := by
      have hxa : x ≠ a := by
        rcases hx with rfl | hx
        · exact hav.ne.symm
        · exact (show G.Adj a x from mem_used_edgeSet hx).ne.symm
      have := hB x
      rwa [← hs, Multiset.mem_add, Multiset.mem_singleton, or_iff_left hxa] at this
    obtain ⟨D₁, hE, hS, hT⟩ := absorb_edge D hav (Multiset.nodup_add.mp hn.2).2.1 hn.1.2 hcov
    have hn₁ : ((p.edges : Multiset _) + used D₁).Nodup := by
      rw [hE, Multiset.singleton_add, Multiset.add_cons, Multiset.nodup_cons]
      exact ⟨by simpa only [Multiset.mem_add, not_or] using hn.1, hn.2⟩
    obtain ⟨D₂, he, hs₂, ht⟩ := ih D₁ (hS.trans hs) hn₁
    refine ⟨D₂, ?_, hs₂, ht.trans hT⟩
    rw [he, hE, Walk.edges_cons, ← Multiset.cons_coe, ← Multiset.singleton_add]; ac_rfl

/-- Padding at an isolated vertex. -/
def trivial (G : SimpleGraph V) (v : V) : Piece G := ⟨v, v, .nil, .nil⟩

@[simp] theorem trivial_edges (x : V) : (trivial G x).edges = 0 := rfl

private theorem isolated_piece {D : Multiset (Piece G)} {x : V}
    (hx : ∀ y, s(x,y) ∉ used D) {P : Piece G} (hP : P ∈ D) (h : P.start = x ∨ P.finish = x) :
    P = trivial G x := by
  by_cases hn : P.walk.Nil
  · obtain ⟨a, b, p, hp⟩ := P
    have hnil : p.Nil := hn
    obtain rfl := hnil.eq
    obtain rfl := hnil.eq_nil
    rcases h with h | h <;> exact congrArg (trivial G) h
  · exfalso
    rcases h with rfl | rfl
    · exact hx _ <| Multiset.mem_bind.mpr ⟨P, hP, P.walk.mk_start_snd_mem_edges hn⟩
    · apply hx P.walk.penultimate
      apply Multiset.mem_bind.mpr
      refine ⟨P, hP, ?_⟩
      rw [Sym2.eq_swap]
      exact P.walk.mk_penultimate_end_mem_edges hn

private theorem isolated_counts {D : Multiset (Piece G)} {x : V}
    (hx : ∀ y, s(x,y) ∉ used D) : (finishes D).count x = (starts D).count x := by
  classical
  simp only [finishes, starts, Multiset.count_map]
  congr 1
  apply Multiset.filter_congr
  intro P hP
  constructor <;> intro h
  · rw [isolated_piece hx hP (.inr h.symm)]; rfl
  · rw [isolated_piece hx hP (.inl h.symm)]; rfl

variable [Fintype V]

/-- If both endpoints of an unused trail are isolated in `D`, absorb the trail while
retaining one start per vertex and at most two finishes per vertex. To start, remove
the trivial path at `a`; to finish, restore a trivial path at `b`. -/
theorem absorb_isolated_trail {a b : V} (p : G.Walk a b) (D : Multiset (Piece G))
    (hs : starts D = Finset.univ.val) (ht : ∀ x, (finishes D).count x ≤ 2)
    (ha : ∀ y, s(a,y) ∉ used D) (hb : ∀ y, s(b,y) ∉ used D)
    (hn : ((p.edges : Multiset _) + used D).Nodup) :
    ∃ D' : Multiset (Piece G), used D' = (p.edges : Multiset _) + used D ∧
      starts D' = Finset.univ.val ∧ ∀ x, (finishes D').count x ≤ 2 := by
  classical
  have hfb : (finishes D).count b = 1 := by rw [isolated_counts hb, hs]; simp
  obtain ⟨P, hP, eP⟩ := Multiset.mem_map.mp (show a ∈ starts D by rw [hs]; simp)
  obtain rfl := isolated_piece ha hP (.inl eP)
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hP
  have hR : starts R + {a} = Finset.univ.val := by
    simp only [starts, Multiset.map_cons] at hs
    rw [← Multiset.singleton_add, add_comm] at hs
    exact hs
  have hnR : ((p.edges : Multiset _) + used R).Nodup := by simpa using hn
  obtain ⟨R', he, hs', ht'⟩ := absorb_walk p R _ (fun x ↦ Finset.mem_univ x) hR hnR
  refine ⟨trivial G b ::ₘ R', by simpa using he, ?_, ?_⟩
  · simp only [starts, Multiset.map_cons]
    rw [← Multiset.singleton_add, add_comm]
    exact hs'
  · intro x
    change ((trivial G b ::ₘ R').map Piece.finish).count x ≤ 2
    rw [Multiset.map_cons, Multiset.count_cons]
    change (finishes R').count x + (if x = b then 1 else 0) ≤ 2
    rw [ht']
    have hle (y : V) : (finishes R).count y ≤ (finishes (trivial G a ::ₘ R)).count y := by
      simp [finishes, Multiset.count_cons]
    by_cases h : x = b
    · subst x
      have := (hle b).trans_eq hfb
      simp; omega
    · simpa [h] using (hle x).trans (ht x)

omit [Fintype V] in
private theorem edgeFinset_irrel (H : SimpleGraph V) (i j : Fintype H.edgeSet) :
    @edgeFinset V H i = @edgeFinset V H j := by rw [Subsingleton.elim i j]

/-- Padded, oriented partition: every vertex is the start of exactly one path,
and the finish of at most two. The paths live in the fixed ambient graph `G`.
The induction removes a longest trail, *not* a longest simple path. -/
theorem padded_subgraph (H : SimpleGraph V) (hHG : H ≤ G) :
    ∃ D : Multiset (Piece G), used D = H.edgeFinset.val ∧ starts D = Finset.univ.val ∧
      ∀ x, (finishes D).count x ≤ 2 := by
  classical
  induction hn : H.edgeFinset.card using Nat.strong_induction_on generalizing H with
  | h n ih =>
    by_cases hz : H = ⊥
    · subst H
      refine ⟨Finset.univ.val.map (trivial G), ?_, ?_, ?_⟩
      · simp only [used, Multiset.bind_map, trivial_edges, Multiset.bind_zero]
        exact (congrArg Finset.val ((edgeFinset_irrel (⊥ : SimpleGraph V) _ _).trans
          edgeFinset_bot)).symm
      · simp [starts, Multiset.map_map, Function.comp_def, trivial]
      · simp [finishes, Multiset.map_map, Function.comp_def, trivial]
    obtain ⟨c, d, hcd⟩ := ne_bot_iff_exists_adj.mp hz
    have : Nonempty V := ⟨c⟩
    obtain ⟨a, b, p, hp, hmax⟩ := Walk.exists_isTrail_forall_isTrail_length_le_length H
    have hlen := hmax c d hcd.toWalk hcd.isPath_toWalk.isTrail
    rw [Adj.length_toWalk] at hlen
    have hnonnil : ¬p.Nil := Walk.not_nil_iff_lt_length.mpr hlen
    let T := hp.edgesFinset
    let R := H.deleteEdges T
    have hsub : T ⊆ H.edgeFinset := fun e he ↦ mem_edgeFinset.mpr (p.edges_subset_edgeSet he)
    have hT : T.Nonempty := ⟨s(a,p.snd), p.mk_start_snd_mem_edges hnonnil⟩
    have hlt : R.edgeFinset.card < n := by
      rw [← hn, show R.edgeFinset = H.edgeFinset \ T from edgeFinset_deleteEdges ..]
      exact Finset.card_lt_card (Finset.sdiff_ssubset hsub hT)
    obtain ⟨D, hD, hs, ht⟩ := ih _ hlt R ((H.deleteEdges_le _).trans hHG)
      (by simp only [edgeFinset_card, Set.fintypeCard_eq_ncard])
    replace hD : used D = R.edgeFinset.val :=
      hD.trans (congrArg Finset.val (edgeFinset_irrel R _ _))
    have heq : ((p.mapLe hHG).edges : Multiset _) + R.edgeFinset.val = H.edgeFinset.val := by
      rw [Walk.edges_mapLe_eq_edges]
      change T.val + R.edgeFinset.val = H.edgeFinset.val
      rw [show R.edgeFinset = H.edgeFinset \ T from edgeFinset_deleteEdges ..,
        Finset.sdiff_val, add_comm, Multiset.sub_add_cancel (Finset.val_le_iff.mpr hsub)]
    have left_iso (y : V) (hy : s(a,y) ∈ used D) : False := by
      rw [hD] at hy
      have hy' := deleteEdges_adj.mp (show R.Adj a y from mem_edgeFinset.mp hy)
      have hfree : s(y,a) ∉ p.edges := by rw [Sym2.eq_swap]; exact hy'.2
      have hlong := hmax _ _ _ (hp.cons hy'.1.symm hfree)
      simp at hlong
    have right_iso (y : V) (hy : s(b,y) ∈ used D) : False := by
      rw [hD] at hy
      have hy' := deleteEdges_adj.mp (show R.Adj b y from mem_edgeFinset.mp hy)
      have hfree : s(y,b) ∉ p.reverse.edges := by
        rw [Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap]; exact hy'.2
      have hlong := hmax _ _ _ ((hp.reverse p).cons hy'.1.symm hfree)
      simp at hlong
    rw [← hD] at heq
    obtain ⟨D', hE, hS, hF⟩ := absorb_isolated_trail (p.mapLe hHG) D hs ht left_iso right_iso
      (heq.symm ▸ H.edgeFinset.nodup)
    exact ⟨D', hE.trans heq, hS, hF⟩

omit [Fintype V] in
private theorem used_filter_nontrivial (D : Multiset (Piece G)) :
    used (D.filter fun P ↦ P.start ≠ P.finish) = used D := by
  classical
  induction D using Multiset.induction_on with
  | empty => rfl
  | cons P R ih =>
    by_cases h : P.start = P.finish
    · have he : P.edges = 0 := by
        rw [Piece.edges, Walk.edges_eq_nil.mpr (P.simple.nil_iff_eq.mpr h)]; rfl
      simp [h, he, ih]
    · simp [h, ih]

/-- **Bounded-endpoint path partition**, in walk form. The multiset of all edges
is exactly `G.edgeFinset.val` (multiplicity one). There are at most `|V|` nonempty
simple paths; each vertex is a start at most once and a finish at most twice. -/
theorem exists_path_partition (G : SimpleGraph V) :
    ∃ D : Multiset (Piece G), (∀ P ∈ D, P.start ≠ P.finish) ∧ used D = G.edgeFinset.val ∧
      D.card ≤ Fintype.card V ∧
      ∀ v, (starts D).count v ≤ 1 ∧ (finishes D).count v ≤ 2 := by
  classical
  obtain ⟨A, he, hs, ht⟩ := padded_subgraph G (le_refl G)
  let D := A.filter (fun P ↦ P.start ≠ P.finish)
  have hDA : D ≤ A := Multiset.filter_le ..
  refine ⟨D, fun _ h ↦ (Multiset.mem_filter.mp h).2,
    (used_filter_nontrivial A).trans he, ?_, fun v ↦ ⟨?_, ?_⟩⟩
  · have hcard := congrArg Multiset.card hs
    exact (Multiset.card_le_card hDA).trans_eq
      (by simpa only [starts, Multiset.card_map, Finset.card_val, Finset.card_univ] using hcard)
  · have hle := Multiset.count_le_of_le v (Multiset.map_le_map (f := Piece.start) hDA)
    change (starts D).count v ≤ (starts A).count v at hle
    simpa [hs] using hle
  · exact (Multiset.count_le_of_le v (Multiset.map_le_map hDA)).trans (ht v)

/-- The degree-one vertices of a nontrivial simple path subgraph are precisely
its two endpoints. The degree here is taken in the *piece*, not the ambient graph. -/
theorem degree_one_iff_endpoint (P : Piece G) (hne : P.start ≠ P.finish) (x : V) :
    P.walk.toSubgraph.degree x = 1 ↔ x = P.start ∨ x = P.finish := by
  classical
  have hn := Walk.not_nil_of_ne (p := P.walk) hne
  by_cases ha : x = P.start
  · subst x
    simp [Subgraph.degree, P.simple.neighborSet_toSubgraph_startpoint hn]
  by_cases hb : x = P.finish
  · subst x
    simp [Subgraph.degree, P.simple.neighborSet_toSubgraph_endpoint hn]
  simp only [ha, hb, or_self, iff_false]
  by_cases hm : x ∈ P.walk.support
  · obtain ⟨i, hi, hle⟩ := Walk.mem_support_iff_exists_getVert.mp hm
    have h0 : i ≠ 0 := by rintro rfl; exact ha (by simpa using hi.symm)
    have he : i < P.walk.length := lt_of_le_of_ne hle (by rintro rfl; exact hb (by simpa using hi.symm))
    rw [Subgraph.degree, Set.fintypeCard_eq_ncard, ← hi,
      P.simple.ncard_neighborSet_toSubgraph_internal_eq_two h0 he]
    decide
  · rw [Subgraph.degree_of_notMem_verts (fun hv ↦ hm (P.walk.mem_verts_toSubgraph.mp hv))]; decide

omit [Fintype V] in
private theorem disjoint_used_pieces {D : Multiset (Piece G)} (hD : (used D).Nodup)
    {P Q : Piece G} (hP : P ∈ D) (hQ : Q ∈ D) (hne : P ≠ Q) : Disjoint P.edges Q.edges := by
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hP
  have hQR : Q ∈ R := (Multiset.mem_cons.mp hQ).resolve_left hne.symm
  rw [used_cons] at hD
  exact (Multiset.disjoint_of_nodup_add hD).mono_right (Multiset.le_bind R hQR)

private theorem card_image_bag_le {α β : Type*} [DecidableEq β] (D : Multiset α) (f : α → β) :
    (D.map f).toFinset.card ≤ D.card := by
  rw [Multiset.card_toFinset]
  exact (Multiset.card_le_card (Multiset.dedup_le _)).trans_eq (Multiset.card_map ..)

/-- **Bounded-endpoint path partition**, in the standard subgraph API. Every piece
is the subgraph of a nontrivial simple walk-path, the edges partition the whole graph,
there are at most `|V|` pieces, and every vertex is a path endpoint at most three times. -/
theorem exists_subgraph_partition (G : SimpleGraph V) :
    ∃ F : Finset G.Subgraph, IsDecomposition G F ∧
      (∀ H ∈ F, ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ a ≠ b ∧ p.toSubgraph = H) ∧
      F.card ≤ Fintype.card V ∧ ∀ x, (F.filter fun H ↦ H.degree x = 1).card ≤ 3 := by
  classical
  obtain ⟨D, hne, he, hc, hload⟩ := exists_path_partition G
  let K (P : Piece G) := P.walk.toSubgraph
  let F := (D.map K).toFinset
  have hF {H : G.Subgraph} : H ∈ F ↔ ∃ P ∈ D, K P = H := by
    simp only [F, Multiset.mem_toFinset, Multiset.mem_map]
  refine ⟨F, ⟨?_, ?_⟩, ?_, (card_image_bag_le D K).trans hc, ?_⟩
  · intro H hH J hJ hj
    obtain ⟨P, hP, rfl⟩ := hF.mp hH
    obtain ⟨Q, hQ, rfl⟩ := hF.mp hJ
    have hd := disjoint_used_pieces (he.symm ▸ G.edgeFinset.nodup) hP hQ (fun e ↦ hj (congrArg K e))
    apply Set.disjoint_left.mpr
    intro e h₁ h₂
    exact Multiset.disjoint_left.mp hd (P.walk.mem_edges_toSubgraph.mp h₁) (Q.walk.mem_edges_toSubgraph.mp h₂)
  · ext e
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨H, _, h⟩; exact H.edgeSet_subset h
    · intro h
      have h' : e ∈ used D := he ▸ mem_edgeFinset.mpr h
      obtain ⟨P, hP, hm⟩ := Multiset.mem_bind.mp h'
      exact ⟨K P, hF.mpr ⟨P, hP, rfl⟩, P.walk.mem_edges_toSubgraph.mpr hm⟩
  · intro H hH
    obtain ⟨P, hp, rfl⟩ := hF.mp hH
    exact ⟨_, _, P.walk, P.simple, hne P hp, rfl⟩
  · intro x
    let A := D.filter (fun P ↦ x = P.start)
    let B := D.filter (fun P ↦ x = P.finish)
    have hsub : (F.filter fun H ↦ H.degree x = 1) ⊆ (A.map K).toFinset ∪ (B.map K).toFinset := by
      intro H hH
      obtain ⟨hf, hd⟩ := Finset.mem_filter.mp hH
      obtain ⟨P, hP, rfl⟩ := hF.mp hf
      rcases (degree_one_iff_endpoint P (hne P hP) x).mp hd with ha | hb
      · exact Finset.mem_union_left _ <| Multiset.mem_toFinset.mpr <|
          Multiset.mem_map.mpr ⟨P, Multiset.mem_filter.mpr ⟨hP, ha⟩, rfl⟩
      · exact Finset.mem_union_right _ <| Multiset.mem_toFinset.mpr <|
          Multiset.mem_map.mpr ⟨P, Multiset.mem_filter.mpr ⟨hP, hb⟩, rfl⟩
    have ha : A.card = (starts D).count x := (Multiset.count_map Piece.start D x).symm
    have hb : B.card = (finishes D).count x := (Multiset.count_map Piece.finish D x).symm
    have hcard := (Finset.card_le_card hsub).trans <| (Finset.card_union_le _ _).trans <|
      Nat.add_le_add (card_image_bag_le A K) (card_image_bag_le B K)
    rw [ha, hb] at hcard
    exact hcard.trans (Nat.add_le_add (hload x).1 (hload x).2)

end Research184.PathPartition
