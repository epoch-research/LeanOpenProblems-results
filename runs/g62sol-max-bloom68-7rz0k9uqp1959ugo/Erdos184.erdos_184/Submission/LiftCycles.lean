import Submission.LiftContraction

/-!
# Opening and closing a cycle through the contraction center

Cut a centered cycle at its two edges incident to the center. Their two original
representatives give the ends of an open walk, with all intervening vertices outside the
contracted set. A simple path inside the set closes this walk, including when that path is nil.
-/

namespace Erdos184.Lift

open SimpleGraph

universe u
variable {V : Type u} {F D H : SimpleGraph V} {A : Finset V} {w : V}

/-- The piece is a simple cycle through `w`. A singleton needs no connector. -/
def NeedsRoute (w : V) (D : SimpleGraph V) : Prop :=
  ∃ p : D.Walk w w, p.IsCycle ∧ p.edgeSet = D.edgeSet

/-- Any chosen cycle witness for a piece gives the request predicate at its vertices. -/
theorem needsRoute_of_cycle_through {v : V} {p : D.Walk v v}
    (hp : p.IsCycle) (he : p.edgeSet = D.edgeSet) (hw : w ∈ p.support) : NeedsRoute w D := by
  classical
  refine ⟨p.rotate w hw, hp.rotate hw, ?_⟩
  rw [← he]
  ext e
  exact (p.rotate_edges w hw).perm.mem_iff

/-- A cycle has a request exactly when its support contains the center. -/
theorem needsRoute_iff_mem_support_of_cycle {v : V} {p : D.Walk v v}
    (hp : p.IsCycle) (he : p.edgeSet = D.edgeSet) : NeedsRoute w D ↔ w ∈ p.support := by
  refine ⟨?_, needsRoute_of_cycle_through hp he⟩
  rintro ⟨q, hq, hqe⟩
  rw [Walk.mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil]
  obtain ⟨e, heq, hwe⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hq.not_nil).mp
    q.start_mem_support
  have heq' : e ∈ q.edgeSet := heq
  rw [hqe, ← he] at heq'
  exact ⟨e, heq', hwe⟩

/-- A piece containing only one edge never needs a connector. -/
theorem not_needsRoute_of_edgeCount_eq_one (h : edgeCount D = 1) : ¬ NeedsRoute w D := by
  classical
  rintro ⟨q, hq, he⟩
  have hcard : q.edges.toFinset.card = 1 := by
    rw [← Set.ncard_coe_finset, Walk.coe_edges_toFinset, he]
    exact h
  have hlen : q.edges.toFinset.card = q.length := by
    rw [List.toFinset_card_of_nodup hq.isTrail.edges_nodup, Walk.length_edges]
  have := hq.three_le_length
  omega

/-- The lifted outside part of a centered cycle. `first` and `last` are its original
crossing edges, and `middle` lies entirely outside the contracted set. -/
structure OpenedCycle (F : SimpleGraph V) (A : Finset V) (B : SimpleGraph V) where
  start : V
  finish : V
  entry : V
  exit : V
  start_mem : start ∈ A
  finish_mem : finish ∈ A
  middle : F.Walk entry exit
  simple : middle.IsPath
  outside : ∀ ⦃z⦄, z ∈ middle.support → z ∉ A
  entry_ne_exit : entry ≠ exit
  first : F.Adj start entry
  last : F.Adj finish exit
  edgeSet_eq : (Walk.cons first (middle.concat last.symm)).edgeSet = B.edgeSet

namespace OpenedCycle

variable {B : SimpleGraph V} (o : OpenedCycle F A B)

/-- The outside part with its two crossing edges, before adding any connector. -/
def baseWalk : F.Walk o.start o.finish := Walk.cons o.first (o.middle.concat o.last.symm)

@[simp] theorem edgeSet_baseWalk : o.baseWalk.edgeSet = B.edgeSet := o.edgeSet_eq

theorem entry_notMem : o.entry ∉ A := o.outside o.middle.start_mem_support

theorem exit_notMem : o.exit ∉ A := o.outside o.middle.end_mem_support

theorem first_mem_edgeSet : s(o.start, o.entry) ∈ B.edgeSet := by
  rw [← o.edgeSet_eq, Walk.edgeSet_cons]
  exact Set.mem_insert _ _

theorem last_mem_edgeSet : s(o.finish, o.exit) ∈ B.edgeSet := by
  rw [Sym2.eq_swap, ← o.edgeSet_eq, Walk.edgeSet_cons, Walk.edgeSet_concat]
  exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)

theorem first_ne_last : s(o.start, o.entry) ≠ s(o.finish, o.exit) := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩
  · exact o.entry_ne_exit h
  · exact o.exit_notMem (h ▸ o.start_mem)

/-- A simple connector from `finish` back to `start`, staying on `A`, closes the
opened cycle. This includes the case `finish = start`: a simple connector is then nil. -/
theorem goodPiece_close (q : H.Walk o.finish o.start) (hq : q.IsPath)
    (hin : ∀ ⦃z⦄, z ∈ q.support → z ∈ A) : GoodPiece (B ⊔ walkGraph q) := by
  let K := F ⊔ H
  let m : K.Walk o.entry o.exit := o.middle.mapLe le_sup_left
  let r : K.Walk o.finish o.start := q.mapLe le_sup_right
  have hfirst : K.Adj o.start o.entry := (le_sup_left : F ≤ K) o.first
  have hlast : K.Adj o.exit o.finish := (le_sup_left : F ≤ K) o.last.symm
  let t := m.append (Walk.cons hlast r)
  have hm : m.support = o.middle.support := Walk.support_mapLe_eq_support _ _
  have hr : r.support = q.support := Walk.support_mapLe_eq_support _ _
  have hpath : t.IsPath := by
    rw [Walk.isPath_def]
    change (m.append (Walk.cons hlast r)).support.Nodup
    rw [Walk.support_append, Walk.support_cons, List.tail_cons, hm, hr, List.nodup_append']
    exact ⟨o.simple.support_nodup, hq.support_nodup,
      List.disjoint_left.mpr fun _ hz hz' ↦ o.outside hz (hin hz')⟩
  have htedges : t.edgeSet = o.middle.edgeSet ∪ insert s(o.exit, o.finish) q.edgeSet := by
    change (m.append (Walk.cons hlast r)).edgeSet = _
    rw [Walk.edgeSet_append, Walk.edgeSet_cons, Walk.edgeSet_mapLe_eq_edgeSet,
      Walk.edgeSet_mapLe_eq_edgeSet]
  have hnot : s(o.start, o.entry) ∉ t.edges := by
    change s(o.start, o.entry) ∉ t.edgeSet
    rw [htedges]
    rintro (h | h | h)
    · exact o.outside (o.middle.fst_mem_support_of_mem_edges h) o.start_mem
    · exact o.first_ne_last (h.trans Sym2.eq_swap)
    · exact o.entry_notMem (hin (q.snd_mem_support_of_mem_edges h))
  let p := Walk.cons hfirst t
  have hp : p.IsCycle := (Walk.cons_isCycle_iff _ _).mpr ⟨hpath, hnot⟩
  have hpE : p.edgeSet = (B ⊔ walkGraph q).edgeSet := by
    change (Walk.cons hfirst t).edgeSet = _
    rw [Walk.edgeSet_cons, htedges, edgeSet_sup, edgeSet_walkGraph, ← o.edgeSet_eq,
      Walk.edgeSet_cons, Walk.edgeSet_concat]
    ext e
    simp only [Set.mem_insert_iff, Set.mem_union]
    tauto
  have htransfer (e : Sym2 V) (he : e ∈ p.edges) : e ∈ (B ⊔ walkGraph q).edgeSet := hpE ▸ he
  exact Or.inr ⟨o.start, p.transfer _ htransfer, hp.transfer htransfer, by simpa using hpE⟩

end OpenedCycle

namespace Contraction

variable (c : Contraction F A w)

private theorem eq_center_of_mem_support (hD : D ≤ contract F A w) {x y z : V}
    {p : D.Walk x y} (hn : ¬ p.Nil) (hz : z ∈ p.support) (hA : z ∈ A) : z = w := by
  obtain ⟨e, he, hze⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hn).mp hz
  obtain ⟨t, rfl⟩ := Sym2.mem_iff_exists.mp hze
  exact eq_center_of_adj_of_mem (hD (p.edges_subset_edgeSet he)) hA

include c

private theorem edges_subset_of_outside (hD : D ≤ contract F A w) {x y : V} (p : D.Walk x y)
    (h : ∀ ⦃z⦄, z ∈ p.support → z ∉ A) {e : Sym2 V} (he : e ∈ p.edges) : e ∈ F.edgeSet := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    exact (c.outside_edge (h (p.fst_mem_support_of_mem_edges he))
      (h (p.snd_mem_support_of_mem_edges he))).mp (hD (p.edges_subset_edgeSet he))

omit c in
private theorem image_edgeSet_of_outside {G : SimpleGraph V} {x y : V} (p : G.Walk x y)
    (h : ∀ ⦃z⦄, z ∈ p.support → z ∉ A) : Sym2.map (collapse A w) '' p.edgeSet = p.edgeSet := by
  refine (Set.image_congr (g := id) fun e ↦ e.inductionOn fun a b he ↦ ?_).trans (Set.image_id _)
  rw [Sym2.map_mk, collapse_of_notMem (h (p.fst_mem_support_of_mem_edges he)),
    collapse_of_notMem (h (p.snd_mem_support_of_mem_edges he))]
  rfl

/-- Singletons and cycles avoiding the center pull back to good pieces without a connector. -/
theorem goodPiece_pullPiece_of_not_needsRoute (hD : D ≤ contract F A w) (hg : GoodPiece D)
    (hn : ¬ NeedsRoute w D) : GoodPiece (pullPiece F A w D) := by
  rcases hg with h | ⟨v, p, hp, he⟩
  · exact Or.inl ((c.edgeCount_pullPiece hD).trans h)
  have hout ⦃z⦄ (hz : z ∈ p.support) : z ∉ A := by
    intro hA
    have hzw := eq_center_of_mem_support hD hp.not_nil hz hA
    exact hn (needsRoute_of_cycle_through hp he (hzw ▸ hz))
  let q := p.transfer F (fun _ he ↦ c.edges_subset_of_outside hD p hout he)
  have hcycle : q.IsCycle := hp.transfer _
  have hqE : (pullPiece F A w D).edgeSet = q.edgeSet := by
    apply c.edgeSet_pullPiece_eq (fun _ he ↦ q.edges_subset_edgeSet he)
    calc
      Sym2.map (collapse A w) '' q.edgeSet = Sym2.map (collapse A w) '' p.edgeSet :=
        congrArg _ (Walk.edgeSet_transfer _ _)
      _ = D.edgeSet := (image_edgeSet_of_outside p hout).trans he
  have htransfer (e : Sym2 V) (he : e ∈ q.edges) : e ∈ (pullPiece F A w D).edgeSet := hqE.symm ▸ he
  exact Or.inr ⟨v, q.transfer _ htransfer, hcycle.transfer htransfer, by simpa using hqE.symm⟩

/-- A cycle through `w` opens up to its original outside path and crossing edges. -/
theorem exists_openedCycle (hD : D ≤ contract F A w) (h : NeedsRoute w D) :
    Nonempty (OpenedCycle F A (pullPiece F A w D)) := by
  obtain ⟨p, hp, he⟩ := h
  let x := p.snd
  let q : D.Walk x w := p.tail
  have hx : D.Adj w x := p.adj_snd hp.not_nil
  have hp_eq : Walk.cons hx q = p := p.cons_tail_eq hp.not_nil
  have hno_first : s(w, x) ∉ q.edges := (Walk.cons_isCycle_iff q hx).mp (hp_eq ▸ hp) |>.2
  have hq : q.IsPath := hp.isPath_tail
  have hqnil : ¬ q.Nil := Walk.not_nil_of_ne hx.ne.symm
  let y := q.penultimate
  let m : D.Walk x y := q.dropLast
  have hy : D.Adj y w := q.adj_penultimate hqnil
  have hyq : q.edgeSet = insert s(y, w) m.edgeSet := by
    calc
      q.edgeSet = (m.concat hy).edgeSet := congrArg Walk.edgeSet (Walk.concat_dropLast hy).symm
      _ = _ := Walk.edgeSet_concat m hy
  have hxy : x ≠ y := by
    rintro hxy
    apply hno_first
    change s(w, x) ∈ q.edgeSet
    rw [hyq]
    exact Set.mem_insert_iff.mpr (Or.inl ((congrArg (fun z ↦ s(w, z)) hxy).trans Sym2.eq_swap))
  have hqs : m.support ++ [w] = q.support := Walk.support_dropLast_concat hqnil
  have hwn : w ∉ m.support := by
    have hnd : (m.support ++ [w]).Nodup := hqs.symm ▸ hq.support_nodup
    exact fun hmem ↦ List.disjoint_left.mp (List.nodup_append'.mp hnd).2.2 hmem (by simp)
  have hmout ⦃z⦄ (hmz : z ∈ m.support) : z ∉ A := by
    intro hz
    have hqz : z ∈ q.support := hqs ▸ List.mem_append_left _ hmz
    exact hwn (eq_center_of_mem_support hD hqnil hqz hz ▸ hmz)
  have hxout := hmout m.start_mem_support
  have hyout := hmout m.end_mem_support
  obtain ⟨a, ha, hax⟩ := (c.center_adj_iff hxout).mp (hD hx)
  obtain ⟨b, hb, hby⟩ := (c.center_adj_iff hyout).mp (hD hy.symm)
  let m' := m.transfer F (fun _ he ↦ c.edges_subset_of_outside hD m hmout he)
  have hm'e : m'.edgeSet = m.edgeSet := Walk.edgeSet_transfer _ _
  have hm's : m'.support = m.support := Walk.support_transfer _ _
  let o : F.Walk a b := Walk.cons hax (m'.concat hby.symm)
  have hoE : (pullPiece F A w D).edgeSet = o.edgeSet := by
    apply c.edgeSet_pullPiece_eq (fun _ he ↦ o.edges_subset_edgeSet he)
    change Sym2.map (collapse A w) '' (Walk.cons hax (m'.concat hby.symm)).edgeSet = D.edgeSet
    rw [Walk.edgeSet_cons, Walk.edgeSet_concat, Set.image_insert_eq, Set.image_insert_eq,
      hm'e, image_edgeSet_of_outside m hmout, Sym2.map_mk, Sym2.map_mk,
      collapse_of_mem ha, collapse_of_mem hb, collapse_of_notMem hxout, collapse_of_notMem hyout,
      ← he, ← hp_eq, Walk.edgeSet_cons, hyq]
  exact ⟨⟨a, b, x, y, ha, hb, m', hq.dropLast.transfer _, fun {_} hz ↦ hmout (hm's ▸ hz),
    hxy, hax, hby, hoE.symm⟩⟩

end Contraction
end Erdos184.Lift
