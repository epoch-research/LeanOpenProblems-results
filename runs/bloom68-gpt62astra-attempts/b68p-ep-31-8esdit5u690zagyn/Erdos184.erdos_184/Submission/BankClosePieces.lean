import Submission.BankDefs
import Submission.Rings
import Submission.Spokes

/-! # Edge sets and single cycles for bank closure

The pool for a side consists of its reserved spokes and the edges internal to its bank.
A spoke can join the two banks, but cannot be internal to either bank.
-/

open SimpleGraph Finset

namespace EG184.BankClose

variable {V : Type*} {G H : SimpleGraph V}

/-- The internal edges, still on the full ambient vertex type. -/
def inside (G : SimpleGraph V) (T : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ T ∧ y ∈ T
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem inside_le (T : Finset V) : inside G T ≤ G := fun _ _ h => h.1

theorem inside_mono {T U : Finset V} (h : T ⊆ U) : inside G T ≤ inside G U :=
  fun _ _ a => ⟨a.1, h a.2.1, h a.2.2⟩

/-- Join two edge-disjoint families index by index; cross disjointness is needed
between every pair of rows of different families. -/
theorem pairwise_sup {I : Type*} {P Q : I → SimpleGraph V}
    (hp : Pairwise fun k l => Disjoint (P k) (P l))
    (hq : Pairwise fun k l => Disjoint (Q k) (Q l))
    (hpq : ∀ k l, Disjoint (P k) (Q l)) :
    Pairwise fun k l => Disjoint (P k ⊔ Q k) (P l ⊔ Q l) := fun k l h =>
  disjoint_sup_left.mpr ⟨disjoint_sup_right.mpr ⟨hp h, hpq k l⟩,
    disjoint_sup_right.mpr ⟨(hpq l k).symm, hq h⟩⟩

section Pools

variable [Fintype V] {B : Bool → Finset V} {n : ℕ} (S : Spokes G n B)

abbrev spokeEdge (j : SpokeIx B) : SimpleGraph V := edge j.src (S.port j)

noncomputable def sideSpokes (i : Bool) : SimpleGraph V :=
  ⨆ j : {j : SpokeIx B // j.side = i}, spokeEdge S j.val

noncomputable def pool (i : Bool) : SimpleGraph V := sideSpokes S i ⊔ inside G (B i)

theorem spokeEdge_le {j : SpokeIx B} {i : Bool} (h : j.side = i) :
    spokeEdge S j ≤ sideSpokes S i :=
  le_iSup (fun k : {k : SpokeIx B // k.side = i} => spokeEdge S k.val) ⟨j, h⟩

theorem sideSpokes_le (i : Bool) : sideSpokes S i ≤ S.graph :=
  iSup_le fun j => (edge_le_iff _).mpr (.inr (S.graph_adj j.val))

theorem spokeEdges_disjoint : Pairwise fun j k => Disjoint (spokeEdge S j) (spokeEdge S k) := by
  intro j k h
  apply disjoint_edgeSet.mp
  rw [edgeSet_edge_of_ne (S.adj j).ne, edgeSet_edge_of_ne (S.adj k).ne, Set.disjoint_singleton]
  exact fun he => h (S.inj he)

theorem sideSpokes_disjoint : Pairwise fun i j => Disjoint (sideSpokes S i) (sideSpokes S j) := by
  intro i j hij
  exact iSup_disjoint_iff.mpr fun a => disjoint_iSup_iff.mpr fun b =>
    spokeEdges_disjoint S (fun he => hij (a.prop.symm.trans ((congrArg SpokeIx.side he).trans b.prop)))

/-- A spoke enters its own bank from outside; to be internal to the other bank,
its port would have to belong to both banks. -/
theorem inside_disjoint_spokes (hB : Pairwise fun i j => Disjoint (B i) (B j)) (i : Bool) :
    Disjoint (inside G (B i)) S.graph := by
  apply disjoint_edgeSet.mp
  refine Set.disjoint_left.mpr fun e hin hs => ?_
  rw [S.graph_edgeSet] at hs
  obtain ⟨j, rfl⟩ := S.mem_reservedEdges.mp hs
  change G.Adj j.src (S.port j) ∧ j.src ∈ B i ∧ S.port j ∈ B i at hin
  by_cases h : j.side = i
  · have hout : j.src ∉ B j.side := j.2.1.prop
    exact hout (h ▸ hin.2.1)
  · exact Finset.disjoint_left.mp (hB h) (S.mem j) hin.2.2

theorem pools_disjoint (hB : Pairwise fun i j => Disjoint (B i) (B j)) :
    Pairwise fun i j => Disjoint (pool S i) (pool S j) :=
  pairwise_sup (sideSpokes_disjoint S)
    (fun _ _ h => SimpleGraph.disjoint_left.mpr fun _ _ a b => Finset.disjoint_left.mp (hB h) a.2.1 b.2.1)
    (fun i j => (inside_disjoint_spokes S hB j).symm.mono_left (sideSpokes_le S i))

end Pools

/-- Nontriviality lets us infer avoidance for the whole walk, not only for its edges. -/
theorem support_outside {T : Finset V} (hout : ∀ ⦃v w⦄, H.Adj v w → v ∉ T ∧ w ∉ T)
    {x y : V} (p : H.Walk x y) (hne : x ≠ y) : ∀ w ∈ p.support, w ∉ T := by
  have hx := (hout (Walk.adj_snd (Walk.not_nil_of_ne (p := p) hne))).1
  clear hne
  induction p with
  | nil => simpa using hx
  | cons h p ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hx
    · exact ih (hout h).2 w hw

theorem label_eq {Z : Type*} {z : V → Z} (hz : ∀ ⦃v w⦄, G.Adj v w → z v = z w)
    {x y : V} (p : G.Walk x y) : z x = z y := by
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hz h).trans ih

/-- Close `p` using a spoke at each end and the reverse of `q`. The bankside
path `q` may be nil: even then the return path has two edges. -/
theorem fits_closed_piece [Fintype V] {x y a b : V} (hHG : H ≤ G)
    (p : H.Walk x y) (hp : p.IsPath) (hne : x ≠ y) (ha : G.Adj x a) (hb : G.Adj y b)
    (q : G.Walk a b) (hq : q.IsPath) (hvis : p.support.Disjoint q.support) :
    Fits (Routing.footprint p ⊔ ((edge x a ⊔ edge y b) ⊔ Routing.footprint q)) 1 := by
  let t := Walk.cons hb (q.reverse.concat ha.symm)
  have hx : x ∉ q.reverse.support := by simpa using hvis p.start_mem_support
  have hy : y ∉ q.support := hvis p.end_mem_support
  have ht : t.IsPath := (hq.reverse.concat hx ha.symm).cons (by simp [hy, hne.symm])
  have htail : (p.mapLe hHG).support.tail.Disjoint t.support.tail := by
    intro w hw hw'
    rw [Walk.support_mapLe_eq_support] at hw
    change w ∈ (q.reverse.concat ha.symm).support at hw'
    simp only [Walk.support_concat, Walk.support_reverse, List.mem_append, List.mem_reverse,
      List.mem_singleton] at hw'
    rcases hw' with hw' | rfl
    · exact hvis (List.mem_of_mem_tail hw) hw'
    · have hn := hp.support_nodup
      rw [← p.cons_tail_support] at hn
      exact hn.notMem hw
  have hc := (hp.mapLe hHG).isCycle_append ht htail (.inr (by simp [t]))
  have he : Routing.footprint ((p.mapLe hHG).append t) =
      Routing.footprint p ⊔ ((edge x a ⊔ edge y b) ⊔ Routing.footprint q) := by
    apply edgeSet_inj.mp
    ext e
    simp only [Routing.footprint_edgeSet, Walk.edgeSet_append, Walk.edgeSet_mapLe_eq_edgeSet,
      t, Walk.edgeSet_cons, Walk.edgeSet_concat, Walk.edgeSet_reverse, edgeSet_sup,
      edgeSet_edge_of_ne ha.ne, edgeSet_edge_of_ne hb.ne, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Sym2.eq_swap (a := a) (b := x)]
    tauto
  exact he ▸ fits_cycle hc

end EG184.BankClose
