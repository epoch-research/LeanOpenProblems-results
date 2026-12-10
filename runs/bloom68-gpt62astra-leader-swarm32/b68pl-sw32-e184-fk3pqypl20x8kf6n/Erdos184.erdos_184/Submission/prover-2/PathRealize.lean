import Submission.LinearTrace

/-! # Realizing strictly nested edge-interval chains as simple paths -/

open SimpleGraph
namespace Erdos184.PathTools

universe u v
variable {V : Type u} {G : SimpleGraph V}

/-- The orientation, endpoints, and simplicity certificate of one nontrivial path. -/
structure PathPiece (G : SimpleGraph V) where
  st : V
  en : V
  walk : G.Walk st en
  simple : walk.IsPath
  nonnil : ¬ walk.Nil

/-- Exact path decomposition with maximum terminal congestion `k`. -/
def BoundedPathPartition [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  open scoped Classical in
  ∃ (N : ℕ) (P : Fin N → PathPiece G),
    2 * N ≤ k * Fintype.card V ∧
    (∀ e : G.edgeSet, ∃! i, e.1 ∈ (P i).walk.edges) ∧
    ∀ v : V, (Finset.univ.filter (fun i => (P i).st = v)).card +
      (Finset.univ.filter (fun i => (P i).en = v)).card ≤ k

/-- At a nested turn the far endpoint of the new edge is strictly between the old endpoints. -/
def Nested (rank : V → ℕ) (a b : G.Dart) : Prop :=
  a.snd = b.fst ∧ ((rank a.fst < rank b.snd ∧ rank b.snd < rank a.snd) ∨
                    (rank a.snd < rank b.snd ∧ rank b.snd < rank a.fst))

private theorem nested_walk_aux (rank : V → ℕ) {z w : V} (p : G.Walk z w) :
    ∀ {v : V} (h : G.Adj v z), ((Walk.cons h p).darts.IsChain (Nested rank)) →
    (Walk.cons h p).IsPath ∧
    ∀ x ∈ (Walk.cons h p).support, min (rank v) (rank z) ≤ rank x ∧
      rank x ≤ max (rank v) (rank z) := by
  induction p with
  | nil =>
    intro v h _
    constructor
    · exact Walk.IsPath.mk' (by simp [Walk.support, h.ne])
    · intro x hx
      simp [Walk.support] at hx
      rcases hx with rfl | rfl <;> exact ⟨by omega,by omega⟩
  | @cons z t w hzt p ih =>
    intro v hvz hc
    have hn : (rank v < rank t ∧ rank t < rank z) ∨ (rank z < rank t ∧ rank t < rank v) := hc.rel.2
    have hi := ih hzt hc.of_cons
    constructor
    · apply Walk.IsPath.mk'
      rw [Walk.support, List.nodup_cons]
      refine ⟨?_,hi.1.support_nodup⟩
      intro hv
      have := hi.2 v hv
      omega
    · intro x hx
      rw [Walk.support, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨min_le_left ..,le_max_left ..⟩
      · have := hi.2 x hx
        omega

theorem nested_walk_isPath (rank : V → ℕ) {u w : V} (p : G.Walk u w)
    (hp : p.darts.IsChain (Nested rank)) : p.IsPath := by
  cases p with
  | nil => exact Walk.IsPath.nil
  | cons h p => exact (nested_walk_aux rank p h hp).1

section Realize

variable {E : Type v}
variable (S : TraceSystem E) (d : E → G.Dart) (rank : V → ℕ)
variable (hstep : ∀ i j, S.next i = some j → Nested rank (d i) (d j))

include hstep in
private theorem map_trace_nest (x : E) : ((S.trace x).map d).IsChain (Nested rank) := by
  rw [List.isChain_map]
  exact (S.trace_isChain x).imp (fun {_ _} h => hstep _ _ h)

private theorem map_trace_ne_nil (x : E) : (S.trace x).map d ≠ [] := by
  simp

include hstep in
private theorem map_trace_adj (x : E) : ((S.trace x).map d).IsChain G.DartAdj :=
  (map_trace_nest S d rank hstep x).imp fun {_ _} h => h.1

private def pathFrom (x : E) : PathPiece G :=
  let l := (S.trace x).map d
  let hn := map_trace_ne_nil S d x
  let hchain := map_trace_adj S d rank hstep x
  let w := Walk.ofDarts l hn hchain
  { st := (l.head hn).fst
    en := (l.getLast hn).snd
    walk := w
    simple := nested_walk_isPath rank w (by simpa [w,l] using map_trace_nest S d rank hstep x)
    nonnil := by
      intro hnw
      have hdarts := Walk.darts_eq_nil.mpr hnw
      exact hn (by simpa only [w,Walk.darts_ofDarts] using hdarts) }

@[simp] private theorem pathFrom_st (x : E) : (pathFrom S d rank hstep x).st = (d x).fst := by
  simp [pathFrom, List.head_map]

@[simp] private theorem pathFrom_en (x : E) : (pathFrom S d rank hstep x).en =
    (d ((S.trace x).getLast (S.trace_ne_nil x))).snd := by
  simp [pathFrom, List.getLast_map]

private theorem pathFrom_mem_edges (x : E) (e : Sym2 V) :
    e ∈ (pathFrom S d rank hstep x).walk.edges ↔
    ∃ y ∈ S.trace x, (d y).edge = e := by
  simp only [pathFrom,Walk.edges_ofDarts,List.map_map,List.mem_map,Function.comp_apply]

end Realize

/-- A finite partial injection with shrinking edge-intervals induces a bounded path partition.
Endpoint loads are measured by unmatched incidences of the partial injection. -/
theorem realize [Fintype V] {E : Type v} [Fintype E] (S : TraceSystem E)
    (d : E → G.Dart) (rank : V → ℕ) (k : ℕ)
    (hstep : ∀ i j, S.next i = some j → Nested rank (d i) (d j))
    (hedge : Function.Bijective (fun e : E => (⟨(d e).edge,(d e).edge_mem⟩ : G.edgeSet)))
    (hload : ∀ v : V, Nat.card {e : E // (d e).fst = v ∧ S.prev e = none} +
      Nat.card {e : E // (d e).snd = v ∧ S.next e = none} ≤ k) :
    BoundedPathPartition G k := by
  classical
  let A := {x : E // S.prev x = none}
  let N := Fintype.card A
  let pick : Fin N ≃ A := (Fintype.equivFin A).symm
  let P (i : Fin N) := pathFrom S d rank hstep (pick i).1
  have hf (v : V) : (Finset.univ.filter (fun i => (P i).st = v)).card ≤
      Nat.card {e : E // (d e).fst = v ∧ S.prev e = none} := by
    rw [← Fintype.card_coe, Nat.card_eq_fintype_card]
    apply Fintype.card_le_of_injective
      (fun i => (⟨(pick i.1).1,by simpa [P] using (Finset.mem_filter.mp i.2).2,(pick i.1).2⟩ :
        {e : E // (d e).fst = v ∧ S.prev e = none}))
    intro i j h
    have he : (pick i.1).1 = (pick j.1).1 := congrArg (fun z : {e : E // (d e).fst = v ∧ S.prev e = none} => z.1) h
    exact Subtype.ext (pick.injective (Subtype.ext he))
  have hl (v : V) : (Finset.univ.filter (fun i => (P i).en = v)).card ≤
      Nat.card {e : E // (d e).snd = v ∧ S.next e = none} := by
    rw [← Fintype.card_coe, Nat.card_eq_fintype_card]
    apply Fintype.card_le_of_injective
      (fun i => (⟨(S.trace (pick i.1).1).getLast (S.trace_ne_nil _),
        by simpa [P] using (Finset.mem_filter.mp i.2).2,S.next_last_trace _⟩ :
        {e : E // (d e).snd = v ∧ S.next e = none}))
    intro i j h
    have he := congrArg (fun z : {e : E // (d e).snd = v ∧ S.next e = none} => z.1) h
    exact Subtype.ext (pick.injective (S.last_of_initial_injective he))
  have hdeg (v : V) := le_trans (add_le_add (hf v) (hl v)) (hload v)
  refine ⟨N,P,?_,?_,hdeg⟩
  · have hh := Finset.sum_le_sum (s:=Finset.univ) fun v _ => hdeg v
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,nsmul_eq_mul] at hh
    have hsum (f : Fin N → V) : (∑ v, (Finset.univ.filter (fun i => f i = v)).card) = N := by
      simpa using (Finset.sum_card_fiberwise_eq_card_filter (s:=(Finset.univ : Finset (Fin N)))
        (t:=(Finset.univ : Finset V)) f)
    simp only [hsum] at hh
    simpa [two_mul, mul_comm] using hh
  · intro e
    obtain ⟨y,hy⟩ := hedge.2 e
    have hy' := congrArg Subtype.val hy
    obtain ⟨x,⟨hx,hmem⟩,huniq⟩ := S.existsUnique_initial y
    let a : A := ⟨x,hx⟩
    refine ⟨pick.symm a,?_,?_⟩
    · simp only [P,Equiv.apply_symm_apply,pathFrom_mem_edges]
      exact ⟨y,hmem,hy'⟩
    · intro j hj
      obtain ⟨z,hz,hze⟩ := (pathFrom_mem_edges ..).mp hj
      obtain rfl : z = y := hedge.1 (Subtype.ext (hze.trans hy'.symm))
      apply pick.injective
      rw [Equiv.apply_symm_apply]
      exact Subtype.ext (huniq _ ⟨(pick j).2,hz⟩)

end Erdos184.PathTools
