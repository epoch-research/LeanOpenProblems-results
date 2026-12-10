import Submission.StrongInterfaces
import Submission.SortedPorts
import Submission.LPSplit
import Submission.LPRuns

/-! Linear-cost paths obtained by cutting sorted turns on the ordered split graph. -/
namespace EG
open SimpleGraph Finset SortedTurn
noncomputable section

namespace LP
variable {V : Type*} {G : SimpleGraph V} {K : SimpleGraph (Copy V)}

private theorem pred_joins (R : Routing K) (e : K.edgeSet) :
    (R.arc (R.succ.symm e)).snd = (R.arc e).fst := by simpa using R.joins (R.succ.symm e)

/-- Even a wraparound turn cannot have equal outer endpoints: the two
traversals would be opposite orientations of the very same undirected edge. -/
private theorem no_backtrack (R : Routing K) (e : K.edgeSet) :
    (R.arc e).fst ≠ (R.arc (R.succ e)).snd := by
  intro h
  have he : R.succ e = e := by
    apply Subtype.ext
    rw [← R.edge_eq, ← R.edge_eq e]
    change s((R.arc (R.succ e)).fst, (R.arc (R.succ e)).snd) = _
    rw [← R.joins, ← h]; exact Sym2.eq_swap
  exact (R.arc e).snd_ne_fst (by simpa only [he] using R.joins e)

variable [Fintype V] [LinearOrder V]

private def routed (hK : K ≤ split G) (R : Routing K) : System G K.edgeSet where
  next := R.succ
  point e := phys (R.arc e).snd
  cut e := (R.arc (R.succ e)).snd < (R.arc e).fst
  adj e := by rw [pred_joins]; exact phys_adj (hK (R.arc e).adj)
  region e := interval (phys (R.arc e).fst) (phys (R.arc e).snd)
  enter_mem e := by rw [pred_joins]; exact left_mem_interval ..
  exit_mem e := right_mem_interval ..
  grow e he := by
    rw [← R.joins e]
    apply turn_grows (hK (R.arc e).adj) _ (lt_of_le_of_ne (le_of_not_gt he) (no_backtrack R e))
    rw [R.joins]; exact hK (R.arc (R.succ e)).adj

private theorem routed_edge (hK : K ≤ split G) (R : Routing K) (e : K.edgeSet) :
    (routed hK R).edge e = e.val.map phys := by
  change s(phys (R.arc (R.succ.symm e)).snd, phys (R.arc e).snd) = _
  rw [pred_joins, ← R.edge_eq e]; rfl

/-- An exact edge partition of the projected core. The path count and the
endpoint multiplicity are recorded separately. -/
structure CorePaths (G : SimpleGraph V) (K : SimpleGraph (Copy V)) where
  k : ℕ
  x : Fin k → V
  y : Fin k → V
  p : ∀ i, G.Walk (x i) (y i)
  count : k ≤ 2 * Fintype.card V
  paths : ∀ i, x i ≠ y i ∧ (p i).IsPath
  separate : ∀ i j, i ≠ j → Disjoint (p i).edges.toFinset (p j).edges.toFinset
  ends : ∀ v, (univ.filter fun i ↦ x i = v ∨ y i = v).card ≤ 4
  covered : ∀ q, (∃ i, q ∈ (p i).edges) ↔ liftEdge q ∈ K.edgeSet

/-- Cut at *all* descents. A cut supplies one ending run and at most one
starting run; each physical vertex has only two possible cut locations. -/
theorem core_paths (hK : K ≤ split G) (he : E184Research.EvenDegrees K) :
    Nonempty (CorePaths G K) := by
  classical
  obtain ⟨R, hlocal⟩ := exists_sorted_routing_local K he
  let D := routed hK R
  have hedge (e : K.edgeSet) : D.edge e = e.val.map phys := routed_edge hK R e
  have einj : Function.Injective D.edge := by
    intro a b eq
    rw [hedge, hedge] at eq
    apply Subtype.ext
    simpa only [lift_project (edgeSet_mono hK a.property), lift_project (edgeSet_mono hK b.property)]
      using congrArg liftEdge eq
  let B := {e : K.edgeSet // D.cut e}
  let mid (b : B) : Copy V := (R.arc b.val).snd
  have minj : Function.Injective mid := fun a b h ↦ Subtype.ext (hlocal a.property b.property h)
  let k := Fintype.card B
  let idx : Fin k ≃ B := (Fintype.equivFin B).symm
  let first (i : Fin k) := mid (D.run (idx i).val).start
  let last (i : Fin k) := mid (idx i)
  have finj : Function.Injective first := minj.comp (D.start_injective.comp idx.injective)
  have linj : Function.Injective last := minj.comp idx.injective
  let p (i : Fin k) : G.Walk (phys (first i)) (phys (last i)) := (D.run (idx i).val).walk
  refine ⟨⟨k, _, _, p, (Fintype.card_le_of_injective mid minj).trans card_copy.le,
    fun i ↦ ⟨(D.run (idx i).val).apart, (D.run (idx i).val).simple⟩,
    fun i j hij ↦ D.disjoint einj (idx.injective.ne hij), ?_, ?_⟩⟩
  · intro v
    rw [filter_or]
    exact (card_union_le _ _).trans (Nat.add_le_add (at_most_two first finj v) (at_most_two last linj v))
  · intro q
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨t,_,eq⟩ := ((D.run (idx i).val).edges_iff q).1 hi
      rw [← eq, hedge, lift_project (edgeSet_mono hK t.property)]
      exact t.property
    · intro h
      let t : K.edgeSet := ⟨liftEdge q,h⟩
      obtain ⟨b,hb⟩ := D.cover t
      have eq : D.edge t = q := (hedge t).trans (project_lift q)
      rw [eq] at hb
      refine ⟨idx.symm b, ?_⟩
      change q ∈ (D.run (idx (idx.symm b)).val).walk.edges
      rwa [idx.apply_symm_apply]

open Classical in
/-- The unused edges correspond bijectively to the deleted split edges.
Projection need not take a split forest to a physical forest, but it does
preserve its edge count. -/
theorem CorePaths.remaining (P : CorePaths G K) :
    (G \ usedGraph P.p).edgeFinset.card = (split G \ K).edgeFinset.card := by
  classical
  apply card_nbij' liftEdge (Sym2.map phys)
  · intro q hq
    have h := mem_edgeFinset.mp hq
    rw [edgeSet_sdiff] at h
    apply mem_edgeFinset.mpr
    rw [edgeSet_sdiff]
    refine ⟨lift_mem h.1, fun hk ↦ h.2 ?_⟩
    rw [usedGraph, edgeSet_fromEdgeSet]
    exact ⟨(P.covered q).2 hk, G.edgeSet_subset_compl_diagSet h.1⟩
  · intro e he
    have h := mem_edgeFinset.mp he
    rw [edgeSet_sdiff] at h
    obtain ⟨hs,hk⟩ := h
    apply mem_edgeFinset.mpr
    rw [edgeSet_sdiff]
    constructor
    · exact project_mem hs
    · rw [usedGraph, edgeSet_fromEdgeSet]
      exact fun hu ↦ hk (lift_project hs ▸ (P.covered _).1 hu.1)
  · intro q _; exact project_lift q
  · intro e he; exact lift_project (edgeSet_mono sdiff_le (mem_edgeFinset.mp he))

end LP

/-- Four suffices uniformly: at most `2n` paths, at most four ends at any
vertex, and only the projection of a split forest left unpaid. -/
theorem linearPaths : ∃ A : ℕ, LinearPaths A := by
  classical
  refine ⟨4, ?_⟩
  intro V _ G
  let : LinearOrder V := (Fintype.equivFin V).linearOrder
  obtain ⟨K,hK,he,_,hforest⟩ := E184Research.even_core (LP.split G)
  obtain ⟨P⟩ := LP.core_paths hK he
  refine ⟨P.k, P.x, P.y, P.p, ?_, P.paths, P.separate, P.ends, ?_⟩
  · have := P.count; omega
  · have h := P.remaining
    rw [LP.card_copy] at hforest
    simp only [edgeFinset_card, ← Nat.card_eq_fintype_card] at h hforest ⊢
    omega

end
end EG
