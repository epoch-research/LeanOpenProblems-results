import Submission.Parity
import Submission.RouteCost

/-! # Decomposing a route into closed trails

The successor permutation orders each of its orbits as a closed trail. Distinct
orbits have disjoint underlying edges and the bad turns partition by orbit.
-/

namespace EGBip

open SimpleGraph

namespace RouteOrbits

variable {V : Type*} {G : SimpleGraph V} (R : Route G)

private def dart (e : R.E) : G.Dart :=
  ⟨e.val, (R.covers _ _).2 (Or.inl e.property)⟩

private def edgeOf (e : R.E) : Sym2 V := s(e.val.1, e.val.2)

/-- Asymmetry is exactly what lets nodup oriented edges give a trail. -/
private theorem edgeOf_injective : Function.Injective (edgeOf R) := by
  rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ he
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact (R.asymm a b hab hcd).elim

/-- Serialize the first `n` iterates. The end vertex is the start of the next dart. -/
private theorem walk_iterates (n : ℕ) (e : R.E) :
    ∃ w : G.Walk e.val.1 ((R.next ^ n) e).val.1,
      w.darts = (List.iterate R.next e n).map (dart R) := by
  induction n generalizing e with
  | zero => exact ⟨.nil, rfl⟩
  | succ n ih =>
    rw [pow_succ, Equiv.Perm.mul_apply]
    obtain ⟨w, hw⟩ := ih (R.next e)
    exact ⟨Walk.cons (dart R e).adj (w.copy (R.join' e) rfl), by
      change dart R e :: (w.copy (R.join' e) rfl).darts =
        dart R e :: (List.iterate R.next (R.next e) n).map (dart R)
      rw [Walk.darts_copy, hw]⟩

variable [LinearOrder V]

/-- With the length of an entire orbit, the walk closes back up. -/
private theorem closed_walk (e : R.E) :
    ∃ w : G.Walk e.val.1 e.val.1, w.darts = (R.next.toList e).map (dart R) := by
  let n := (R.next.cycleOf e).support.card
  obtain ⟨w, hw⟩ := walk_iterates R n e
  have he : (R.next ^ n) e = e := by
    simpa [n] using (R.next.pow_mod_card_support_cycleOf_self_apply n e).symm
  refine ⟨w.copy rfl (congrArg (fun f : R.E ↦ f.val.1) he), ?_⟩
  rw [Walk.darts_copy]
  exact hw

/-- Rotating the list shifts each oriented edge to its prescribed successor. -/
private theorem rotate_toList (e : R.E) :
    (R.next.toList e).rotate 1 = (R.next.toList e).map R.next := by
  rw [← R.next.toList_pow_apply_eq_rotate, pow_one]
  apply List.ext_getElem
  · simp only [Equiv.Perm.length_toList, List.length_map, Equiv.Perm.cycleOf_self_apply]
  · intro i hi hi'
    rw [List.getElem_map, Equiv.Perm.getElem_toList, Equiv.Perm.getElem_toList,
      ← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply]

private theorem walk_edges {e : R.E} {w : G.Walk e.val.1 e.val.1}
    (hw : w.darts = (R.next.toList e).map (dart R)) :
    w.edges = (R.next.toList e).map (edgeOf R) := by
  rw [Walk.edges_eq_map_darts, hw, List.map_map]
  rfl

/-- In this order, `turnCost` counts precisely the bad elements in the orbit. -/
private theorem walk_cost {e : R.E} {w : G.Walk e.val.1 e.val.1}
    (hw : w.darts = (R.next.toList e).map (dart R)) :
    turnCost w = ((R.next.toList e).toFinset.filter
      (fun f : R.E ↦ (R.next f).val.2 ≤ f.val.1)).card := by
  rw [turnCost, hw, ← List.map_rotate, rotate_toList, List.map_map, List.zip_map',
    List.countP_map, (R.next.nodup_toList e).card_eq_countP]
  rfl

private theorem mem_support (e : R.E) : e ∈ R.next.support := by
  apply Equiv.Perm.mem_support.mpr
  intro he
  apply (dart R e).fst_ne_snd
  change e.val.1 = e.val.2
  simpa only [he] using R.join' e

omit [LinearOrder V] in
private theorem bounded_sup {I : Type*} [Fintype V] (A : I → SimpleGraph V) (b : I → ℕ)
    (hd : Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    (hb : ∀ i, EGCyclePacking.Bounded (A i) (b i)) (s : Finset I) :
    EGCyclePacking.Bounded (s.sup A) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty, Finset.sum_empty]
    exact ⟨∅, by simp, ⟨by simp, by simp⟩, by simp⟩
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    apply EGCyclePacking.Bounded.sup _ (hb i) ih
    apply Finset.disjoint_sup_right.mpr
    intro j hj
    exact hd (ne_of_mem_of_not_mem hj hi).symm

end RouteOrbits

open RouteOrbits

/-- A bound for decomposing individual closed trails, charged to their cyclic
turns, gives the same bound for a whole route, charged to its bad transitions. -/
theorem route_bound_of_trail {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (R : Route G) (h : ∀ {v : V} (p : G.Walk v v), p.IsTrail →
      EGCyclePacking.Bounded p.toSubgraph.spanningCoe (turnCost p)) :
    EGCyclePacking.Bounded G R.bad := by
  classical
  let Q := Quotient (Equiv.Perm.SameCycle.setoid R.next)
  let cl : R.E → Q := Quotient.mk _
  have mem_orbit (q : Q) (e : R.E) : e ∈ R.next.toList q.out ↔ cl e = q := by
    rw [Equiv.Perm.mem_toList_iff, and_iff_left (mem_support R q.out)]
    constructor
    · intro he
      exact (Quotient.sound (s := Equiv.Perm.SameCycle.setoid R.next) he).symm.trans q.out_eq
    · intro he
      exact Quotient.exact (q.out_eq.trans he.symm : cl q.out = cl e)
  choose w hw using fun q : Q ↦ closed_walk R q.out
  let A (q : Q) := (w q).toSubgraph.spanningCoe
  have edges (q : Q) (z : Sym2 V) : z ∈ (A q).edgeSet ↔
      ∃ e : R.E, cl e = q ∧ edgeOf R e = z := by
    change z ∈ (w q).toSubgraph.spanningCoe.edgeSet ↔ _
    rw [Subgraph.edgeSet_spanningCoe, Walk.mem_edges_toSubgraph, walk_edges R (hw q), List.mem_map]
    simp_rw [mem_orbit]
  -- Every underlying edge has a unique orientation, hence belongs to exactly one orbit.
  have hd : Pairwise (fun i j ↦ Disjoint (A i) (A j)) := by
    intro i j hij
    apply disjoint_edgeSet.mp
    refine Set.disjoint_left.mpr ?_
    intro z hi hj
    obtain ⟨e, hei, he⟩ := (edges i z).mp hi
    obtain ⟨f, hfj, hf⟩ := (edges j z).mp hj
    obtain rfl := edgeOf_injective R (he.trans hf.symm)
    exact hij (hei.symm.trans hfj)
  have hG : Finset.univ.sup A = G := by
    apply le_antisymm (Finset.sup_le fun q _ ↦ (w q).toSubgraph.spanningCoe_le)
    intro u v huv
    have : ∃ e : R.E, edgeOf R e = s(u, v) := by
      obtain he | he := (R.covers u v).mp huv
      · exact ⟨⟨(u, v), he⟩, rfl⟩
      · exact ⟨⟨(v, u), he⟩, Sym2.eq_swap⟩
    obtain ⟨e, he⟩ := this
    have hz := (edges (cl e) s(u, v)).mpr ⟨e, rfl, he⟩
    exact (Finset.le_sup (f := A) (Finset.mem_univ (cl e))) ((A (cl e)).mem_edgeSet.mp hz)
  -- Charge the bound of each trail to the fiber of bad edges in that orbit.
  let D := Finset.univ.filter (fun e : R.E ↦ (R.next e).val.2 ≤ e.val.1)
  let b (q : Q) := (D.filter (fun e ↦ cl e = q)).card
  have hb (q : Q) : EGCyclePacking.Bounded (A q) (b q) := by
    have ht : (w q).IsTrail := by
      rw [Walk.isTrail_def, walk_edges R (hw q)]
      exact (R.next.nodup_toList q.out).map (edgeOf_injective R)
    have hc : turnCost (w q) = b q := by
      rw [walk_cost R (hw q)]
      apply congrArg Finset.card
      ext e
      simp [D, mem_orbit, and_comm]
    rw [← hc]
    exact h (w q) ht
  have hcard : D.card = ∑ q : Q, b q :=
    Finset.card_eq_sum_card_fiberwise (f := cl) (s := D) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
  have hall := bounded_sup A b hd hb Finset.univ
  rw [hG, ← hcard] at hall
  exact hall

end EGBip
