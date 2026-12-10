import Submission.LocalDefs

/-! # Accounting for a partial family of routes

An endpoint costs one incident edge; a transit costs two. Saturation counts
only transits, so a saturated vertex can still be used as an endpoint.
-/

open SimpleGraph
namespace Weighted184.Routing
noncomputable section
universe u w
variable {V : Type u} {R : SimpleGraph V} {u v : V}

open Classical in
/-- Vertices visited by a walk other than its two ends. -/
def interior (p : R.Walk u v) : Finset V := (p.support.toFinset.erase u).erase v

lemma mem_interior {p : R.Walk u v} {x : V} :
    x ∈ interior p ↔ x ∈ p.support ∧ x ≠ u ∧ x ≠ v := by
  classical
  simp [interior, and_comm, and_left_comm, and_assoc]

lemma card_interior_le (p : R.Walk u v) : (interior p).card ≤ p.length := by
  classical
  refine Finset.card_erase_le.trans ?_
  rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr p.start_mem_support)]
  have h := p.support.toFinset_card_le
  rw [p.length_support] at h
  omega

open Classical in
/-- The row of the used-edge degree ledger for one simple path. -/
private theorem neighbor_charge (p : R.Walk u v) (hp : p.IsPath) (x : V) :
    (p.toSubgraph.neighborSet x).ncard ≤ (if u = x then 1 else 0) + (if v = x then 1 else 0) +
      2 * (if x ∈ interior p then 1 else 0) := by
  classical
  by_cases hn : p.Nil
  · cases hn
    simp [neighborSet_singletonSubgraph]
  by_cases hu : u = x
  · subst x
    rw [hp.neighborSet_toSubgraph_startpoint hn]
    simp
    omega
  by_cases hv : v = x
  · subst x
    rw [hp.neighborSet_toSubgraph_endpoint hn]
    simp [hu]
  by_cases h : x ∈ p.support
  · have hi := mem_interior.mpr ⟨h, Ne.symm hu, Ne.symm hv⟩
    obtain ⟨i, hi', hle⟩ := Walk.mem_support_iff_exists_getVert.mp h
    have h0 : i ≠ 0 := by rintro rfl; exact hu (by simpa using hi')
    have hl : i < p.length := lt_of_le_of_ne hle (by rintro rfl; exact hv (by simpa using hi'))
    have hc := hp.ncard_neighborSet_toSubgraph_internal_eq_two h0 hl
    rw [hi'] at hc
    simp [hc, hi]
  · have hempty : p.toSubgraph.neighborSet x = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        fun _ hy => h (Walk.mem_support_of_adj_toSubgraph hy)
    simp [hempty]

variable {I : Type w} {a b : I → V}

open Classical in
/-- Number of completed routes traversing `x` as an interior vertex. -/
def transit (S : Finset I) (p : ∀ i, R.Walk (a i) (b i)) (x : V) : ℕ :=
  (S.filter fun i => x ∈ interior (p i)).card

/-- Graph of edges already taken. -/
def usedGraph (S : Finset I) (p : ∀ i, R.Walk (a i) (b i)) : SimpleGraph V where
  Adj x y := ∃ i ∈ S, (p i).toSubgraph.Adj x y
  symm := ⟨fun _ _ ⟨i, hi, hxy⟩ => ⟨i, hi, hxy.symm⟩⟩
  loopless := ⟨fun _ ⟨i, _, h⟩ => R.irrefl ((p i).toSubgraph.adj_sub h)⟩

lemma edgeSet_subset_usedGraph (S : Finset I) (p : ∀ i, R.Walk (a i) (b i)) {i : I}
    (hi : i ∈ S) : (p i).toSubgraph.edgeSet ⊆ (usedGraph S p).edgeSet := by
  intro e
  induction e using Sym2.ind with
  | h x y => exact fun he => ⟨i, hi, Subgraph.mem_edgeSet.mp he⟩

variable [Fintype V] {S : Finset I} {p : ∀ i, R.Walk (a i) (b i)}

open Classical in
lemma degree_usedGraph (hs : ∀ i ∈ S, (p i).IsPath) (x : V) :
    (usedGraph S p).degree x ≤ (S.filter fun i => a i = x).card +
      (S.filter fun i => b i = x).card + 2 * transit S p x := by
  classical
  let N (i : I) := ((p i).toSubgraph.neighborSet x).toFinset
  have hsub : (usedGraph S p).neighborFinset x ⊆ S.biUnion N := by
    intro y hy
    obtain ⟨i, hi, he⟩ := ((usedGraph S p).mem_neighborFinset x y).mp hy
    exact Finset.mem_biUnion.mpr ⟨i, hi, Set.mem_toFinset.mpr he⟩
  have hsum := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  refine hsum.trans ?_
  calc
    _ ≤ ∑ i ∈ S, ((if a i = x then 1 else 0) + (if b i = x then 1 else 0) +
          2 * (if x ∈ interior (p i) then 1 else 0)) := Finset.sum_le_sum fun i hi => by
      simpa only [N, ← Set.ncard_eq_toFinset_card'] using neighbor_charge (p i) (hs i hi) x
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, transit,
          Nat.cast_id]

open Classical in
/-- Double count incidences between saturated vertices and path interiors. -/
lemma card_saturated_le {K L : ℕ} (hK : 0 < K) (hlen : ∀ i ∈ S, (p i).length ≤ L) :
    (Finset.univ.filter fun x => K ≤ transit S p x).card ≤ S.card * L / K := by
  classical
  apply (Nat.le_div_iff_mul_le hK).mpr
  apply Finset.card_mul_le_card_mul (fun x i => x ∈ interior (p i))
  · exact fun _ hx => (Finset.mem_filter.mp hx).2
  · intro i hi
    refine (Finset.card_le_card ?_).trans ((card_interior_le (p i)).trans (hlen i hi))
    exact fun x hx => (Finset.mem_filter.mp hx).2

end
end Weighted184.Routing
