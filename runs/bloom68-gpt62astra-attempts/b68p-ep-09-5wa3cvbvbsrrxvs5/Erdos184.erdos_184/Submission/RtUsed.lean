import Submission.Interfaces

/-! The used-edge ledger: one edge per step of a join, one incidence at a tip,
    at most two at an internal vertex. -/
namespace EG.Rt
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*}

/-- Real counts independent of any particular decidability instances. -/
def deg (U : SimpleGraph V) (v : V) : ℝ := (U.neighborSet v).ncard
def edgeCount (U : SimpleGraph V) : ℝ := U.edgeSet.ncard

theorem deg_eq (U : SimpleGraph V) (v : V) [Fintype (U.neighborSet v)] :
    deg U v = U.degree v := by
  simp only [deg, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]

theorem edgeCount_eq (U : SimpleGraph V) [Fintype U.edgeSet] : edgeCount U = U.edgeFinset.card := by
  simp only [edgeCount, edgeFinset, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Set.toFinset_card]

theorem deg_sup_le (U H : SimpleGraph V) (v : V) : deg (U ⊔ H) v ≤ deg U v + deg H v := by
  unfold deg
  change (((U.neighborSet v ∪ H.neighborSet v).ncard : ℕ) : ℝ) ≤ _
  exact_mod_cast Set.ncard_union_le _ _

theorem edgeCount_sup_le (U H : SimpleGraph V) : edgeCount (U ⊔ H) ≤ edgeCount U + edgeCount H := by
  simp only [edgeCount, edgeSet_sup]
  exact_mod_cast Set.ncard_union_le _ _

variable {G : SimpleGraph V} {a b : V}

def pathGraph (p : G.Walk a b) : SimpleGraph V := p.toSubgraph.spanningCoe

theorem path_mem (p : G.Walk a b) {e : Sym2 V} : e ∈ (pathGraph p).edgeSet ↔ e ∈ p.edges :=
  p.mem_edges_toSubgraph

theorem path_size_le (p : G.Walk a b) : edgeCount (pathGraph p) ≤ p.length := by
  have h : (pathGraph p).edgeSet = ↑p.edges.toFinset := by ext; simp [path_mem]
  simp only [edgeCount, h, Set.ncard_coe_finset, Nat.cast_le]
  exact p.edges.toFinset_card_le.trans_eq p.length_edges

theorem path_deg_off (p : G.Walk a b) {v : V} (hv : v ∉ p.support) : deg (pathGraph p) v = 0 := by
  have h : p.toSubgraph.neighborSet v = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    fun _ h => hv (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert h))
  change ((p.toSubgraph.neighborSet v).ncard : ℝ) = 0
  simp [h]

theorem path_deg_end {p : G.Walk a b} (hp : p.IsPath) (hab : a ≠ b) {v : V}
    (hv : a = v ∨ b = v) : deg (pathGraph p) v = 1 := by
  have hn : ¬ p.Nil := fun h => hab h.eq
  change ((p.toSubgraph.neighborSet v).ncard : ℝ) = 1
  rcases hv with rfl | rfl
  · simp [hp.neighborSet_toSubgraph_startpoint hn]
  · simp [hp.neighborSet_toSubgraph_endpoint hn]

theorem path_deg_le {p : G.Walk a b} (hp : p.IsPath) (hab : a ≠ b) (v : V) :
    deg (pathGraph p) v ≤ 2 := by
  by_cases he : a = v ∨ b = v
  · rw [path_deg_end hp hab he]; norm_num
  by_cases hm : v ∈ p.support
  · obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hm
    have hi₀ : i ≠ 0 := fun h => he (Or.inl (by simp [h]))
    have hi' : i < p.length := lt_of_le_of_ne hi (fun h => he (Or.inr (p.getVert_of_length_le h.ge).symm))
    change ((p.toSubgraph.neighborSet _).ncard : ℝ) ≤ 2
    rw [hp.ncard_neighborSet_toSubgraph_internal_eq_two hi₀ hi']; norm_num
  · rw [path_deg_off p hm]; norm_num

/-- High-degree vertices, allowed to serve only as tips in subsequent joins. -/
def sat [Fintype V] (U : SimpleGraph V) (s : ℝ) : Finset V := univ.filter (s/16 ≤ deg U ·)

theorem sat_budget [Fintype V] (U : SimpleGraph V) (s : ℝ) :
    ((sat U s).card : ℝ) * (s/16) ≤ 2 * edgeCount U := calc
  _ = ∑ _ ∈ sat U s, s/16 := by simp
  _ ≤ ∑ v ∈ sat U s, deg U v := sum_le_sum fun _ h => (mem_filter.mp h).2
  _ ≤ ∑ v, deg U v := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
  _ = _ := by simp_rw [deg_eq, edgeCount_eq]; exact_mod_cast U.sum_degrees_eq_twice_card_edges

end
end EG.Rt
