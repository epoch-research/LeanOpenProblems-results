import FormalConjecturesUtil

/-! # Endpoint covers for graphs with deleted edges -/
open SimpleGraph

namespace E74

variable {V : Type*}

/-- The finite set of vertices incident with at least one pair in `E`. -/
noncomputable def endpoints (E : Finset (Sym2 V)) : Finset V := by
  classical
  exact E.biUnion Sym2.toFinset

@[simp] theorem mem_endpoints {E : Finset (Sym2 V)} {x : V} :
    x ∈ endpoints E ↔ ∃ e ∈ E, x ∈ e := by
  classical
  simp [endpoints]

lemma endpoints_left {E : Finset (Sym2 V)} {x y : V} (h : s(x,y) ∈ E) : x ∈ endpoints E :=
  mem_endpoints.mpr ⟨_, h, Sym2.mem_mk_left _ _⟩

lemma endpoints_right {E : Finset (Sym2 V)} {x y : V} (h : s(x,y) ∈ E) : y ∈ endpoints E :=
  mem_endpoints.mpr ⟨_, h, Sym2.mem_mk_right _ _⟩

lemma endpoints_mono {E F : Finset (Sym2 V)} (h : E ⊆ F) : endpoints E ⊆ endpoints F := by
  intro x hx
  obtain ⟨e, he, hx⟩ := mem_endpoints.mp hx
  exact mem_endpoints.mpr ⟨e, h he, hx⟩

lemma card_endpoints_le (E : Finset (Sym2 V)) : (endpoints E).card ≤ 2 * E.card := by
  classical
  calc
    (endpoints E).card ≤ ∑ e ∈ E, e.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ E, 2 := Finset.sum_le_sum fun e _ => by
      rw [Sym2.card_toFinset]; split <;> decide
    _ = _ := by simp [Nat.mul_comm]

/-- Following a walk from `x`, stop when its next edge would be a deleted pair.
The stopping point is its old destination or an endpoint of a deleted pair. -/
theorem fault_prefix {G : SimpleGraph V} (E : Finset (Sym2 V)) {x y : V} (p : G.Walk x y) :
    ∃ z, (z = y ∨ z ∈ endpoints E) ∧
      ∃ q : (G.deleteEdges (E : Set _)).Walk x z, q.length ≤ p.length := by
  classical
  induction p with
  | nil => exact ⟨_, Or.inl rfl, .nil, le_rfl⟩
  | @cons x y z ha p ih =>
    by_cases he : s(x,y) ∈ E
    · exact ⟨x, Or.inr (endpoints_left he), .nil, Nat.zero_le _⟩
    · obtain ⟨w, hw, q, hq⟩ := ih
      exact ⟨w, hw, .cons (deleteEdges_adj.mpr ⟨ha, he⟩) q, Nat.succ_le_succ hq⟩

theorem lastFault {G : SimpleGraph V} (E : Finset (Sym2 V)) (S : Finset V)
    {x s : V} (hs : s ∈ S) {r : ℕ} (p : G.Walk x s) (hp : p.length ≤ r) :
    ∃ z, (z ∈ S ∨ z ∈ endpoints E) ∧
      ∃ q : (G.deleteEdges (E : Set _)).Walk x z, q.length ≤ r := by
  obtain ⟨z, hz, q, hq⟩ := fault_prefix E p
  refine ⟨z, ?_, q, hq.trans hp⟩
  rcases hz with rfl | hz <;> solve_by_elim [Or.inl, Or.inr]

end E74
