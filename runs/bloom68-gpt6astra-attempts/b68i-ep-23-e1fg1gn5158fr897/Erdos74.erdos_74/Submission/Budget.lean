import Submission.Basic

/-! Finite edge-deletion budgets, their endpoint defect covers, and the minimum
edge-deletion cost. -/
namespace Erdos74Proof

universe u
variable {V : Type u}

/-- A budget for a graph is also a budget for every subgraph. -/
theorem EdgeBudget.mono_graph {G H : SimpleGraph V} {k : ℕ}
    (h : EdgeBudget G k) (hHG : H ≤ G) : EdgeBudget H k := by
  obtain ⟨D, hD, hc⟩ := h
  exact ⟨D, hD, hc.mono_left (SimpleGraph.deleteEdges_mono hHG)⟩

/-- Increasing the number of permitted deletions preserves an edge budget. -/
theorem EdgeBudget.mono {G : SimpleGraph V} {k l : ℕ}
    (h : EdgeBudget G k) (hkl : k ≤ l) : EdgeBudget G l := by
  obtain ⟨D, hD, hc⟩ := h
  exact ⟨D, hD.trans hkl, hc⟩

/-- Budgets pass to a spanning restriction. -/
theorem EdgeBudget.restrict {G : SimpleGraph V} {k : ℕ}
    (h : EdgeBudget G k) (A : Set V) : EdgeBudget (restrict G A) k :=
  h.mono_graph (restrict_le G A)

/-- Both endpoints of each of a finite set of unordered pairs. -/
noncomputable def edgeEndpoints (D : Finset (Sym2 V)) : Finset V := by
  classical
  exact D.biUnion Sym2.toFinset

/-- Every endpoint of a pair in `D` belongs to `edgeEndpoints D`. -/
theorem mem_edgeEndpoints {D : Finset (Sym2 V)} {e : Sym2 V} {x : V}
    (he : e ∈ D) (hx : x ∈ e) : x ∈ edgeEndpoints D := by
  classical
  exact Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hx⟩

/-- Taking both endpoints costs at most twice the number of pairs. -/
theorem card_edgeEndpoints_le (D : Finset (Sym2 V)) :
    (edgeEndpoints D).card ≤ 2 * D.card := by
  classical
  calc
    (edgeEndpoints D).card ≤ ∑ e ∈ D, e.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ D, 2 := by
      apply Finset.sum_le_sum
      intro e _
      rw [Sym2.card_toFinset]
      split <;> omega
    _ = 2 * D.card := by simp [Nat.mul_comm]

/-- The endpoints of a witnessing deletion set cover every monochromatic edge
of the surviving binary coloring. No choice of a single endpoint is needed. -/
theorem EdgeBudget.exists_defectCover {G : SimpleGraph V} {k : ℕ}
    (h : EdgeBudget G k) :
    ∃ g : V → Bool, ∃ T : Finset V, DefectCover G g T ∧ T.card ≤ 2 * k := by
  classical
  obtain ⟨D, hD, hc⟩ := h
  let c : (G.deleteEdges (D : Set (Sym2 V))).Coloring Bool := hc.toColoring (by decide)
  refine ⟨c, edgeEndpoints D, ?_, (card_edgeEndpoints_le D).trans (Nat.mul_le_mul_left 2 hD)⟩
  intro x y hxy hsame
  have hmem : s(x, y) ∈ D := by
    by_contra hn
    exact c.valid (SimpleGraph.deleteEdges_adj.mpr ⟨hxy, hn⟩) hsame
  exact Or.inl (mem_edgeEndpoints hmem (by simp))

/-- A zero edge-deletion budget is exactly two-colorability. -/
theorem edgeBudget_zero_iff (G : SimpleGraph V) : EdgeBudget G 0 ↔ G.Colorable 2 := by
  constructor
  · rintro ⟨D, hD, hc⟩
    have hD' : D = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hD)
    simpa [hD', SimpleGraph.deleteEdges_empty] using hc
  · intro hc
    exact ⟨∅, by simp, by simpa [SimpleGraph.deleteEdges_empty] using hc⟩

/-- Every finite graph has some edge-deletion budget: deleting all pairs leaves
an empty graph. -/
theorem exists_edgeBudget [Fintype V] (G : SimpleGraph V) : ∃ k, EdgeBudget G k := by
  classical
  refine ⟨(Finset.univ : Finset (Sym2 V)).card, Finset.univ, le_rfl, ?_⟩
  simp only [Finset.coe_univ, SimpleGraph.deleteEdges_univ]
  refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
  intro x y hxy
  cases hxy

/-- The minimum number of edge deletions needed for a binary coloring. -/
noncomputable def edgeCost [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact Nat.find (exists_edgeBudget G)

/-- The minimum budget is a valid budget. -/
theorem edgeCost_budget [Fintype V] (G : SimpleGraph V) : EdgeBudget G (edgeCost G) := by
  classical
  exact Nat.find_spec (exists_edgeBudget G)

/-- Any valid budget bounds the minimum cost. -/
theorem edgeCost_le_of_budget [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : EdgeBudget G k) : edgeCost G ≤ k := by
  classical
  exact Nat.find_min' (exists_edgeBudget G) h

/-- Characterization of budgets in terms of the minimum cost. -/
theorem edgeCost_le_iff [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    edgeCost G ≤ k ↔ EdgeBudget G k :=
  ⟨fun h => (edgeCost_budget G).mono h, edgeCost_le_of_budget⟩

/-- Deleting edges cannot increase the minimum cost. -/
theorem edgeCost_mono [Fintype V] {G H : SimpleGraph V} (hGH : G ≤ H) :
    edgeCost G ≤ edgeCost H :=
  edgeCost_le_of_budget ((edgeCost_budget H).mono_graph hGH)

/-- The minimum cost is attained by an actual deletion set of exactly that size. -/
theorem edgeCost_attained [Fintype V] (G : SimpleGraph V) :
    ∃ D : Finset (Sym2 V), D.card = edgeCost G ∧
      (G.deleteEdges (D : Set (Sym2 V))).Colorable 2 := by
  obtain ⟨D, hD, hc⟩ := edgeCost_budget G
  refine ⟨D, le_antisymm hD ?_, hc⟩
  exact edgeCost_le_of_budget ⟨D, le_rfl, hc⟩

/-- Zero cost is exactly binary colorability. -/
theorem edgeCost_eq_zero_iff [Fintype V] (G : SimpleGraph V) :
    edgeCost G = 0 ↔ G.Colorable 2 := by
  constructor
  · intro h
    exact (edgeBudget_zero_iff G).mp (h ▸ edgeCost_budget G)
  · intro h
    exact Nat.eq_zero_of_le_zero (edgeCost_le_of_budget ((edgeBudget_zero_iff G).mpr h))

end Erdos74Proof
