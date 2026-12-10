import Submission.Proof.UnbalancedCycle.C6

/-! Alternating BFS expansion with separate shore degrees, on the same carrier. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open SimpleGraph Finset Fintype
namespace UnbalancedCycle
universe u
variable {V : Type u} [Fintype V]
noncomputable section
open scoped Classical

omit [Fintype V] in
lemma bipartite_walk_even {G : SimpleGraph V} {U W : Finset V}
    (h : G.IsBipartiteWith U W) {x y : V} (p : G.Walk x y)
    {n : ℕ} (hx : x ∈ U) (hlen : p.length = 2 * n) : y ∈ U := by
  induction n generalizing x y with
  | zero =>
    have hxy := p.eq_of_length_eq_zero (by simpa using hlen)
    simpa only [← hxy] using hx
  | succ n ih =>
    cases p with
    | nil => simp at hlen
    | @cons x z y hxz p =>
      cases p with
      | nil => simp at hlen; omega
      | @cons z w y hzw p =>
        have hw : w ∈ U := h.symm.mem_of_mem_adj (h.mem_of_mem_adj hx hxz) hzw
        have ht : p.length = 2 * n := by simp only [Walk.length_cons] at hlen; omega
        exact ih p hw ht

omit [Fintype V] in
lemma bipartite_walk_odd {G : SimpleGraph V} {U W : Finset V}
    (h : G.IsBipartiteWith U W) {x y : V} (p : G.Walk x y)
    {n : ℕ} (hx : x ∈ U) (hlen : p.length = 2 * n + 1) : y ∈ W := by
  cases p with
  | nil => simp at hlen
  | @cons x z y hxz p =>
    apply bipartite_walk_even h.symm p (n := n) (h.mem_of_mem_adj hx hxz)
    simp only [Walk.length_cons] at hlen
    omega

lemma bfsLevel_even_subset {G : SimpleGraph V} {U W : Finset V}
    (h : G.IsBipartiteWith U W) {r : V} (hr : r ∈ U) (n : ℕ) :
    bfsLevel G r (2 * n) ⊆ U := by
  intro v hv
  obtain ⟨hre, hd⟩ := mem_bfsLevel.mp hv
  obtain ⟨p, hp⟩ := hre.exists_walk_length_eq_dist
  exact bipartite_walk_even h p hr (hp.trans hd)

lemma bfsLevel_odd_subset {G : SimpleGraph V} {U W : Finset V}
    (h : G.IsBipartiteWith U W) {r : V} (hr : r ∈ U) (n : ℕ) :
    bfsLevel G r (2 * n + 1) ⊆ W := by
  intro v hv
  obtain ⟨hre, hd⟩ := mem_bfsLevel.mp hv
  obtain ⟨p, hp⟩ := hre.exists_walk_length_eq_dist
  exact bipartite_walk_odd h p hr (hp.trans hd)

omit [Fintype V] in
lemma shore_coloring {G : SimpleGraph V} {U W : Finset V}
    (h : G.IsBipartiteWith U W) :
    ∀ ⦃x y⦄, G.Adj x y → decide (x ∈ U) ≠ decide (y ∈ U) := by
  intro x y hxy
  rcases h.mem_of_adj hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hyU : y ∉ U := fun hyU => Set.disjoint_left.mp h.disjoint hyU hy
    simp [show x ∈ U from hx, hyU]
  · have hxU : x ∉ U := fun hxU => Set.disjoint_left.mp h.disjoint hxU hx
    simp [show y ∈ U from hy, hxU]

lemma bfs_degree_pos {G : SimpleGraph V} {r v : V} {i : ℕ}
    (hi : 1 ≤ i) (hv : v ∈ bfsLevel G r i) : 0 < G.degree v := by
  have hd := (mem_bfsLevel.mp hv).2
  obtain ⟨w, hvw, _⟩ := exists_parent G r v (by omega)
  exact (G.degree_pos_iff_exists_adj v).mpr ⟨w, hvw⟩

/-- Count the actual degree flow from a level, using only the degree bound on
that level. Each layer edge is counted exactly once from that shore. -/
lemma bfs_degree_flow_on_level (G : SimpleGraph V) (r : V) (c : V → Bool)
    (hcolor : ∀ ⦃x y⦄, G.Adj x y → c x ≠ c y) {i k : ℕ} (hi : 1 ≤ i)
    (hk : ∀ v ∈ bfsLevel G r i, k ≤ G.degree v) :
    k * (bfsLevel G r i).card ≤ (bfsLayerGraph G r (i - 1)).edgeFinset.card +
      (bfsLayerGraph G r i).edgeFinset.card := by
  calc
    k * (bfsLevel G r i).card = ∑ v ∈ bfsLevel G r i, k := by simp [Nat.mul_comm]
    _ ≤ ∑ v ∈ bfsLevel G r i, G.degree v := sum_le_sum hk
    _ ≤ ∑ v ∈ bfsLevel G r i,
        ((bfsLayerGraph G r (i - 1)).degree v + (bfsLayerGraph G r i).degree v) :=
      sum_le_sum (fun v hv => bfs_degree_le G r c hcolor hi hv)
    _ = (bfsLayerGraph G r (i - 1)).edgeFinset.card +
        (bfsLayerGraph G r i).edgeFinset.card := by
      rw [sum_add_distrib]
      congr 1
      · have h := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges'
          (bfsLayerGraph_bipartite G r (i - 1))
        simpa only [Nat.sub_add_cancel hi] using h
      · exact SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges
          (bfsLayerGraph_bipartite G r i)

/-- The first three alternating expansion steps, as natural-number arithmetic. -/
lemma alternating_three {a b s₀ s₁ s₂ s₃ e₀ e₁ e₂ : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hs₀ : s₀ = 1) (hs₁ : 32 * a ≤ s₁)
    (he₀ : e₀ ≤ 7 * (s₀ + s₁)) (he₁ : e₁ ≤ 7 * (s₁ + s₂))
    (he₂ : e₂ ≤ 7 * (s₂ + s₃))
    (hf₁ : 32 * b * s₁ ≤ e₀ + e₁) (hf₂ : 32 * a * s₂ ≤ e₁ + e₂) :
    a ^ 2 * b ≤ s₃ ∧ s₂ ≤ s₃ := by
  have ha₁ : a ≤ s₁ := by omega
  have hg₁ : b * s₁ ≤ s₂ := growth_step hb (by omega) he₀ he₁ hf₁
  have hm₁ : s₁ ≤ s₂ := (Nat.le_mul_of_pos_left _ hb).trans hg₁
  have hg₂ : a * s₂ ≤ s₃ := growth_step ha hm₁ he₁ he₂ hf₂
  refine ⟨?_, (Nat.le_mul_of_pos_left _ ha).trans hg₂⟩
  calc
    a ^ 2 * b = a * (b * a) := by ring
    _ ≤ a * (b * s₁) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha₁)
    _ ≤ a * s₂ := Nat.mul_le_mul_left _ hg₁
    _ ≤ s₃ := hg₂

/-- Starting in U, three expansions in a C6-free graph end inside W. -/
theorem c6_core_shore_lower_bound (G : SimpleGraph V) (U W : Finset V)
    (hparts : G.IsBipartiteWith U W) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hU : ∀ v ∈ U, 0 < G.degree v → 32 * a ≤ G.degree v)
    (hW : ∀ v ∈ W, 0 < G.degree v → 32 * b ≤ G.degree v)
    (r : V) (hrU : r ∈ U) (hr : 0 < G.degree r) (hfree : (cycleGraph 6).Free G) :
    a ^ 2 * b ≤ W.card := by
  let s : ℕ → ℕ := fun i => (bfsLevel G r i).card
  let e : ℕ → ℕ := fun i => (bfsLayerGraph G r i).edgeFinset.card
  have hs₀ : s 0 = 1 := by simp [s, bfsLevel_zero]
  have hs₁ : 32 * a ≤ s 1 := by
    simpa only [s, bfsLevel_one, SimpleGraph.card_neighborFinset_eq_degree] using hU r hrU hr
  have hedge (i : ℕ) (hi : i ≤ 2) : e i ≤ 7 * (s i + s (i + 1)) :=
    (bfsLayer6_edges_le_all G r hfree hi).trans (Nat.mul_le_mul_right _ (by decide))
  have hf₁ : 32 * b * s 1 ≤ e 0 + e 1 := by
    apply bfs_degree_flow_on_level G r (fun v => decide (v ∈ U)) (shore_coloring hparts) (by decide)
    intro v hv
    exact hW v (bfsLevel_odd_subset hparts hrU 0 hv) (bfs_degree_pos (by decide) hv)
  have hf₂ : 32 * a * s 2 ≤ e 1 + e 2 := by
    apply bfs_degree_flow_on_level G r (fun v => decide (v ∈ U)) (shore_coloring hparts) (by decide)
    intro v hv
    exact hU v (bfsLevel_even_subset hparts hrU 1 hv) (bfs_degree_pos (by decide) hv)
  have hthree := alternating_three ha hb hs₀ hs₁ (hedge 0 (by decide))
    (hedge 1 (by decide)) (hedge 2 (by decide)) hf₁ hf₂
  exact hthree.1.trans (card_le_card (bfsLevel_odd_subset hparts hrU 1))

/-- Starting in U, four expansions in a C8-free graph end back inside U.
The two shore thresholds may be arbitrarily different. -/
theorem c8_core_shore_lower_bound (G : SimpleGraph V) (U W : Finset V)
    (hparts : G.IsBipartiteWith U W) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hU : ∀ v ∈ U, 0 < G.degree v → 32 * a ≤ G.degree v)
    (hW : ∀ v ∈ W, 0 < G.degree v → 32 * b ≤ G.degree v)
    (r : V) (hrU : r ∈ U) (hr : 0 < G.degree r) (hfree : (cycleGraph 8).Free G) :
    a ^ 2 * b ^ 2 ≤ U.card := by
  let s : ℕ → ℕ := fun i => (bfsLevel G r i).card
  let e : ℕ → ℕ := fun i => (bfsLayerGraph G r i).edgeFinset.card
  have hs₀ : s 0 = 1 := by simp [s, bfsLevel_zero]
  have hs₁ : 32 * a ≤ s 1 := by
    simpa only [s, bfsLevel_one, SimpleGraph.card_neighborFinset_eq_degree] using hU r hrU hr
  have hedge (i : ℕ) (hi : i ≤ 3) : e i ≤ 7 * (s i + s (i + 1)) :=
    bfsLayer_edges_le_all G r hfree hi
  have hf₁ : 32 * b * s 1 ≤ e 0 + e 1 := by
    apply bfs_degree_flow_on_level G r (fun v => decide (v ∈ U)) (shore_coloring hparts) (by decide)
    intro v hv
    exact hW v (bfsLevel_odd_subset hparts hrU 0 hv) (bfs_degree_pos (by decide) hv)
  have hf₂ : 32 * a * s 2 ≤ e 1 + e 2 := by
    apply bfs_degree_flow_on_level G r (fun v => decide (v ∈ U)) (shore_coloring hparts) (by decide)
    intro v hv
    exact hU v (bfsLevel_even_subset hparts hrU 1 hv) (bfs_degree_pos (by decide) hv)
  have hf₃ : 32 * b * s 3 ≤ e 2 + e 3 := by
    apply bfs_degree_flow_on_level G r (fun v => decide (v ∈ U)) (shore_coloring hparts) (by decide)
    intro v hv
    exact hW v (bfsLevel_odd_subset hparts hrU 1 hv) (bfs_degree_pos (by decide) hv)
  have hthree := alternating_three ha hb hs₀ hs₁ (hedge 0 (by decide))
    (hedge 1 (by decide)) (hedge 2 (by decide)) hf₁ hf₂
  have hfour : b * s 3 ≤ s 4 := growth_step hb hthree.2
    (hedge 2 (by decide)) (hedge 3 (by decide)) hf₃
  calc
    a ^ 2 * b ^ 2 = b * (a ^ 2 * b) := by ring
    _ ≤ b * s 3 := Nat.mul_le_mul_left b hthree.1
    _ ≤ s 4 := hfour
    _ ≤ U.card := card_le_card (bfsLevel_even_subset hparts hrU 2)

end
end UnbalancedCycle
