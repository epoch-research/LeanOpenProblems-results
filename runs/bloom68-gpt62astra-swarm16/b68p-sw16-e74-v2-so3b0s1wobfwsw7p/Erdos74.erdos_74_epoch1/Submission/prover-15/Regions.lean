import FormalConjecturesUtil

/-! # Balls about exceptional edge endpoints -/

open SimpleGraph
namespace Erdos74
variable {V : Type*}

/-- The union of the closed graph balls of radius `r` centered at `S`. -/
def vertexRegion (G : SimpleGraph V) (S : Finset V) (r : ℕ) : Set V :=
  {x | ∃ a ∈ S, ∃ p : G.Walk a x, p.length ≤ r}

theorem vertexRegion_mem (G : SimpleGraph V) {S : Finset V} {a : V} (h : a ∈ S) (r : ℕ) :
    a ∈ vertexRegion G S r := ⟨a, h, .nil, Nat.zero_le r⟩

@[simp] theorem vertexRegion_empty (G : SimpleGraph V) (r : ℕ) :
    vertexRegion G ∅ r = ∅ := by
  ext x
  simp [vertexRegion]

theorem vertexRegion_adj (G : SimpleGraph V) {S T : Finset V} {r : ℕ} {x y : V}
    (hST : S ⊆ T) (hx : x ∈ vertexRegion G S r) (hxy : G.Adj x y) :
    y ∈ vertexRegion G T (r + 1) := by
  obtain ⟨a, ha, p, hp⟩ := hx
  refine ⟨a, hST ha, p.append hxy.toWalk, ?_⟩
  simpa [Walk.length_append, Adj.length_toWalk] using Nat.add_le_add_right hp 1

private theorem vertexRegion_walk_cut (G : SimpleGraph V) (T : Finset V)
    (E : Finset (Sym2 V)) (hend : ∀ {x y : V}, s(x, y) ∈ E → x ∈ T)
    {x a : V} (p : G.Walk x a) (ha : a ∈ T) :
    ∃ b ∈ T, ∃ q : (G.deleteEdges E).Walk x b, q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨_, ha, .nil, le_rfl⟩
  | @cons x y a h p ih =>
    by_cases he : s(x, y) ∈ E
    · exact ⟨x, hend he, .nil, Nat.zero_le _⟩
    · obtain ⟨b, hb, q, hq⟩ := ih ha
      have h' : (G.deleteEdges E).Adj x y := deleteEdges_adj.mpr ⟨h, he⟩
      exact ⟨b, hb, .cons h' q, Nat.succ_le_succ hq⟩

/-- Deleting edges with both endpoints among the centers leaves the union of balls unchanged. -/
theorem vertexRegion_cut (G : SimpleGraph V) (T : Finset V) (r : ℕ) (E : Finset (Sym2 V))
    (hend : ∀ {x y : V}, s(x, y) ∈ E → x ∈ T) :
    vertexRegion G T r ⊆ vertexRegion (G.deleteEdges E) T r := by
  rintro x ⟨a, ha, p, hp⟩
  obtain ⟨b, hb, q, hq⟩ := vertexRegion_walk_cut G T E hend p.reverse ha
  exact ⟨b, hb, q.reverse, by simpa using hq.trans (by simpa using hp)⟩

theorem vertexRegion_layer_bipartite (G : SimpleGraph V) (S T : Finset V) (r : ℕ)
    (E : Finset (Sym2 V)) (hend : ∀ {x y : V}, s(x, y) ∈ E → x ∈ S) (hST : S ⊆ T)
    (hcol : ∃ c : V → Fin 2, ∀ {x y}, x ∈ vertexRegion (G.deleteEdges E) T (r+1) →
      y ∈ vertexRegion (G.deleteEdges E) T (r+1) → (G.deleteEdges E).Adj x y → c x ≠ c y) :
    (G.induce (vertexRegion G T (r+1) \ vertexRegion G S r)).IsBipartite := by
  obtain ⟨c, hc⟩ := hcol
  have hcut := vertexRegion_cut G T (r+1) E (fun h ↦ hST (hend h))
  refine ⟨⟨fun v ↦ c v.val, fun {x y} hxy ↦ ?_⟩⟩
  apply hc (hcut x.prop.1) (hcut y.prop.1)
  apply deleteEdges_adj.mpr
  refine ⟨hxy, fun he ↦ x.prop.2 ?_⟩
  exact vertexRegion_mem G (hend he) r

/-- Collect endpoints through stage `i`. The resulting increasing family of centers has
quadratic size because the `i`th exceptional edge set has cost at most `i`. -/
theorem exists_edgeCenters (E : ℕ → Finset (Sym2 V)) (hE : ∀ i, (E i).card ≤ i) :
    ∃ S : ℕ → Finset V, S 0 = ∅ ∧ (∀ i, S i ⊆ S (i+1)) ∧
      (∀ i {x y : V}, s(x, y) ∈ E i → x ∈ S i) ∧ ∀ i, (S i).card ≤ 2 * (i + 1)^2 := by
  classical
  let C (i : ℕ) := (E i).biUnion Sym2.toFinset
  let S (i : ℕ) := (Finset.range (i+1)).biUnion C
  have h0 : E 0 = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero (hE 0))
  have hC (i : ℕ) : (C i).card ≤ 2 * i := by
    refine (Finset.card_biUnion_le_card_mul (E i) Sym2.toFinset 2 ?_).trans ?_
    · intro e _
      rw [Sym2.card_toFinset]
      split <;> decide
    · rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (hE i)
  refine ⟨S, by simp [S,C,h0], ?_, ?_, ?_⟩
  · intro i
    exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono (Nat.le_succ _))
  · intro i x y hxy
    exact Finset.mem_biUnion.mpr ⟨i, by simp, Finset.mem_biUnion.mpr
      ⟨s(x,y), hxy, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y)⟩⟩
  · intro i
    have h := Finset.card_biUnion_le_card_mul (Finset.range (i + 1)) C (2*i) (by
      intro j hj
      exact (hC j).trans (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
    exact h.trans (by rw [Finset.card_range]; nlinarith)

end Erdos74
