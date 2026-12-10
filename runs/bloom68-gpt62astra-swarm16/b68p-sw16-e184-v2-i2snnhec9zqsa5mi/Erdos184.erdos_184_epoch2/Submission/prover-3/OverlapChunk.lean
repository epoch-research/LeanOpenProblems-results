import FormalConjecturesUtil

/-!
# Edge partitions by chunks with overlapping vertex scopes

Only vertices in an extracted chunk are removed from the current scope. Its outside
neighbors may therefore occur in later scopes, but no edge occurs in two children.
There are no finiteness or decidability assumptions on the ambient vertex type.
-/
namespace EGOverlapChunk

open SimpleGraph

universe u
variable {V : Type u}

/-- Outside neighbors of `a` inside `T`. This filter is definitionally the
`border` in the separator lemma, without importing that lemma here. -/
noncomputable def border (G : SimpleGraph V) (T a : Finset V) : Finset V := by
  classical
  exact T.filter (fun y ↦ y ∉ a ∧ ∃ x ∈ a, G.Adj x y)

@[simp] theorem mem_border {G : SimpleGraph V} {T a : Finset V} {y : V} :
    y ∈ border G T a ↔ y ∈ T ∧ y ∉ a ∧ ∃ x ∈ a, G.Adj x y := by
  classical exact Finset.mem_filter

/-- `t` is the actual upper bound on the number of outside neighbors. -/
def HasChunks (G : SimpleGraph V) (s : Finset V) (k t : ℕ) : Prop :=
  ∀ T ⊆ s, k ≤ T.card → ∃ a ⊆ T,
    k ≤ a.card ∧ a.card ≤ 2*k ∧ (border G T a).card ≤ t

/-- A child stays on the ambient vertex type, with an explicit finite support witness. -/
structure Piece (V : Type u) where
  graph : SimpleGraph V
  scope : Finset V
  supported : graph.support ⊆ (scope : Set V)

/-- Supremum (edge union) of the children in a list. -/
def joinGraphs : List (Piece V) → SimpleGraph V
  | [] => ⊥
  | C :: L => C.graph ⊔ joinGraphs L

/-- List of vertex counts, retaining multiplicity when two scopes have the same size. -/
def sizes (L : List (Piece V)) : List ℕ := L.map (fun C ↦ C.scope.card)

theorem le_joinGraphs {C : Piece V} {L : List (Piece V)} (h : C ∈ L) :
    C.graph ≤ joinGraphs L := by
  induction L with
  | nil => simp at h
  | cons D L ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_sup_left
    · exact (ih h).trans le_sup_right

/-- An edge-disjoint partition with quantitative bounds on its vertex scopes.
The final, possibly empty, leftover child uses no boundary allowance. -/
structure IsPartition (G : SimpleGraph V) (s : Finset V) (k t : ℕ)
    (L : List (Piece V)) : Prop where
  within : ∀ C ∈ L, C.scope ⊆ s
  small : ∀ C ∈ L, C.scope.card ≤ 2*k+t
  pairwise : L.Pairwise (fun C D ↦ Disjoint C.graph D.graph)
  covers : joinGraphs L = G
  count : L.length ≤ s.card / k + 1
  mass : (sizes L).sum ≤ s.card + (s.card / k)*t

theorem IsPartition.child_le {G : SimpleGraph V} {s k t L} (h : IsPartition G s k t L)
    {C : Piece V} (hC : C ∈ L) : C.graph ≤ G := (le_joinGraphs hC).trans_eq h.covers

/-- Induce on a scope, keeping the ambient vertex type (and isolating all other vertices). -/
private def onScope (G : SimpleGraph V) (T : Finset V) : SimpleGraph V where
  Adj x y := x ∈ T ∧ y ∈ T ∧ G.Adj x y
  symm := ⟨fun _ _ ⟨hx, hy, h⟩ ↦ ⟨hy, hx, h.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.irrefl h.2.2⟩

private theorem onScope_mono (G : SimpleGraph V) {U T : Finset V} (h : U ⊆ T) :
    onScope G U ≤ onScope G T := fun _ _ ⟨hx, hy, hxy⟩ ↦ ⟨h hx, h hy, hxy⟩

/-- The edges lost on removing `a` have both endpoints in `a ∪ border G T a`. -/
private theorem removed_supported [DecidableEq V] (G : SimpleGraph V) (T a : Finset V) :
    (onScope G T \ onScope G (T \ a)).support ⊆ (↑(a ∪ border G T a) : Set V) := by
  classical
  rintro x ⟨y, ⟨hx, hy, hxy⟩, hn⟩
  by_cases hxa : x ∈ a
  · exact Finset.mem_union_left _ hxa
  · apply Finset.mem_union_right
    apply mem_border.mpr
    refine ⟨hx, hxa, y, ?_, hxy.symm⟩
    by_contra hya
    exact hn ⟨Finset.mem_sdiff.mpr ⟨hx, hxa⟩, Finset.mem_sdiff.mpr ⟨hy, hya⟩, hxy⟩

private theorem partitionOn {G : SimpleGraph V} {s : Finset V} {k t : ℕ}
    (hk : 0 < k) (hchunks : HasChunks G s k t) (T : Finset V) (hTs : T ⊆ s) :
    ∃ L, IsPartition (onScope G T) T k t L := by
  classical
  by_cases hlarge : k ≤ T.card
  · obtain ⟨a, ha, hka, ha2, hb⟩ := hchunks T hTs hlarge
    let U := T \ a
    have hU : U ⊆ T := Finset.sdiff_subset
    have hcard : U.card + a.card = T.card := Finset.card_sdiff_add_card_eq_card ha
    have hlt : U.card < T.card := by omega
    obtain ⟨L, p⟩ := partitionOn hk hchunks U (hU.trans hTs)
    let D : Piece V := ⟨onScope G T \ onScope G U, a ∪ border G T a, removed_supported G T a⟩
    have hDsize : D.scope.card ≤ a.card+t := (Finset.card_union_le _ _).trans
      (Nat.add_le_add_left hb _)
    have hdis : Disjoint D.graph (onScope G U) := disjoint_sdiff_self_left
    have hdiv : U.card / k + 1 ≤ T.card / k := by
      rw [← Nat.add_div_right _ hk]
      exact Nat.div_le_div_right (by omega)
    refine ⟨D :: L, ?_⟩
    constructor
    · intro C hC
      rcases List.mem_cons.mp hC with rfl | hC
      · exact Finset.union_subset ha (Finset.filter_subset _ _)
      · exact (p.within C hC).trans hU
    · intro C hC
      rcases List.mem_cons.mp hC with rfl | hC
      · exact hDsize.trans (Nat.add_le_add_right ha2 _)
      · exact p.small C hC
    · exact List.pairwise_cons.mpr ⟨fun C hC ↦ hdis.mono_right (p.child_le hC), p.pairwise⟩
    · change (onScope G T \ onScope G U) ⊔ joinGraphs L = onScope G T
      rw [p.covers, sdiff_sup_cancel (onScope_mono G hU)]
    · simpa only [List.length_cons] using Nat.add_le_add_right (p.count.trans hdiv) 1
    · calc
        (sizes (D :: L)).sum = D.scope.card + (sizes L).sum := rfl
        _ ≤ a.card + t + (U.card + (U.card / k)*t) := Nat.add_le_add hDsize p.mass
        _ = T.card + (U.card / k + 1)*t := by rw [Nat.add_mul, one_mul]; omega
        _ ≤ T.card + (T.card / k)*t := Nat.add_le_add_left (Nat.mul_le_mul_right t hdiv) _
  · let D : Piece V := ⟨onScope G T, T, fun _ ⟨_, h⟩ ↦ h.1⟩
    refine ⟨[D], ?_⟩
    constructor
    · simp [D]
    · simpa [D] using (show T.card ≤ 2*k+t by omega)
    · simp
    · simp [joinGraphs, D]
    · simp
    · simp [sizes, D]
termination_by T.card
decreasing_by exact hlt

/-- Repeatedly extract a medium chunk, give it all still-present incident edges,
and recurse on the induced complement. Keep the entire last scope of size `< k`. -/
theorem exists_partition (G : SimpleGraph V) (s : Finset V) {k t : ℕ}
    (hk : 0 < k) (hsupp : G.support ⊆ (s : Set V)) (hchunks : HasChunks G s k t) :
    ∃ L, IsPartition G s k t L := by
  have heq : onScope G s = G := by
    ext x y
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hsupp h.mem_support_left, hsupp h.mem_support_right, h⟩⟩
  simpa only [heq] using partitionOn hk hchunks s (by rfl)

/-- The looser bound charging a boundary even to the last child. -/
theorem IsPartition.mass_le {G : SimpleGraph V} {s k t L} (p : IsPartition G s k t L) :
    (sizes L).sum ≤ s.card + (s.card / k + 1)*t :=
  p.mass.trans (Nat.add_le_add_left (Nat.mul_le_mul_right t (Nat.le_succ _)) _)

/-- Only empty-graph and disjoint-union rules are needed to reassemble costs. -/
structure CostRules (P : SimpleGraph V → ℕ → Prop) : Prop where
  bot : P ⊥ 0
  join {H K : SimpleGraph V} {a b : ℕ} :
    Disjoint H K → P H a → P K b → P (H ⊔ K) (a+b)

theorem disjoint_joinGraphs_iff (H : SimpleGraph V) (L : List (Piece V)) :
    Disjoint H (joinGraphs L) ↔ ∀ C ∈ L, Disjoint H C.graph := by
  induction L with
  | nil => simp [joinGraphs]
  | cons C L ih => simp [joinGraphs, disjoint_sup_right, ih]

variable {P : SimpleGraph V → ℕ → Prop}

private theorem join_cost (rules : CostRules P) (w : Piece V → ℕ) {L : List (Piece V)}
    (hd : L.Pairwise (fun C D ↦ Disjoint C.graph D.graph)) (hc : ∀ C ∈ L, P C.graph (w C)) :
    P (joinGraphs L) ((L.map w).sum) := by
  induction L with
  | nil => exact rules.bot
  | cons C L ih =>
    obtain ⟨hC, hL⟩ := List.pairwise_cons.mp hd
    exact rules.join ((disjoint_joinGraphs_iff _ _).mpr hC) (hc C (by simp))
      (ih hL (fun D hD ↦ hc D (List.mem_cons_of_mem _ hD)))

/-- Assemble arbitrary exact local costs by summing over the list, not the set of scopes. -/
theorem IsPartition.assemble {G : SimpleGraph V} {s k t L} (p : IsPartition G s k t L)
    (rules : CostRules P) (w : Piece V → ℕ) (hc : ∀ C ∈ L, P C.graph (w C)) :
    P G ((L.map w).sum) := p.covers ▸ join_cost rules w p.pairwise hc

/-- If `P` certifies actual costs instead of monotone budgets, the total actual cost
is at most the sum of the child budgets. No monotonicity of `P` or `φ` is used. -/
theorem IsPartition.assemble_le {G : SimpleGraph V} {s k t L} (p : IsPartition G s k t L)
    (rules : CostRules P) (φ : ℕ → ℕ)
    (hc : ∀ C ∈ L, ∃ b, P C.graph b ∧ b ≤ φ C.scope.card) :
    ∃ b, P G b ∧ b ≤ ((sizes L).map φ).sum := by
  classical
  let w (C : Piece V) := if h : C ∈ L then (hc C h).choose else 0
  have hw (C : Piece V) (h : C ∈ L) : P C.graph (w C) ∧ w C ≤ φ C.scope.card := by
    simpa only [w, dif_pos h] using (hc C h).choose_spec
  refine ⟨(L.map w).sum, p.assemble rules w (fun C h ↦ (hw C h).1), ?_⟩
  rw [sizes, List.map_map]
  exact List.sum_le_sum (fun C h ↦ (hw C h).2)

/-- One-shot interface for vertex-count induction and numerical budgets over a `Finset`:
use `Finset.univ : Finset (Fin m)` with the returned `sz`. A child hypothesis can
induce its graph on `u` using the supplied support inclusion. -/
theorem assemble_chunks (G : SimpleGraph V) (s : Finset V) {k t : ℕ}
    (hk : 0 < k) (hsupp : G.support ⊆ (s : Set V)) (hchunks : HasChunks G s k t)
    (rules : CostRules P) (φ : ℕ → ℕ)
    (hchild : ∀ (H : SimpleGraph V) (u : Finset V), H ≤ G → u ⊆ s →
      H.support ⊆ (u : Set V) → u.card ≤ 2*k+t → P H (φ u.card)) :
    ∃ (m : ℕ) (sz : Fin m → ℕ), m ≤ s.card / k + 1 ∧ (∀ i, sz i ≤ 2*k+t) ∧
      (∑ i, sz i) ≤ s.card + (s.card / k)*t ∧ P G (∑ i, φ (sz i)) := by
  obtain ⟨L, p⟩ := exists_partition G s hk hsupp hchunks
  let sz (i : Fin L.length) := L[i.val].scope.card
  refine ⟨L.length, sz, p.count, (fun i ↦ p.small _ (List.getElem_mem i.isLt)), ?_, ?_⟩
  · exact (Fin.sum_univ_fun_getElem L (fun C ↦ C.scope.card)).trans_le p.mass
  · rw [show (∑ i, φ (sz i)) = _ from Fin.sum_univ_fun_getElem L (fun C ↦ φ C.scope.card)]
    exact p.assemble rules _ (fun C h ↦ hchild C.graph C.scope (p.child_le h) (p.within C h)
      C.supported (p.small C h))

end EGOverlapChunk
