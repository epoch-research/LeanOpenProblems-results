import FormalConjecturesUtil

/-!
# A vertex-retirement reduction for Erdős 184

`CostLE` counts pieces in an edge decomposition, not vertices in those pieces.
Consequently one can combine decompositions of edge-disjoint graphs on the same
vertex set, and one can discard isolated vertices before finding a decomposition.
-/

open Filter SimpleGraph

namespace Erdos184

universe u v

open scoped Classical in
/-- An allowed piece: a connected 2-regular graph or a graph with exactly one edge.
This is definitionally the predicate `IsCycleOrEdge` of the problem statement. -/
def Good {U : Type*} [Fintype U] (G : SimpleGraph U) : Prop :=
  (G.Connected ∧ G.IsRegularOfDegree 2) ∨ G.edgeFinset.card = 1

open scoped Classical in
/-- `G` has an edge decomposition into at most `k` allowed pieces. -/
def CostLE {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ D : Finset G.Subgraph, (∀ H ∈ D, Good H.coe) ∧ IsDecomposition G D ∧ D.card ≤ k

variable {V : Type u} {W : Type v} [Fintype V] [Fintype W]
variable {G P Q : SimpleGraph V} {J : SimpleGraph W} {a b k : ℕ}

/-- Isomorphisms preserve the class of allowed pieces. -/
theorem Good.of_iso (h : Good G) (e : G ≃g J) : Good J := by
  classical
  rcases h with ⟨hc, hd⟩ | he
  · refine Or.inl ⟨e.connected_iff.mp hc, ?_⟩
    intro w
    obtain ⟨x, rfl⟩ := e.surjective w
    exact (e.degree_eq x).trans (hd x)
  · exact Or.inr (e.card_edgeFinset_eq.symm.trans he)

/-- Increasing the budget preserves a decomposition bound. -/
theorem CostLE.mono (h : CostLE G a) (hab : a ≤ b) : CostLE G b := by
  obtain ⟨D, hg, hd, hk⟩ := h
  exact ⟨D, hg, hd, hk.trans hab⟩

open scoped Classical in
/-- An injective homomorphism transports a decomposition to a family in the target
covering precisely the *image* of the source edges, not necessarily the whole target. -/
theorem CostLE.pieces_image (h : CostLE G k) (f : G.Copy J) :
    ∃ D : Finset J.Subgraph, (∀ H ∈ D, Good H.coe) ∧
      (D : Set J.Subgraph).PairwiseDisjoint (·.edgeSet) ∧
      (⋃ H ∈ D, H.edgeSet) = Sym2.map f '' G.edgeSet ∧ D.card ≤ k := by
  obtain ⟨D, hg, ⟨hd, hu⟩, hk⟩ := h
  refine ⟨D.image (Subgraph.map f.toHom), ?_, ?_, ?_, Finset.card_image_le.trans hk⟩
  · intro K hK
    obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hK
    exact (hg H hH).of_iso (f.isoSubgraphMap H)
  · intro K hK L hL hne
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hL
    simp only [Function.onFun, Subgraph.edgeSet_map]
    exact Set.disjoint_image_of_injective (Sym2.map.injective f.injective)
      (hd hA hB (ne_of_apply_ne (Subgraph.map f.toHom) hne))
  · change (⋃ H ∈ (D.image (Subgraph.map f.toHom) : Set J.Subgraph), H.edgeSet) = _
    rw [Finset.coe_image, Set.biUnion_image, ← hu]
    simp only [Subgraph.edgeSet_map, Set.image_iUnion, Copy.coe_toHom, Finset.mem_coe]

/-- Glue the two decompositions by including their subgraphs into `P ⊔ Q`.
Only edges must be disjoint; the two families may use common vertices. -/
theorem CostLE.sup (hP : CostLE P a) (hQ : CostLE Q b) (hPQ : Disjoint P Q) :
    CostLE (P ⊔ Q) (a + b) := by
  classical
  obtain ⟨D, gD, dD, uD, kD⟩ := hP.pieces_image (Copy.ofLE P (P ⊔ Q) le_sup_left)
  obtain ⟨E, gE, dE, uE, kE⟩ := hQ.pieces_image (Copy.ofLE Q (P ⊔ Q) le_sup_right)
  simp only [Copy.coe_ofLE, Sym2.map_id, Set.image_id] at uD uE
  refine ⟨D ∪ E, ?_, ⟨?_, ?_⟩, (Finset.card_union_le ..).trans (Nat.add_le_add kD kE)⟩
  · intro H hH
    exact (Finset.mem_union.mp hH).elim (gD H) (gE H)
  · rw [Finset.coe_union]
    apply dD.union dE
    intro H hH K hK _
    apply (disjoint_edgeSet.mpr hPQ).mono
    · rw [← uD]
      exact Set.subset_iUnion₂_of_subset H hH le_rfl
    · rw [← uE]
      exact Set.subset_iUnion₂_of_subset K hK le_rfl
  · change (⋃ H ∈ ((D ∪ E : Finset (P ⊔ Q).Subgraph) : Set (P ⊔ Q).Subgraph), H.edgeSet) = _
    rw [Finset.coe_union, Set.biUnion_union, edgeSet_sup, ← uD, ← uE]
    simp only [Finset.mem_coe]

/-- If every non-isolated vertex is in `s`, a decomposition on `s` already pays for `G`. -/
theorem CostLE.of_induce {s : Set V} [Fintype s] (h : CostLE (G.induce s) k) (hs : G.support ⊆ s) :
    CostLE G k := by
  obtain ⟨D, hg, hd, hu, hk⟩ := h.pieces_image (Copy.induce G s)
  refine ⟨D, hg, ⟨hd, hu.trans ?_⟩, hk⟩
  calc
    _ = (G.induce s).spanningCoe.edgeSet := (edgeSet_map _ _).symm
    _ = G.edgeSet := congrArg (fun J : SimpleGraph V ↦ J.edgeSet)
      ((G.spanningCoe_induce_eq_self s).mpr hs)

/-- The edgeless graph needs no pieces, even if it has vertices. -/
theorem CostLE.bot : CostLE (⊥ : SimpleGraph V) 0 := by
  refine ⟨∅, by simp, ?_, by simp⟩
  simp [IsDecomposition]

/-- Pay for a subgraph on the same vertices, then for the edges left over. -/
theorem CostLE.add_sdiff (hP : CostLE P a) (hR : CostLE (G \ P) b) (hle : P ≤ G) :
    CostLE G (a + b) := by
  simpa only [sup_sdiff_cancel_right hle] using hP.sup hR disjoint_sdiff_self_right

/-- Linear Erdős–Gallai bound for graphs equipped with a proper two-coloring. -/
def BipartiteBound (cCross : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (φ : V → Bool),
    (∀ ⦃x y⦄, G.Adj x y → φ x ≠ φ y) → CostLE G (cCross * Fintype.card V)

open scoped Classical in
/-- One retirement stage on a nonempty vertex set. The paid graph `P` must contain
all edges internal to `s`, but may also pay for edges elsewhere in `G`. -/
def RetirementStep (cStage r : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V),
    ∃ (s : Set V) (P : SimpleGraph V), P ≤ G ∧ Fintype.card V ≤ r * Fintype.card s ∧
      CostLE P (cStage * Fintype.card V) ∧
      ∀ ⦃x y⦄, x ∈ s → y ∈ s → G.Adj x y → P.Adj x y

/-- A linear bound for bipartite graphs and a positive-fraction retirement step
give a linear bound for all graphs, with coefficient `(cStage + cCross) * r`. -/
theorem costLE_of_retirement {cCross cStage r : ℕ} (hr : 0 < r)
    (cross : BipartiteBound.{u} cCross) (stage : RetirementStep.{u} cStage r)
    (G : SimpleGraph V) : CostLE G ((cStage + cCross) * r * Fintype.card V) := by
  classical
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    subst n
    cases isEmpty_or_nonempty V with
    | inl h =>
      have hG : G = ⊥ := Subsingleton.elim _ _
      rw [hG]
      exact CostLE.bot.mono (Nat.zero_le _)
    | inr h =>
      obtain ⟨s, P, hPG, hfrac, hP, hcover⟩ := stage G
      have hpos : 0 < Fintype.card s := by
        apply (Nat.mul_lt_mul_left hr).mp
        simpa using (Fintype.card_pos.trans_le hfrac)
      have hparts : Fintype.card s + Fintype.card (↥sᶜ) = Fintype.card V := by
        rw [Fintype.card_compl_set]
        exact Nat.add_sub_of_le (set_fintype_card_le_univ s)
      have hlt : Fintype.card (↥sᶜ) < Fintype.card V := by omega
      -- In the residual graph, take exactly the edges that change color.
      let R := G \ P
      let φ : V → Bool := fun x ↦ decide (x ∈ s)
      let X := R ⊓ (⊤ : SimpleGraph Bool).comap φ
      have hX : CostLE X (cCross * Fintype.card V) := cross X φ fun {_ _} e ↦ e.2
      have hsupp : (R \ X).support ⊆ sᶜ := by
        rintro x ⟨y, hxy⟩ hx
        obtain ⟨hR, hnotX⟩ := hxy
        by_cases hy : y ∈ s
        · exact hR.2 (hcover hx hy hR.1)
        · exact hnotX ⟨hR, by change φ x ≠ φ y; simp [φ, hx, hy]⟩
      -- Recurse on the complement only, then put its isolated vertices back.
      have hT : CostLE (R \ X) ((cStage + cCross) * r * Fintype.card (↥sᶜ)) :=
        CostLE.of_induce (s := sᶜ) (ih _ hlt ((R \ X).induce sᶜ) rfl) hsupp
      have hR := hX.add_sdiff (G := R) hT inf_le_left
      apply (hP.add_sdiff (G := G) hR hPG).mono
      -- The current stage is paid for by the vertices retired, not by all future stages.
      calc
        _ = (cStage + cCross) * Fintype.card V +
              (cStage + cCross) * r * Fintype.card (↥sᶜ) := by rw [← Nat.add_assoc, ← Nat.add_mul]
        _ ≤ (cStage + cCross) * (r * Fintype.card s) +
              (cStage + cCross) * r * Fintype.card (↥sᶜ) := by gcongr
        _ = _ := by rw [← Nat.mul_assoc, ← Nat.mul_add, hparts]

open scoped Classical in
/-- A universal natural-number budget `c * |V|` gives the real big-O formulation
of Erdős 184, with the explicit witness `f n = c * n`. -/
theorem exists_bigO_of_linear_costLE {c : ℕ}
    (h : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), CostLE G (c * Fintype.card V)) :
    ∃ f : ℕ → ℝ, (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        ∃ D : Finset G.Subgraph, (∀ H ∈ D, Good H.coe) ∧
          IsDecomposition G D ∧ (D.card : ℝ) ≤ f (Fintype.card V) := by
  refine ⟨fun n ↦ (c : ℝ) * (n : ℝ), Asymptotics.isBigO_const_mul_self _ _ _, ?_⟩
  intro V _ _ G
  obtain ⟨D, hg, hd, hk⟩ := h G
  refine ⟨D, hg, hd, ?_⟩
  change (D.card : ℝ) ≤ (c : ℝ) * (Fintype.card V : ℝ)
  exact_mod_cast hk

end Erdos184
