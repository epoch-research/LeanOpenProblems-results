import FormalConjecturesUtil

/-! # Reduction of cycle decomposition to graphs of even degree -/

open SimpleGraph
namespace Erdos184.Reduction

variable {V : Type*} [Fintype V]
open scoped Classical

/-- A finite graph with no cycle has at most as many edges as vertices. -/
lemma card_forest {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.IsAcyclic) : G.edgeFinset.card ≤ Fintype.card V := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h =>
    have h' : G = ⊥ := Subsingleton.elim _ _
    simp [h']
  | inr h =>
    obtain ⟨T,hGT,_,hT⟩ := (connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic le_top hG
    have := Finset.card_le_card (edgeFinset_mono hGT)
    have := hT.card_edgeFinset
    omega

lemma even_degree_cycle {G : SimpleGraph V} {v : V} {p : G.Walk v v} (hp : p.IsCycle) (w : V) :
    Even (p.toSubgraph.spanningCoe.degree w) := by
  classical
  rw [p.toSubgraph.degree_spanningCoe]
  by_cases hw : w ∈ p.toSubgraph.verts
  · have h := hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp hw)
    rw [← Set.fintypeCard_eq_ncard] at h
    simp [← p.toSubgraph.finset_card_neighborSet_eq_degree, h]
  · simp [Subgraph.degree_of_notMem_verts hw]

/-- A spanning even subgraph misses at most `card V` edges, since one maximal
such subgraph has a forest for its complement in `G`. -/
theorem exists_even {G : SimpleGraph V} : ∃ H ≤ G, (∀ v, Even (H.degree v)) ∧
    (G \ H).edgeFinset.card ≤ Fintype.card V := by
  classical
  let F : Finset (SimpleGraph V) := Finset.univ.filter (fun H ↦ H ≤ G ∧ ∀ v, Even (Nat.card (H.neighborSet v)))
  have hbot : ⊥ ∈ F := by
    simp [F]
  obtain ⟨H, hH, hmax⟩ := F.exists_max_image (fun H ↦ Nat.card H.edgeSet) ⟨_, hbot⟩
  have ⟨hHG, hHe⟩ : H ≤ G ∧ ∀ v, Even (Nat.card (H.neighborSet v)) := by simpa [F] using hH
  refine ⟨H,hHG,?_,?_⟩
  · simpa only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] using hHe
  suffices hh : (G \ H).IsAcyclic by exact card_forest (G := G \ H) hh
  intro v p hp
  let C := p.toSubgraph.spanningCoe
  have hd : Disjoint C H := disjoint_sdiff_self_left.mono_left p.toSubgraph.spanningCoe_le
  have hCG : C ≤ G := p.toSubgraph.spanningCoe_le.trans sdiff_le
  have hne : C ≠ ⊥ := by
    have hpos := hp.ncard_neighborSet_toSubgraph_eq_two p.start_mem_support
    have : p.toSubgraph.spanningCoe.degree v = 2 := by
      rw [Subgraph.degree_spanningCoe, ← Subgraph.finset_card_neighborSet_eq_degree, Set.toFinset_card, Set.fintypeCard_eq_ncard]
      exact hpos
    intro h
    change C.degree v = 2 at this
    simp [h] at this
  have hbig : H < H ⊔ C := lt_of_le_of_ne le_sup_left (by
    intro h
    have hc : C ≤ H := h ▸ le_sup_right
    exact hne (hd.eq_bot_of_le hc))
  have h' := hmax (H ⊔ C) (by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨sup_le hHG hCG,fun w ↦ ?_⟩
    rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree, SimpleGraph.degree, neighborFinset_sup_of_disjoint w hd.symm, Finset.card_disjUnion]
    apply Even.add
    · simpa only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree, SimpleGraph.degree] using hHe w
    · exact even_degree_cycle hp w)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_edgeSet, card_edgeSet] at h'
  exact (Nat.not_lt_of_le h') (Finset.card_lt_card (edgeFinset_strict_mono hbig))

/-- The predicate used on an individual piece. -/
def Piece (X : SimpleGraph V) : Prop := (X.Connected ∧ X.IsRegularOfDegree 2) ∨ X.edgeFinset.card = 1

/-- The desired decomposition with a given upper bound. -/
def Good (G : SimpleGraph V) (k : ℕ) : Prop := ∃ D : Finset G.Subgraph,
    (∀ X ∈ D, Piece X.coe) ∧
      IsDecomposition G D ∧ D.card ≤ k

omit [Fintype V] in
lemma ncard_edgeSet_coe {G : SimpleGraph V} (X : G.Subgraph) [Fintype X.coe.edgeSet] :
    X.coe.edgeFinset.card = X.edgeSet.ncard := by
  rw [edgeFinset_card, Set.fintypeCard_eq_ncard, ← X.image_coe_edgeSet_coe,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

lemma singleton_pieces (G : SimpleGraph V) [Fintype G.edgeSet] : Good G G.edgeFinset.card := by
  classical
  have ex (e : Sym2 V) (h : e ∈ G.edgeSet) : ∃ X : G.Subgraph, X.edgeSet = {e} := by
    induction e using Sym2.ind with
    | _ v w => exact ⟨G.subgraphOfAdj h, edgeSet_subgraphOfAdj h⟩
  let φ (e : G.edgeFinset) := (ex e.val (mem_edgeFinset.mp e.prop)).choose
  have spec (e : G.edgeFinset) : (φ e).edgeSet = {e.val} := (ex e.val (mem_edgeFinset.mp e.prop)).choose_spec
  let D := (Finset.univ : Finset G.edgeFinset).image φ
  refine ⟨D, ?_, ⟨?_,?_⟩,?_⟩
  · intro X hX
    rcases Finset.mem_image.mp hX with ⟨e,_,rfl⟩
    right
    rw [ncard_edgeSet_coe, spec,Set.ncard_singleton]
  · apply Set.pairwiseDisjoint_iff.mpr
    intro X hX Y hY h
    rcases Finset.mem_image.mp hX with ⟨e,_,rfl⟩
    rcases Finset.mem_image.mp hY with ⟨f,_,rfl⟩
    rw [spec, spec] at h
    rcases h with ⟨i,hi,hj⟩
    exact congrArg φ (Subtype.ext (hi.symm.trans hj))
  · ext e
    simp only [D, Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨X, _, he⟩
      exact X.edgeSet_subset he
    · let e' : G.edgeFinset := ⟨e,mem_edgeFinset.mpr h⟩
      exact ⟨φ e', ⟨e',rfl⟩, by simp [spec,e']⟩
  · simpa [D] using (Finset.card_image_le (s := (Finset.univ : Finset G.edgeFinset)) (f := φ))

/-- Extend the ambient graph without changing a subgraph's vertices or edges. -/
def extendSub {A B : SimpleGraph V} (hab : A ≤ B) (X : A.Subgraph) : B.Subgraph where
  verts := X.verts
  Adj := X.Adj
  adj_sub h := hab (X.adj_sub h)
  edge_vert := X.edge_vert
  symm := X.symm

lemma combine {A B : SimpleGraph V} {a b : ℕ} (dis : Disjoint A B) (hA : Good A a) (hB : Good B b) :
    Good (A ⊔ B) (a+b) := by
  classical
  obtain ⟨D₁, good₁, ⟨pw₁, un₁⟩, card₁⟩ := hA
  obtain ⟨D₂, good₂, ⟨pw₂, un₂⟩, card₂⟩ := hB
  let i := extendSub (show A ≤ A ⊔ B from le_sup_left)
  let j := extendSub (show B ≤ A ⊔ B from le_sup_right)
  let D := D₁.image i ∪ D₂.image j
  refine ⟨D, ?_, ⟨?_,?_⟩,?_⟩
  · intro X hX
    rcases Finset.mem_union.mp hX with h|h
    · rcases Finset.mem_image.mp h with ⟨Y,hY,rfl⟩
      exact good₁ _ hY
    · rcases Finset.mem_image.mp h with ⟨Y,hY,rfl⟩
      exact good₂ _ hY
  · have hfold : Disjoint A.edgeSet B.edgeSet := disjoint_edgeSet.mpr dis
    apply Set.pairwiseDisjoint_iff.mpr
    intro X hX Y hY
    rcases Finset.mem_union.mp hX with h|h <;> rcases Finset.mem_image.mp h with ⟨U,hU,rfl⟩ <;>
      rcases Finset.mem_union.mp hY with h|h <;> rcases Finset.mem_image.mp h with ⟨W,hW,rfl⟩
    · exact fun hXW ↦ congrArg i (Set.pairwiseDisjoint_iff.mp pw₁ hU hW hXW)
    · rintro ⟨z,hz,hz'⟩
      exact False.elim (Set.disjoint_left.mp hfold (U.edgeSet_subset hz) (W.edgeSet_subset hz'))
    · rintro ⟨z,hz,hz'⟩
      exact False.elim (Set.disjoint_left.mp hfold (W.edgeSet_subset hz') (U.edgeSet_subset hz))
    · exact fun hXW ↦ congrArg j (Set.pairwiseDisjoint_iff.mp pw₂ hU hW hXW)
  · ext z
    simp only [Set.mem_iUnion, edgeSet_sup, Set.mem_union]
    refine ⟨?_,?_⟩
    · rintro ⟨X,hX,hz⟩
      rcases Finset.mem_union.mp hX with h|h <;> rcases Finset.mem_image.mp h with ⟨U,hU,rfl⟩
      · exact Or.inl (U.edgeSet_subset hz)
      · exact Or.inr (U.edgeSet_subset hz)
    · rintro (h|h)
      · rw [← un₁] at h
        simp only [Set.mem_iUnion] at h
        obtain ⟨X,hX,hZ⟩ := h
        exact ⟨i X, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hX),hZ⟩
      · rw [← un₂] at h
        simp only [Set.mem_iUnion] at h
        obtain ⟨X,hX,hZ⟩ := h
        exact ⟨j X, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hX),hZ⟩
  · exact (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_image_le.trans card₁)
      (Finset.card_image_le.trans card₂))

/-- It suffices to bound cycle decompositions of finite **even** graphs. -/
theorem of_even {C : ℕ} (h : ∀ H : SimpleGraph V, (∀ v, Even (H.degree v)) →
    Good H (C * Fintype.card V)) (G : SimpleGraph V) : Good G ((C+1) * Fintype.card V) := by
  classical
  obtain ⟨H, hHG, hH, card⟩ := exists_even (G := G)
  have hh := combine (disjoint_sdiff_self_left : Disjoint (G \ H) H) (singleton_pieces _) (h H hH)
  rw [sdiff_sup_cancel hHG] at hh
  obtain ⟨D, h₁, h₂, h₃⟩ := hh
  refine ⟨D,h₁,h₂,?_⟩
  rw [Nat.add_mul, one_mul, Nat.add_comm]
  exact h₃.trans (Nat.add_le_add_right card _)

universe u

/-- A uniform constant in the even-graph bound yields the asymptotic statement. -/
theorem from_even {C : ℕ}
    (heven : ∀ {U : Type u} [Fintype U] [DecidableEq U] (H : SimpleGraph U),
      (∀ v, Even (H.degree v)) → Good H (C * Fintype.card U)) :
    ∃ f : ℕ → ℝ, (f =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {U : Type u} [Fintype U] [DecidableEq U] (G : SimpleGraph U),
      ∃ D : Finset G.Subgraph, (∀ X ∈ D, Piece X.coe) ∧
        IsDecomposition G D ∧ (D.card : ℝ) ≤ f (Fintype.card U) := by
  refine ⟨fun n ↦ (C+1 : ℝ) * n, (Asymptotics.isBigO_refl _ _).const_mul_left _, ?_⟩
  intro U _ _ G
  obtain ⟨D,h₁,h₂,h₃⟩ := of_even (C := C) heven G
  refine ⟨D,h₁,h₂,?_⟩
  dsimp only
  exact_mod_cast h₃

end Erdos184.Reduction
