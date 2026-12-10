import FormalConjecturesUtil

/-! Scratch lemmas for the parity reduction of the Erdős–Gallai cycle decomposition conjecture. -/
namespace EG184Reduction
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V]

omit [Fintype V] in
private lemma degree_ncard (Q : SimpleGraph V) (v : V) [Fintype (Q.neighborSet v)] :
    Q.degree v = (Q.neighborSet v).ncard := by
  rw [Set.ncard_eq_toFinset_card']; rfl

private lemma neighbors_sdiff_add {F G : SimpleGraph V} (h : F ≤ G) (v : V) :
    ((G \ F).neighborSet v).ncard + (F.neighborSet v).ncard = (G.neighborSet v).ncard := by
  rw [neighborSet_sdiff]
  exact Set.ncard_sdiff_add_ncard_of_subset (show F.neighborSet v ⊆ G.neighborSet v from fun _ hw ↦ h hw)

omit [Fintype V] in
private lemma cycle_even {G : SimpleGraph V} {v : V} {p : G.Walk v v} (hp : p.IsCycle) (w : V) :
    Even (p.toSubgraph.spanningCoe.neighborSet w).ncard := by
  by_cases h : (p.toSubgraph.spanningCoe.neighborSet w).Nonempty
  · rw [hp.isCycles_spanningCoe_toSubgraph h]; decide
  · simp [Set.not_nonempty_iff_eq_empty.mp h]

lemma forest_card (F : SimpleGraph V) (h : F.IsAcyclic) :
    F.edgeFinset.card ≤ Fintype.card V - 1 := by
  classical
  cases isEmpty_or_nonempty V with
  | inl he => simp [Subsingleton.elim F ⊥]
  | inr hn =>
    obtain ⟨T, hFT, _, hT⟩ := (@connected_top V hn).exists_isTree_le_of_le_of_isAcyclic le_top h
    have := Finset.card_le_card (edgeFinset_mono hFT)
    have := hT.card_edgeFinset
    omega

/-- One can discard at most n-1 singleton edges (a forest) to make every degree even. -/
theorem even_remainder (G : SimpleGraph V) :
    ∃ F : SimpleGraph V, F ≤ G ∧ F.IsAcyclic ∧ F.edgeFinset.card ≤ Fintype.card V - 1 ∧
      ∀ v, Even ((G \ F).degree v) := by
  classical
  let P (F : SimpleGraph V) : Prop := F ≤ G ∧ ∀ v, (F.neighborSet v).ncard % 2 = (G.neighborSet v).ncard % 2
  obtain ⟨F, hmin⟩ := exists_minimalFor_of_wellFoundedLT P (fun Q ↦ Q.edgeSet.ncard)
    ⟨G, le_rfl, fun _ ↦ rfl⟩
  have hF : P F := hmin.1
  have haf : F.IsAcyclic := by
    intro v p hp
    let C := p.toSubgraph.spanningCoe
    have hCF : C ≤ F := p.toSubgraph.spanningCoe_le
    have hC : C ≠ ⊥ := ne_bot_iff_exists_adj.mpr ⟨v, p.snd, p.toSubgraph_adj_snd hp.not_nil⟩
    apply hmin.not_prop_of_lt (j := F \ C)
      (Set.ncard_lt_ncard (edgeSet_strict_mono (sdiff_lt hCF hC)))
    refine ⟨sdiff_le.trans hF.1, fun w ↦ ?_⟩
    have hsum := neighbors_sdiff_add hCF w
    have hcw : (C.neighborSet w).ncard % 2 = 0 := Nat.even_iff.mp (cycle_even hp w)
    have hfw := hF.2 w
    omega
  refine ⟨F, hF.1, haf, forest_card F haf, fun v ↦ ?_⟩
  rw [degree_ncard, Nat.even_iff]
  have := neighbors_sdiff_add hF.1 v
  have := hF.2 v
  omega

/-- This abbreviation uses the exact predicate from `Submission.Spec`, without importing either stub. -/
abbrev Piece {U : Type*} [Fintype U] (Q : SimpleGraph U) : Prop :=
  (Q.Connected ∧ Q.IsRegularOfDegree 2) ∨ Q.edgeFinset.card = 1

private def pushSG {U : Type*} {A G : SimpleGraph U} (h : A ≤ G) (H : A.Subgraph) : G.Subgraph where
  verts := H.verts
  Adj := H.Adj
  adj_sub hx := h (H.adj_sub hx)
  edge_vert := H.edge_vert
  symm := H.symm

private lemma card_coe_edges {U : Type*} {A : SimpleGraph U} (H : A.Subgraph) [Fintype H.coe.edgeSet] :
    H.coe.edgeFinset.card = H.edgeSet.ncard := calc
  _ = H.coe.edgeSet.ncard := (Set.ncard_eq_toFinset_card' H.coe.edgeSet).symm
  _ = (Sym2.map (Subtype.val : H.verts → U) '' H.coe.edgeSet).ncard :=
    (Set.InjOn.ncard_image (s := H.coe.edgeSet) (Sym2.map.injective Subtype.val_injective).injOn).symm
  _ = H.edgeSet.ncard := congrArg Set.ncard H.image_coe_edgeSet_coe

/-- Add the discarded edges back as singletons without breaking exact edge-disjointness. -/
lemma extend_by_edges {F G : SimpleGraph V} (hF : F ≤ G) {D : Finset (G \ F).Subgraph}
    (hpiece : ∀ H ∈ D, Piece H.coe) (hd : IsDecomposition (G \ F) D) :
    ∃ L : Finset G.Subgraph, (∀ H ∈ L, Piece H.coe) ∧ IsDecomposition G L ∧
      L.card ≤ D.card + F.edgeFinset.card := by
  classical
  let lift : (G \ F).Subgraph → G.Subgraph := pushSG (sdiff_le : G \ F ≤ G)
  have singleton_for (e : F.edgeSet) : ∃ H : G.Subgraph, H.edgeSet = {e.val} := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | h v w => exact ⟨G.subgraphOfAdj (hF he), edgeSet_subgraphOfAdj (hF he)⟩
  choose one hs using singleton_for
  let K : D ⊕ F.edgeSet → G.Subgraph := Sum.elim (fun H ↦ lift H) one
  let L := Finset.univ.image K
  have mem (H : G.Subgraph) : H ∈ L ↔ ∃ i, K i = H := by simp [L]
  have left (H : D) : (K (.inl H)).edgeSet = H.val.edgeSet := rfl
  have right (e : F.edgeSet) : (K (.inr e)).edgeSet = {e.val} := hs e
  have cross (H : D) (e : F.edgeSet) : Disjoint (K (.inl H)).edgeSet (K (.inr e)).edgeSet := by
    rw [left, right, Set.disjoint_singleton_right]
    intro he
    have hg := H.val.edgeSet_subset he
    rw [edgeSet_sdiff] at hg
    exact hg.2 e.property
  refine ⟨L, ?_, ⟨?_, ?_⟩, (Finset.card_image_le.trans ?_)⟩
  · intro H hH
    obtain ⟨i, rfl⟩ := (mem H).1 hH
    cases i with
    | inl H => exact hpiece H H.property
    | inr e => right; rw [card_coe_edges, right, Set.ncard_singleton]
  · intro H hH J hJ hHJ
    change Disjoint H.edgeSet J.edgeSet
    obtain ⟨i, rfl⟩ := (mem _).1 hH
    obtain ⟨j, rfl⟩ := (mem _).1 hJ
    cases i with
    | inl a => cases j with
      | inl b => exact hd.1 a.2 b.2 (fun hab ↦ hHJ (congrArg lift hab))
      | inr b => exact cross a b
    | inr a => cases j with
      | inl b => exact (cross b a).symm
      | inr b =>
        rw [right, right, Set.disjoint_singleton]
        exact fun hab ↦ hHJ (congrArg one (Subtype.ext hab))
  · ext e; simp only [Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨H, _, he⟩ ↦ H.edgeSet_subset he, fun he ↦ ?_⟩
    by_cases h : e ∈ F.edgeSet
    · let i : D ⊕ F.edgeSet := .inr ⟨e, h⟩
      exact ⟨K i, (mem _).2 ⟨i, rfl⟩, by rw [show i = .inr ⟨e, h⟩ from rfl, right]; rfl⟩
    · have hres : e ∈ (G \ F).edgeSet := by rw [edgeSet_sdiff]; exact ⟨he, h⟩
      rw [← hd.2] at hres
      simp only [Set.mem_iUnion, exists_prop] at hres
      obtain ⟨H, hH, hres⟩ := hres
      let i : D ⊕ F.edgeSet := .inl ⟨H, hH⟩
      exact ⟨K i, (mem _).2 ⟨i, rfl⟩, hres⟩
  · simp [F.card_edgeSet]

universe u
open Filter

/-- A shorthand for the decomposition requirement, independent of any unproved declaration. -/
abbrev Budget {U : Type*} [Fintype U] (G : SimpleGraph U) (b : ℝ) : Prop :=
  ∃ D : Finset G.Subgraph,
    (∀ H ∈ D, Piece H.coe) ∧ IsDecomposition G D ∧ (D.card : ℝ) ≤ b

/-- LHS is definitionally the specification; RHS need only handle graphs with all degrees even.
The RHS permits single edges as well as cycles. Neither side is proved unconditionally. -/
theorem statement_iff_even :
    (∃ f : ℕ → ℝ, (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {U : Type u} [Fintype U] [DecidableEq U] (G : SimpleGraph U), Budget G (f (Fintype.card U))) ↔
    (∃ f : ℕ → ℝ, (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {U : Type u} [Fintype U] [DecidableEq U] (G : SimpleGraph U),
        (∀ v, Even (G.degree v)) → Budget G (f (Fintype.card U))) := by
  constructor
  · rintro ⟨f, hf, hg⟩
    exact ⟨f, hf, fun G _ ↦ hg G⟩
  · rintro ⟨f, hf, hg⟩
    refine ⟨fun n ↦ f n + n, hf.add (Asymptotics.isBigO_refl _ _), ?_⟩
    intro U _ _ G
    obtain ⟨F, hF, _, hc, he⟩ := even_remainder G
    obtain ⟨D, hD, hd, hb⟩ := hg (G \ F) (fun v ↦ by simpa only [degree_ncard] using he v)
    obtain ⟨L, hL, hl, hk⟩ := extend_by_edges hF hD hd
    refine ⟨L, hL, hl, ?_⟩
    calc
      (L.card : ℝ) ≤ (D.card : ℝ) + (F.edgeFinset.card : ℝ) := by exact_mod_cast hk
      _ ≤ f (Fintype.card U) + (Fintype.card U : ℝ) := add_le_add hb (by exact_mod_cast hc.trans (Nat.sub_le ..))

#print axioms even_remainder
#print axioms extend_by_edges
#print axioms statement_iff_even
end EG184Reduction
