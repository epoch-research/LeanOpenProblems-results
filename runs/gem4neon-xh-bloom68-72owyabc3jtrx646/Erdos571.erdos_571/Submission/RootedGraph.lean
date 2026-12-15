import FormalConjecturesUtil

/-!
# Rooted Bipartite Graphs, Blowups, and the Unified `Ψ^{(k)}_*` Operator

This file defines:
* `BipartiteGraph` and `RootedBipartiteGraph` (connected, bipartite, nonempty independent root set,
  both sides containing non-roots).
* Balancedness `IsBalanced` (`e(S) / |S| ≥ e(F) / |V \ R|`, expressed in `ℕ` without division).
* The rooted `t`-blowup `blowup F t` (`F^t`), with bipartiteness and connectedness.
* The unified operator `psiStar k hk F` (`Ψ^{(k)}_*(F)` for `k ≥ 1`) and full operator
  `psiFull k hk H` (`Ψ^{(k)}(H)` for `k ≥ 1`), preserving all invariants and balancedness,
  with `(psiStar k hk F).blowup t ⊑ psiFull k hk (F.blowupBipartite t)`.
* The base case `baseP3` (`ρ = 1`) with `ex(n, baseP3.blowup t) ≤ 2 * t * n`.
* Universal rational generation `rootedForRat a b` for all `0 < a ≤ b`.
-/

open SimpleGraph Finset

namespace Erdos571

/-- A finite connected simple graph equipped with an explicit bipartition `(sideA, sideB)`. -/
structure BipartiteGraph where
  V : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  graph : SimpleGraph V
  [decAdj : DecidableRel graph.Adj]
  sideA : Finset V
  sideB : Finset V
  bipartite_union : sideA ∪ sideB = Finset.univ
  bipartite_disjoint : Disjoint sideA sideB
  bipartite_adj : ∀ u v, graph.Adj u v → (u ∈ sideA ∧ v ∈ sideB) ∨ (u ∈ sideB ∧ v ∈ sideA)
  connected : graph.Connected

attribute [instance] BipartiteGraph.fintypeV BipartiteGraph.decEqV BipartiteGraph.decAdj

namespace BipartiteGraph

lemma mem_sideA_or_sideB (H : BipartiteGraph) (v : H.V) : v ∈ H.sideA ∨ v ∈ H.sideB := by
  have hv : v ∈ H.sideA ∪ H.sideB := by rw [H.bipartite_union]; exact mem_univ v
  exact mem_union.mp hv

lemma not_mem_sideB_of_mem_sideA (H : BipartiteGraph) {v : H.V} (hv : v ∈ H.sideA) :
    v ∉ H.sideB :=
  Finset.disjoint_left.mp H.bipartite_disjoint hv

lemma not_mem_sideA_of_mem_sideB (H : BipartiteGraph) {v : H.V} (hv : v ∈ H.sideB) :
    v ∉ H.sideA :=
  Finset.disjoint_right.mp H.bipartite_disjoint hv

lemma isBipartite (H : BipartiteGraph) : H.graph.IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun v => if v ∈ H.sideA then (0 : Fin 2) else 1) ?_⟩
  intro u v huv
  rcases H.bipartite_adj u v huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · simp [hu, H.not_mem_sideA_of_mem_sideB hv]
  · simp [hv, H.not_mem_sideA_of_mem_sideB hu]

/-- Oriented edges `(u, v)` with `u ∈ sideA`, `v ∈ sideB`, and `graph.Adj u v`. -/
abbrev DirEdge (H : BipartiteGraph) : Type :=
  {p : H.V × H.V // p.1 ∈ H.sideA ∧ p.2 ∈ H.sideB ∧ H.graph.Adj p.1 p.2}

/-- Explicit bijection between `H.DirEdge` and `H.graph.edgeFinset`. -/
noncomputable def dirEdgeEquivEdgeFinset (H : BipartiteGraph) : H.DirEdge ≃ H.graph.edgeFinset where
  toFun e := ⟨s(e.1.1, e.1.2), by
    rw [mem_edgeFinset, mem_edgeSet]
    exact e.2.2.2⟩
  invFun e :=
    let hne : e.1 ∈ H.graph.edgeSet := (mem_edgeFinset).mp e.2
    let p := Classical.choose (Quot.exists_rep e.1)
    have hp : s(p.1, p.2) = e.1 := Classical.choose_spec (Quot.exists_rep e.1)
    have hadj : H.graph.Adj p.1 p.2 := by
      rw [← mem_edgeSet, hp]; exact hne
    if h : p.1 ∈ H.sideA then
      ⟨(p.1, p.2), h, (H.bipartite_adj p.1 p.2 hadj).elim And.right (fun hc => absurd h (H.not_mem_sideA_of_mem_sideB hc.1)), hadj⟩
    else
      ⟨(p.2, p.1),
        (H.bipartite_adj p.1 p.2 hadj).elim (fun hc => absurd hc.1 h) And.right,
        (H.bipartite_adj p.1 p.2 hadj).elim (fun hc => absurd hc.1 h) And.left,
        hadj.symm⟩
  left_inv e := by
    apply Subtype.ext
    dsimp only
    have hrep : s((Classical.choose (Quot.exists_rep (s(e.1.1, e.1.2) : Sym2 H.V))).1,
                  (Classical.choose (Quot.exists_rep (s(e.1.1, e.1.2) : Sym2 H.V))).2) =
                s(e.1.1, e.1.2) :=
      Classical.choose_spec (Quot.exists_rep (s(e.1.1, e.1.2) : Sym2 H.V))
    rcases Sym2.eq_iff.mp hrep with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hA : (Classical.choose (Quot.exists_rep (s(e.1.1, e.1.2) : Sym2 H.V))).1 ∈ H.sideA :=
        h1.symm ▸ e.2.1
      rw [dif_pos hA]
      exact Prod.ext h1 h2
    · have hB : (Classical.choose (Quot.exists_rep (s(e.1.1, e.1.2) : Sym2 H.V))).1 ∈ H.sideB :=
        h1.symm ▸ e.2.2.1
      have hnA : (Classical.choose (Quot.exists_rep (s(e.1.1, e.1.2) : Sym2 H.V))).1 ∉ H.sideA :=
        H.not_mem_sideA_of_mem_sideB hB
      rw [dif_neg hnA]
      exact Prod.ext h2 h1
  right_inv e := by
    apply Subtype.ext
    dsimp only
    have hrep : s((Classical.choose (Quot.exists_rep e.1)).1,
                  (Classical.choose (Quot.exists_rep e.1)).2) = e.1 :=
      Classical.choose_spec (Quot.exists_rep e.1)
    by_cases hA : (Classical.choose (Quot.exists_rep e.1)).1 ∈ H.sideA
    · rw [dif_pos hA]; exact hrep
    · rw [dif_neg hA]; rw [Sym2.eq_swap]; exact hrep

lemma card_dirEdge (H : BipartiteGraph) : Fintype.card H.DirEdge = H.graph.edgeFinset.card := by
  rw [Fintype.card_congr H.dirEdgeEquivEdgeFinset, Fintype.card_coe]

end BipartiteGraph

/-- A connected bipartite rooted graph satisfying the structural invariant `ℐ`:
nonempty independent root set `roots`, and non-roots present on both sides `sideA` and `sideB`. -/
structure RootedBipartiteGraph extends BipartiteGraph where
  roots : Finset V
  roots_nonempty : roots.Nonempty
  roots_indep : ∀ u ∈ roots, ∀ v ∈ roots, ¬ graph.Adj u v
  nonrootsA_nonempty : (sideA \ roots).Nonempty
  nonrootsB_nonempty : (sideB \ roots).Nonempty

namespace RootedBipartiteGraph

instance (F : RootedBipartiteGraph) : Fintype F.V := F.fintypeV
instance (F : RootedBipartiteGraph) : DecidableEq F.V := F.decEqV
instance (F : RootedBipartiteGraph) : DecidableRel F.graph.Adj := F.decAdj

def nonroots (F : RootedBipartiteGraph) : Finset F.V := Finset.univ \ F.roots

def edgeCount (F : RootedBipartiteGraph) : ℕ := F.graph.edgeFinset.card

/-- Edges of `F` incident to at least one vertex in `S`. -/
def incidentEdges (F : RootedBipartiteGraph) (S : Finset F.V) : Finset (Sym2 F.V) :=
  F.graph.edgeFinset.filter (fun e => ∃ v ∈ S, v ∈ e)

/-- Oriented edges of `F` incident to at least one vertex in `S`. -/
def incidentDirEdges (F : RootedBipartiteGraph) (S : Finset F.V) : Finset F.toBipartiteGraph.DirEdge :=
  Finset.univ.filter (fun e => e.1.1 ∈ S ∨ e.1.2 ∈ S)

lemma card_incidentDirEdges (F : RootedBipartiteGraph) (S : Finset F.V) :
    (F.incidentDirEdges S).card = (F.incidentEdges S).card := by
  refine Finset.card_bij (fun e _ => (F.toBipartiteGraph.dirEdgeEquivEdgeFinset e).1) ?_ ?_ ?_
  · intro e he
    simp only [incidentDirEdges, mem_filter, mem_univ, true_and] at he
    simp only [incidentEdges, mem_filter]
    refine ⟨(F.toBipartiteGraph.dirEdgeEquivEdgeFinset e).2, ?_⟩
    rcases he with h1 | h2
    · exact ⟨e.1.1, h1, Sym2.mem_mk_left _ _⟩
    · exact ⟨e.1.2, h2, Sym2.mem_mk_right _ _⟩
  · intro e₁ _ e₂ _ h
    exact F.toBipartiteGraph.dirEdgeEquivEdgeFinset.injective (Subtype.ext h)
  · intro e he
    simp only [incidentEdges, mem_filter] at he
    let d := F.toBipartiteGraph.dirEdgeEquivEdgeFinset.symm ⟨e, he.1⟩
    refine ⟨d, ?_, ?_⟩
    · simp only [incidentDirEdges, mem_filter, mem_univ, true_and]
      have hd : (F.toBipartiteGraph.dirEdgeEquivEdgeFinset d).1 = e := by
        simp [d]
      rcases he.2 with ⟨v, hvS, hve⟩
      rw [← hd] at hve
      change v ∈ s(d.1.1, d.1.2) at hve
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact Or.inl hvS
      · exact Or.inr hvS
    · simp [d]

lemma nonroots_eq_union (F : RootedBipartiteGraph) :
    F.nonroots = (F.sideA \ F.roots) ∪ (F.sideB \ F.roots) := by
  ext v
  simp only [nonroots, mem_sdiff, mem_univ, true_and, mem_union]
  constructor
  · intro hv
    rcases F.toBipartiteGraph.mem_sideA_or_sideB v with hA | hB
    · exact Or.inl ⟨hA, hv⟩
    · exact Or.inr ⟨hB, hv⟩
  · rintro (⟨_, hv⟩ | ⟨_, hv⟩) <;> exact hv

lemma nonroots_card_pos (F : RootedBipartiteGraph) : 0 < F.nonroots.card := by
  obtain ⟨u, hu⟩ := F.nonrootsA_nonempty
  refine Finset.card_pos.mpr ⟨u, ?_⟩
  rw [F.nonroots_eq_union]
  exact mem_union_left _ hu

lemma edgeCount_pos (F : RootedBipartiteGraph) : 0 < F.edgeCount := by
  obtain ⟨r, hr⟩ := F.roots_nonempty
  obtain ⟨u, hu⟩ := F.nonrootsA_nonempty
  have hne : r ≠ u := fun h => (mem_sdiff.mp hu).2 (h ▸ hr)
  obtain ⟨p⟩ := F.connected r u
  cases p with
  | nil => exact absurd rfl hne
  | cons hadj _ =>
    exact Finset.card_pos.mpr ⟨s(r, _), by rw [mem_edgeFinset, mem_edgeSet]; exact hadj⟩

lemma incidentEdges_nonroots (F : RootedBipartiteGraph) :
    F.incidentEdges F.nonroots = F.graph.edgeFinset := by
  ext e
  simp only [incidentEdges, mem_filter, and_iff_left_iff_imp]
  intro he
  rw [mem_edgeFinset] at he
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeSet] at he
    by_cases hu : u ∈ F.roots
    · have hv : v ∉ F.roots := fun hv => F.roots_indep u hu v hv he
      exact ⟨v, by simp [nonroots, hv], Sym2.mem_mk_right _ _⟩
    · exact ⟨u, by simp [nonroots, hu], Sym2.mem_mk_left _ _⟩

/-- Balancedness of `(F, R)`: for every nonempty `S ⊆ V(F) \ R`, `e(F) / |V \ R| ≤ e_F(S) / |S|`. -/
def IsBalanced (F : RootedBipartiteGraph) : Prop :=
  ∀ S : Finset F.V, S ⊆ F.nonroots → S.Nonempty →
    F.edgeCount * S.card ≤ (F.incidentEdges S).card * F.nonroots.card

/-- Density of `F` is at least `1` (`|V \ R| ≤ e(F)`). -/
def DensityGeOne (F : RootedBipartiteGraph) : Prop :=
  F.nonroots.card ≤ F.edgeCount

/- ### Rooted `t`-blowup `F^t` -/

/-- Vertex type of the rooted `t`-blowup `F^t`: shared roots plus `t` disjoint copies of non-roots. -/
abbrev BlowupVert (F : RootedBipartiteGraph) (t : ℕ) : Type :=
  {v : F.V // v ∈ F.roots} ⊕ (Fin t × {v : F.V // v ∉ F.roots})

/-- Forgetful projection from `BlowupVert F t` to `F.V`. -/
def blowupProj {F : RootedBipartiteGraph} {t : ℕ} : BlowupVert F t → F.V
  | Sum.inl r => r.1
  | Sum.inr (_, u) => u.1

/-- Adjacency in the rooted `t`-blowup `F^t`. -/
def blowupAdj (F : RootedBipartiteGraph) (t : ℕ) : BlowupVert F t → BlowupVert F t → Prop
  | Sum.inl _, Sum.inl _ => False
  | Sum.inl r, Sum.inr (_, u) => F.graph.Adj r.1 u.1
  | Sum.inr (_, u), Sum.inl r => F.graph.Adj u.1 r.1
  | Sum.inr (i, u), Sum.inr (j, v) => i = j ∧ F.graph.Adj u.1 v.1

instance (F : RootedBipartiteGraph) (t : ℕ) : DecidableRel (blowupAdj F t) := by
  intro x y
  cases x <;> cases y <;> unfold blowupAdj <;> infer_instance

/-- The rooted `t`-blowup graph `F^t`. -/
def blowup (F : RootedBipartiteGraph) (t : ℕ) : SimpleGraph (BlowupVert F t) where
  Adj := blowupAdj F t
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact False.elim h
    · exact h.symm
    · exact h.symm
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro x h
    cases x with
    | inl r => exact h
    | inr iu => exact F.graph.loopless.irrefl iu.2.1 h.2⟩

instance (F : RootedBipartiteGraph) (t : ℕ) : DecidableRel (F.blowup t).Adj :=
  inferInstanceAs (DecidableRel (blowupAdj F t))

/-- Copy `i` embedding of `F.V` into `BlowupVert F t`. -/
def blowupLayer (F : RootedBipartiteGraph) {t : ℕ} (i : Fin t) (v : F.V) : BlowupVert F t :=
  if hv : v ∈ F.roots then Sum.inl ⟨v, hv⟩ else Sum.inr (i, ⟨v, hv⟩)

lemma blowupLayer_adj (F : RootedBipartiteGraph) {t : ℕ} (i : Fin t) {u v : F.V}
    (h : F.graph.Adj u v) : (F.blowup t).Adj (F.blowupLayer i u) (F.blowupLayer i v) := by
  unfold blowupLayer
  by_cases hu : u ∈ F.roots <;> by_cases hv : v ∈ F.roots
  · exact absurd h (F.roots_indep u hu v hv)
  · simp [hu, hv, blowup, blowupAdj, h]
  · simp [hu, hv, blowup, blowupAdj, h]
  · simp [hu, hv, blowup, blowupAdj, h]

lemma blowup_reachable_layer (F : RootedBipartiteGraph) {t : ℕ} (i : Fin t) (u v : F.V) :
    (F.blowup t).Reachable (F.blowupLayer i u) (F.blowupLayer i v) := by
  obtain ⟨p⟩ := F.connected u v
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hadj _ ih =>
    exact (SimpleGraph.Adj.reachable (F.blowupLayer_adj i hadj)).trans ih

lemma blowup_connected (F : RootedBipartiteGraph) {t : ℕ} (ht : 1 ≤ t) :
    (F.blowup t).Connected := by
  obtain ⟨r, hr⟩ := F.roots_nonempty
  have hne : Nonempty (BlowupVert F t) := ⟨Sum.inl ⟨r, hr⟩⟩
  refine SimpleGraph.Connected.mk ?_
  intro x y
  have htoR : ∀ z : BlowupVert F t, (F.blowup t).Reachable z (Sum.inl ⟨r, hr⟩) := by
    intro z
    cases z with
    | inl r' =>
      let i0 : Fin t := ⟨0, ht⟩
      have h1 : F.blowupLayer i0 r'.1 = Sum.inl r' := by
        simp [blowupLayer, r'.2]
      have h2 : F.blowupLayer i0 r = Sum.inl ⟨r, hr⟩ := by
        simp [blowupLayer, hr]
      rw [← h1, ← h2]
      exact F.blowup_reachable_layer i0 r'.1 r
    | inr iu =>
      have h1 : F.blowupLayer iu.1 iu.2.1 = Sum.inr iu := by
        simp [blowupLayer, iu.2.2]
      have h2 : F.blowupLayer iu.1 r = Sum.inl ⟨r, hr⟩ := by
        simp [blowupLayer, hr]
      rw [← h1, ← h2]
      exact F.blowup_reachable_layer iu.1 iu.2.1 r
  exact (htoR x).trans (htoR y).symm

/-- `F^t` packaged as a `BipartiteGraph` (for `t ≥ 1`). -/
abbrev blowupBipartite (F : RootedBipartiteGraph) (t : ℕ) (ht : 1 ≤ t) : BipartiteGraph where
  V := BlowupVert F t
  graph := F.blowup t
  sideA := Finset.univ.filter (fun x => blowupProj x ∈ F.sideA)
  sideB := Finset.univ.filter (fun x => blowupProj x ∈ F.sideB)
  bipartite_union := by
    ext x
    simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact F.toBipartiteGraph.mem_sideA_or_sideB (blowupProj x)
  bipartite_disjoint := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [mem_filter, mem_univ, true_and] at hxA hxB
    exact F.toBipartiteGraph.not_mem_sideB_of_mem_sideA hxA hxB
  bipartite_adj := by
    intro x y hxy
    have hadj : F.graph.Adj (blowupProj x) (blowupProj y) := by
      cases x <;> cases y
      · exact False.elim hxy
      · exact hxy
      · exact hxy
      · exact hxy.2
    simpa [mem_filter, mem_univ, true_and] using F.bipartite_adj _ _ hadj
  connected := F.blowup_connected ht

lemma blowup_isBipartite (F : RootedBipartiteGraph) (t : ℕ) (ht : 1 ≤ t) :
    (F.blowup t).IsBipartite :=
  (F.blowupBipartite t ht).isBipartite

end RootedBipartiteGraph

/- ### The Unified Operators `Ψ^{(k)}(H)` and `Ψ^{(k)}_*(F)` for all `k ≥ 1` -/

/-- Vertex type for `Ψ^{(k)}(H)` and `Ψ^{(k)}_*(F)`:
original vertices, `k - 1` internal vertices per oriented edge, plus two hubs `w_1 = false`, `w_2 = true`. -/
abbrev PsiVert (V E : Type) (k : ℕ) : Type :=
  V ⊕ (E × Fin (k - 1)) ⊕ Bool

/-- Adjacency in `Ψ^{(k)}` parameterized by subsets `hubA ⊆ sideA` and `hubB ⊆ sideB`
that connect to `w_1` and `w_2` respectively. -/
def psiAdj (H : BipartiteGraph) (k : ℕ) (hubA hubB : Finset H.V) :
    PsiVert H.V H.DirEdge k → PsiVert H.V H.DirEdge k → Prop
  | Sum.inl u, Sum.inl v => k = 1 ∧ H.graph.Adj u v
  | Sum.inl u, Sum.inr (Sum.inl (e, i)) =>
      2 ≤ k ∧ ((u = e.1.1 ∧ i.val = 0) ∨ (u = e.1.2 ∧ i.val + 2 = k))
  | Sum.inr (Sum.inl (e, i)), Sum.inl u =>
      2 ≤ k ∧ ((u = e.1.1 ∧ i.val = 0) ∨ (u = e.1.2 ∧ i.val + 2 = k))
  | Sum.inr (Sum.inl (e₁, i)), Sum.inr (Sum.inl (e₂, j)) =>
      e₁ = e₂ ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)
  | Sum.inl u, Sum.inr (Sum.inr false) => u ∈ hubA
  | Sum.inr (Sum.inr false), Sum.inl u => u ∈ hubA
  | Sum.inl v, Sum.inr (Sum.inr true) => v ∈ hubB
  | Sum.inr (Sum.inr true), Sum.inl v => v ∈ hubB
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => False
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => False
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => False

instance (H : BipartiteGraph) (k : ℕ) (hubA hubB : Finset H.V) :
    DecidableRel (psiAdj H k hubA hubB) := by
  intro x y
  rcases x with u | (⟨e, i⟩ | b) <;> rcases y with v | (⟨e', j⟩ | b')
  all_goals try cases b
  all_goals try cases b'
  all_goals unfold psiAdj; infer_instance

/-- The graph `Ψ^{(k)}` with hub neighborhoods `hubA` and `hubB`. -/
def psiGraph (H : BipartiteGraph) (k : ℕ) (hubA hubB : Finset H.V) :
    SimpleGraph (PsiVert H.V H.DirEdge k) where
  Adj := psiAdj H k hubA hubB
  symm := ⟨by
    intro x y h
    rcases x with u | (⟨e, i⟩ | b) <;> rcases y with v | (⟨e', j⟩ | b')
    all_goals try cases b
    all_goals try cases b'
    all_goals dsimp only [psiAdj] at h ⊢
    all_goals try exact h
    · exact ⟨h.1, h.2.symm⟩
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro x h
    rcases x with u | (⟨e, i⟩ | b)
    · exact H.graph.loopless.irrefl u h.2
    · exact (by omega : ¬ (i.val + 1 = i.val ∨ i.val + 1 = i.val)) h.2
    · cases b <;> exact h⟩

instance (H : BipartiteGraph) (k : ℕ) (hubA hubB : Finset H.V) :
    DecidableRel (psiGraph H k hubA hubB).Adj :=
  inferInstanceAs (DecidableRel (psiAdj H k hubA hubB))

/-- The full operator `Ψ^{(k)}(H)`: `w_1` connects to all of `H.sideA`, `w_2` to all of `H.sideB`. -/
def psiFull (k : ℕ) (H : BipartiteGraph) : SimpleGraph (PsiVert H.V H.DirEdge k) :=
  psiGraph H k H.sideA H.sideB

/-- Bipartition side A predicate for `Ψ^{(k)}`:
* if `k` is even: original vertices `A ∪ B`, and internal vertices `z_{e, r}` (`r = i+1`) with `r` even (i.e. `i` odd);
* if `k` is odd: `sideA`, `w_2 = true`, and internal vertices `z_{e, r}` with `r` even (i.e. `i` odd). -/
def psiInSideA (H : BipartiteGraph) (k : ℕ) : PsiVert H.V H.DirEdge k → Prop
  | Sum.inl u => Even k ∨ u ∈ H.sideA
  | Sum.inr (Sum.inl (_, i)) => Odd i.val
  | Sum.inr (Sum.inr false) => False
  | Sum.inr (Sum.inr true) => Odd k

instance (H : BipartiteGraph) (k : ℕ) : DecidablePred (psiInSideA H k) := by
  intro x
  rcases x with u | (⟨e, i⟩ | b)
  · unfold psiInSideA; infer_instance
  · unfold psiInSideA; infer_instance
  · cases b <;> unfold psiInSideA <;> infer_instance

lemma psiGraph_bipartite_adj (H : BipartiteGraph) (k : ℕ) (hk : 1 ≤ k)
    (hubA hubB : Finset H.V) (hA : hubA ⊆ H.sideA) (hB : hubB ⊆ H.sideB)
    (x y : PsiVert H.V H.DirEdge k) (hxy : (psiGraph H k hubA hubB).Adj x y) :
    (psiInSideA H k x ∧ ¬ psiInSideA H k y) ∨ (¬ psiInSideA H k x ∧ psiInSideA H k y) := by
  rcases x with u | (⟨e, i⟩ | b) <;> rcases y with v | (⟨e', j⟩ | b')
  all_goals try cases b
  all_goals try cases b'
  all_goals dsimp only [psiGraph, psiAdj, psiInSideA] at hxy ⊢
  · -- inl u, inl v (k = 1)
    rcases hxy with ⟨rfl, huv⟩
    have hnot : ¬ Even 1 := by decide
    rcases H.bipartite_adj u v huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨Or.inr hu, by simp [hnot, H.not_mem_sideA_of_mem_sideB hv]⟩
    · exact Or.inr ⟨by simp [hnot, H.not_mem_sideA_of_mem_sideB hu], Or.inr hv⟩
  · -- inl u, internal (e', j)
    rcases hxy with ⟨hk2, ⟨rfl, hj0⟩ | ⟨rfl, hjk⟩⟩
    · have hA1 : e'.1.1 ∈ H.sideA := e'.2.1
      have hnotOdd : ¬ Odd j.val := by rw [hj0]; decide
      exact Or.inl ⟨Or.inr hA1, hnotOdd⟩
    · have hB2 : e'.1.2 ∈ H.sideB := e'.2.2.1
      have hnA2 : e'.1.2 ∉ H.sideA := H.not_mem_sideA_of_mem_sideB hB2
      rcases Nat.even_or_odd k with hkE | hkO
      · have hjE : Even j.val := by
          obtain ⟨m, hm⟩ := hkE
          exact ⟨m - 1, by omega⟩
        exact Or.inl ⟨Or.inl hkE, Nat.not_odd_iff_even.mpr hjE⟩
      · have hjO : Odd j.val := by
          obtain ⟨m, hm⟩ := hkO
          exact ⟨m - 1, by omega⟩
        exact Or.inr ⟨by simp [Nat.not_even_iff_odd.mpr hkO, hnA2], hjO⟩
  · -- inl u, false (w_1)
    exact Or.inl ⟨Or.inr (hA hxy), id⟩
  · -- inl u, true (w_2)
    have hnA : u ∉ H.sideA := H.not_mem_sideA_of_mem_sideB (hB hxy)
    rcases Nat.even_or_odd k with hkE | hkO
    · exact Or.inl ⟨Or.inl hkE, Nat.not_odd_iff_even.mpr hkE⟩
    · exact Or.inr ⟨by simp [Nat.not_even_iff_odd.mpr hkO, hnA], hkO⟩
  · -- internal (e, i), inl v
    rcases hxy with ⟨hk2, ⟨rfl, hi0⟩ | ⟨rfl, hik⟩⟩
    · have hA1 : e.1.1 ∈ H.sideA := e.2.1
      have hnotOdd : ¬ Odd i.val := by rw [hi0]; decide
      exact Or.inr ⟨hnotOdd, Or.inr hA1⟩
    · have hB2 : e.1.2 ∈ H.sideB := e.2.2.1
      have hnA2 : e.1.2 ∉ H.sideA := H.not_mem_sideA_of_mem_sideB hB2
      rcases Nat.even_or_odd k with hkE | hkO
      · have hiE : Even i.val := by
          obtain ⟨m, hm⟩ := hkE
          exact ⟨m - 1, by omega⟩
        exact Or.inr ⟨Nat.not_odd_iff_even.mpr hiE, Or.inl hkE⟩
      · have hiO : Odd i.val := by
          obtain ⟨m, hm⟩ := hkO
          exact ⟨m - 1, by omega⟩
        exact Or.inl ⟨hiO, by simp [Nat.not_even_iff_odd.mpr hkO, hnA2]⟩
  · -- internal (e, i), internal (e', j)
    rcases hxy with ⟨_, h1 | h2⟩
    · rcases Nat.even_or_odd i.val with hiE | hiO
      · exact Or.inr ⟨Nat.not_odd_iff_even.mpr hiE, by obtain ⟨m, hm⟩ := hiE; exact ⟨m, by omega⟩⟩
      · exact Or.inl ⟨hiO, Nat.not_odd_iff_even.mpr (by obtain ⟨m, hm⟩ := hiO; exact ⟨m + 1, by omega⟩)⟩
    · rcases Nat.even_or_odd j.val with hjE | hjO
      · exact Or.inl ⟨by obtain ⟨m, hm⟩ := hjE; exact ⟨m, by omega⟩, Nat.not_odd_iff_even.mpr hjE⟩
      · exact Or.inr ⟨Nat.not_odd_iff_even.mpr (by obtain ⟨m, hm⟩ := hjO; exact ⟨m + 1, by omega⟩), hjO⟩
  · -- false (w_1), inl v
    exact Or.inr ⟨id, Or.inr (hA hxy)⟩
  · -- true (w_2), inl v
    have hnA : v ∉ H.sideA := H.not_mem_sideA_of_mem_sideB (hB hxy)
    rcases Nat.even_or_odd k with hkE | hkO
    · exact Or.inr ⟨Nat.not_odd_iff_even.mpr hkE, Or.inl hkE⟩
    · exact Or.inl ⟨hkO, by simp [Nat.not_even_iff_odd.mpr hkO, hnA]⟩

lemma psiGraph_reachable_internal (H : BipartiteGraph) (k : ℕ) (hk : 2 ≤ k)
    (hubA hubB : Finset H.V) (e : H.DirEdge) (i : Fin (k - 1)) :
    (psiGraph H k hubA hubB).Reachable (Sum.inl e.1.1) (Sum.inr (Sum.inl (e, i))) := by
  rcases i with ⟨m, hm⟩
  induction m with
  | zero =>
    refine SimpleGraph.Adj.reachable ?_
    exact ⟨hk, Or.inl ⟨rfl, rfl⟩⟩
  | succ m ih =>
    have hm' : m < k - 1 := by omega
    have hstep : (psiGraph H k hubA hubB).Adj
        (Sum.inr (Sum.inl (e, ⟨m, hm'⟩))) (Sum.inr (Sum.inl (e, ⟨m + 1, hm⟩))) :=
      ⟨rfl, Or.inl rfl⟩
    exact (ih hm').trans (SimpleGraph.Adj.reachable hstep)

lemma psiGraph_reachable_edge (H : BipartiteGraph) (k : ℕ) (hk : 1 ≤ k)
    (hubA hubB : Finset H.V) (e : H.DirEdge) :
    (psiGraph H k hubA hubB).Reachable (Sum.inl e.1.1) (Sum.inl e.1.2) := by
  by_cases hk1 : k = 1
  · exact SimpleGraph.Adj.reachable ⟨hk1, e.2.2.2⟩
  · have hk2 : 2 ≤ k := by omega
    let last : Fin (k - 1) := ⟨k - 2, by omega⟩
    have h1 := psiGraph_reachable_internal H k hk2 hubA hubB e last
    have h2 : (psiGraph H k hubA hubB).Adj (Sum.inr (Sum.inl (e, last))) (Sum.inl e.1.2) :=
      ⟨hk2, Or.inr ⟨rfl, by simp [last]; omega⟩⟩
    exact h1.trans (SimpleGraph.Adj.reachable h2)

lemma psiGraph_reachable_orig (H : BipartiteGraph) (k : ℕ) (hk : 1 ≤ k)
    (hubA hubB : Finset H.V) (u v : H.V) :
    (psiGraph H k hubA hubB).Reachable (Sum.inl u) (Sum.inl v) := by
  obtain ⟨p⟩ := H.connected u v
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab _ ih =>
    have hstep : (psiGraph H k hubA hubB).Reachable (Sum.inl a) (Sum.inl b) := by
      rcases H.bipartite_adj a b hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact psiGraph_reachable_edge H k hk hubA hubB ⟨(a, b), ha, hb, hab⟩
      · exact (psiGraph_reachable_edge H k hk hubA hubB ⟨(b, a), hb, ha, hab.symm⟩).symm
    exact hstep.trans ih

lemma psiGraph_connected (H : BipartiteGraph) (k : ℕ) (hk : 1 ≤ k)
    (hubA hubB : Finset H.V) (hA_ne : hubA.Nonempty) (hB_ne : hubB.Nonempty) :
    (psiGraph H k hubA hubB).Connected := by
  obtain ⟨u₀, hu₀⟩ := hA_ne
  obtain ⟨v₀, hv₀⟩ := hB_ne
  have hne : Nonempty (PsiVert H.V H.DirEdge k) := ⟨Sum.inl u₀⟩
  refine SimpleGraph.Connected.mk ?_
  have hto : ∀ x : PsiVert H.V H.DirEdge k,
      (psiGraph H k hubA hubB).Reachable (Sum.inl u₀) x := by
    intro x
    rcases x with u | (⟨e, i⟩ | b)
    · exact psiGraph_reachable_orig H k hk hubA hubB u₀ u
    · have hk2 : 2 ≤ k := by have := i.isLt; omega
      exact (psiGraph_reachable_orig H k hk hubA hubB u₀ e.1.1).trans
        (psiGraph_reachable_internal H k hk2 hubA hubB e i)
    · cases b with
      | false =>
        exact SimpleGraph.Adj.reachable hu₀
      | true =>
        exact (psiGraph_reachable_orig H k hk hubA hubB u₀ v₀).trans
          (SimpleGraph.Adj.reachable hv₀)
  intro x y
  exact (hto x).symm.trans (hto y)

/- ### The Rooted Operator `Ψ^{(k)}_*(F)` -/

/-- The rooted operator `Ψ^{(k)}_*(F)` for `k ≥ 1`. -/
abbrev psiStar (k : ℕ) (hk : 1 ≤ k) (F : RootedBipartiteGraph) : RootedBipartiteGraph where
  V := PsiVert F.V F.toBipartiteGraph.DirEdge k
  graph := psiGraph F.toBipartiteGraph k (F.sideA \ F.roots) (F.sideB \ F.roots)
  sideA := Finset.univ.filter (psiInSideA F.toBipartiteGraph k)
  sideB := Finset.univ.filter (fun x => ¬ psiInSideA F.toBipartiteGraph k x)
  bipartite_union := by
    ext x; simp [em]
  bipartite_disjoint := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact h2 h1
  bipartite_adj := by
    intro x y hxy
    simpa [mem_filter, mem_univ, true_and] using
      psiGraph_bipartite_adj F.toBipartiteGraph k hk (F.sideA \ F.roots) (F.sideB \ F.roots)
        sdiff_subset sdiff_subset x y hxy
  connected := psiGraph_connected F.toBipartiteGraph k hk
    (F.sideA \ F.roots) (F.sideB \ F.roots) F.nonrootsA_nonempty F.nonrootsB_nonempty
  roots := (F.roots.image Sum.inl) ∪ {Sum.inr (Sum.inr false), Sum.inr (Sum.inr true)}
  roots_nonempty := ⟨Sum.inr (Sum.inr false), by simp⟩
  roots_indep := by
    intro x hx y hy hxy
    simp only [mem_union, mem_image, mem_insert, mem_singleton] at hx hy
    rcases hx with ⟨u, hu, rfl⟩ | rfl | rfl <;> rcases hy with ⟨v, hv, rfl⟩ | rfl | rfl
    · exact F.roots_indep u hu v hv hxy.2
    · exact (mem_sdiff.mp hxy).2 hu
    · exact (mem_sdiff.mp hxy).2 hu
    · exact (mem_sdiff.mp hxy).2 hv
    · exact hxy
    · exact hxy
    · exact (mem_sdiff.mp hxy).2 hv
    · exact hxy
    · exact hxy
  nonrootsA_nonempty := by
    obtain ⟨u, hu⟩ := F.nonrootsA_nonempty
    refine ⟨Sum.inl u, ?_⟩
    rw [mem_sdiff, mem_filter]
    refine ⟨⟨mem_univ _, Or.inr (mem_sdiff.mp hu).1⟩, ?_⟩
    intro hmem
    rcases mem_union.mp hmem with h1 | h2
    · rcases mem_image.mp h1 with ⟨r, hr, hrEq⟩
      exact (mem_sdiff.mp hu).2 (Sum.inl.inj hrEq ▸ hr)
    · simp at h2
  nonrootsB_nonempty := by
    rcases Nat.even_or_odd k with hkE | hkO
    · have hk2 : 2 ≤ k := by obtain ⟨m, hm⟩ := hkE; omega
      have hne : 0 < Fintype.card F.toBipartiteGraph.DirEdge := by
        rw [F.toBipartiteGraph.card_dirEdge]; exact F.edgeCount_pos
      obtain ⟨e⟩ := Fintype.card_pos_iff.mp hne
      let i0 : Fin (k - 1) := ⟨0, by omega⟩
      refine ⟨Sum.inr (Sum.inl (e, i0)), ?_⟩
      rw [mem_sdiff, mem_filter]
      refine ⟨⟨mem_univ _, by simp [psiInSideA, i0]⟩, ?_⟩
      intro hmem
      rcases mem_union.mp hmem with h1 | h2
      · rcases mem_image.mp h1 with ⟨_, _, h⟩; cases h
      · simp at h2
    · obtain ⟨v, hv⟩ := F.nonrootsB_nonempty
      refine ⟨Sum.inl v, ?_⟩
      rw [mem_sdiff, mem_filter]
      have hnA : v ∉ F.sideA := F.toBipartiteGraph.not_mem_sideA_of_mem_sideB (mem_sdiff.mp hv).1
      refine ⟨⟨mem_univ _, by simp [psiInSideA, Nat.not_even_iff_odd.mpr hkO, hnA]⟩, ?_⟩
      intro hmem
      rcases mem_union.mp hmem with h1 | h2
      · rcases mem_image.mp h1 with ⟨r, hr, hrEq⟩
        exact (mem_sdiff.mp hv).2 (Sum.inl.inj hrEq ▸ hr)
      · simp at h2

/- ### Exact Vertex/Edge Counts and Balancedness of `Ψ^{(k)}_*(F)` -/

lemma mem_psiStar_roots (k : ℕ) (hk : 1 ≤ k) (F : RootedBipartiteGraph)
    (x : (psiStar k hk F).V) :
    x ∈ (psiStar k hk F).roots ↔
      (∃ r ∈ F.roots, x = Sum.inl r) ∨ x = Sum.inr (Sum.inr false) ∨ x = Sum.inr (Sum.inr true) := by
  change x ∈ (F.roots.image Sum.inl) ∪ {Sum.inr (Sum.inr false), Sum.inr (Sum.inr true)} ↔ _
  simp only [mem_union, mem_image, mem_insert, mem_singleton, eq_comm]

lemma psiStar_nonroots_mem (k : ℕ) (hk : 1 ≤ k) (F : RootedBipartiteGraph)
    (x : (psiStar k hk F).V) :
    x ∈ (psiStar k hk F).nonroots ↔
      (∃ u ∈ F.nonroots, x = Sum.inl u) ∨ (∃ ei, x = Sum.inr (Sum.inl ei)) := by
  rw [RootedBipartiteGraph.nonroots, mem_sdiff]
  simp only [mem_univ, true_and]
  rw [mem_psiStar_roots]
  rcases x with u | (ei | b)
  · simp [RootedBipartiteGraph.nonroots]
  · simp
  · cases b <;> simp

lemma psiStar_nonroots_card (k : ℕ) (hk : 1 ≤ k) (F : RootedBipartiteGraph) :
    (psiStar k hk F).nonroots.card = F.nonroots.card + (k - 1) * F.edgeCount := by
  let S₁ : Finset (psiStar k hk F).V := F.nonroots.image Sum.inl
  let S₂ : Finset (psiStar k hk F).V :=
    Finset.univ.image (fun ei : F.toBipartiteGraph.DirEdge × Fin (k - 1) => Sum.inr (Sum.inl ei))
  have hEq : (psiStar k hk F).nonroots = S₁ ∪ S₂ := by
    ext x
    rw [psiStar_nonroots_mem, mem_union]
    simp only [S₁, S₂, mem_image, mem_univ, true_and, eq_comm]
  have hDisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases mem_image.mp h1 with ⟨u, _, rfl⟩
    rcases mem_image.mp h2 with ⟨ei, _, h⟩
    cases h
  rw [hEq, Finset.card_union_of_disjoint hDisj]
  have h1 : S₁.card = F.nonroots.card :=
    Finset.card_image_of_injective _ Sum.inl_injective
  have h2 : S₂.card = (k - 1) * F.edgeCount := by
    dsimp only [S₂]
    rw [Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inr.inj h)),
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, F.toBipartiteGraph.card_dirEdge,
      RootedBipartiteGraph.edgeCount, mul_comm]
  rw [h1, h2]

/-- Partition edges of `psiStar k hk F` into hub edges (1 per non-root) and subdivided path edges
(`k` per oriented edge of `F`). -/
def psiStarHubEdge (k : ℕ) (hk : 1 ≤ k) (F : RootedBipartiteGraph)
    (u : {v : F.V // v ∈ F.nonroots}) : Sym2 (psiStar k hk F).V :=
  if u.1 ∈ F.sideA then s(Sum.inl u.1, Sum.inr (Sum.inr false))
  else s(Sum.inl u.1, Sum.inr (Sum.inr true))

/-- The `j`-th edge (`j : Fin k`) along the subdivided `k`-path of oriented edge `e`. -/
def psiStarPathEdge (k : ℕ) (hk : 1 ≤ k) (F : RootedBipartiteGraph)
    (e : F.toBipartiteGraph.DirEdge) (j : Fin k) : Sym2 (psiStar k hk F).V :=
  if hk1 : k = 1 then
    s(Sum.inl e.1.1, Sum.inl e.1.2)
  else if hj0 : j.val = 0 then
    s(Sum.inl e.1.1, Sum.inr (Sum.inl (e, ⟨0, by omega⟩)))
  else if hjk : j.val + 1 = k then
    s(Sum.inr (Sum.inl (e, ⟨k - 2, by omega⟩)), Sum.inl e.1.2)
  else
    s(Sum.inr (Sum.inl (e, ⟨j.val - 1, by omega⟩)), Sum.inr (Sum.inl (e, ⟨j.val, by omega⟩)))

lemma psiStarHubEdge_mem (k : ℕ) (hk : 1 ≤ k) (F : RootedBipartiteGraph)
    (u : {v : F.V // v ∈ F.nonroots}) :
    psiStarHubEdge k hk F u ∈ (psiStar k hk F).graph.edgeFinset := by
  rw [mem_edgeFinset]
  have huR : u.1 ∉ F.roots := (mem_sdiff.mp u.2).2
  unfold psiStarHubEdge
  split_ifs with hA
  · rw [mem_edgeSet]; exact mem_sdiff.mpr ⟨hA, huR⟩
  · rw [mem_edgeSet]
    have hB : u.1 ∈ F.sideB := (F.toBipartiteGraph.mem_sideA_or_sideB u.1).resolve_left hA
    exact mem_sdiff.mpr ⟨hB, huR⟩

lemma psiStarPathEdge_mem (k : ℕ) (hk : 1 ≤ k) (F : RootedBipartiteGraph)
    (e : F.toBipartiteGraph.DirEdge) (j : Fin k) :
    psiStarPathEdge k hk F e j ∈ (psiStar k hk F).graph.edgeFinset := by
  rw [mem_edgeFinset]
  unfold psiStarPathEdge
  split_ifs with hk1 hj0 hjk
  · rw [mem_edgeSet]; exact ⟨hk1, e.2.2.2⟩
  · rw [mem_edgeSet]; exact ⟨by omega, Or.inl ⟨rfl, rfl⟩⟩
  · rw [mem_edgeSet]; exact ⟨by omega, Or.inr ⟨rfl, by dsimp; omega⟩⟩
  · rw [mem_edgeSet]; exact ⟨rfl, Or.inl (by dsimp; omega)⟩

open Classical in
/-- Explicit bijection between `({v // v ∈ F.nonroots} ⊕ (DirEdge × Fin k))` and
`(psiStar k hk F).graph.edgeFinset`. -/
lemma psiStar_edgeFinset_eq_disjoint_union (k : ℕ) (hk : 1 ≤ k) (F : RootedBipartiteGraph) :
    let E₁ : Finset (Sym2 (psiStar k hk F).V) :=
      Finset.univ.image (psiStarHubEdge k hk F)
    let E₂ : Finset (Sym2 (psiStar k hk F).V) :=
      Finset.univ.image (fun p : F.toBipartiteGraph.DirEdge × Fin k =>
        psiStarPathEdge k hk F p.1 p.2)
    (psiStar k hk F).graph.edgeFinset = E₁ ∪ E₂ ∧ Disjoint E₁ E₂ ∧
    Function.Injective (psiStarHubEdge k hk F) ∧
    Function.Injective (fun p : F.toBipartiteGraph.DirEdge × Fin k =>
      psiStarPathEdge k hk F p.1 p.2) := by
  intro E₁ E₂
  have hinj1 : Function.Injective (psiStarHubEdge k hk F) := by
    intro u v h
    unfold psiStarHubEdge at h
    split_ifs at h with h1 h2 h2
    all_goals rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Subtype.ext (Sum.inl.inj ha)
    · cases ha
    · cases hb
    · cases ha
    · cases hb
    · cases ha
    · exact Subtype.ext (Sum.inl.inj ha)
    · cases ha
  have hinj2 : Function.Injective (fun p : F.toBipartiteGraph.DirEdge × Fin k =>
      psiStarPathEdge k hk F p.1 p.2) := by
    rintro ⟨e₁, j₁⟩ ⟨e₂, j₂⟩ h
    dsimp only at h
    unfold psiStarPathEdge at h
    by_cases hk1 : k = 1
    · simp only [hk1, dite_true] at h
      have hj : j₁ = j₂ := Fin.ext (by omega)
      subst hj
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext (Subtype.ext (Prod.ext (Sum.inl.inj h1) (Sum.inl.inj h2))) rfl
      · exfalso
        have hA : e₁.1.1 ∈ F.sideA := e₁.2.1
        have hB : e₂.1.2 ∈ F.sideB := e₂.2.2.1
        rw [Sum.inl.inj h1] at hA
        exact F.toBipartiteGraph.not_mem_sideB_of_mem_sideA hA hB
    · simp only [hk1, dite_false] at h
      by_cases h10 : j₁.val = 0 <;> by_cases h20 : j₂.val = 0
      · simp only [h10, h20, dite_true] at h
        rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, _⟩
        · have he : e₁ = e₂ := (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj hb))).1
          exact Prod.ext he (Fin.ext (h10.trans h20.symm))
        · cases ha
      · simp only [h10, h20, dite_true, dite_false] at h
        by_cases h2k : j₂.val + 1 = k
        · simp only [h2k, dite_true] at h
          rcases Sym2.eq_iff.mp h with ⟨ha, _⟩ | ⟨ha, _⟩
          · cases ha
          · exfalso
            have hA : e₁.1.1 ∈ F.sideA := e₁.2.1
            have hB : e₂.1.2 ∈ F.sideB := e₂.2.2.1
            rw [Sum.inl.inj ha] at hA
            exact F.toBipartiteGraph.not_mem_sideB_of_mem_sideA hA hB
        · simp only [h2k, dite_false] at h
          rcases Sym2.eq_iff.mp h with ⟨ha, _⟩ | ⟨ha, _⟩ <;> cases ha
      · simp only [h10, h20, dite_true, dite_false] at h
        by_cases h1k : j₁.val + 1 = k
        · simp only [h1k, dite_true] at h
          rcases Sym2.eq_iff.mp h with ⟨ha, _⟩ | ⟨_, hb⟩
          · cases ha
          · exfalso
            have hA : e₂.1.1 ∈ F.sideA := e₂.2.1
            have hB : e₁.1.2 ∈ F.sideB := e₁.2.2.1
            rw [Sum.inl.inj hb] at hB
            exact F.toBipartiteGraph.not_mem_sideB_of_mem_sideA hA hB
        · simp only [h1k, dite_false] at h
          rcases Sym2.eq_iff.mp h with ⟨ha, _⟩ | ⟨_, hb⟩
          · cases ha
          · cases hb
      · simp only [h10, h20, dite_false] at h
        by_cases h1k : j₁.val + 1 = k <;> by_cases h2k : j₂.val + 1 = k
        · simp only [h1k, h2k, dite_true] at h
          rcases Sym2.eq_iff.mp h with ⟨ha, _⟩ | ⟨ha, _⟩
          · have he : e₁ = e₂ := (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj ha))).1
            have hj : j₁ = j₂ := Fin.ext (by omega)
            exact Prod.ext he hj
          · cases ha
        · simp only [h1k, h2k, dite_true, dite_false] at h
          rcases Sym2.eq_iff.mp h with ⟨_, hb⟩ | ⟨_, hb⟩ <;> cases hb
        · simp only [h1k, h2k, dite_true, dite_false] at h
          rcases Sym2.eq_iff.mp h with ⟨_, hb⟩ | ⟨ha, _⟩
          · cases hb
          · cases ha
        · simp only [h1k, h2k, dite_false] at h
          rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have hpair := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj hb))
            have hval := Fin.mk.inj hpair.2
            exact Prod.ext hpair.1 (Fin.ext hval)
          · have h1 := Fin.mk.inj (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj ha))).2
            have h2 := Fin.mk.inj (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj hb))).2
            omega
  have hDisj : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases mem_image.mp he1 with ⟨u, _, rfl⟩
    rcases mem_image.mp he2 with ⟨⟨d, j⟩, _, h⟩
    unfold psiStarHubEdge psiStarPathEdge at h
    split_ifs at h
    all_goals rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    all_goals try cases ha
    all_goals try cases hb
  have hEq : (psiStar k hk F).graph.edgeFinset = E₁ ∪ E₂ := by
    ext e
    rw [mem_union]
    constructor
    · intro he
      rw [mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet] at he
        rcases x with u | (⟨d, i⟩ | b) <;> rcases y with v | (⟨d', j⟩ | b')
        all_goals try cases b
        all_goals try cases b'
        all_goals (dsimp only [psiStar, psiGraph, psiAdj] at he; try exact he.elim)
        · -- inl u, inl v (k = 1)
          rcases he with ⟨hk1, huv⟩
          right
          rcases F.bipartite_adj u v huv with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
          · refine mem_image.mpr ⟨(⟨(u, v), huA, hvB, huv⟩, ⟨0, hk⟩), mem_univ _, ?_⟩
            simp [psiStarPathEdge, hk1]
          · refine mem_image.mpr ⟨(⟨(v, u), hvA, huB, huv.symm⟩, ⟨0, hk⟩), mem_univ _, ?_⟩
            rw [Sym2.eq_swap]; simp [psiStarPathEdge, hk1]
        · -- inl u, internal (d', j)
          rcases he with ⟨hk2, ⟨rfl, hj0⟩ | ⟨rfl, hjk⟩⟩
          · right
            refine mem_image.mpr ⟨(d', ⟨0, by omega⟩), mem_univ _, ?_⟩
            have hk1 : k ≠ 1 := by omega
            have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
            simp [psiStarPathEdge, hk1, hj]
          · right
            refine mem_image.mpr ⟨(d', ⟨k - 1, by omega⟩), mem_univ _, ?_⟩
            have hk1 : k ≠ 1 := by omega
            have hnz : k - 1 ≠ 0 := by omega
            have hlast : k - 1 + 1 = k := by omega
            have hj : j = ⟨k - 2, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [Sym2.eq_swap]; simp [psiStarPathEdge, hk1, hnz, hlast, hj]
        · -- inl u, w_1
          left
          have huNR : u ∈ F.nonroots := by
            simp [RootedBipartiteGraph.nonroots, (mem_sdiff.mp he).2]
          refine mem_image.mpr ⟨⟨u, huNR⟩, mem_univ _, ?_⟩
          simp [psiStarHubEdge, (mem_sdiff.mp he).1]
        · -- inl u, w_2
          left
          have huNR : u ∈ F.nonroots := by
            simp [RootedBipartiteGraph.nonroots, (mem_sdiff.mp he).2]
          have hnA : u ∉ F.sideA :=
            F.toBipartiteGraph.not_mem_sideA_of_mem_sideB (mem_sdiff.mp he).1
          refine mem_image.mpr ⟨⟨u, huNR⟩, mem_univ _, ?_⟩
          simp [psiStarHubEdge, hnA]
        · -- internal (d, i), inl v
          rcases he with ⟨hk2, ⟨rfl, hi0⟩ | ⟨rfl, hik⟩⟩
          · right
            refine mem_image.mpr ⟨(d, ⟨0, by omega⟩), mem_univ _, ?_⟩
            have hk1 : k ≠ 1 := by omega
            have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
            rw [Sym2.eq_swap]; simp [psiStarPathEdge, hk1, hi]
          · right
            refine mem_image.mpr ⟨(d, ⟨k - 1, by omega⟩), mem_univ _, ?_⟩
            have hk1 : k ≠ 1 := by omega
            have hnz : k - 1 ≠ 0 := by omega
            have hlast : k - 1 + 1 = k := by omega
            have hi : i = ⟨k - 2, by omega⟩ := Fin.ext (by dsimp; omega)
            simp [psiStarPathEdge, hk1, hnz, hlast, hi]
        · -- internal (d, i), internal (d', j)
          rcases he with ⟨rfl, h1 | h2⟩
          · right
            have hk1 : k ≠ 1 := by have := j.isLt; omega
            refine mem_image.mpr ⟨(d, ⟨j.val, by have := j.isLt; omega⟩), mem_univ _, ?_⟩
            have hj0 : j.val ≠ 0 := by omega
            have hjk : j.val + 1 ≠ k := by have := j.isLt; omega
            have hi : i = ⟨j.val - 1, by have := j.isLt; omega⟩ := Fin.ext (by dsimp; omega)
            simp [psiStarPathEdge, hk1, hj0, hjk, hi]
          · right
            have hk1 : k ≠ 1 := by have := i.isLt; omega
            refine mem_image.mpr ⟨(d, ⟨i.val, by have := i.isLt; omega⟩), mem_univ _, ?_⟩
            have hi0 : i.val ≠ 0 := by omega
            have hik : i.val + 1 ≠ k := by have := i.isLt; omega
            have hj : j = ⟨i.val - 1, by have := i.isLt; omega⟩ := Fin.ext (by dsimp; omega)
            rw [Sym2.eq_swap]; simp [psiStarPathEdge, hk1, hi0, hik, hj]
        · -- w_1, inl v
          left
          have hvNR : v ∈ F.nonroots := by
            simp [RootedBipartiteGraph.nonroots, (mem_sdiff.mp he).2]
          refine mem_image.mpr ⟨⟨v, hvNR⟩, mem_univ _, ?_⟩
          rw [Sym2.eq_swap]; simp [psiStarHubEdge, (mem_sdiff.mp he).1]
        · -- w_2, inl v
          left
          have hvNR : v ∈ F.nonroots := by
            simp [RootedBipartiteGraph.nonroots, (mem_sdiff.mp he).2]
          have hnA : v ∉ F.sideA :=
            F.toBipartiteGraph.not_mem_sideA_of_mem_sideB (mem_sdiff.mp he).1
          refine mem_image.mpr ⟨⟨v, hvNR⟩, mem_univ _, ?_⟩
          rw [Sym2.eq_swap]; simp [psiStarHubEdge, hnA]
    · rintro (he1 | he2)
      · rcases mem_image.mp he1 with ⟨u, _, rfl⟩
        exact psiStarHubEdge_mem k hk F u
      · rcases mem_image.mp he2 with ⟨⟨d, j⟩, _, rfl⟩
        exact psiStarPathEdge_mem k hk F d j
  exact ⟨hEq, hDisj, hinj1, hinj2⟩

lemma psiStar_edgeCount (k : ℕ) (hk : 1 ≤ k) (F : RootedBipartiteGraph) :
    (psiStar k hk F).edgeCount = F.nonroots.card + k * F.edgeCount := by
  classical
  obtain ⟨hEq, hDisj, hinj1, hinj2⟩ := psiStar_edgeFinset_eq_disjoint_union k hk F
  unfold RootedBipartiteGraph.edgeCount
  rw [hEq, Finset.card_union_of_disjoint hDisj]
  rw [Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2]
  simp only [Finset.card_univ, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin,
    F.toBipartiteGraph.card_dirEdge, mul_comm]

/-- Counting edges incident to a subset `P` along a `k`-path (`k ≥ 2`).
If `e` is NOT incident to `S` and `P` has `m ≥ 1` internal vertices, then at least `m + 1` edges
of the `k`-path are incident to `P`. -/
lemma path_incident_ge_succ_of_nonempty (k : ℕ) (hk : 2 ≤ k) (P : Finset (Fin (k - 1)))
    (hP : P.Nonempty) :
    P.card + 1 ≤ (Finset.univ.filter (fun j : Fin k =>
      (∃ i ∈ P, j.val = i.val) ∨ (∃ i ∈ P, j.val = i.val + 1))).card := by
  let L : Finset (Fin k) := P.image (fun i => ⟨i.val, by omega⟩)
  let imax : Fin (k - 1) := P.max' hP
  let r_edge : Fin k := ⟨imax.val + 1, by have := imax.isLt; omega⟩
  have hsub : insert r_edge L ⊆ Finset.univ.filter (fun j : Fin k =>
      (∃ i ∈ P, j.val = i.val) ∨ (∃ i ∈ P, j.val = i.val + 1)) := by
    intro j hj
    simp only [L, mem_insert, mem_image] at hj
    simp only [mem_filter, mem_univ, true_and]
    rcases hj with rfl | ⟨i, hiP, rfl⟩
    · exact Or.inr ⟨imax, Finset.max'_mem P hP, rfl⟩
    · exact Or.inl ⟨i, hiP, rfl⟩
  have hnotmem : r_edge ∉ L := by
    intro h
    rcases mem_image.mp h with ⟨i, hiP, hiEq⟩
    have hval : i.val = imax.val + 1 := congrArg Fin.val hiEq
    have hle : i ≤ imax := Finset.le_max' P i hiP
    change i.val ≤ imax.val at hle
    omega
  have hLcard : L.card = P.card :=
    Finset.card_image_of_injective P (fun _ _ h => Fin.ext (Fin.mk.inj h))
  calc P.card + 1
      = L.card + 1 := by omega
    _ = (insert r_edge L).card := (Finset.card_insert_of_notMem hnotmem).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- If `e` IS incident to `S` (either left endpoint `u ∈ S` or right endpoint `v ∈ S`),
then at least `P.card + 1` edges of the `k`-path are incident to `S ∪ P`. -/
lemma path_incident_ge_succ_of_endpoint (k : ℕ) (hk : 2 ≤ k) (P : Finset (Fin (k - 1)))
    (leftIn rightIn : Prop) [Decidable leftIn] [Decidable rightIn] (hEnd : leftIn ∨ rightIn) :
    P.card + 1 ≤ (Finset.univ.filter (fun j : Fin k =>
      (j.val = 0 ∧ leftIn) ∨ (j.val + 1 = k ∧ rightIn) ∨
      (∃ i ∈ P, j.val = i.val) ∨ (∃ i ∈ P, j.val = i.val + 1))).card := by
  rcases hEnd with hL | hR
  · -- Right edges of `{0} ∪ {i + 1 : i ∈ P}` give `P.card + 1` distinct edges in `Fin k`!
    let R : Finset (Fin k) := P.image (fun i => ⟨i.val + 1, by have := i.isLt; omega⟩)
    let e0 : Fin k := ⟨0, by omega⟩
    have hnotmem : e0 ∉ R := by
      intro h; rcases mem_image.mp h with ⟨i, _, hi⟩
      have := congrArg Fin.val hi; simp [e0] at this
    have hsub : insert e0 R ⊆ Finset.univ.filter (fun j : Fin k =>
        (j.val = 0 ∧ leftIn) ∨ (j.val + 1 = k ∧ rightIn) ∨
        (∃ i ∈ P, j.val = i.val) ∨ (∃ i ∈ P, j.val = i.val + 1)) := by
      intro j hj
      simp only [R, mem_insert, mem_image] at hj
      simp only [mem_filter, mem_univ, true_and]
      rcases hj with rfl | ⟨i, hiP, rfl⟩
      · exact Or.inl ⟨rfl, hL⟩
      · exact Or.inr (Or.inr (Or.inr ⟨i, hiP, rfl⟩))
    calc P.card + 1
        = R.card + 1 := by
          dsimp only [R]
          rw [Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
      _ = (insert e0 R).card := (Finset.card_insert_of_notMem hnotmem).symm
      _ ≤ _ := Finset.card_le_card hsub
  · -- Left edges of `{i : i ∈ P} ∪ {k - 1}` give `P.card + 1` distinct edges in `Fin k`!
    let L : Finset (Fin k) := P.image (fun i => ⟨i.val, by omega⟩)
    let ek : Fin k := ⟨k - 1, by omega⟩
    have hnotmem : ek ∉ L := by
      intro h; rcases mem_image.mp h with ⟨i, _, hi⟩
      have h1 : i.val = k - 1 := congrArg Fin.val hi
      have h2 : i.val < k - 1 := i.isLt
      omega
    have hsub : insert ek L ⊆ Finset.univ.filter (fun j : Fin k =>
        (j.val = 0 ∧ leftIn) ∨ (j.val + 1 = k ∧ rightIn) ∨
        (∃ i ∈ P, j.val = i.val) ∨ (∃ i ∈ P, j.val = i.val + 1)) := by
      intro j hj
      simp only [L, mem_insert, mem_image] at hj
      simp only [mem_filter, mem_univ, true_and]
      rcases hj with rfl | ⟨i, hiP, rfl⟩
      · exact Or.inr (Or.inl ⟨by dsimp [ek]; omega, hR⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨i, hiP, rfl⟩))
    have hLcard : L.card = P.card :=
      Finset.card_image_of_injective P (fun _ _ h => Fin.ext (Fin.mk.inj h))
    calc P.card + 1
        = L.card + 1 := by omega
      _ = (insert ek L).card := (Finset.card_insert_of_notMem hnotmem).symm
      _ ≤ _ := Finset.card_le_card hsub

/-- **Main Balancedness Preservation Theorem**: for ALL `k ≥ 1`, if `(F, R)` is balanced with
density `≥ 1`, then `Ψ^{(k)}_*(F)` is balanced with density `≥ 1`! -/
theorem psiStar_isBalanced (k : ℕ) (hk : 1 ≤ k) (F : RootedBipartiteGraph)
    (hbal : F.IsBalanced) (_hden : F.DensityGeOne) :
    (psiStar k hk F).IsBalanced ∧ (psiStar k hk F).DensityGeOne := by
  have ha' : (psiStar k hk F).nonroots.card = F.nonroots.card + (k - 1) * F.edgeCount :=
    psiStar_nonroots_card k hk F
  have hb' : (psiStar k hk F).edgeCount = F.nonroots.card + k * F.edgeCount :=
    psiStar_edgeCount k hk F
  have hden' : (psiStar k hk F).DensityGeOne := by
    unfold RootedBipartiteGraph.DensityGeOne
    rw [ha', hb']
    have hle : (k - 1) * F.edgeCount ≤ k * F.edgeCount :=
      Nat.mul_le_mul_right _ (Nat.sub_le k 1)
    omega
  refine ⟨?_, hden'⟩
  classical
  intro S' hS'sub hS'ne
  -- Decompose S' into original non-roots S and internal vertex sets P e
  let S : Finset F.V := F.nonroots.filter (fun u => Sum.inl u ∈ S')
  let P : F.toBipartiteGraph.DirEdge → Finset (Fin (k - 1)) :=
    fun e => Finset.univ.filter (fun i => Sum.inr (Sum.inl (e, i)) ∈ S')
  have hS_sub : S ⊆ F.nonroots := Finset.filter_subset _ _
  -- Compute |S'| = |S| + ∑ e, |P e|
  have hS'_card : S'.card = S.card + ∑ e : F.toBipartiteGraph.DirEdge, (P e).card := by
    let T₁ : Finset (psiStar k hk F).V := S.image Sum.inl
    let T₂ : Finset (psiStar k hk F).V :=
      (Finset.univ.biUnion (fun e : F.toBipartiteGraph.DirEdge =>
        (P e).image (fun i => Sum.inr (Sum.inl (e, i)))))
    have hEq : S' = T₁ ∪ T₂ := by
      ext x
      rw [mem_union]
      constructor
      · intro hx
        have hxNR := hS'sub hx
        rw [psiStar_nonroots_mem] at hxNR
        rcases hxNR with ⟨u, hu, rfl⟩ | ⟨⟨e, i⟩, rfl⟩
        · left; exact mem_image.mpr ⟨u, mem_filter.mpr ⟨hu, hx⟩, rfl⟩
        · right
          refine mem_biUnion.mpr ⟨e, mem_univ _, mem_image.mpr ⟨i, ?_, rfl⟩⟩
          exact mem_filter.mpr ⟨mem_univ _, hx⟩
      · rintro (h1 | h2)
        · rcases mem_image.mp h1 with ⟨u, hu, rfl⟩
          exact (mem_filter.mp hu).2
        · rcases mem_biUnion.mp h2 with ⟨e, _, hi⟩
          rcases mem_image.mp hi with ⟨i, hiP, rfl⟩
          exact (mem_filter.mp hiP).2
    have hDisj : Disjoint T₁ T₂ := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      rcases mem_image.mp h1 with ⟨u, _, rfl⟩
      rcases mem_biUnion.mp h2 with ⟨e, _, hi⟩
      rcases mem_image.mp hi with ⟨i, _, h⟩
      cases h
    rw [hEq, Finset.card_union_of_disjoint hDisj]
    have hc1 : T₁.card = S.card := Finset.card_image_of_injective _ Sum.inl_injective
    have hc2 : T₂.card = ∑ e : F.toBipartiteGraph.DirEdge, (P e).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl (fun e _ => ?_)
        exact Finset.card_image_of_injective _ (fun _ _ h =>
          (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2)
      · intro e₁ _ e₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x h1 h2
        rcases mem_image.mp h1 with ⟨i₁, _, rfl⟩
        rcases mem_image.mp h2 with ⟨i₂, _, h⟩
        exact hne (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1.symm
    rw [hc1, hc2]
  -- Count incident edges of S' via our disjoint decomposition E₁ ∪ E₂
  obtain ⟨hEeq, hEdisj, hinj1, hinj2⟩ := psiStar_edgeFinset_eq_disjoint_union k hk F
  let c : F.toBipartiteGraph.DirEdge → ℕ := fun e =>
    (Finset.univ.filter (fun j : Fin k => ∃ v ∈ S', v ∈ psiStarPathEdge k hk F e j)).card
  have hInc_ge : S.card + ∑ e : F.toBipartiteGraph.DirEdge, c e ≤
      ((psiStar k hk F).incidentEdges S').card := by
    let I₁ : Finset (Sym2 (psiStar k hk F).V) :=
      (Finset.univ.filter (fun u : {v : F.V // v ∈ F.nonroots} => u.1 ∈ S)).image
        (psiStarHubEdge k hk F)
    let I₂ : Finset (Sym2 (psiStar k hk F).V) :=
      Finset.univ.biUnion (fun e : F.toBipartiteGraph.DirEdge =>
        (Finset.univ.filter (fun j : Fin k => ∃ v ∈ S', v ∈ psiStarPathEdge k hk F e j)).image
          (fun j => psiStarPathEdge k hk F e j))
    have hSub : I₁ ∪ I₂ ⊆ (psiStar k hk F).incidentEdges S' := by
      intro edge hedge
      simp only [RootedBipartiteGraph.incidentEdges, mem_filter]
      rcases mem_union.mp hedge with h1 | h2
      · rcases mem_image.mp h1 with ⟨u, hu, rfl⟩
        have huS' : Sum.inl u.1 ∈ S' := (mem_filter.mp (mem_filter.mp hu).2).2
        refine ⟨psiStarHubEdge_mem k hk F u, Sum.inl u.1, huS', ?_⟩
        unfold psiStarHubEdge; split_ifs <;> exact Sym2.mem_mk_left _ _
      · rcases mem_biUnion.mp h2 with ⟨e, _, hj⟩
        rcases mem_image.mp hj with ⟨j, hjf, rfl⟩
        exact ⟨psiStarPathEdge_mem k hk F e j, (mem_filter.mp hjf).2⟩
    have hIDisj : Disjoint I₁ I₂ := by
      refine Disjoint.mono ?_ ?_ hEdisj
      · exact Finset.image_subset_image (subset_univ _)
      · intro x hx
        rcases mem_biUnion.mp hx with ⟨e, _, hj⟩
        rcases mem_image.mp hj with ⟨j, _, rfl⟩
        exact mem_image.mpr ⟨(e, j), mem_univ _, rfl⟩
    have hcI₁ : I₁.card = S.card := by
      rw [Finset.card_image_of_injective _ hinj1]
      refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
      · intro u hu; exact (mem_filter.mp hu).2
      · intro u₁ _ u₂ _ h; exact Subtype.ext h
      · intro u hu; exact ⟨⟨u, hS_sub hu⟩, mem_filter.mpr ⟨mem_univ _, hu⟩, rfl⟩
    have hcI₂ : I₂.card = ∑ e : F.toBipartiteGraph.DirEdge, c e := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl (fun e _ => ?_)
        exact Finset.card_image_of_injective _ (fun j₁ j₂ h => (Prod.mk.inj (hinj2 h)).2)
      · intro e₁ _ e₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x h1 h2
        rcases mem_image.mp h1 with ⟨j₁, _, rfl⟩
        rcases mem_image.mp h2 with ⟨j₂, _, h⟩
        exact hne (Prod.mk.inj (hinj2 h)).1.symm
    calc S.card + ∑ e : F.toBipartiteGraph.DirEdge, c e
        = I₁.card + I₂.card := by rw [hcI₁, hcI₂]
      _ = (I₁ ∪ I₂).card := (Finset.card_union_of_disjoint hIDisj).symm
      _ ≤ ((psiStar k hk F).incidentEdges S').card := Finset.card_le_card hSub
  -- Now work in ℤ so we can manipulate `c_e * a' - b' * m_e` cleanly without Nat subtraction!
  set a := F.nonroots.card
  set b := F.edgeCount
  set a' := a + (k - 1) * b
  set b' := a + k * b
  rw [ha', hb', hS'_card]
  suffices hZ : (b' : ℤ) * ((S.card : ℤ) + ∑ e : F.toBipartiteGraph.DirEdge, ((P e).card : ℤ)) ≤
      ((S.card : ℤ) + ∑ e : F.toBipartiteGraph.DirEdge, (c e : ℤ)) * (a' : ℤ) by
    have hNat : b' * (S.card + ∑ e : F.toBipartiteGraph.DirEdge, (P e).card) ≤
        (S.card + ∑ e : F.toBipartiteGraph.DirEdge, c e) * a' := by
      exact_mod_cast hZ
    exact le_trans hNat (Nat.mul_le_mul_right a' hInc_ge)
  -- Case split on k = 1 vs k ≥ 2
  by_cases hk1 : k = 1
  · subst hk1
    have hP0 : ∀ e : F.toBipartiteGraph.DirEdge, (P e).card = 0 := fun e => by
      simp [P]
    have hce_ge : ∀ e : F.toBipartiteGraph.DirEdge,
        e ∈ F.incidentDirEdges S → 1 ≤ c e := by
      intro e he
      simp only [RootedBipartiteGraph.incidentDirEdges, mem_filter, mem_univ, true_and] at he
      refine Finset.card_pos.mpr ⟨⟨0, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      simp only [psiStarPathEdge, dite_true]
      rcases he with h1 | h2
      · exact ⟨Sum.inl e.1.1, (mem_filter.mp h1).2, Sym2.mem_mk_left _ _⟩
      · exact ⟨Sum.inl e.1.2, (mem_filter.mp h2).2, Sym2.mem_mk_right _ _⟩
    have hSne : S.Nonempty := by
      by_contra hEmp
      rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      have h0 : S'.card = 0 := by simp [hS'_card, hEmp, hP0]
      exact (Finset.card_pos.mpr hS'ne).ne' h0
    have hsum_ce : ((F.incidentEdges S).card : ℤ) ≤
        ∑ e : F.toBipartiteGraph.DirEdge, (c e : ℤ) := by
      rw [← F.card_incidentDirEdges S]
      have h1 : (F.incidentDirEdges S).card ≤ ∑ e : F.toBipartiteGraph.DirEdge, c e := by
        calc (F.incidentDirEdges S).card
            = ∑ _e ∈ F.incidentDirEdges S, 1 := by simp
          _ ≤ ∑ e ∈ F.incidentDirEdges S, c e := Finset.sum_le_sum hce_ge
          _ ≤ ∑ e : F.toBipartiteGraph.DirEdge, c e :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      exact_mod_cast h1
    have hbalZ : (b : ℤ) * (S.card : ℤ) ≤ ((F.incidentEdges S).card : ℤ) * (a : ℤ) := by
      exact_mod_cast hbal S hS_sub hSne
    have ha0 : (0 : ℤ) ≤ a := Nat.cast_nonneg _
    have hPsum0 : (∑ e : F.toBipartiteGraph.DirEdge, ((P e).card : ℤ)) = 0 := by
      simp [hP0]
    rw [hPsum0]
    have ha'1 : (a' : ℤ) = (a : ℤ) := by simp [a']
    have hb'1 : (b' : ℤ) = (a : ℤ) + (b : ℤ) := by simp [b']
    rw [ha'1, hb'1]
    nlinarith
  · -- k ≥ 2
    have hk2 : 2 ≤ k := by omega
    -- Relate c e to our combinatorial path lower bounds
    have hc_lower : ∀ e : F.toBipartiteGraph.DirEdge,
        (Finset.univ.filter (fun j : Fin k =>
          (j.val = 0 ∧ e.1.1 ∈ S) ∨ (j.val + 1 = k ∧ e.1.2 ∈ S) ∨
          (∃ i ∈ P e, j.val = i.val) ∨ (∃ i ∈ P e, j.val = i.val + 1))).card ≤ c e := by
      intro e
      refine Finset.card_le_card ?_
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      unfold psiStarPathEdge
      simp only [hk1, dite_false]
      rcases hj with ⟨hj0, huS⟩ | ⟨hjk, hvS⟩ | ⟨i, hiP, hji⟩ | ⟨i, hiP, hji⟩
      · simp only [hj0, dite_true]
        exact ⟨Sum.inl e.1.1, (mem_filter.mp huS).2, Sym2.mem_mk_left _ _⟩
      · have hj0 : j.val ≠ 0 := by omega
        simp only [hj0, dite_false, hjk, dite_true]
        exact ⟨Sum.inl e.1.2, (mem_filter.mp hvS).2, Sym2.mem_mk_right _ _⟩
      · have hiS' : Sum.inr (Sum.inl (e, i)) ∈ S' := (mem_filter.mp hiP).2
        have hiLt := i.isLt
        by_cases hj0 : j.val = 0
        · simp only [hj0, dite_true]
          have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hi0] at hiS'
          exact ⟨_, hiS', Sym2.mem_mk_right _ _⟩
        · have hjk : j.val + 1 ≠ k := by omega
          simp only [hj0, dite_false, hjk]
          have hii : i = ⟨j.val, by omega⟩ := Fin.ext hji.symm
          rw [hii] at hiS'
          exact ⟨_, hiS', Sym2.mem_mk_right _ _⟩
      · have hiS' : Sum.inr (Sum.inl (e, i)) ∈ S' := (mem_filter.mp hiP).2
        have hiLt := i.isLt
        have hj0 : j.val ≠ 0 := by omega
        simp only [hj0, dite_false]
        by_cases hjk : j.val + 1 = k
        · simp only [hjk, dite_true]
          have hik : i = ⟨k - 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hik] at hiS'
          exact ⟨_, hiS', Sym2.mem_mk_left _ _⟩
        · simp only [hjk, dite_false]
          have hii : i = ⟨j.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hii] at hiS'
          exact ⟨_, hiS', Sym2.mem_mk_left _ _⟩
    -- Key per-edge inequality:
    -- (1) For e ∉ incidentDirEdges S: 0 ≤ c e * a' - b' * (P e).card
    have hTerm_noninc : ∀ e : F.toBipartiteGraph.DirEdge,
        0 ≤ (c e : ℤ) * (a' : ℤ) - (b' : ℤ) * ((P e).card : ℤ) := by
      intro e
      by_cases hPe : (P e).Nonempty
      · have h1 : (P e).card + 1 ≤ c e := by
          refine le_trans (path_incident_ge_succ_of_nonempty k hk2 (P e) hPe) ?_
          refine le_trans (Finset.card_le_card ?_) (hc_lower e)
          intro j hj
          simp only [mem_filter, mem_univ, true_and] at hj ⊢
          exact Or.inr (Or.inr hj)
        have hP_le : (P e).card ≤ k - 1 := by
          simpa using Finset.card_le_univ (P e)
        have h1Z : ((P e).card : ℤ) + 1 ≤ (c e : ℤ) := by exact_mod_cast h1
        have hP_leZ : ((P e).card : ℤ) ≤ (k : ℤ) - 1 := by omega
        have ha'Z : (a' : ℤ) = (a : ℤ) + ((k : ℤ) - 1) * (b : ℤ) := by
          simp only [a', Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_one]
        have hb'Z : (b' : ℤ) = (a : ℤ) + (k : ℤ) * (b : ℤ) := by
          simp only [b', Nat.cast_add, Nat.cast_mul]
        have ha_pos : (0 : ℤ) < a := by exact_mod_cast F.nonroots_card_pos
        have hb_pos : (0 : ℤ) < b := by exact_mod_cast F.edgeCount_pos
        -- (m + 1) * (a + (k-1)*b) - (a + k*b) * m = a + ((k-1) - m) * b ≥ a > 0!
        have hmul : (((P e).card : ℤ) + 1) * (a' : ℤ) ≤ (c e : ℤ) * (a' : ℤ) :=
          mul_le_mul_of_nonneg_right h1Z (Nat.cast_nonneg _)
        rw [ha'Z] at hmul
        rw [ha'Z, hb'Z]
        nlinarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hPe
        simp only [hPe, Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero]
        exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    -- (2) For e ∈ incidentDirEdges S:
    --     k * a' - b' * (k - 1) ≤ c e * a' - b' * (P e).card
    have hTerm_inc : ∀ e ∈ F.incidentDirEdges S,
        (k : ℤ) * (a' : ℤ) - (b' : ℤ) * ((k : ℤ) - 1) ≤
          (c e : ℤ) * (a' : ℤ) - (b' : ℤ) * ((P e).card : ℤ) := by
      intro e he
      simp only [RootedBipartiteGraph.incidentDirEdges, mem_filter, mem_univ, true_and] at he
      have h1 : (P e).card + 1 ≤ c e :=
        le_trans (path_incident_ge_succ_of_endpoint k hk2 (P e) (e.1.1 ∈ S) (e.1.2 ∈ S) he)
          (hc_lower e)
      have hP_le : (P e).card ≤ k - 1 := by simpa using Finset.card_le_univ (P e)
      have h1Z : ((P e).card : ℤ) + 1 ≤ (c e : ℤ) := by exact_mod_cast h1
      have hP_leZ : ((P e).card : ℤ) ≤ (k : ℤ) - 1 := by omega
      have ha'Z : (a' : ℤ) = (a : ℤ) + ((k : ℤ) - 1) * (b : ℤ) := by
        simp only [a', Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_one]
      have hb'Z : (b' : ℤ) = (a : ℤ) + (k : ℤ) * (b : ℤ) := by
        simp only [b', Nat.cast_add, Nat.cast_mul]
      have hb_pos : (0 : ℤ) < b := by exact_mod_cast F.edgeCount_pos
      have hmul : (((P e).card : ℤ) + 1) * (a' : ℤ) ≤ (c e : ℤ) * (a' : ℤ) :=
        mul_le_mul_of_nonneg_right h1Z (Nat.cast_nonneg _)
      rw [ha'Z] at hmul
      rw [ha'Z, hb'Z]
      nlinarith
    -- Now sum over all e ∈ DirEdge, splitting by incidentDirEdges S
    have hSum : ((F.incidentDirEdges S).card : ℤ) * ((k : ℤ) * (a' : ℤ) - (b' : ℤ) * ((k : ℤ) - 1)) ≤
        ∑ e : F.toBipartiteGraph.DirEdge, ((c e : ℤ) * (a' : ℤ) - (b' : ℤ) * ((P e).card : ℤ)) := by
      calc ((F.incidentDirEdges S).card : ℤ) * ((k : ℤ) * (a' : ℤ) - (b' : ℤ) * ((k : ℤ) - 1))
          = ∑ _e ∈ F.incidentDirEdges S, ((k : ℤ) * (a' : ℤ) - (b' : ℤ) * ((k : ℤ) - 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ e ∈ F.incidentDirEdges S, ((c e : ℤ) * (a' : ℤ) - (b' : ℤ) * ((P e).card : ℤ)) :=
            Finset.sum_le_sum hTerm_inc
        _ ≤ ∑ e : F.toBipartiteGraph.DirEdge, ((c e : ℤ) * (a' : ℤ) - (b' : ℤ) * ((P e).card : ℤ)) :=
            Finset.sum_le_univ_sum_of_nonneg hTerm_noninc
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hSum
    rw [F.card_incidentDirEdges S] at hSum
    -- Note that k * a' - b' * (k - 1) = a!
    have hCoeff : (k : ℤ) * (a' : ℤ) - (b' : ℤ) * ((k : ℤ) - 1) = (a : ℤ) := by
      have ha'Z : (a' : ℤ) = (a : ℤ) + ((k : ℤ) - 1) * (b : ℤ) := by
        simp only [a', Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_one]
      have hb'Z : (b' : ℤ) = (a : ℤ) + (k : ℤ) * (b : ℤ) := by
        simp only [b', Nat.cast_add, Nat.cast_mul]
      rw [ha'Z, hb'Z]; ring
    rw [hCoeff] at hSum
    -- Also b' - a' = b!
    have hDiff : (b' : ℤ) - (a' : ℤ) = (b : ℤ) := by
      have ha'Z : (a' : ℤ) = (a : ℤ) + ((k : ℤ) - 1) * (b : ℤ) := by
        simp only [a', Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_one]
      have hb'Z : (b' : ℤ) = (a : ℤ) + (k : ℤ) * (b : ℤ) := by
        simp only [b', Nat.cast_add, Nat.cast_mul]
      rw [ha'Z, hb'Z]; ring
    have hbalZ : (b : ℤ) * (S.card : ℤ) ≤ ((F.incidentEdges S).card : ℤ) * (a : ℤ) := by
      by_cases hSne : S.Nonempty
      · exact_mod_cast hbal S hS_sub hSne
      · rw [Finset.not_nonempty_iff_eq_empty] at hSne
        simp only [hSne, Finset.card_empty, Nat.cast_zero, mul_zero]
        exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hDiffS : (b' : ℤ) * (S.card : ℤ) - (a' : ℤ) * (S.card : ℤ) = (b : ℤ) * (S.card : ℤ) := by
      rw [← sub_mul, hDiff]
    linarith

/- ### Embedding `(Ψ^{(k)}_*(F))^t ⊑ Ψ^{(k)}(F^t)` -/

/-- The rooted `t`-blowup of `Ψ^{(k)}_*(F)` embeds as a subgraph of `Ψ^{(k)}(F^t)`. -/
def psiStarBlowupCopyPsiFull (k : ℕ) (hk : 1 ≤ k) (F : RootedBipartiteGraph)
    (t : ℕ) (ht : 1 ≤ t) :
    Copy ((psiStar k hk F).blowup t) (psiFull k (F.blowupBipartite t ht)) := by
  let H := F.blowupBipartite t ht
  -- Map oriented edge (i, e) of F to the corresponding oriented edge of H = F^t
  let mapEdge : Fin t → F.toBipartiteGraph.DirEdge → H.DirEdge := fun i e =>
    ⟨(F.blowupLayer i e.1.1, F.blowupLayer i e.1.2), by
      have hproj1 : RootedBipartiteGraph.blowupProj (F.blowupLayer i e.1.1) = e.1.1 := by
        unfold RootedBipartiteGraph.blowupLayer; split_ifs <;> rfl
      have hproj2 : RootedBipartiteGraph.blowupProj (F.blowupLayer i e.1.2) = e.1.2 := by
        unfold RootedBipartiteGraph.blowupLayer; split_ifs <;> rfl
      refine ⟨?_, ?_, F.blowupLayer_adj i e.2.2.2⟩
      · rw [show H.sideA = Finset.univ.filter (fun x => RootedBipartiteGraph.blowupProj x ∈ F.sideA) from rfl,
          mem_filter]
        exact ⟨mem_univ _, hproj1.symm ▸ e.2.1⟩
      · rw [show H.sideB = Finset.univ.filter (fun x => RootedBipartiteGraph.blowupProj x ∈ F.sideB) from rfl,
          mem_filter]
        exact ⟨mem_univ _, hproj2.symm ▸ e.2.2.1⟩⟩
  have hmapEdge_inj : Function.Injective (fun p : Fin t × F.toBipartiteGraph.DirEdge => mapEdge p.1 p.2) := by
    rintro ⟨i₁, e₁⟩ ⟨i₂, e₂⟩ h
    have hpair := Subtype.ext_iff.mp h
    have h1 : F.blowupLayer i₁ e₁.1.1 = F.blowupLayer i₂ e₂.1.1 := congrArg Prod.fst hpair
    have h2 : F.blowupLayer i₁ e₁.1.2 = F.blowupLayer i₂ e₂.1.2 := congrArg Prod.snd hpair
    have hu : e₁.1.1 = e₂.1.1 := by
      have := congrArg RootedBipartiteGraph.blowupProj h1
      unfold RootedBipartiteGraph.blowupLayer at this
      split_ifs at this <;> exact this
    have hv : e₁.1.2 = e₂.1.2 := by
      have := congrArg RootedBipartiteGraph.blowupProj h2
      unfold RootedBipartiteGraph.blowupLayer at this
      split_ifs at this <;> exact this
    have he : e₁ = e₂ := Subtype.ext (Prod.ext hu hv)
    subst he
    -- Since R is independent in F, at least one endpoint of e₁ is NOT in F.roots!
    have hnr : e₁.1.1 ∉ F.roots ∨ e₁.1.2 ∉ F.roots := by
      by_contra hc; push Not at hc
      exact F.roots_indep e₁.1.1 hc.1 e₁.1.2 hc.2 e₁.2.2.2
    rcases hnr with huNR | hvNR
    · simp only [RootedBipartiteGraph.blowupLayer, huNR, dite_false] at h1
      exact Prod.ext (Prod.mk.inj (Sum.inr.inj h1)).1 rfl
    · simp only [RootedBipartiteGraph.blowupLayer, hvNR, dite_false] at h2
      exact Prod.ext (Prod.mk.inj (Sum.inr.inj h2)).1 rfl
  -- Define vertex map φ : BlowupVert (psiStar k hk F) t → PsiVert H.V H.DirEdge k
  let φ : RootedBipartiteGraph.BlowupVert (psiStar k hk F) t → PsiVert H.V H.DirEdge k := fun x =>
    match x with
    | Sum.inl ⟨Sum.inl r, hr⟩ =>
      have hr' : r ∈ F.roots := by
        rw [mem_psiStar_roots] at hr
        rcases hr with ⟨u, hu, hEq⟩ | hEq | hEq
        · exact Sum.inl.inj hEq ▸ hu
        · cases hEq
        · cases hEq
      Sum.inl (Sum.inl ⟨r, hr'⟩)
    | Sum.inl ⟨Sum.inr (Sum.inl _), hr⟩ =>
      False.elim (by rw [mem_psiStar_roots] at hr; rcases hr with ⟨_, _, h⟩ | h | h <;> cases h)
    | Sum.inl ⟨Sum.inr (Sum.inr b), _⟩ =>
      Sum.inr (Sum.inr b)
    | Sum.inr (i, ⟨Sum.inl u, hu⟩) =>
      have hu' : u ∉ F.roots := fun h => hu ((mem_psiStar_roots k hk F _).mpr (Or.inl ⟨u, h, rfl⟩))
      Sum.inl (Sum.inr (i, ⟨u, hu'⟩))
    | Sum.inr (i, ⟨Sum.inr (Sum.inl (e, j)), _⟩) =>
      Sum.inr (Sum.inl (mapEdge i e, j))
    | Sum.inr (_, ⟨Sum.inr (Sum.inr b), hb⟩) =>
      False.elim (hb ((mem_psiStar_roots k hk F _).mpr (by cases b; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl))))
  have h_not_root_int : ∀ p, Sum.inr (Sum.inl p) ∉ (psiStar k hk F).roots := by
    intro p hp; rw [mem_psiStar_roots] at hp; rcases hp with ⟨_, _, h⟩ | h | h <;> cases h
  have h_root_hub : ∀ b, Sum.inr (Sum.inr b) ∈ (psiStar k hk F).roots := by
    intro b; rw [mem_psiStar_roots]; cases b; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
  refine ⟨⟨φ, ?_⟩, ?_⟩
  · -- Homomorphism preserves adjacency
    intro x y hxy
    rcases x with ⟨rx | (⟨re, rj⟩ | rb), hrx⟩ | ⟨i, ⟨ux | (⟨ue, uj⟩ | ub), hux⟩⟩ <;>
    rcases y with ⟨ry | (⟨re', rj'⟩ | rb'), hry⟩ | ⟨i', ⟨uy | (⟨ue', uj'⟩ | ub'), huy⟩⟩
    all_goals first
      | exact False.elim (h_not_root_int _ hrx)
      | exact False.elim (h_not_root_int _ hry)
      | exact False.elim (hux (h_root_hub _))
      | exact False.elim (huy (h_root_hub _))
      | skip
    all_goals try cases rb
    all_goals try cases rb'
    all_goals (dsimp only [RootedBipartiteGraph.blowup, RootedBipartiteGraph.blowupAdj,
      psiStar, psiGraph, psiAdj] at hxy; try exact False.elim hxy)
    · -- inl (inl rx), inr (i', inl uy)
      rcases hxy with ⟨hk1, hadj⟩
      exact ⟨hk1, hadj⟩
    · -- inl (inl rx), inr (i', internal (ue', uj'))
      rcases hxy with ⟨hk2, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have hrx' : rx ∈ F.roots := by
          rw [mem_psiStar_roots] at hrx
          rcases hrx with ⟨u, hu, hEq⟩ | hEq | hEq
          · exact Sum.inl.inj hEq ▸ hu
          · cases hEq
          · cases hEq
        refine ⟨hk2, Or.inl ⟨?_, h2⟩⟩
        dsimp [mapEdge, RootedBipartiteGraph.blowupLayer]
        rw [← h1]; simp [hrx']
      · have hrx' : rx ∈ F.roots := by
          rw [mem_psiStar_roots] at hrx
          rcases hrx with ⟨u, hu, hEq⟩ | hEq | hEq
          · exact Sum.inl.inj hEq ▸ hu
          · cases hEq
          · cases hEq
        refine ⟨hk2, Or.inr ⟨?_, h2⟩⟩
        dsimp [mapEdge, RootedBipartiteGraph.blowupLayer]
        rw [← h1]; simp [hrx']
    · -- inl (hub false), inr (i', inl uy)
      change uy ∈ F.sideA \ F.roots at hxy
      change Sum.inr (i', _) ∈ H.sideA
      rw [show H.sideA = Finset.univ.filter (fun x => RootedBipartiteGraph.blowupProj x ∈ F.sideA) from rfl,
        mem_filter]
      exact ⟨mem_univ _, (mem_sdiff.mp hxy).1⟩
    · -- inl (hub true), inr (i', inl uy)
      change uy ∈ F.sideB \ F.roots at hxy
      change Sum.inr (i', _) ∈ H.sideB
      rw [show H.sideB = Finset.univ.filter (fun x => RootedBipartiteGraph.blowupProj x ∈ F.sideB) from rfl,
        mem_filter]
      exact ⟨mem_univ _, (mem_sdiff.mp hxy).1⟩
    · -- inr (i, inl ux), inl (inl ry)
      rcases hxy with ⟨hk1, hadj⟩
      exact ⟨hk1, hadj⟩
    · -- inr (i, inl ux), inl (hub false)
      change ux ∈ F.sideA \ F.roots at hxy
      change Sum.inr (i, _) ∈ H.sideA
      rw [show H.sideA = Finset.univ.filter (fun x => RootedBipartiteGraph.blowupProj x ∈ F.sideA) from rfl,
        mem_filter]
      exact ⟨mem_univ _, (mem_sdiff.mp hxy).1⟩
    · -- inr (i, inl ux), inl (hub true)
      change ux ∈ F.sideB \ F.roots at hxy
      change Sum.inr (i, _) ∈ H.sideB
      rw [show H.sideB = Finset.univ.filter (fun x => RootedBipartiteGraph.blowupProj x ∈ F.sideB) from rfl,
        mem_filter]
      exact ⟨mem_univ _, (mem_sdiff.mp hxy).1⟩
    · -- inr (i, inl ux), inr (i', inl uy)
      rcases hxy with ⟨rfl, hk1, hadj⟩
      exact ⟨hk1, ⟨rfl, hadj⟩⟩
    · -- inr (i, inl ux), inr (i', internal (ue', uj'))
      rcases hxy with ⟨rfl, hk2, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have hux' : ux ∉ F.roots := fun h => hux ((mem_psiStar_roots k hk F _).mpr (Or.inl ⟨ux, h, rfl⟩))
        refine ⟨hk2, Or.inl ⟨?_, h2⟩⟩
        dsimp [mapEdge, RootedBipartiteGraph.blowupLayer]
        rw [← h1]; simp [hux']
      · have hux' : ux ∉ F.roots := fun h => hux ((mem_psiStar_roots k hk F _).mpr (Or.inl ⟨ux, h, rfl⟩))
        refine ⟨hk2, Or.inr ⟨?_, h2⟩⟩
        dsimp [mapEdge, RootedBipartiteGraph.blowupLayer]
        rw [← h1]; simp [hux']
    · -- inr (i, internal (ue, uj)), inl (inl ry)
      rcases hxy with ⟨hk2, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have hry' : ry ∈ F.roots := by
          rw [mem_psiStar_roots] at hry
          rcases hry with ⟨u, hu, hEq⟩ | hEq | hEq
          · exact Sum.inl.inj hEq ▸ hu
          · cases hEq
          · cases hEq
        refine ⟨hk2, Or.inl ⟨?_, h2⟩⟩
        dsimp [mapEdge, RootedBipartiteGraph.blowupLayer]
        rw [← h1]; simp [hry']
      · have hry' : ry ∈ F.roots := by
          rw [mem_psiStar_roots] at hry
          rcases hry with ⟨u, hu, hEq⟩ | hEq | hEq
          · exact Sum.inl.inj hEq ▸ hu
          · cases hEq
          · cases hEq
        refine ⟨hk2, Or.inr ⟨?_, h2⟩⟩
        dsimp [mapEdge, RootedBipartiteGraph.blowupLayer]
        rw [← h1]; simp [hry']
    · -- inr (i, internal (ue, uj)), inr (i', inl uy)
      rcases hxy with ⟨rfl, hk2, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have huy' : uy ∉ F.roots := fun h => huy ((mem_psiStar_roots k hk F _).mpr (Or.inl ⟨uy, h, rfl⟩))
        refine ⟨hk2, Or.inl ⟨?_, h2⟩⟩
        dsimp [mapEdge, RootedBipartiteGraph.blowupLayer]
        rw [← h1]; simp [huy']
      · have huy' : uy ∉ F.roots := fun h => huy ((mem_psiStar_roots k hk F _).mpr (Or.inl ⟨uy, h, rfl⟩))
        refine ⟨hk2, Or.inr ⟨?_, h2⟩⟩
        dsimp [mapEdge, RootedBipartiteGraph.blowupLayer]
        rw [← h1]; simp [huy']
    · -- inr (i, internal (ue, uj)), inr (i', internal (ue', uj'))
      rcases hxy with ⟨rfl, rfl, hstep⟩
      exact ⟨rfl, hstep⟩
  · -- Injectivity of φ
    intro x y h
    rcases x with ⟨rx | (⟨re, rj⟩ | rb), hrx⟩ | ⟨i, ⟨ux | (⟨ue, uj⟩ | ub), hux⟩⟩ <;>
    rcases y with ⟨ry | (⟨re', rj'⟩ | rb'), hry⟩ | ⟨i', ⟨uy | (⟨ue', uj'⟩ | ub'), huy⟩⟩
    all_goals first
      | exact False.elim (h_not_root_int _ hrx)
      | exact False.elim (h_not_root_int _ hry)
      | exact False.elim (hux (h_root_hub _))
      | exact False.elim (huy (h_root_hub _))
      | skip
    all_goals dsimp only [φ] at h
    · have := Subtype.ext_iff.mp (Sum.inl.inj (Sum.inl.inj h)); subst this; rfl
    · cases h
    · cases Sum.inl.inj h
    · cases h
    · cases h
    · have := Sum.inr.inj (Sum.inr.inj h); subst this; rfl
    · cases h
    · cases Sum.inr.inj h
    · cases Sum.inl.inj h
    · cases h
    · have hp := Prod.mk.inj (Sum.inr.inj (Sum.inl.inj h))
      have hu := Subtype.ext_iff.mp hp.2
      cases hp.1; subst hu; rfl
    · cases h
    · cases h
    · cases Sum.inr.inj h
    · cases h
    · rcases Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h)) with ⟨hp1, rfl⟩
      have hie := hmapEdge_inj (a₁ := (i, ue)) (a₂ := (i', ue')) hp1
      have hi := congrArg Prod.fst hie
      have he := congrArg Prod.snd hie
      cases hi; subst he; rfl

/- ### Base Case `F_0 = P_3` (`ρ = 1`) and Its Linear Turán Upper Bound -/

/-- Underlying graph of `F_0 = P_3` (`0 - 1 - 2` on `Fin 3`). -/
abbrev baseP3Graph : SimpleGraph (Fin 3) where
  Adj := fun u v => (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨by intro u v h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨by intro u h; fin_cases u <;> simp at h⟩

/-- Base graph `F_0 = P_3` (`0 - 1 - 2` on `Fin 3`) with root set `{0}` (`a = 2, b = 2, ρ = 1`). -/
abbrev baseP3 : RootedBipartiteGraph where
  V := Fin 3
  graph := baseP3Graph
  sideA := {0, 2}
  sideB := {1}
  bipartite_union := by decide
  bipartite_disjoint := by decide
  bipartite_adj := by intro u v h; fin_cases u <;> fin_cases v <;> simp_all
  connected := by
    refine SimpleGraph.Connected.mk (fun u v => ?_)
    have h01 : baseP3Graph.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
    have h12 : baseP3Graph.Adj 1 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    fin_cases u <;> fin_cases v
    · exact .refl _
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.symm.reachable
    · exact .refl _
    · exact h12.reachable
    · exact (h01.reachable.trans h12.reachable).symm
    · exact h12.symm.reachable
    · exact .refl _
  roots := {0}
  roots_nonempty := ⟨0, by simp⟩
  roots_indep := by intro u hu v hv; simp at hu hv; subst hu; subst hv; decide
  nonrootsA_nonempty := ⟨2, by decide⟩
  nonrootsB_nonempty := ⟨1, by decide⟩

lemma baseP3_nonroots_card : baseP3.nonroots.card = 2 := by decide
lemma baseP3_edgeCount : baseP3.edgeCount = 2 := by decide

lemma baseP3_isBalanced : baseP3.IsBalanced ∧ baseP3.DensityGeOne := by
  constructor
  · intro S hS _
    rw [baseP3_nonroots_card, baseP3_edgeCount]
    have hSub : S ⊆ ({1, 2} : Finset (Fin 3)) := by
      intro x hx; have := hS hx; fin_cases x <;> simp [baseP3, RootedBipartiteGraph.nonroots] at this ⊢
    have h0 : (0 : Fin 3) ∉ S := fun hx => absurd (hSub hx) (by decide)
    by_cases h1 : (1 : Fin 3) ∈ S <;> by_cases h2 : (2 : Fin 3) ∈ S
    · have hEq : S = {1, 2} := by ext x; fin_cases x <;> simp [h0, h1, h2]
      subst hEq; decide
    · have hEq : S = {1} := by ext x; fin_cases x <;> simp [h0, h1, h2]
      subst hEq; decide
    · have hEq : S = {2} := by ext x; fin_cases x <;> simp [h0, h1, h2]
      subst hEq; decide
    · have hEq : S = ∅ := by ext x; fin_cases x <;> simp [h0, h1, h2]
      subst hEq; simp
  · unfold RootedBipartiteGraph.DensityGeOne
    rw [baseP3_nonroots_card, baseP3_edgeCount]

/-- Any finite graph with `d * |V| < #E` has a nonempty induced subgraph of minimum degree `≥ d + 1`
(in fact `d * |V| < 2 * #E` suffices: if `#E ≥ d * |V|` and `d ≥ 1`, there is a nonempty induced
subgraph with minimum degree `≥ d`). -/
lemma exists_induce_minDegree_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hE : d * Fintype.card V < G.edgeFinset.card) :
    ∃ S : Finset V, S.Nonempty ∧ ∀ v : S, d + 1 ≤ (G.induce S).degree v := by
  suffices ∀ (S : Finset V), d * S.card < (G.induce S).edgeFinset.card →
      ∃ T : Finset V, T ⊆ S ∧ T.Nonempty ∧ ∀ v : T, d + 1 ≤ (G.induce T).degree v by
    have hUniv : d * (Finset.univ : Finset V).card < (G.induce (Finset.univ : Finset V)).edgeFinset.card := by
      have hcard : (G.induce (Finset.univ : Finset V)).edgeFinset.card = G.edgeFinset.card := by
        refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
        · intro e he
          rw [mem_edgeFinset] at he ⊢
          induction e using Sym2.ind with
          | _ u v => exact he
        · intro e₁ _ e₂ _ h
          exact Sym2.map.injective Subtype.val_injective h
        · intro e he
          rw [mem_edgeFinset] at he
          induction e using Sym2.ind with
          | _ u v =>
            exact ⟨s(⟨u, mem_univ u⟩, ⟨v, mem_univ v⟩), by rw [mem_edgeFinset]; exact he, rfl⟩
      simpa [hcard] using hE
    obtain ⟨T, _, hTne, hTdeg⟩ := this Finset.univ hUniv
    exact ⟨T, hTne, hTdeg⟩
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h m ih =>
    intro hS
    have hSne : S.Nonempty := by
      by_contra hEmp
      rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      subst hEmp
      have h0 : (G.induce (∅ : Finset V)).edgeFinset.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he
        induction e using Sym2.ind with
        | _ u _ => exact Finset.notMem_empty u.1 u.2
      omega
    by_cases hall : ∀ v : S, d + 1 ≤ (G.induce S).degree v
    · exact ⟨S, Subset.refl _, hSne, hall⟩
    · push Not at hall
      obtain ⟨v, hvdeg⟩ := hall
      let S' : Finset V := S.erase v.1
      have hS'card : S'.card + 1 = S.card := Finset.card_erase_add_one v.2
      have hS'lt : S'.card < m := by omega
      -- Deleting v removes at most (G.induce S).degree v ≤ d edges!
      have hedge_loss : (G.induce S).edgeFinset.card ≤
          (G.induce S').edgeFinset.card + (G.induce S).degree v := by
        let E_inc : Finset (Sym2 S) := (G.induce S).edgeFinset.filter (fun e => v ∈ e)
        let E_rem : Finset (Sym2 S) := (G.induce S).edgeFinset.filter (fun e => v ∉ e)
        have hpart : (G.induce S).edgeFinset.card = E_rem.card + E_inc.card := by
          rw [add_comm]
          exact (Finset.card_filter_add_card_filter_not (s := (G.induce S).edgeFinset) (p := fun e => v ∈ e)).symm
        have hinc_le : E_inc.card ≤ (G.induce S).degree v := by
          rw [← SimpleGraph.card_incidenceFinset_eq_degree]
          refine Finset.card_le_card ?_
          intro e he
          simp only [E_inc, mem_filter] at he
          rw [SimpleGraph.mem_incidenceFinset]
          exact ⟨(mem_edgeFinset).mp he.1, he.2⟩
        have hrem_le : E_rem.card ≤ (G.induce S').edgeFinset.card := by
          let lift : S' → S := fun x => ⟨x.1, Finset.mem_of_mem_erase x.2⟩
          have hsub : E_rem ⊆ (G.induce S').edgeFinset.image (Sym2.map lift) := by
            intro e he
            simp only [E_rem, mem_filter] at he
            rcases he with ⟨heE, hnv⟩
            rw [mem_edgeFinset] at heE
            induction e using Sym2.ind with
            | _ a b =>
              have ha : a.1 ∈ S' := mem_erase.mpr ⟨fun h => hnv (Subtype.ext h ▸ Sym2.mem_mk_left _ _), a.2⟩
              have hb : b.1 ∈ S' := mem_erase.mpr ⟨fun h => hnv (Subtype.ext h ▸ Sym2.mem_mk_right _ _), b.2⟩
              refine mem_image.mpr ⟨s(⟨a.1, ha⟩, ⟨b.1, hb⟩), ?_, rfl⟩
              rw [mem_edgeFinset]
              exact heE
          exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
        omega
      have hS' : d * S'.card < (G.induce S').edgeFinset.card := by
        have hmul : d * S.card = d * S'.card + d := by rw [← hS'card, Nat.mul_add, mul_one]
        rw [← hcard] at hS
        omega
      obtain ⟨T, hTsub, hTne, hTdeg⟩ := ih S'.card hS'lt S' rfl hS'
      exact ⟨T, hTsub.trans (Finset.erase_subset _ _), hTne, hTdeg⟩

/-- Upper bound for the base case `F_0^t` (a `t`-legged `2`-spider on `2t + 1` vertices):
`ex(n, baseP3.blowup t) ≤ (2 * t) * n`. -/
theorem extremalNumber_baseP3_blowup_le (t n : ℕ) :
    extremalNumber n (baseP3.blowup t) ≤ (2 * t) * n := by
  rw [show n = Fintype.card (Fin n) from (Fintype.card_fin n).symm]
  rw [SimpleGraph.extremalNumber_le_iff]
  intro G _ hfree
  by_contra hlt
  push Not at hlt
  obtain ⟨S, hSne, hdeg⟩ := exists_induce_minDegree_ge G (2 * t) (by simpa using hlt)
  -- Greedily embed baseP3.blowup t inside G.induce S (every vertex has degree ≥ 2t + 1)
  obtain ⟨r₀, hr₀⟩ := hSne
  let root : S := ⟨r₀, hr₀⟩
  -- Pick t distinct neighbors u_0, ..., u_{t-1} of root, and for each i pick a fresh neighbor v_i of u_i
  have hbuild : ∀ m : ℕ, m ≤ t →
      ∃ (u v : Fin m → S),
        (∀ i, (G.induce S).Adj root (u i)) ∧
        (∀ i, (G.induce S).Adj (u i) (v i)) ∧
        (∀ i, u i ≠ root) ∧ (∀ i, v i ≠ root) ∧
        Function.Injective u ∧ Function.Injective v ∧
        (∀ i j, u i ≠ v j) := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ m ih =>
      obtain ⟨u, v, hru, huv, hur, hvr, huinj, hvinj, hdisj⟩ := ih (by omega)
      let used : Finset S := insert root ((Finset.univ.image u) ∪ (Finset.univ.image v))
      have hused_card : used.card ≤ 2 * m + 1 := by
        calc used.card
            ≤ ((Finset.univ.image u) ∪ (Finset.univ.image v)).card + 1 := Finset.card_insert_le _ _
          _ ≤ (Finset.univ.image u).card + (Finset.univ.image v).card + 1 := by
              have := Finset.card_union_le (Finset.univ.image u) (Finset.univ.image v); omega
          _ ≤ m + m + 1 := by
              have h1 : (Finset.univ.image u).card ≤ m := by
                simpa using Finset.card_image_le (f := u) (s := Finset.univ)
              have h2 : (Finset.univ.image v).card ≤ m := by
                simpa using Finset.card_image_le (f := v) (s := Finset.univ)
              omega
          _ = 2 * m + 1 := by omega
      -- Pick u_new ∈ N(root) \ used (|N(root)| ≥ 2t + 1 ≥ 2m + 3 > 2m + 1)
      have hNu : ((G.induce S).neighborFinset root \ used).Nonempty := by
        refine Finset.card_pos.mp ?_
        have h1 := Finset.card_sdiff_add_card_inter ((G.induce S).neighborFinset root) used
        have h2 : (((G.induce S).neighborFinset root) ∩ used).card ≤ used.card :=
          Finset.card_le_card Finset.inter_subset_right
        have h3 := hdeg root
        rw [← SimpleGraph.card_neighborFinset_eq_degree] at h3
        omega
      obtain ⟨u_new, hu_new⟩ := hNu
      have hu_adj : (G.induce S).Adj root u_new :=
        (SimpleGraph.mem_neighborFinset _ _ _).mp (mem_sdiff.mp hu_new).1
      have hu_notused : u_new ∉ used := (mem_sdiff.mp hu_new).2
      -- Pick v_new ∈ N(u_new) \ (insert u_new used) (|N(u_new)| ≥ 2t + 1 ≥ 2m + 3 > 2m + 2)
      let used' : Finset S := insert u_new used
      have hused'_card : used'.card ≤ 2 * m + 2 := by
        have h1 : used'.card ≤ used.card + 1 := Finset.card_insert_le u_new used
        omega
      have hNv : ((G.induce S).neighborFinset u_new \ used').Nonempty := by
        refine Finset.card_pos.mp ?_
        have h1 := Finset.card_sdiff_add_card_inter ((G.induce S).neighborFinset u_new) used'
        have h2 : (((G.induce S).neighborFinset u_new) ∩ used').card ≤ used'.card :=
          Finset.card_le_card Finset.inter_subset_right
        have h3 := hdeg u_new
        rw [← SimpleGraph.card_neighborFinset_eq_degree] at h3
        omega
      obtain ⟨v_new, hv_new⟩ := hNv
      have hv_adj : (G.induce S).Adj u_new v_new :=
        (SimpleGraph.mem_neighborFinset _ _ _).mp (mem_sdiff.mp hv_new).1
      have hv_notused' : v_new ∉ used' := (mem_sdiff.mp hv_new).2
      have hv_ne_u : v_new ≠ u_new := fun h => hv_notused' (h ▸ mem_insert_self _ _)
      have hv_notused : v_new ∉ used := fun h => hv_notused' (mem_insert_of_mem h)
      let u' : Fin (m + 1) → S := Fin.snoc u u_new
      let v' : Fin (m + 1) → S := Fin.snoc v v_new
      refine ⟨u', v', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [u'] using hu_adj
        · simpa [u'] using hru j
      · intro i; refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [u', v'] using hv_adj
        · simpa [u', v'] using huv j
      · intro i; refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [u'] using (fun h => hu_notused (h ▸ mem_insert_self _ _) : u_new ≠ root)
        · simpa [u'] using hur j
      · intro i; refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [v'] using (fun h => hv_notused (h ▸ mem_insert_self _ _) : v_new ≠ root)
        · simpa [v'] using hvr j
      · intro i j
        refine Fin.lastCases ?_ (fun i₀ => ?_) i <;> refine Fin.lastCases ?_ (fun j₀ => ?_) j
        · intro _; rfl
        · intro hij
          simp only [u', Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact absurd (hij ▸ mem_insert_of_mem (mem_union_left _ (mem_image_of_mem u (mem_univ j₀)))) hu_notused
        · intro hij
          simp only [u', Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact absurd (hij.symm ▸ mem_insert_of_mem (mem_union_left _ (mem_image_of_mem u (mem_univ i₀)))) hu_notused
        · intro hij
          simp only [u', Fin.snoc_castSucc] at hij
          exact congrArg Fin.castSucc (huinj hij)
      · intro i j
        refine Fin.lastCases ?_ (fun i₀ => ?_) i <;> refine Fin.lastCases ?_ (fun j₀ => ?_) j
        · intro _; rfl
        · intro hij
          simp only [v', Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact absurd (hij ▸ mem_insert_of_mem (mem_union_right _ (mem_image_of_mem v (mem_univ j₀)))) hv_notused
        · intro hij
          simp only [v', Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact absurd (hij.symm ▸ mem_insert_of_mem (mem_union_right _ (mem_image_of_mem v (mem_univ i₀)))) hv_notused
        · intro hij
          simp only [v', Fin.snoc_castSucc] at hij
          exact congrArg Fin.castSucc (hvinj hij)
      · intro i j
        refine Fin.lastCases ?_ (fun i₀ => ?_) i <;> refine Fin.lastCases ?_ (fun j₀ => ?_) j
        · intro hij
          simp only [u', v', Fin.snoc_last] at hij; exact hv_ne_u hij.symm
        · intro hij
          simp only [u', v', Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact hu_notused (hij ▸ mem_insert_of_mem (mem_union_right _ (mem_image_of_mem v (mem_univ j₀))))
        · intro hij
          simp only [u', v', Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact hv_notused (hij.symm ▸ mem_insert_of_mem (mem_union_left _ (mem_image_of_mem u (mem_univ i₀))))
        · intro hij
          simp only [u', v', Fin.snoc_castSucc] at hij
          exact hdisj i₀ j₀ hij
  obtain ⟨u, v, hru, huv, hur, hvr, huinj, hvinj, hdisj⟩ := hbuild t le_rfl
  -- Build Copy (baseP3.blowup t) G, contradicting hfree!
  let φ : RootedBipartiteGraph.BlowupVert baseP3 t → Fin n := fun x =>
    match x with
    | Sum.inl _ => root.1
    | Sum.inr (i, ⟨x, hx⟩) => if x = 1 then (u i).1 else (v i).1
  have hcopy : Copy (baseP3.blowup t) G := by
    refine ⟨⟨φ, ?_⟩, ?_⟩
    · intro x y hxy
      rcases x with ⟨rx, hrx⟩ | ⟨i, ⟨ux, hux⟩⟩ <;> rcases y with ⟨ry, hry⟩ | ⟨j, ⟨uy, huy⟩⟩
      · exact False.elim hxy
      · simp only [baseP3, mem_singleton] at hrx huy
        subst hrx
        fin_cases uy
        · exact absurd rfl huy
        · simpa [φ] using hru j
        · simp [RootedBipartiteGraph.blowup, RootedBipartiteGraph.blowupAdj, baseP3] at hxy
      · simp only [baseP3, mem_singleton] at hux hry
        subst hry
        fin_cases ux
        · exact absurd rfl hux
        · simpa [φ] using (hru i).symm
        · simp [RootedBipartiteGraph.blowup, RootedBipartiteGraph.blowupAdj, baseP3] at hxy
      · rcases hxy with ⟨rfl, hadj⟩
        simp only [baseP3, mem_singleton] at hux huy
        fin_cases ux <;> fin_cases uy <;> simp at hadj hux huy
        · simpa [φ] using huv i
        · simpa [φ] using (huv i).symm
    · intro x y h
      rcases x with ⟨rx, hrx⟩ | ⟨i, ⟨ux, hux⟩⟩ <;> rcases y with ⟨ry, hry⟩ | ⟨j, ⟨uy, huy⟩⟩
      · simp only [baseP3, mem_singleton] at hrx hry; subst hrx; subst hry; rfl
      · simp only [baseP3, mem_singleton] at hrx huy
        fin_cases uy
        · exact absurd rfl huy
        · simp only [φ] at h; exact absurd (Subtype.ext h.symm) (hur j)
        · simp only [φ] at h; exact absurd (Subtype.ext h.symm) (hvr j)
      · simp only [baseP3, mem_singleton] at hux hry
        fin_cases ux
        · exact absurd rfl hux
        · simp only [φ] at h; exact absurd (Subtype.ext h) (hur i)
        · simp only [φ] at h; exact absurd (Subtype.ext h) (hvr i)
      · simp only [baseP3, mem_singleton] at hux huy
        fin_cases ux <;> fin_cases uy
        · exact absurd rfl hux
        · exact absurd rfl hux
        · exact absurd rfl hux
        · exact absurd rfl huy
        · simp only [φ] at h
          have hi : i = j := huinj (Subtype.ext h)
          subst hi; rfl
        · simp only [φ] at h
          exact absurd (Subtype.ext h) (hdisj i j)
        · exact absurd rfl huy
        · simp only [φ] at h
          exact absurd (Subtype.ext h.symm) (hdisj j i)
        · simp only [φ] at h
          have hi : i = j := hvinj (Subtype.ext h)
          subst hi; rfl
  exact hfree ⟨hcopy⟩

/- ### Universal Rational Generation for ALL `ρ = b / a ∈ [1, ∞) ∩ ℚ` -/

/-- Recursive construction of a balanced `RootedBipartiteGraph` of exact density `b / a`
for every `0 < a ≤ b`, using only `baseP3` and `{psiStar k : k ≥ 1}`! -/
def rootedForRat (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) : RootedBipartiteGraph :=
  if hEq : a = b then
    baseP3
  else if h2 : 2 * a ≤ b then
    psiStar 1 le_rfl (rootedForRat a (b - a) ha (by omega))
  else
    let k : ℕ := (b - 1) / (b - a)
    have hba : 0 < b - a := by omega
    have hk2 : 2 ≤ k := by
      dsimp only [k]
      rw [Nat.le_div_iff_mul_le hba]
      omega
    have hk_le : k * (b - a) ≤ b - 1 := Nat.div_mul_le_self (b - 1) (b - a)
    have hk_gt : b - 1 < k * (b - a) + (b - a) := by
      dsimp only [k]
      exact Nat.lt_div_mul_add (a := b - 1) hba
    let a₀ : ℕ := b - k * (b - a)
    let b₀ : ℕ := b - a
    psiStar k (by omega) (rootedForRat a₀ b₀ (by dsimp only [a₀]; omega) (by dsimp only [a₀, b₀]; omega))
termination_by b
decreasing_by
  · omega
  · omega

/-- Every `rootedForRat a b` is balanced, has density `≥ 1`, and has exact density `b / a`! -/
theorem rootedForRat_props (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    (rootedForRat a b ha hab).IsBalanced ∧
    (rootedForRat a b ha hab).DensityGeOne ∧
    (rootedForRat a b ha hab).edgeCount * a = (rootedForRat a b ha hab).nonroots.card * b := by
  by_cases hEq : a = b
  · have hdef : rootedForRat a b ha hab = baseP3 := by
      rw [rootedForRat]; simp [hEq]
    rw [hdef]
    subst hEq
    refine ⟨baseP3_isBalanced.1, baseP3_isBalanced.2, ?_⟩
    rw [baseP3_nonroots_card, baseP3_edgeCount]
  · by_cases h2 : 2 * a ≤ b
    · have hdef : rootedForRat a b ha hab = psiStar 1 le_rfl (rootedForRat a (b - a) ha (by omega)) := by
        rw [rootedForRat]; simp [hEq, h2]
      rw [hdef]
      have ⟨hbal0, hden0, hrat0⟩ := rootedForRat_props a (b - a) ha (by omega)
      have ⟨hbal, hden⟩ := psiStar_isBalanced 1 le_rfl _ hbal0 hden0
      refine ⟨hbal, hden, ?_⟩
      rw [psiStar_nonroots_card, psiStar_edgeCount]
      simp only [Nat.sub_self, zero_mul, add_zero, one_mul]
      zify [hab] at hrat0 ⊢
      nlinarith
    · let k : ℕ := (b - 1) / (b - a)
      have hba : 0 < b - a := by omega
      have hk2 : 2 ≤ k := by
        dsimp only [k]
        rw [Nat.le_div_iff_mul_le hba]
        omega
      have hk_le : k * (b - a) ≤ b - 1 := Nat.div_mul_le_self (b - 1) (b - a)
      have hk_gt : b - 1 < k * (b - a) + (b - a) := by
        dsimp only [k]
        exact Nat.lt_div_mul_add (a := b - 1) hba
      let a₀ : ℕ := b - k * (b - a)
      let b₀ : ℕ := b - a
      have ha₀_pos : 0 < a₀ := by dsimp only [a₀]; omega
      have ha₀_le : a₀ ≤ b₀ := by dsimp only [a₀, b₀]; omega
      have hdef : rootedForRat a b ha hab = psiStar k (by omega) (rootedForRat a₀ b₀ ha₀_pos ha₀_le) := by
        rw [rootedForRat]
        simp only [hEq, dite_false, h2]
        rfl
      rw [hdef]
      have ⟨hbal0, hden0, hrat0⟩ := rootedForRat_props a₀ b₀ ha₀_pos ha₀_le
      have ⟨hbal, hden⟩ := psiStar_isBalanced k (by omega) _ hbal0 hden0
      refine ⟨hbal, hden, ?_⟩
      rw [psiStar_nonroots_card, psiStar_edgeCount]
      have hk1 : 1 ≤ k := by omega
      have hkleb : k * (b - a) ≤ b := by omega
      set aF := (rootedForRat a₀ b₀ ha₀_pos ha₀_le).nonroots.card
      set bF := (rootedForRat a₀ b₀ ha₀_pos ha₀_le).edgeCount
      have hratZ : (bF : ℤ) * ((b : ℤ) - (k : ℤ) * ((b : ℤ) - (a : ℤ))) =
          (aF : ℤ) * ((b : ℤ) - (a : ℤ)) := by
        have h1 : (bF : ℤ) * (a₀ : ℤ) = (aF : ℤ) * (b₀ : ℤ) := by exact_mod_cast hrat0
        have ha₀Z : (a₀ : ℤ) = (b : ℤ) - (k : ℤ) * ((b : ℤ) - (a : ℤ)) := by
          dsimp only [a₀]
          zify [hkleb, hab]
        have hb₀Z : (b₀ : ℤ) = (b : ℤ) - (a : ℤ) := by
          dsimp only [b₀]
          zify [hab]
        rw [ha₀Z, hb₀Z] at h1
        exact h1
      have hgoalZ : ((aF : ℤ) + (k : ℤ) * (bF : ℤ)) * (a : ℤ) =
          ((aF : ℤ) + ((k : ℤ) - 1) * (bF : ℤ)) * (b : ℤ) := by
        linarith
      have hgoalNat : (aF + k * bF) * a = (aF + (k - 1) * bF) * b := by
        zify [hk1]
        exact hgoalZ
      exact hgoalNat
termination_by b
decreasing_by
  · omega
  · omega

end Erdos571
