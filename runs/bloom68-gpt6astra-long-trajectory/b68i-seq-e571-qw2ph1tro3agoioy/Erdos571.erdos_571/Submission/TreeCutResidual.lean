import Submission.TreeCutCover
import Submission.TreeCutForest

/-!
# Actual connected rooted residuals

For a nonempty connected set `P` of target nonroots, the residual has interior
`P`, roots all outside neighbors of `P`, and exactly the incident target edges.
Its inclusion into the target is an actual graph copy. In a tree it is a
connected subtree (hence induced), not a substituted source.

Every proper partial state admits such a residual with all boundary roots
fixed. Physical residual packings therefore discharge the entire proper-state
cover obligation. The resulting clean-fibre bound has no counting hypothesis.
-/

noncomputable section
open scoped Classical

namespace Erdos571.TreeCut
open Finset SimpleGraph RootedPacking StationaryTree

variable {R U V : Type*} [Fintype R] [Fintype U]

/-- The graph on the original nonroots. -/
abbrev core (T : SimpleGraph (R ⊕ U)) : SimpleGraph U := T.comap Sum.inr

/-- Outside neighbors, with their original physical target labels. -/
def Boundary (T : SimpleGraph (R ⊕ U)) (P : Finset U) :=
  {v : R ⊕ U // (∀ u ∈ P, v ≠ Sum.inr u) ∧ ∃ u ∈ P, T.Adj v (Sum.inr u)}

instance boundaryFintype (T : SimpleGraph (R ⊕ U)) (P : Finset U) : Fintype (Boundary T P) := by
  unfold Boundary
  infer_instance

/-- Literal inclusion of the residual positions into target positions. -/
def residualVertex (T : SimpleGraph (R ⊕ U)) (P : Finset U) :
    Boundary T P ⊕ P → R ⊕ U := Sum.elim Subtype.val (fun u => Sum.inr u.val)

lemma residualVertex_injective (T : SimpleGraph (R ⊕ U)) (P : Finset U) :
    Function.Injective (residualVertex T P) := by
  rintro (r | u) (s | v) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · exact (r.property.1 v.val v.property h).elim
  · exact (s.property.1 u.val u.property h.symm).elim
  · exact congrArg Sum.inr (Subtype.ext (Sum.inr_injective h))

/-- Precisely the incident target pattern. There are no root-root edges. -/
def residual (T : SimpleGraph (R ⊕ U)) (P : Finset U) : SimpleGraph (Boundary T P ⊕ P) where
  Adj
    | .inl _, .inl _ => False
    | .inl r, .inr u => T.Adj r.val (.inr u.val)
    | .inr u, .inl r => T.Adj (.inr u.val) r.val
    | .inr u, .inr v => T.Adj (.inr u.val) (.inr v.val)
  symm.symm := by
    rintro (r | u) (s | v) h
    · exact h
    · exact h.symm
    · exact h.symm
    · exact h.symm
  loopless.irrefl := by
    rintro (r | u) h
    · exact h
    · exact T.irrefl h

lemma residual_rootsIndependent (T : SimpleGraph (R ⊕ U)) (P : Finset U) :
    RootedGraph.RootsIndependent (residual T P) := fun _ _ => not_false

/-- Ordinary injective homomorphism into the actual target. -/
def residualCopy (T : SimpleGraph (R ⊕ U)) (P : Finset U) : Copy (residual T P) T where
  toHom := {
    toFun := residualVertex T P
    map_rel' := by
      rintro (r | u) (s | v) h
      · exact h.elim
      · exact h
      · exact h
      · exact h }
  injective' := residualVertex_injective T P

@[simp] lemma residualCopy_root (T : SimpleGraph (R ⊕ U)) (P : Finset U) (b : Boundary T P) :
    residualCopy T P (.inl b) = b.val := rfl
@[simp] lemma residualCopy_nonroot (T : SimpleGraph (R ⊕ U)) (P : Finset U) (u : P) :
    residualCopy T P (.inr u) = Sum.inr u.val := rfl

/-- A connected interior plus its outside neighbors is connected. -/
theorem residual_connected (T : SimpleGraph (R ⊕ U)) (P : Finset U)
    (hP : ((core T).induce (P : Set U)).Connected) : (residual T P).Connected := by
  let f : (core T).induce (P : Set U) →g residual T P := {
    toFun := Sum.inr
    map_rel' := fun {a b} h => h }
  have hreach (x : Boundary T P ⊕ P) :
      ∃ u : P, (residual T P).Reachable x (.inr u) := by
    cases x with
    | inl b =>
      obtain ⟨u, hu, ha⟩ := b.property.2
      exact ⟨⟨u, hu⟩, (show (residual T P).Adj (.inl b) (.inr ⟨u, hu⟩) from ha).reachable⟩
    | inr u => exact ⟨u, SimpleGraph.Reachable.refl _⟩
  letI : Nonempty (Boundary T P ⊕ P) := hP.nonempty.map Sum.inr
  refine ⟨?_⟩
  intro x y
  obtain ⟨u, hu⟩ := hreach x
  obtain ⟨v, hv⟩ := hreach y
  exact hu.trans (((hP.preconnected u v).map f).trans hv.symm)

/-- In a tree the literal residual copy is induced, by acyclicity. -/
def residualEmbedding {T : SimpleGraph (R ⊕ U)} (hT : T.IsTree) (P : Finset U)
    (hP : ((core T).induce (P : Set U)).Connected) : residual T P ↪g T :=
  embeddingOfCopy (residual_connected T P hP) hT.isAcyclic (residualCopy T P)

/-- Every ordinary residual source is a tree. -/
theorem residual_isTree {T : SimpleGraph (R ⊕ U)} (hT : T.IsTree) (P : Finset U)
    (hP : ((core T).induce (P : Set U)).Connected) : (residual T P).IsTree :=
  ⟨residual_connected T P hP, hT.isAcyclic.comap (residualCopy T P).toHom (residualCopy T P).injective⟩

/-- Every residual boundary root is a genuine leaf. Its unique neighbor is
an interior vertex, so it is also a valid ordinary-source leaf port. -/
theorem residual_root_leaf {T : SimpleGraph (R ⊕ U)} (hT : T.IsTree) (P : Finset U)
    (hP : ((core T).induce (P : Set U)).Connected) (b : Boundary T P) :
    ∃ u : P, Leaf (residual T P) (.inl b) (.inr u) := by
  obtain ⟨u, hu, hbu⟩ := b.property.2
  let u₀ : P := ⟨u, hu⟩
  let f : (core T).induce (P : Set U) →g residual T P := {
    toFun := Sum.inr
    map_rel' := fun {_ _} h => h }
  have hfi : Function.Injective f := Sum.inr_injective
  have ha : (residual T P).Adj (.inl b) (.inr u₀) := hbu
  refine ⟨u₀, ?_⟩
  intro x
  constructor
  · intro hx
    cases x with
    | inl c => exact hx.elim
    | inr v =>
      obtain ⟨p, hp⟩ := hP.exists_isPath u₀ v
      have hnot : (Sum.inl b : Boundary T P ⊕ P) ∉ (p.map f).support := by
        rw [Walk.support_map]
        simp [f]
      let path := Walk.cons ha (p.map f)
      have hpath : path.IsPath := (Walk.IsPath.map hfi hp).cons hnot
      have he := (residual_isTree hT P hP).isAcyclic.eq_snd_of_adj_start
        hpath hx path.end_mem_support
      simpa only [path, Walk.snd_cons] using he
  · rintro rfl
    exact ha

/-- All labelled connected proper nonroot sets, not just isomorphism types. -/
abbrev ResidualIndex (T : SimpleGraph (R ⊕ U)) :=
  {P : Finset U // P ≠ Finset.univ ∧ ((core T).induce (P : Set U)).Connected}

lemma residualIndex_nonempty {T : SimpleGraph (R ⊕ U)} (j : ResidualIndex T) : j.val.Nonempty := by
  obtain ⟨u⟩ := j.property.2.nonempty
  exact ⟨u.val, u.property⟩

/-- A proper residual has a boundary root: connectedness of the actual
target supplies an edge leaving its nonempty interior. -/
theorem residual_boundary_nonempty {T : SimpleGraph (R ⊕ U)} (hT : T.Connected)
    (j : ResidualIndex T) : Nonempty (Boundary T j.val) := by
  obtain ⟨u, hu⟩ := residualIndex_nonempty j
  obtain ⟨v, hv⟩ : ∃ v : U, v ∉ j.val := by
    by_contra hn
    apply j.property.1
    ext v
    simp only [Finset.mem_univ, iff_true]
    exact Classical.not_not.mp (fun hv => hn ⟨v, hv⟩)
  let s : Set (R ⊕ U) := {x | ∃ u ∈ j.val, x = Sum.inr u}
  obtain ⟨p⟩ := hT (.inr u) (.inr v)
  have hs : Sum.inr u ∈ s := ⟨u, hu, rfl⟩
  have hn : Sum.inr v ∉ s := by
    rintro ⟨w, hw, he⟩
    exact hv ((Sum.inr_injective he).symm ▸ hw)
  obtain ⟨d, _, hstart, hend⟩ := p.exists_boundary_dart s hs hn
  obtain ⟨w, hw, he⟩ := hstart
  refine ⟨⟨d.snd, ?_, w, hw, ?_⟩⟩
  · intro z hz hez
    exact hend ⟨z, hz, hez⟩
  · simpa only [he] using d.adj.symm

/-- Every proper residual admits an ordinary leaf port with a non-output
anchor. This is the geometric interface needed by reservoir marking. -/
theorem residual_has_leaf_port {T : SimpleGraph (R ⊕ U)} (hT : T.IsTree)
    (j : ResidualIndex T) :
    ∃ (b : Boundary T j.val) (u : j.val), Leaf (residual T j.val) (.inl b) (.inr u) := by
  obtain ⟨b⟩ := residual_boundary_nonempty hT.connected j
  obtain ⟨u, hu⟩ := residual_root_leaf hT j.val j.property.2 b
  exact ⟨b, u, hu⟩

/-- An unknown connected component exists at every proper state. All of its
neighbors outside itself belong to the known set. This is the main geometric
obligation in the automatic all-residual cover. -/
theorem exists_unknown_component (H : SimpleGraph U) (A : Finset U)
    (hA : A.Nonempty) (hp : A ≠ Finset.univ) :
    ∃ P : Finset U, P ≠ Finset.univ ∧ (H.induce (P : Set U)).Connected ∧
      Disjoint P A ∧ ∀ u ∈ P, ∀ v, H.Adj u v → v ∉ P → v ∈ A := by
  obtain ⟨u₀, hu₀⟩ : ∃ u : U, u ∉ A := by
    by_contra hn
    apply hp
    ext u
    simp only [Finset.mem_univ, iff_true]
    exact Classical.not_not.mp (fun hu => hn ⟨u, hu⟩)
  let K := H.induce {u | u ∉ A}
  let c : K.ConnectedComponent := K.connectedComponentMk ⟨u₀, hu₀⟩
  let e : c.toSimpleGraph ↪g H :=
    (SimpleGraph.Embedding.induce {u | u ∉ A}).comp (SimpleGraph.Embedding.induce c.supp)
  let P : Finset U := Finset.univ.image e
  have hmem (u : U) : u ∈ P ↔ ∃ v : c, e v = u := by simp [P]
  have hPA : Disjoint P A := by
    apply Finset.disjoint_left.mpr
    intro u hu ha
    obtain ⟨v, rfl⟩ := (hmem u).mp hu
    exact v.val.property ha
  have hproper : P ≠ Finset.univ := by
    intro he
    obtain ⟨u, hu⟩ := hA
    exact Finset.disjoint_left.mp hPA (he ▸ Finset.mem_univ u) hu
  have hconn : (H.induce (P : Set U)).Connected := by
    have hs : (P : Set U) = Set.range e := by ext u; simpa using hmem u
    rw [hs]
    exact e.isoInduceRange.connected_iff.mp c.connected_toSimpleGraph
  refine ⟨P, hproper, hconn, hPA, ?_⟩
  intro u hu v huv hvP
  by_contra hvA
  obtain ⟨w, rfl⟩ := (hmem u).mp hu
  have hvc : (⟨v, hvA⟩ : {u // u ∉ A}) ∈ c.supp :=
    c.mem_supp_of_adj_mem_supp w.property huv
  exact hvP ((hmem v).mpr ⟨⟨⟨v, hvA⟩, hvc⟩, rfl⟩)

/-- All boundary outputs of the chosen residual are original roots or known
nonroots. In particular no test root is silently left unfixed. -/
theorem boundary_known (T : SimpleGraph (R ⊕ U)) {A P : Finset U}
    (hclosed : ∀ u ∈ P, ∀ v, (core T).Adj u v → v ∉ P → v ∈ A)
    (b : Boundary T P) :
    ∀ v : U, b.val = Sum.inr v → v ∈ A := by
  intro v hv
  obtain ⟨u, hu, ha⟩ := b.property.2
  have hvP : v ∉ P := fun h => b.property.1 v h hv
  exact hclosed u hu v (by change T.Adj (.inr u) (.inr v); simpa only [hv] using ha.symm) hvP

variable (G : SimpleGraph V) (T : SimpleGraph (R ⊕ U))

/-- Cleanliness is defined by *whole-host physical ampleness* of every actual
ordinary residual. It is not a capacity of tagged roles or restricted copies. -/
def Clean (q : ℕ) (φ : R ⊕ U → V) : Prop :=
  ∀ j : ResidualIndex T, ¬Ample (residual T j.val) G (fun b => φ b.val) q

/-- The full data for a selected clean assignment. -/
def CleanCopy (q : ℕ) (φ : R ⊕ U → V) : Prop :=
  IsHom G T φ ∧ Function.Injective φ ∧ Clean G T q φ

/-- Construct an actual copy from a selected assignment. -/
def assignmentCopy (φ : R ⊕ U → V) (hh : IsHom G T φ) (hi : Function.Injective φ) : Copy T G :=
  ⟨⟨φ, fun {_ _} h => hh h⟩, hi⟩

/-- Automatic proper-state cover, instantiated with actual rooted subgraphs.
Neither the recursive completion bound nor any numerical count is an input. -/
theorem clean_properStateCover (C : Finset (R ⊕ U → V)) {q : ℕ} (hq : 0 < q)
    (hC : ∀ φ ∈ C, CleanCopy G T q φ) (w : R → V)
    (hroots : ∀ φ ∈ C, ∀ r, φ (.inl r) = w r) :
    ProperStateCover C (fun φ u => φ (.inr u)) ((Fintype.card U)^2 * (q-1)) := by
  apply properStateCover_of_light_tests
  intro A z hA hp
  obtain ⟨P, hproper, hconn, hPA, hclosed⟩ := exists_unknown_component (core T) A hA hp
  refine ⟨P, hPA, ?_⟩
  rintro ⟨c, hc⟩
  let i₀ : Fin q := ⟨0, hq⟩
  have hmem (i : Fin q) : (c i).val ∈ C := ((mem_fibre _ _ _ _ _).mp (c i).property).1
  have hfix (i : Fin q) (u : U) (hu : u ∈ A) : (c i).val (.inr u) = z u :=
    ((mem_fibre _ _ _ _ _).mp (c i).property).2 u hu
  let j : ResidualIndex T := ⟨P, hproper, hconn⟩
  apply (hC _ (hmem i₀)).2.2 j
  let copies (i : Fin q) : Copy (residual T P) G :=
    (assignmentCopy G T (c i).val (hC _ (hmem i)).1 (hC _ (hmem i)).2.1).comp (residualCopy T P)
  refine ⟨copies, ?_, ?_⟩
  · intro i b
    change (c i).val b.val = (c i₀).val b.val
    cases hb : b.val with
    | inl r => exact (hroots _ (hmem i) r).trans (hroots _ (hmem i₀) r).symm
    | inr u =>
      have hu := boundary_known T hclosed b u hb
      exact (hfix i u hu).trans (hfix i₀ u hu).symm
  · exact hc

/-- Actual forbidden-power freeness supplies the initial physical no-packing
hypothesis. This direction does not even require independent roots. -/
theorem clean_fibre_bound (C : Finset (R ⊕ U → V)) {t q : ℕ}
    (ht : 0 < t) (hq : 0 < q) (hfree : (RootedGraph.power T (Fin t)).Free G)
    (hC : ∀ φ ∈ C, CleanCopy G T q φ) (w : R → V)
    (hroots : ∀ φ ∈ C, ∀ r, φ (.inl r) = w r) :
    C.card ≤ (Fintype.card U)^2 * (t-1) *
      ((Fintype.card U)^2 * (q-1))^(Fintype.card U-1) := by
  apply card_le_of_properStateCover C (fun φ u => φ (.inr u)) ?_ ?_
    (clean_properStateCover G T C hq hC w hroots)
  · intro φ hφ ψ hψ he
    funext v
    cases v with
    | inl r => exact (hroots φ hφ r).trans (hroots ψ hψ r).symm
    | inr u => exact congrFun he u
  · rintro ⟨c, hc⟩
    have ha : Ample T G w t := by
      refine ⟨fun i => assignmentCopy G T (c i).val (hC _ (c i).property).1
        (hC _ (c i).property).2.1, ?_, hc⟩
      intro i r
      exact hroots _ (c i).property r
    obtain ⟨f, _⟩ := ha.hasRootedPower (ha.root_injective ht)
    exact hfree ⟨f⟩

end Erdos571.TreeCut
