import FormalConjecturesUtil
import Submission.RootedGraph

/-!
# The balanced-union counting lemma

For a finite graph `F` on `R ⊕ U`, `Balanced F` means
`|E(F)| * |S| ≤ |U| * |{e ∈ E(F) : e meets S}|` for every `S : Finset U`.
Edges are unordered pairs (`Sym2`), and an edge meeting two vertices of `S` is
counted only once. `BalancedRooted F` also records independence of the roots.

`balanced_union` proves `b * v ≤ a * m` for any finite family of individually
injective vertex maps agreeing on the roots. Here `a = |U|`, `b = |E(F)|`,
`v` counts distinct nonroot images, and `m` counts distinct image edges.
Different copies may coincide or identify *different* nonroot roles. There
is no injectivity assumption on the map from the disjoint union of copies.

The proof records the new nonroot roles when adding a copy. Their incident
edges inject into the new host edges. Balance bounds each increment, and
`weighted_biUnion_card_le` adds the increments. Root independence, positivity,
connectedness, and acyclicity are not needed for this inequality itself.
The host need not be finite; in particular the result applies uniformly to
all finite hosts. Only `U` and `F.edgeSet` need enumerations.
-/

namespace Erdos571.AlgebraicLower.Union

open SimpleGraph

universe uR uU uV uI uE

variable {R : Type uR} {U : Type uU} {V : Type uV} {I : Type uI}

/- ## Adding finite unions by their increments -/

/-- A weighted inequality for each new part implies the inequality for the
whole union. No disjointness of the members of either family is assumed. -/
theorem weighted_biUnion_card_le {E : Type uE} [DecidableEq V] [DecidableEq E]
    (vertices : I → Finset V) (edges : I → Finset E) (a b : ℕ)
    (hstep : ∀ (s : Finset I) (i : I),
      b * (vertices i \ s.biUnion vertices).card ≤
        a * (edges i \ s.biUnion edges).card) (s : Finset I) :
    b * (s.biUnion vertices).card ≤ a * (s.biUnion edges).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.biUnion_insert, ← Finset.card_sdiff_add_card, Nat.mul_add]
    exact Nat.add_le_add (hstep s i) ih

/- ## Balance, with distinct unordered incident edges -/

/-- Edges with at least one endpoint in the designated set of nonroot roles. -/
noncomputable def incidentEdges (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet]
    (S : Finset U) : Finset (Sym2 (R ⊕ U)) := by
  classical
  exact F.edgeFinset.filter (fun e => ∃ u ∈ S, Sum.inr u ∈ e)

@[simp] theorem mem_incidentEdges (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet]
    (S : Finset U) (e : Sym2 (R ⊕ U)) :
    e ∈ incidentEdges F S ↔ e ∈ F.edgeFinset ∧ ∃ u ∈ S, Sum.inr u ∈ e := by
  classical
  simp [incidentEdges]

@[simp] theorem incidentEdges_empty (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet] :
    incidentEdges F ∅ = ∅ := by
  classical
  simp [incidentEdges]

/-- Integer cross-multiplied balance. Empty sets and the whole nonroot set
are included; no division or nonzero-cardinality convention is needed. -/
def Balanced [Fintype U] (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet] : Prop :=
  ∀ S : Finset U, F.edgeFinset.card * S.card ≤
    Fintype.card U * (incidentEdges F S).card

/-- A balanced rooted graph in the independent-root convention of
`Submission.RootedGraph`. The counting theorem below only needs `balanced`. -/
structure BalancedRooted [Fintype U] (F : SimpleGraph (R ⊕ U))
    [Fintype F.edgeSet] : Prop where
  rootsIndependent : Erdos571.RootedGraph.RootsIndependent F
  balanced : Balanced F

/-- For independent roots, every edge is incident with the nonroot set. -/
theorem incidentEdges_univ [Fintype U] (F : SimpleGraph (R ⊕ U))
    [Fintype F.edgeSet] (hF : Erdos571.RootedGraph.RootsIndependent F) :
    incidentEdges F Finset.univ = F.edgeFinset := by
  classical
  ext e
  rw [mem_incidentEdges]
  constructor
  · exact And.left
  · intro he
    refine ⟨he, ?_⟩
    rcases e with ⟨r | u, t | w⟩
    · exact (hF r t (SimpleGraph.mem_edgeFinset.mp he)).elim
    · exact ⟨w, Finset.mem_univ _, Sym2.mem_mk_right _ _⟩
    · exact ⟨u, Finset.mem_univ _, Sym2.mem_mk_left _ _⟩
    · exact ⟨u, Finset.mem_univ _, Sym2.mem_mk_left _ _⟩

/- ## Images and their finite unions -/

/-- The nonroot vertex set of one copy. -/
noncomputable def nonrootImage [Fintype U] (f : R ⊕ U → V) : Finset V := by
  classical
  exact Finset.univ.image (fun u => f (.inr u))

/-- The distinct unordered edges in one image. -/
noncomputable def edgeImage (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet]
    (f : R ⊕ U → V) : Finset (Sym2 V) := by
  classical
  exact F.edgeFinset.image (Sym2.map f)

/-- Distinct nonroot images of the copies indexed by `s`. -/
noncomputable def unionNonroots [Fintype U] (f : I → R ⊕ U → V)
    (s : Finset I) : Finset V := by
  classical
  exact s.biUnion (fun i => nonrootImage (f i))

/-- Distinct unordered image edges of the copies indexed by `s`. -/
noncomputable def unionEdges (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet]
    (f : I → R ⊕ U → V) (s : Finset I) : Finset (Sym2 V) := by
  classical
  exact s.biUnion (fun i => edgeImage F (f i))

@[simp] theorem mem_nonrootImage [Fintype U] (f : R ⊕ U → V) (x : V) :
    x ∈ nonrootImage f ↔ ∃ u, f (.inr u) = x := by
  classical
  simp [nonrootImage]

@[simp] theorem mem_edgeImage (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet]
    (f : R ⊕ U → V) (e : Sym2 V) :
    e ∈ edgeImage F f ↔ ∃ d ∈ F.edgeFinset, Sym2.map f d = e := by
  classical
  simp [edgeImage]

@[simp] theorem mem_unionNonroots [Fintype U] (f : I → R ⊕ U → V)
    (s : Finset I) (x : V) :
    x ∈ unionNonroots f s ↔ ∃ i ∈ s, ∃ u, f i (.inr u) = x := by
  classical
  simp [unionNonroots]

@[simp] theorem mem_unionEdges (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet]
    (f : I → R ⊕ U → V) (s : Finset I) (e : Sym2 V) :
    e ∈ unionEdges F f s ↔ ∃ i ∈ s, ∃ d ∈ F.edgeFinset, Sym2.map (f i) d = e := by
  classical
  simp [unionEdges]

@[simp] theorem unionNonroots_empty [Fintype U] (f : I → R ⊕ U → V) :
    unionNonroots f ∅ = ∅ := by
  classical
  simp [unionNonroots]

@[simp] theorem unionEdges_empty (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet]
    (f : I → R ⊕ U → V) : unionEdges F f ∅ = ∅ := by
  classical
  simp [unionEdges]

@[simp] theorem unionNonroots_singleton [Fintype U] (f : I → R ⊕ U → V) (i : I) :
    unionNonroots f {i} = nonrootImage (f i) := by
  classical
  simp [unionNonroots]

@[simp] theorem unionEdges_singleton (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet]
    (f : I → R ⊕ U → V) (i : I) : unionEdges F f {i} = edgeImage F (f i) := by
  classical
  simp [unionEdges]

@[simp] theorem card_nonrootImage [Fintype U] (f : R ⊕ U → V)
    (hf : Function.Injective f) : (nonrootImage f).card = Fintype.card U := by
  classical
  exact (Finset.card_image_of_injective _ (hf.comp Sum.inr_injective)).trans
    Finset.card_univ

@[simp] theorem card_edgeImage (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet]
    (f : R ⊕ U → V) (hf : Function.Injective f) :
    (edgeImage F f).card = F.edgeFinset.card := by
  classical
  exact Finset.card_image_of_injective _ (Sym2.map.injective hf)

/-- Full injectivity of an individual copy forbids a nonroot from hitting
*any* fixed root. No condition on other nonroot images is used. -/
theorem nonroot_ne_root (ρ : R → V) (f : R ⊕ U → V)
    (hf : Function.Injective f) (hroot : ∀ r, f (.inl r) = ρ r) (u : U) (r : R) :
    f (.inr u) ≠ ρ r := by
  intro h
  exact Sum.inr_ne_inl (hf (h.trans (hroot r).symm))

/-- Consequently `unionNonroots` counts genuinely free host vertices,
not vertices that are also in the common root image. -/
theorem root_not_mem_unionNonroots [Fintype U] (ρ : R → V)
    (f : I → R ⊕ U → V) (hf : ∀ i, Function.Injective (f i))
    (hroot : ∀ i r, f i (.inl r) = ρ r) (s : Finset I) (r : R) :
    ρ r ∉ unionNonroots f s := by
  rintro h
  obtain ⟨i, hi, u, hu⟩ := (mem_unionNonroots f s _).mp h
  exact nonroot_ne_root ρ (f i) (hf i) (hroot i) u r hu

/-- Every endpoint of an old edge is either a fixed root or an old nonroot.
This remains true for arbitrary cross-role overlaps. -/
theorem endpoint_mem_roots_or_unionNonroots [Fintype U]
    (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet] (ρ : R → V)
    (f : I → R ⊕ U → V) (hroot : ∀ i r, f i (.inl r) = ρ r)
    (s : Finset I) {e : Sym2 V} (he : e ∈ unionEdges F f s)
    {x : V} (hx : x ∈ e) : (∃ r, x = ρ r) ∨ x ∈ unionNonroots f s := by
  obtain ⟨i, hi, d, hd, rfl⟩ := (mem_unionEdges F f s e).mp he
  obtain ⟨y, hy, hxy⟩ := Sym2.mem_map.mp hx
  cases y with
  | inl r => exact Or.inl ⟨r, hxy.symm.trans (hroot i r)⟩
  | inr u => exact Or.inr ((mem_unionNonroots f s x).mpr ⟨i, hi, u, hxy⟩)

/- ## The new-vertex / new-edge step -/

/-- Roles in the new copy whose images have not appeared as nonroots in any
old copy. The test uses the whole old image, not the same role in old copies. -/
noncomputable def newNonroots [Fintype U] (f : I → R ⊕ U → V)
    (s : Finset I) (i : I) : Finset U := by
  classical
  exact Finset.univ.filter (fun u => f i (.inr u) ∉ unionNonroots f s)

@[simp] theorem mem_newNonroots [Fintype U] (f : I → R ⊕ U → V)
    (s : Finset I) (i : I) (u : U) :
    u ∈ newNonroots f s i ↔ f i (.inr u) ∉ unionNonroots f s := by
  classical
  simp [newNonroots]

/-- The new roles map onto precisely the new nonroot images. -/
theorem image_newNonroots [Fintype U] [DecidableEq V] (f : I → R ⊕ U → V)
    (s : Finset I) (i : I) :
    (newNonroots f s i).image (fun u => f i (.inr u)) =
      nonrootImage (f i) \ unionNonroots f s := by
  classical
  ext x
  simp only [Finset.mem_image, mem_newNonroots, Finset.mem_sdiff, mem_nonrootImage]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, rfl⟩, hu⟩
  · rintro ⟨⟨u, rfl⟩, hu⟩
    exact ⟨u, hu, rfl⟩

/-- Injectivity is needed only within the newly added copy. -/
theorem card_newNonroots [Fintype U] [DecidableEq V] (f : I → R ⊕ U → V)
    (s : Finset I) (i : I) (hi : Function.Injective (f i)) :
    (newNonroots f s i).card = (nonrootImage (f i) \ unionNonroots f s).card := by
  rw [← image_newNonroots f s i]
  exact (Finset.card_image_of_injective _ (hi.comp Sum.inr_injective)).symm

/-- Every edge incident with a new nonroot maps to a new edge. This is the
key incidence statement: old copies may overlap in entirely unrelated roles. -/
theorem image_incidentEdges_subset_newEdges [Fintype U] [DecidableEq V]
    (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet] (ρ : R → V)
    (f : I → R ⊕ U → V) (hroot : ∀ j r, f j (.inl r) = ρ r)
    (s : Finset I) (i : I) (hi : Function.Injective (f i)) :
    (incidentEdges F (newNonroots f s i)).image (Sym2.map (f i)) ⊆
      edgeImage F (f i) \ unionEdges F f s := by
  classical
  intro e he
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨hdF, u, hu, hud⟩ := (mem_incidentEdges F _ d).mp hd
  refine Finset.mem_sdiff.mpr ⟨(mem_edgeImage F (f i) _).mpr ⟨d, hdF, rfl⟩, ?_⟩
  intro hold
  have hendpoint : f i (.inr u) ∈ Sym2.map (f i) d :=
    Sym2.mem_map.mpr ⟨.inr u, hud, rfl⟩
  rcases endpoint_mem_roots_or_unionNonroots F ρ f hroot s hold hendpoint with
    ⟨r, hr⟩ | hnonroot
  · exact nonroot_ne_root ρ (f i) hi (hroot i) u r hr
  · exact (mem_newNonroots f s i u).mp hu hnonroot

/-- The incident edges are distinct after mapping, so they give a cardinal
lower bound on the increment in the union's edge set. -/
theorem card_incidentEdges_le_newEdges [Fintype U] [DecidableEq V]
    (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet] (ρ : R → V)
    (f : I → R ⊕ U → V) (hroot : ∀ j r, f j (.inl r) = ρ r)
    (s : Finset I) (i : I) (hi : Function.Injective (f i)) :
    (incidentEdges F (newNonroots f s i)).card ≤
      (edgeImage F (f i) \ unionEdges F f s).card := by
  calc
    _ = ((incidentEdges F (newNonroots f s i)).image (Sym2.map (f i))).card :=
      (Finset.card_image_of_injective _ (Sym2.map.injective hi)).symm
    _ ≤ _ := Finset.card_le_card
      (image_incidentEdges_subset_newEdges F ρ f hroot s i hi)

/-- The exact incremental inequality `b * Δv ≤ a * Δm`. -/
theorem balanced_increment [Fintype U] [DecidableEq V]
    (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet] (hF : Balanced F)
    (ρ : R → V) (f : I → R ⊕ U → V) (hroot : ∀ j r, f j (.inl r) = ρ r)
    (s : Finset I) (i : I) (hi : Function.Injective (f i)) :
    F.edgeFinset.card * (nonrootImage (f i) \ unionNonroots f s).card ≤
      Fintype.card U * (edgeImage F (f i) \ unionEdges F f s).card := by
  rw [← card_newNonroots f s i hi]
  exact (hF (newNonroots f s i)).trans
    (Nat.mul_le_mul_left _ (card_incidentEdges_le_newEdges F ρ f hroot s i hi))

/-- **Balanced-union lemma.** Arbitrarily overlapping, individually injective
copies with fixed roots satisfy `a * m ≥ b * v`. An embedding of the roots is
explicit, but no embedding of the union of the nonroot domains is assumed.
The theorem includes the empty family and repeated copies. -/
theorem balanced_union [Fintype U]
    (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet] (hF : Balanced F)
    (ρ : R ↪ V) (f : I → R ⊕ U → V) (hf : ∀ i, Function.Injective (f i))
    (hroot : ∀ i r, f i (.inl r) = ρ r) (s : Finset I) :
    F.edgeFinset.card * (unionNonroots f s).card ≤
      Fintype.card U * (unionEdges F f s).card := by
  classical
  exact weighted_biUnion_card_le (fun i => nonrootImage (f i))
    (fun i => edgeImage F (f i)) (Fintype.card U) F.edgeFinset.card
    (fun t i => balanced_increment F hF ρ f hroot t i (hf i)) s

/- ## Size bounds, empty families, and repeated copies -/

/-- The trivial upper bound on distinct image vertices, without injectivity. -/
theorem card_unionNonroots_le [Fintype U] (f : I → R ⊕ U → V) (s : Finset I) :
    (unionNonroots f s).card ≤ s.card * Fintype.card U := by
  classical
  apply Finset.card_biUnion_le_card_mul
  intro i hi
  exact Finset.card_image_le.trans (by simp)

/-- The union has at most `s.card * b` edges, also when copies repeat. -/
theorem card_unionEdges_le (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet]
    (f : I → R ⊕ U → V) (s : Finset I) :
    (unionEdges F f s).card ≤ s.card * F.edgeFinset.card := by
  classical
  exact Finset.card_biUnion_le_card_mul _ _ _ (fun _ _ => Finset.card_image_le)

/-- Repeating one copy adds no nonroot vertices. -/
theorem unionNonroots_const [Fintype U] (f : R ⊕ U → V)
    (s : Finset I) (hs : s.Nonempty) :
    unionNonroots (fun _ : I => f) s = nonrootImage f := by
  classical
  ext x
  rw [mem_unionNonroots, mem_nonrootImage]
  constructor
  · rintro ⟨i, hi, u, hu⟩
    exact ⟨u, hu⟩
  · rintro ⟨u, hu⟩
    obtain ⟨i, hi⟩ := hs
    exact ⟨i, hi, u, hu⟩

/-- Repeating one copy adds no edges. -/
theorem unionEdges_const (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet]
    (f : R ⊕ U → V) (s : Finset I) (hs : s.Nonempty) :
    unionEdges F (fun _ : I => f) s = edgeImage F f := by
  classical
  ext e
  rw [mem_unionEdges, mem_edgeImage]
  constructor
  · rintro ⟨i, hi, d, hd, hde⟩
    exact ⟨d, hd, hde⟩
  · rintro ⟨d, hd, hde⟩
    obtain ⟨i, hi⟩ := hs
    exact ⟨i, hi, d, hd, hde⟩

/-- A single injective copy has exactly `a` nonroots and `b` edges. -/
theorem singleton_counts [Fintype U]
    (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet]
    (f : I → R ⊕ U → V) (i : I) (hi : Function.Injective (f i)) :
    (unionNonroots f {i}).card = Fintype.card U ∧
      (unionEdges F f {i}).card = F.edgeFinset.card := by
  simp [hi]

/-- Any positive number of identical copies still has exactly `a` nonroots
and `b` edges. The family of copies is not required to be injective. -/
theorem repeated_counts [Fintype U]
    (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet]
    (f : R ⊕ U → V) (hf : Function.Injective f) (s : Finset I) (hs : s.Nonempty) :
    (unionNonroots (fun _ : I => f) s).card = Fintype.card U ∧
      (unionEdges F (fun _ : I => f) s).card = F.edgeFinset.card := by
  rw [unionNonroots_const f s hs, unionEdges_const F f s hs]
  exact ⟨card_nonrootImage f hf, card_edgeImage F f hf⟩

/- ## The actual union graph and graph-homomorphic copies -/

/-- The union graph on the host vertex type. Its edge set is exactly
`unionEdges` for individually injective maps. The free-vertex count is
`unionNonroots.card`, not the cardinality of the ambient host or the support;
thus isolated nonroot vertices are counted too. -/
noncomputable def unionGraph (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet]
    (f : I → R ⊕ U → V) (s : Finset I) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (unionEdges F f s : Set (Sym2 V))

/-- Injective copies of a loopless graph never create diagonal edges. -/
theorem not_isDiag_of_mem_unionEdges (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet]
    (f : I → R ⊕ U → V) (hf : ∀ i, Function.Injective (f i))
    (s : Finset I) {e : Sym2 V} (he : e ∈ unionEdges F f s) : ¬ e.IsDiag := by
  obtain ⟨i, hi, d, hd, rfl⟩ := (mem_unionEdges F f s e).mp he
  exact fun h => F.not_isDiag_of_mem_edgeFinset hd ((Sym2.isDiag_map (hf i)).mp h)

/-- No edge is lost when constructing the loopless union graph. -/
@[simp] theorem mem_unionGraph_edgeSet (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet]
    (f : I → R ⊕ U → V) (hf : ∀ i, Function.Injective (f i))
    (s : Finset I) (e : Sym2 V) :
    e ∈ (unionGraph F f s).edgeSet ↔ e ∈ unionEdges F f s := by
  rw [unionGraph, SimpleGraph.edgeSet_fromEdgeSet]
  simp only [Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet]
  constructor
  · exact And.left
  · intro he
    exact ⟨he, not_isDiag_of_mem_unionEdges F f hf s he⟩

theorem edgeSet_unionGraph (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet]
    (f : I → R ⊕ U → V) (hf : ∀ i, Function.Injective (f i)) (s : Finset I) :
    (unionGraph F f s).edgeSet = (unionEdges F f s : Set (Sym2 V)) := by
  ext e
  exact mem_unionGraph_edgeSet F f hf s e

/-- The union-edge count is literally the graph's `edgeFinset.card`, for any
chosen enumeration of its edge set (automatic for finite hosts). -/
theorem edgeFinset_unionGraph (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet]
    (f : I → R ⊕ U → V) (hf : ∀ i, Function.Injective (f i)) (s : Finset I)
    [Fintype (unionGraph F f s).edgeSet] :
    (unionGraph F f s).edgeFinset = unionEdges F f s := by
  ext e
  rw [SimpleGraph.mem_edgeFinset, mem_unionGraph_edgeSet F f hf s]

/-- Independent roots stay independent in the union, even for overlapping
copies. This is separate from the balance inequality. -/
theorem rootsIndependent_unionGraph
    (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet]
    (hF : Erdos571.RootedGraph.RootsIndependent F) (ρ : R → V)
    (f : I → R ⊕ U → V) (hf : ∀ i, Function.Injective (f i))
    (hroot : ∀ i r, f i (.inl r) = ρ r) (s : Finset I) :
    ∀ r t, ¬ (unionGraph F f s).Adj (ρ r) (ρ t) := by
  intro r t h
  have he : s(ρ r, ρ t) ∈ unionEdges F f s := h.1
  obtain ⟨i, hi, d, hd, hde⟩ := (mem_unionEdges F f s _).mp he
  have hmap : Sym2.map (f i) d = Sym2.map (f i) s(Sum.inl r, Sum.inl t) := by
    simpa only [Sym2.map_mk, hroot] using hde
  have hd_eq := Sym2.map.injective (hf i) hmap
  rw [hd_eq] at hd
  exact hF r t (SimpleGraph.mem_edgeFinset.mp hd)

/-- Every member of the family is an injective graph copy in the union.
Only membership of the index and individual injectivity are required. -/
def copyIntoUnionGraph (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet]
    (f : I → R ⊕ U → V) (hf : ∀ i, Function.Injective (f i))
    (s : Finset I) (i : I) (hi : i ∈ s) : SimpleGraph.Copy F (unionGraph F f s) where
  toHom :=
    { toFun := f i
      map_rel' := by
        intro x y hxy
        change s(f i x, f i y) ∈ (unionGraph F f s).edgeSet
        apply (mem_unionGraph_edgeSet F f hf s _).mpr
        exact (mem_unionEdges F f s _).mpr
          ⟨i, hi, s(x, y), SimpleGraph.mem_edgeFinset.mpr hxy, rfl⟩ }
  injective' := hf i

@[simp] theorem copyIntoUnionGraph_apply (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet]
    (f : I → R ⊕ U → V) (hf : ∀ i, Function.Injective (f i))
    (s : Finset I) (i : I) (hi : i ∈ s) (x : R ⊕ U) :
    copyIntoUnionGraph F f hf s i hi x = f i x := rfl

/-- The lower bound expressed using the actual union graph's edge finset. -/
theorem balanced_union_edgeFinset [Fintype U]
    (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet] (hF : Balanced F)
    (ρ : R ↪ V) (f : I → R ⊕ U → V) (hf : ∀ i, Function.Injective (f i))
    (hroot : ∀ i r, f i (.inl r) = ρ r) (s : Finset I)
    [Fintype (unionGraph F f s).edgeSet] :
    F.edgeFinset.card * (unionNonroots f s).card ≤
      Fintype.card U * (unionGraph F f s).edgeFinset.card := by
  rw [edgeFinset_unionGraph F f hf s]
  exact balanced_union F hF ρ f hf hroot s

/-- For genuine (not necessarily induced) copies into a host graph, every
union edge is a host edge. Thus the counting theorem concerns precisely the
usual union of copies, not an abstract role-aligned surrogate. -/
theorem unionEdges_copies_subset (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet]
    {G : SimpleGraph V} (c : I → SimpleGraph.Copy F G) (s : Finset I) :
    (unionEdges F (fun i => c i) s : Set (Sym2 V)) ⊆ G.edgeSet := by
  intro e he
  obtain ⟨i, hi, d, hd, rfl⟩ := (mem_unionEdges F (fun i => c i) s e).mp he
  exact (c i).toHom.map_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp hd)

/-- The union of graph copies is a subgraph of their common host. -/
theorem unionGraph_copies_le (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet]
    {G : SimpleGraph V} (c : I → SimpleGraph.Copy F G) (s : Finset I) :
    unionGraph F (fun i => c i) s ≤ G := by
  apply SimpleGraph.edgeSet_subset_edgeSet.mp
  rw [edgeSet_unionGraph F (fun i => c i) (fun i => (c i).injective) s]
  exact unionEdges_copies_subset F c s

/-- The main theorem for Mathlib's injective graph homomorphisms `Copy`.
There is no assumption of inducedness or of distinctness of the copies. -/
theorem balanced_copy_union [Fintype U]
    (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet] (hF : Balanced F)
    {G : SimpleGraph V} (ρ : R ↪ V) (c : I → SimpleGraph.Copy F G)
    (hroot : ∀ i r, c i (.inl r) = ρ r) (s : Finset I) :
    F.edgeFinset.card * (unionNonroots (fun i => c i) s).card ≤
      Fintype.card U * (unionEdges F (fun i => c i) s).card :=
  balanced_union F hF ρ (fun i => c i) (fun i => (c i).injective) hroot s

/-- Uniform finite-host form for any `s` copies, including `s = 0`.
The three bounds are `b*v ≤ a*m`, `m ≤ s*b`, and `v ≤ s*a`.
No decidable adjacency or fixed host size is built into the definition of balance. -/
theorem balanced_copy_union_fin [Fintype U]
    (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet] (hF : Balanced F)
    {N s : ℕ} (G : SimpleGraph (Fin N)) (ρ : R ↪ Fin N)
    (c : Fin s → SimpleGraph.Copy F G) (hroot : ∀ i r, c i (.inl r) = ρ r) :
    let v := (unionNonroots (fun i => c i) Finset.univ).card
    let m := (unionEdges F (fun i => c i) Finset.univ).card
    F.edgeFinset.card * v ≤ Fintype.card U * m ∧
      m ≤ s * F.edgeFinset.card ∧ v ≤ s * Fintype.card U := by
  dsimp only
  refine ⟨balanced_copy_union F hF ρ c hroot Finset.univ, ?_, ?_⟩
  · simpa using card_unionEdges_le F (fun i => c i) Finset.univ
  · simpa using card_unionNonroots_le (fun i => c i) Finset.univ

/- ## Checked examples -/

/-- Zero nonroots cause no exceptional division or positivity case. -/
theorem balanced_of_isEmpty_nonroots [Fintype U] [IsEmpty U]
    (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet] : Balanced F := by
  intro S
  have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
  simp [hS]

/-- Edgeless graphs are balanced, including graphs with isolated nonroots. -/
theorem balanced_bot [Fintype U] : Balanced (⊥ : SimpleGraph (R ⊕ U)) := by
  intro S
  simp

/-- The `Fin 0` indexing convention gives zero vertices and zero edges. -/
example [Fintype U] (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet]
    (f : Fin 0 → R ⊕ U → V) :
    (unionNonroots f Finset.univ).card = 0 ∧
      (unionEdges F f Finset.univ).card = 0 := by
  simp [Finset.univ_eq_empty]

/-- A singleton family attains equality, whether or not the base is balanced. -/
example [Fintype U] (F : SimpleGraph (R ⊕ U)) [Fintype F.edgeSet]
    (f : I → R ⊕ U → V) (i : I) (hi : Function.Injective (f i)) :
    F.edgeFinset.card * (unionNonroots f {i}).card =
      Fintype.card U * (unionEdges F f {i}).card := by
  simp [hi, Nat.mul_comm]

namespace Examples

/-- A nontrivial balanced rooted graph: a two-leaf star, rooted at its centre. -/
abbrev star : SimpleGraph (Unit ⊕ Bool) := completeBipartiteGraph Unit Bool

instance : DecidableRel star.Adj := by
  intro x y
  change Decidable (x.isLeft ∧ y.isRight ∨ x.isRight ∧ y.isLeft)
  infer_instance

/-- The edge belonging to a leaf role. -/
def starEdge (u : Bool) : Sym2 (Unit ⊕ Bool) := s(Sum.inl (), Sum.inr u)

theorem starEdge_injective : Function.Injective starEdge := by
  intro u v h
  simpa [starEdge, Sym2.eq_iff] using h

theorem star_edgeFinset : star.edgeFinset = {starEdge false, starEdge true} := by
  ext e
  rcases e with ⟨r | u, t | v⟩
  · simp [starEdge]
  · cases v <;> simp [starEdge, completeBipartiteGraph_adj]
  · cases u <;> simp [starEdge, completeBipartiteGraph_adj]
  · simp [starEdge, completeBipartiteGraph_adj]

theorem star_edges_card : star.edgeFinset.card = 2 := by
  rw [star_edgeFinset]
  decide

theorem star_incidentEdges (S : Finset Bool) :
    incidentEdges star S = S.image starEdge := by
  classical
  ext e
  rcases e with ⟨r | u, t | v⟩ <;>
    simp [starEdge, Sym2.mem_iff, completeBipartiteGraph_adj]

theorem star_balancedRooted : BalancedRooted star where
  rootsIndependent := by
    intro r t
    simp
  balanced := by
    intro S
    rw [star_incidentEdges, Finset.card_image_of_injective _ starEdge_injective]
    simp [star_edges_card]

/-- The root is host vertex zero. -/
def root : Unit ↪ Fin 4 := ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩

/-- The first copy uses leaves `1,2`; the second uses `2,3`. Thus the shared
host vertex `2` has different nonroot roles in the two copies. -/
def maps : Bool → Unit ⊕ Bool → Fin 4
  | _, .inl _ => 0
  | false, .inr false => 1
  | false, .inr true => 2
  | true, .inr false => 2
  | true, .inr true => 3

theorem maps_injective : ∀ i, Function.Injective (maps i) := by decide

theorem maps_fixed_roots : ∀ i r, maps i (.inl r) = root r := by decide

/-- This family deliberately violates any joint-injectivity requirement. -/
theorem maps_not_jointly_injective :
    ¬ Function.Injective (fun p : Bool × Bool => maps p.1 (.inr p.2)) := by
  intro h
  have hpair : (false, true) = (true, false) := h rfl
  exact Bool.false_ne_true (congrArg Prod.fst hpair)

/-- These are actual copies into a finite host, not just vertex assignments. -/
def copies (i : Bool) : SimpleGraph.Copy star (⊤ : SimpleGraph (Fin 4)) where
  toHom :=
    { toFun := maps i
      map_rel' := fun h => (maps_injective i).ne h.ne }
  injective' := maps_injective i

theorem overlap_nonroots :
    unionNonroots maps Finset.univ = ({1, 2, 3} : Finset (Fin 4)) := by
  ext x
  simp [unionNonroots, nonrootImage, maps, Fintype.univ_bool, or_assoc, or_comm]

theorem overlap_edges : unionEdges star maps Finset.univ =
    ({s(0, 1), s(0, 2), s(0, 3)} : Finset (Sym2 (Fin 4))) := by
  ext e
  simp [unionEdges, edgeImage, star_edgeFinset, starEdge, maps, Fintype.univ_bool, or_comm]

/-- Both counts are `3`, rather than the disjoint-copy value `4`. -/
theorem overlap_counts :
    (unionNonroots maps Finset.univ).card = 3 ∧
      (unionEdges star maps Finset.univ).card = 3 := by
  rw [overlap_nonroots, overlap_edges]
  decide

/-- Apply the proved inequality to actual cross-role-overlapping graph copies. -/
theorem overlap_bound :
    star.edgeFinset.card * (unionNonroots (fun i => copies i) Finset.univ).card ≤
      Fintype.card Bool * (unionEdges star (fun i => copies i) Finset.univ).card :=
  balanced_copy_union star star_balancedRooted.balanced root copies maps_fixed_roots
    Finset.univ

/-- The bound in this example is the sharp inequality `2 * 3 ≤ 2 * 3`. -/
example : 2 * 3 ≤ 2 * 3 := by
  have h := overlap_bound
  change star.edgeFinset.card * (unionNonroots maps Finset.univ).card ≤
    Fintype.card Bool * (unionEdges star maps Finset.univ).card at h
  simpa only [star_edges_card, overlap_counts.1, overlap_counts.2, Fintype.card_bool] using h

/-- Any positive number of repeated copies is also accepted by the API. -/
example (s : Finset ℕ) (hs : s.Nonempty) :
    (unionNonroots (fun _ : ℕ => maps false) s).card = 2 ∧
      (unionEdges star (fun _ : ℕ => maps false) s).card = 2 := by
  simpa only [star_edges_card, Fintype.card_bool] using
    repeated_counts star (maps false) (maps_injective false) s hs

/-- An unrooted single edge tests internal nonroot--nonroot edges. -/
abbrev link : SimpleGraph (Empty ⊕ Bool) := ⊤

def linkEdge : Sym2 (Empty ⊕ Bool) := s(Sum.inr false, Sum.inr true)

theorem link_edgeFinset : link.edgeFinset = {linkEdge} := by
  ext e
  rcases e with ⟨x, y⟩
  fin_cases x <;> fin_cases y <;> simp [linkEdge]

theorem link_balancedRooted : BalancedRooted link where
  rootsIndependent := fun r => nomatch r
  balanced := by
    intro S
    by_cases hS : S = ∅
    · simp [hS]
    · have hinc : incidentEdges link S = link.edgeFinset := by
        ext e
        rw [mem_incidentEdges]
        constructor
        · exact And.left
        · intro he
          refine ⟨he, ?_⟩
          obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hS
          rw [link_edgeFinset, Finset.mem_singleton] at he
          refine ⟨u, hu, ?_⟩
          rw [he]
          cases u <;> simp [linkEdge]
      rw [hinc, link_edgeFinset]
      simpa using S.card_le_univ

/-- Both nonroots can be new, but their common edge is counted just once. -/
example : (incidentEdges link Finset.univ).card = 1 := by
  rw [incidentEdges_univ link link_balancedRooted.rootsIndependent, link_edgeFinset]
  simp

/-- The two maps exchange the nonroot roles and have the very same unordered
image edge. They are individually injective but have complete image overlap. -/
def swapMaps (i : Bool) : Empty ⊕ Bool → Bool
  | .inl e => nomatch e
  | .inr u => if i then !u else u

theorem swapMaps_injective : ∀ i, Function.Injective (swapMaps i) := by decide

def emptyRoot : Empty ↪ Bool := ⟨Empty.elim, fun e => nomatch e⟩

theorem swap_counts :
    (unionNonroots swapMaps Finset.univ).card = 2 ∧
      (unionEdges link swapMaps Finset.univ).card = 1 := by
  constructor
  · simp [unionNonroots, nonrootImage, swapMaps, Fintype.univ_bool]
  · simp only [unionEdges, edgeImage]
    rw [link_edgeFinset]
    simp [linkEdge, swapMaps, Fintype.univ_bool]

/-- Applying the main theorem needs no roots, and counts the reversed edges
as a single edge rather than two oriented or role-labelled edges. -/
theorem swap_bound :
    link.edgeFinset.card * (unionNonroots swapMaps Finset.univ).card ≤
      Fintype.card Bool * (unionEdges link swapMaps Finset.univ).card :=
  balanced_union link link_balancedRooted.balanced emptyRoot swapMaps
    swapMaps_injective (fun _ r => nomatch r) Finset.univ

end Examples

end Erdos571.AlgebraicLower.Union

#print axioms Erdos571.AlgebraicLower.Union.weighted_biUnion_card_le
#print axioms Erdos571.AlgebraicLower.Union.image_incidentEdges_subset_newEdges
#print axioms Erdos571.AlgebraicLower.Union.balanced_increment
#print axioms Erdos571.AlgebraicLower.Union.balanced_union
#print axioms Erdos571.AlgebraicLower.Union.balanced_union_edgeFinset
#print axioms Erdos571.AlgebraicLower.Union.balanced_copy_union_fin
#print axioms Erdos571.AlgebraicLower.Union.rootsIndependent_unionGraph
#print axioms Erdos571.AlgebraicLower.Union.Examples.star_balancedRooted
#print axioms Erdos571.AlgebraicLower.Union.Examples.overlap_bound
#print axioms Erdos571.AlgebraicLower.Union.Examples.overlap_counts
#print axioms Erdos571.AlgebraicLower.Union.copyIntoUnionGraph
#print axioms Erdos571.AlgebraicLower.Union.Examples.link_balancedRooted
#print axioms Erdos571.AlgebraicLower.Union.Examples.swap_counts
#print axioms Erdos571.AlgebraicLower.Union.Examples.swap_bound
