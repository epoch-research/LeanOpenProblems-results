import Submission.Packing

/-!
# Contracting an independent vertex set without identifying edges

The graph stays on the original vertex type. Vertices of the contracted set other than
its center become isolated. The hypotheses ensure that the map on edges is a bijection.
-/

namespace Erdos184.Lift

open SimpleGraph

universe u v
variable {V : Type u} {I : Type v}

open Classical in
/-- Send the vertices of `A` to `w` and fix all other vertices. -/
noncomputable def collapse (A : Finset V) (w x : V) : V :=
  if x ∈ A then w else x

@[simp] theorem collapse_of_mem {A : Finset V} {w x : V} (h : x ∈ A) :
    collapse A w x = w := if_pos h

@[simp] theorem collapse_of_notMem {A : Finset V} {w x : V} (h : x ∉ A) :
    collapse A w x = x := if_neg h

/-- The contracted graph, still on the same vertex type. -/
noncomputable def contract (F : SimpleGraph V) (A : Finset V) (w : V) : SimpleGraph V :=
  F.map (collapse A w)

/-- No loops are lost and no two edges coalesce when `A` is contracted to `w`. -/
structure Contraction (F : SimpleGraph V) (A : Finset V) (w : V) : Prop where
  center_mem : w ∈ A
  independent : ∀ ⦃a b⦄, a ∈ A → b ∈ A → ¬ F.Adj a b
  unique_neighbor : ∀ ⦃x a b⦄, x ∉ A → a ∈ A → b ∈ A → F.Adj a x → F.Adj b x → a = b

/-- The crossing edges of a set, as a spanning simple graph. -/
def crossGraph (F : SimpleGraph V) (A : Finset V) : SimpleGraph V where
  Adj x y := F.Adj x y ∧ ((x ∈ A ∧ y ∉ A) ∨ (y ∈ A ∧ x ∉ A))
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1.ne rfl

@[simp] theorem crossGraph_adj {F : SimpleGraph V} {A : Finset V} {x y : V} :
    (crossGraph F A).Adj x y ↔ F.Adj x y ∧ ((x ∈ A ∧ y ∉ A) ∨ (y ∈ A ∧ x ∉ A)) :=
  Iff.rfl

theorem crossGraph_le (F : SimpleGraph V) (A : Finset V) : crossGraph F A ≤ F :=
  fun _ _ h ↦ h.1

/-- If the larger set is independent, every edge crossing the smaller one also crosses it. -/
theorem crossGraph_le_of_subset {F : SimpleGraph V} {A W : Finset V} (hAW : A ⊆ W)
    (hind : ∀ ⦃a b⦄, a ∈ W → b ∈ W → ¬ F.Adj a b) : crossGraph F A ≤ crossGraph F W := by
  rintro x y ⟨hxy, h | h⟩
  · exact ⟨hxy, Or.inl ⟨hAW h.1, fun hy ↦ hind (hAW h.1) hy hxy⟩⟩
  · exact ⟨hxy, Or.inr ⟨hAW h.1, fun hx ↦ hind hx (hAW h.1) hxy⟩⟩

/-- Pull back the edges of a piece of the contracted graph to the original graph. -/
noncomputable def pullPiece (F : SimpleGraph V) (A : Finset V) (w : V)
    (D : SimpleGraph V) : SimpleGraph V :=
  fromEdgeSet {e ∈ F.edgeSet | e.map (collapse A w) ∈ D.edgeSet}

@[simp] theorem mem_edgeSet_pullPiece {F D : SimpleGraph V} {A : Finset V} {w : V} {e : Sym2 V} :
    e ∈ (pullPiece F A w D).edgeSet ↔ e ∈ F.edgeSet ∧ e.map (collapse A w) ∈ D.edgeSet := by
  rw [pullPiece, edgeSet_fromEdgeSet]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, F.not_isDiag_of_mem_edgeSet h.1⟩⟩

theorem pullPiece_le (F : SimpleGraph V) (A : Finset V) (w : V) (D : SimpleGraph V) :
    pullPiece F A w D ≤ F :=
  edgeSet_subset_edgeSet.mp fun _ h ↦ (mem_edgeSet_pullPiece.mp h).1

namespace Contraction

variable {F D : SimpleGraph V} {A : Finset V} {w x y : V}

/-- For `A = W \ ports` it suffices to know independence on `W` and uniqueness of the
neighbor in `A` for vertices outside `W`. Vertices in `ports` have no edges to `A`. -/
theorem of_sdiff [DecidableEq V] {W ports : Finset V} (hw : w ∈ W \ ports)
    (hind : ∀ ⦃a b⦄, a ∈ W → b ∈ W → ¬ F.Adj a b)
    (hunique : ∀ ⦃x a b⦄, x ∉ W → a ∈ W \ ports → b ∈ W \ ports →
      F.Adj a x → F.Adj b x → a = b) : Contraction F (W \ ports) w := by
  refine ⟨hw, fun {_ _} ha hb ↦ hind (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hb).1, ?_⟩
  intro x a b _ ha hb hax hbx
  have hxW : x ∉ W := fun hx ↦ hind (Finset.mem_sdiff.mp ha).1 hx hax
  exact hunique hxW ha hb hax hbx

/-- An adjacent vertex of the contracted graph lying in `A` must be the center. -/
theorem eq_center_of_adj_of_mem (h : (contract F A w).Adj x y) (hx : x ∈ A) : x = w := by
  obtain ⟨_, a, _, _, ha, _⟩ := h
  by_cases haA : a ∈ A
  · exact ha.symm.trans (collapse_of_mem haA)
  · rw [collapse_of_notMem haA] at ha
    exact (haA (ha.symm ▸ hx)).elim

variable (c : Contraction F A w)
include c

theorem collapse_eq_center_iff {z : V} : collapse A w z = w ↔ z ∈ A := by
  by_cases hz : z ∈ A
  · simp [hz]
  · simpa [hz] using (show z ≠ w from fun h ↦ hz (h ▸ c.center_mem))

theorem eq_of_collapse_eq_of_notMem {z t : V} (ht : t ∉ A)
    (h : collapse A w z = t) : z = t := by
  by_cases hz : z ∈ A
  · rw [collapse_of_mem hz] at h
    exact (ht (h ▸ c.center_mem)).elim
  · simpa only [collapse_of_notMem hz] using h

theorem collapse_ne_of_adj (h : F.Adj x y) : collapse A w x ≠ collapse A w y := by
  by_cases hx : x ∈ A
  · intro he
    exact c.independent hx (c.collapse_eq_center_iff.mp (he.symm.trans (collapse_of_mem hx))) h
  · rw [collapse_of_notMem hx]
    exact fun he ↦ h.ne (c.eq_of_collapse_eq_of_notMem hx he.symm).symm

/-- Vertex contraction is a graph homomorphism (in particular, it drops no edges). -/
noncomputable def hom : F →g contract F A w where
  toFun := collapse A w
  map_rel' := fun h ↦ map_adj_apply' h (c.collapse_ne_of_adj h)

@[simp] theorem hom_apply (z : V) : c.hom z = collapse A w z := rfl

/-- Edges and non-edges between two outside vertices are unchanged. -/
theorem outside_adj (hx : x ∉ A) (hy : y ∉ A) :
    (contract F A w).Adj x y ↔ F.Adj x y := by
  constructor
  · rintro ⟨_, a, b, hab, ha, hb⟩
    rwa [c.eq_of_collapse_eq_of_notMem hx ha, c.eq_of_collapse_eq_of_notMem hy hb] at hab
  · intro hab
    simpa only [hom_apply, collapse_of_notMem hx, collapse_of_notMem hy] using c.hom.map_adj hab

/-- A center edge comes from one edge between `A` and its outside endpoint. -/
theorem center_adj_iff (hx : x ∉ A) :
    (contract F A w).Adj w x ↔ ∃ a ∈ A, F.Adj a x := by
  constructor
  · rintro ⟨_, a, b, hab, ha, hb⟩
    exact ⟨a, c.collapse_eq_center_iff.mp ha, c.eq_of_collapse_eq_of_notMem hx hb ▸ hab⟩
  · rintro ⟨a, ha, hax⟩
    simpa only [hom_apply, collapse_of_mem ha, collapse_of_notMem hx] using c.hom.map_adj hax

/-- Each neighbor of the center determines a unique actual neighbor in `A`. -/
theorem existsUnique_center_neighbor (h : (contract F A w).Adj w x) :
    ∃! a, a ∈ A ∧ F.Adj a x := by
  have hx : x ∉ A := fun hx ↦ h.ne (eq_center_of_adj_of_mem h.symm hx).symm
  obtain ⟨a, ha, hax⟩ := (c.center_adj_iff hx).mp h
  exact ⟨a, ⟨ha, hax⟩, fun b hb ↦ c.unique_neighbor hx hb.1 ha hb.2 hax⟩

/-- Outside-to-outside edges are their own representatives. -/
theorem outside_edge (hx : x ∉ A) (hy : y ∉ A) :
    s(x, y) ∈ (contract F A w).edgeSet ↔ s(x, y) ∈ F.edgeSet :=
  c.outside_adj hx hy

/-- A contracted edge not meeting the center is its own original representative. -/
theorem representative_of_notMem_center {e : Sym2 V} (he : e ∈ (contract F A w).edgeSet)
    (hw : w ∉ e) : e ∈ F.edgeSet ∧ e.map (collapse A w) = e := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    have h : (contract F A w).Adj a b := he
    have ha : a ∉ A := fun ha ↦ hw (Sym2.mem_iff.mpr (Or.inl (eq_center_of_adj_of_mem h ha).symm))
    have hb : b ∉ A := fun hb ↦ hw (Sym2.mem_iff.mpr (Or.inr (eq_center_of_adj_of_mem h.symm hb).symm))
    exact ⟨(c.outside_edge ha hb).mp he, by simp only [Sym2.map_mk, collapse_of_notMem ha, collapse_of_notMem hb]⟩

private theorem eq_pair_of_adj_of_collapse_eq {a b a' b' : V}
    (h : F.Adj a b) (h' : F.Adj a' b') (ha : collapse A w a = collapse A w a')
    (hb : collapse A w b = collapse A w b') : a = a' ∧ b = b' := by
  by_cases haA : a ∈ A
  · have hbA : b ∉ A := fun hbA ↦ c.independent haA hbA h
    have hbb' : b' = b := c.eq_of_collapse_eq_of_notMem hbA (hb.symm.trans (collapse_of_notMem hbA))
    have ha'A : a' ∈ A := c.collapse_eq_center_iff.mp (ha.symm.trans (collapse_of_mem haA))
    exact ⟨c.unique_neighbor hbA haA ha'A h (hbb' ▸ h'), hbb'.symm⟩
  · have haa' : a' = a := c.eq_of_collapse_eq_of_notMem haA (ha.symm.trans (collapse_of_notMem haA))
    refine ⟨haa'.symm, ?_⟩
    by_cases hbA : b ∈ A
    · have hb'A : b' ∈ A := c.collapse_eq_center_iff.mp (hb.symm.trans (collapse_of_mem hbA))
      exact c.unique_neighbor haA hbA hb'A h.symm (haa' ▸ h'.symm)
    · exact (c.eq_of_collapse_eq_of_notMem hbA (hb.symm.trans (collapse_of_notMem hbA))).symm

/-- The vertex map is injective on unordered pairs that are original edges. -/
theorem edge_injOn : Set.InjOn (Sym2.map (collapse A w)) F.edgeSet := by
  intro e he f hf hef
  induction e using Sym2.inductionOn with
  | _ a b =>
    induction f using Sym2.inductionOn with
    | _ a' b' =>
      rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at hef
      rcases hef with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Sym2.eq_iff.mpr (Or.inl (c.eq_pair_of_adj_of_collapse_eq he hf ha hb))
      · exact Sym2.eq_iff.mpr (Or.inr (c.eq_pair_of_adj_of_collapse_eq he (F.mem_edgeSet.mp hf).symm ha hb))

/-- Every contracted edge is the image of an original edge. -/
theorem edgeSet_contract : (contract F A w).edgeSet = Sym2.map (collapse A w) '' F.edgeSet := by
  ext e
  refine e.inductionOn fun a b ↦ ⟨?_, ?_⟩
  · rintro ⟨_, a', b', hab, rfl, rfl⟩
    exact ⟨s(a', b'), hab, rfl⟩
  · rintro ⟨e, he, hm⟩
    rw [← hm]
    exact c.hom.map_mem_edgeSet he

/-- The canonical edge bijection, whose inverse chooses the unique representative. -/
noncomputable def edgeEquiv : F.edgeSet ≃ (contract F A w).edgeSet :=
  Equiv.ofBijective c.hom.mapEdgeSet
    ⟨fun a b h ↦ Subtype.ext (c.edge_injOn a.property b.property (congrArg Subtype.val h)), by
      rintro ⟨e, he⟩
      rw [c.edgeSet_contract] at he
      obtain ⟨f, hf, rfl⟩ := he
      exact ⟨⟨f, hf⟩, rfl⟩⟩

@[simp] theorem edgeEquiv_apply (e : F.edgeSet) :
    (c.edgeEquiv e : Sym2 V) = (e : Sym2 V).map (collapse A w) := rfl

/-- A contracted edge has exactly one original representative. -/
theorem existsUnique_representative {e : Sym2 V} (he : e ∈ (contract F A w).edgeSet) :
    ∃! f, f ∈ F.edgeSet ∧ f.map (collapse A w) = e := by
  obtain ⟨f, hf, rfl⟩ := c.edgeSet_contract ▸ he
  exact ⟨f, ⟨hf, rfl⟩, fun g hg ↦ c.edge_injOn hg.1 hf hg.2⟩

/-- Identify a pulled-back piece by checking its projected edge set. -/
theorem edgeSet_pullPiece_eq {E : Set (Sym2 V)} (hE : E ⊆ F.edgeSet)
    (hmap : Sym2.map (collapse A w) '' E = D.edgeSet) :
    (pullPiece F A w D).edgeSet = E := by
  ext e
  rw [mem_edgeSet_pullPiece, ← hmap]
  constructor
  · rintro ⟨he, f, hf, hfe⟩
    exact c.edge_injOn (hE hf) he hfe ▸ hf
  · exact fun he ↦ ⟨hE he, e, he, rfl⟩

/-- Projecting the pulled-back edges of a piece recovers precisely its edges. -/
theorem image_edgeSet_pullPiece (hD : D ≤ contract F A w) :
    Sym2.map (collapse A w) '' (pullPiece F A w D).edgeSet = D.edgeSet := by
  ext e
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact (mem_edgeSet_pullPiece.mp hf).2
  · intro he
    obtain ⟨f, ⟨hf, hfe⟩, _⟩ := c.existsUnique_representative (edgeSet_subset_edgeSet.mpr hD he)
    exact ⟨f, mem_edgeSet_pullPiece.mpr ⟨hf, hfe.symm ▸ he⟩, hfe⟩

/-- Pulling back a piece of the contracted graph preserves its edge count. -/
theorem edgeCount_pullPiece (hD : D ≤ contract F A w) :
    edgeCount (pullPiece F A w D) = edgeCount D := by
  unfold edgeCount
  apply Set.BijOn.ncard_eq (f := Sym2.map (collapse A w))
  refine ⟨fun e he ↦ (mem_edgeSet_pullPiece.mp he).2,
    c.edge_injOn.mono (edgeSet_subset_edgeSet.mpr (pullPiece_le F A w D)), ?_⟩
  intro e he
  have heR := edgeSet_subset_edgeSet.mpr hD he
  rw [c.edgeSet_contract] at heR
  obtain ⟨f, hf, rfl⟩ := heR
  exact ⟨f, mem_edgeSet_pullPiece.mpr ⟨hf, he⟩, rfl⟩

/-- Pullback takes edge partitions of the contraction to edge partitions of the original. -/
theorem pullPartition {B : I → SimpleGraph V} (h : EdgePartition (contract F A w) B) :
    EdgePartition F (fun i ↦ pullPiece F A w (B i)) where
  cover e := by
    constructor
    · intro he
      obtain ⟨i, hi⟩ := (h.cover _).mp (c.hom.map_mem_edgeSet he)
      exact ⟨i, mem_edgeSet_pullPiece.mpr ⟨he, hi⟩⟩
    · rintro ⟨i, hi⟩
      exact (mem_edgeSet_pullPiece.mp hi).1
  disjoint := fun _ _ hij ↦ Set.disjoint_left.mpr fun _ hi hj ↦
    Set.disjoint_left.mp (h.disjoint hij) (mem_edgeSet_pullPiece.mp hi).2 (mem_edgeSet_pullPiece.mp hj).2

/-- Any graph supported on the contracted set is edge-disjoint from the original. -/
theorem disjoint_of_on {H : SimpleGraph V} (hH : On H A) : Disjoint F H := by
  rw [← disjoint_edgeSet]
  refine Set.disjoint_left.mpr fun e ↦ e.inductionOn fun a b ha hb ↦ ?_
  exact c.independent (hH hb).1 (hH hb).2 ha

end Contraction
end Erdos184.Lift
