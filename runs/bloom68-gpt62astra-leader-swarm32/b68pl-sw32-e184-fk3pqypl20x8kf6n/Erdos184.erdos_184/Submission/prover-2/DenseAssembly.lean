import Submission.Assembly

/-! # Additive cost accounting for core absorption

An edge pack is a partial decomposition in a common ambient graph. The separate
sources of pieces (a recursive decomposition with lifted portal edges, a family
of stick cycles, the gray cut, and the core with route edges removed) can thus be
combined without any support equality requirements on vertices. -/

namespace Erdos184.DenseAssembly
open SimpleGraph Erdos184.Partition
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

/-- A partial edge partition of cost at most `k` and exact edge set `E`. -/
def Pack (G : SimpleGraph V) (E : Set (Sym2 V)) (k : ℕ) : Prop :=
  ∃ D : Finset G.Subgraph, (∀ S ∈ D, Good S.coe) ∧
    Set.PairwiseDisjoint (D : Set G.Subgraph) (fun S ↦ S.edgeSet) ∧
    (⋃ S ∈ D, S.edgeSet) = E ∧ D.card ≤ k

namespace Pack

variable {E F : Set (Sym2 V)} {k l : ℕ}

theorem costLE_iff : Pack G G.edgeSet k ↔ CostLE G k := by
  constructor
  · rintro ⟨D, hgood, hd, hE, hk⟩
    exact ⟨D, hgood, ⟨hd, hE⟩, hk⟩
  · rintro ⟨D, hgood, ⟨hd, hE⟩, hk⟩
    exact ⟨D, hgood, hd, hE, hk⟩

theorem ofFamily {I : Type*} [Fintype I] (part : I → G.Subgraph)
    (hg : ∀ i, Good (part i).coe) (hd : Pairwise fun i j ↦ Disjoint (part i).edgeSet (part j).edgeSet) :
    Pack G (⋃ i, (part i).edgeSet) (Fintype.card I) := by
  classical
  refine ⟨Finset.univ.image part, ?_, ?_, ?_, by simpa using Finset.card_image_le (s:=Finset.univ) (f:=part)⟩
  · intro S hS
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
    exact hg i
  · intro S hS T hT hst
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hT
    exact hd (ne_of_apply_ne part hst)
  · simp

theorem ofCycles {I : Type*} [Fintype I] (p : I → Cycle G)
    (hd : Pairwise fun i j ↦ Disjoint (p i).walk.edgeSet (p j).walk.edgeSet) :
    Pack G (⋃ i, (p i).walk.edgeSet) (Fintype.card I) := by
  classical
  let s := fun i ↦ (p i).walk.toSubgraph
  have hg i : Good (s i).coe := by
    refine Or.inl ⟨(p i).walk.toSubgraph_connected.coe, fun v ↦ ?_⟩
    rw [Subgraph.coe_degree, Subgraph.degree, ← Nat.card_eq_fintype_card]
    exact (p i).isCycle.ncard_neighborSet_toSubgraph_eq_two ((p i).walk.mem_verts_toSubgraph.mp v.2)
  simpa [s] using ofFamily s hg (by simpa [s] using hd)

theorem ofCostLE (f : H →g G) (hf : Function.Injective f) (h : CostLE H k) :
    Pack G (Sym2.map f '' H.edgeSet) k := by
  classical
  obtain ⟨D, hgood, ⟨hd, hE⟩, hk⟩ := h
  refine ⟨D.image (Subgraph.map f), ?_, ?_, ?_, Finset.card_image_le.trans hk⟩
  · intro S hS
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hS
    exact (hgood A hA).iso (partMapIso f hf A)
  · intro S hS T hT hne
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hT
    exact (Set.disjoint_image_iff (Sym2.map.injective hf)).mpr
         (hd hA hB (ne_of_apply_ne (Subgraph.map f) hne)) |>.mono
         ((A.edgeSet_map f) ▸ Set.Subset.rfl) ((B.edgeSet_map f) ▸ Set.Subset.rfl)
  · rw [← hE]
    simp [Subgraph.edgeSet_map, Set.image_iUnion]

theorem union (hdisj : Disjoint E F) (hE : Pack G E k) (hF : Pack G F l) :
    Pack G (E ∪ F) (k + l) := by
  classical
  obtain ⟨A, hgoodA, hdA, heA, hk⟩ := hE
  obtain ⟨B, hgoodB, hdB, heB, hl⟩ := hF
  refine ⟨A ∪ B, ?_, ?_, ?_, (Finset.card_union_le A B).trans (Nat.add_le_add hk hl)⟩
  · intro S hs
    rcases Finset.mem_union.mp hs with h|h
    · exact hgoodA S h
    · exact hgoodB S h
  · rw [Finset.coe_union, Set.pairwiseDisjoint_union]
    refine ⟨hdA, hdB, ?_⟩
    intro S hS T hT hst
    refine hdisj.mono ?_ ?_
    · rw [← heA]; exact fun _ he ↦ Set.mem_iUnion₂.mpr ⟨S, hS, he⟩
    · rw [← heB]; exact fun _ he ↦ Set.mem_iUnion₂.mpr ⟨T, hT, he⟩
  · ext e
    simp only [← heA, ← heB, Set.mem_union, Set.mem_iUnion, Finset.mem_union]
    aesop

/-- Four-piece assembly with internally allocated route edges. The `lift` class
means original residual edges plus actual leftover spokes (after removing their
portal labels), so `lift` and `sticks` together contain every exterior edge not
in `gray`. The routings belonging to the two packs are charged inside the core. -/
theorem combineCoreParts (lift sticks gray core Ul Us : Set (Sym2 V))
    (cover : lift ∪ sticks ∪ gray ∪ core = G.edgeSet)
    (hc : Disjoint core (lift ∪ sticks ∪ gray)) (hg : Disjoint gray (lift ∪ sticks))
    (hl : Disjoint lift sticks) (hUl : Ul ⊆ core) (hUs : Us ⊆ core) (hU : Disjoint Ul Us)
    {nl ns ng nc : ℕ}
    (l : Pack G (lift ∪ Ul) nl) (s : Pack G (sticks ∪ Us) ns) (g : Pack G gray ng)
    (c : Pack G (core \ (Ul ∪ Us)) nc) : CostLE G (nl + ns + ng + nc) := by
  simp only [Set.disjoint_union_right] at hc hg
  have h1 := (hl.union_right (hc.1.1.symm.mono_right hUs)).union_left
    ((hc.1.2.mono_left hUl).union_right hU)
  have h2 := (hg.1.symm.union_left (hc.2.mono_left hUl)).union_left
    (hg.2.symm.union_left (hc.2.mono_left hUs))
  have heq : ((lift ∪ Ul) ∪ (sticks ∪ Us) ∪ gray) = (lift ∪ sticks ∪ gray) ∪ (Ul ∪ Us) := by ac_rfl
  have hc' : Disjoint (lift ∪ sticks ∪ gray) core :=
    (hc.1.1.symm.union_left hc.1.2.symm).union_left hc.2.symm
  have h3 : Disjoint ((lift ∪ Ul) ∪ (sticks ∪ Us) ∪ gray) (core \ (Ul ∪ Us)) := by
    rw [heq]; exact (hc'.mono_right Set.sdiff_subset).union_left Set.disjoint_sdiff_right
  have htotal := union h3 (union h2 (union h1 l s) g) c
  rw [heq, Set.union_assoc, Set.union_sdiff_cancel (Set.union_subset hUl hUs), cover] at htotal
  exact costLE_iff.mp htotal

end Pack
end Erdos184.DenseAssembly
