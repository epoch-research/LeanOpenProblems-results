import Submission.EG.Contracts

/-! # Heavy core pairs and their blocks

The graph is on vertex sets, with all non-cores isolated. Only components
rooted at members of `C` are used. In particular isolated cores are blocks,
and there are no spurious blocks when `C` is empty.
-/

namespace EG.Heavy
open Cores

/-- For disjoint sides the ordered count `cross` counts each unordered edge exactly once. -/
theorem card_between_eq_cross (E : Edges) {X Y : VSet} (hd : Disjoint X Y) :
    (between E X Y).card = cross E X Y := by
  classical
  unfold between cross
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro x _
    apply Finset.card_image_of_injective
    intro a b he
    exact (Sym2.eq_iff.mp he).elim And.right (fun h => h.2.trans h.1)
  · intro x hx x' _ hn
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp he'
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩
    · exact hn h.symm
    · exact Finset.disjoint_left.mp hd hx (h ▸ (Finset.mem_filter.mp hz).1)

/-- `q` is a threshold in *actual edges*, not an edge density. -/
def graph (E : Edges) (C : Finset VSet) (q : ℝ) : SimpleGraph VSet where
  Adj A B := A ∈ C ∧ B ∈ C ∧ A ≠ B ∧ q ≤ (cross E A B : ℝ)
  symm := ⟨fun A B h => ⟨h.2.1, h.1, h.2.2.1.symm, cross_comm E A B ▸ h.2.2.2⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

/-- Core indices in the component of `A`. -/
noncomputable def component (E : Edges) (C : Finset VSet) (q : ℝ) (A : VSet) : Finset VSet :=
  open Classical in C.filter ((graph E C q).Reachable A)

/-- Vertex sets of the blocks. A block is a union of whole cores. -/
noncomputable def blocks (E : Edges) (C : Finset VSet) (q : ℝ) : Finset VSet :=
  C.image fun A => support (component E C q A)

/-- Exactly the original edges not contained in any one block. -/
noncomputable def interblock (E : Edges) (C : Finset VSet) (q : ℝ) : Edges :=
  remainder E (blocks E C q)

/-- The graph left after paying interblock edges and using internal supply `U`. -/
noncomputable def residual (E : Edges) (C : Finset VSet) (q : ℝ) (U : Edges) : Edges :=
  E \ (interblock E C q ∪ U)

variable {S A B D : VSet} {E : Edges} {C : Finset VSet} {q h : ℝ}

/-- On distinct members of a family this is precisely the threshold test on
unordered edges. -/
theorem adj_iff_card_between (hc : Family S E h C) (ha : A ∈ C) (hb : B ∈ C) (hn : A ≠ B) :
    (graph E C q).Adj A B ↔ q ≤ ((between E A B).card : ℝ) := by
  rw [card_between_eq_cross E (X := A) (Y := B) (hc.disj ha hb hn)]
  exact ⟨fun hadj => hadj.2.2.2, fun ht => ⟨ha, hb, hn, ht⟩⟩

@[simp] theorem mem_component : B ∈ component E C q A ↔ B ∈ C ∧ (graph E C q).Reachable A B := by
  classical exact Finset.mem_filter

theorem component_disjoint (hc : Family S E h C) :
    (component E C q A : Set VSet).PairwiseDisjoint id :=
  fun _ ha _ hb hn => hc.disj (mem_component.mp ha).1 (mem_component.mp hb).1 hn

theorem self_mem_component (hA : A ∈ C) : A ∈ component E C q A :=
  mem_component.mpr ⟨hA, .rfl⟩

theorem component_eq (hab : (graph E C q).Reachable A B) : component E C q A = component E C q B := by
  ext D
  simp only [mem_component]
  exact and_congr_right' ⟨hab.symm.trans, hab.trans⟩

theorem component_block (hA : A ∈ C) : support (component E C q A) ∈ blocks E C q :=
  Finset.mem_image_of_mem _ hA

theorem block_subset (hc : Family S E h C) (hd : D ∈ blocks E C q) : D ⊆ S := by
  obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hd
  exact Finset.biUnion_subset.mpr fun B hB => hc.sub B (mem_component.mp hB).1

theorem support_blocks : support (blocks E C q) = support C := by
  ext x
  constructor
  · intro hx
    obtain ⟨D, hD, hx⟩ := mem_support.mp hx
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hD
    obtain ⟨B, hB, hx⟩ := mem_support.mp hx
    exact mem_support.mpr ⟨B, (mem_component.mp hB).1, hx⟩
  · intro hx
    obtain ⟨B, hB, hx⟩ := mem_support.mp hx
    exact mem_support.mpr ⟨_, component_block hB, subset_support (self_mem_component hB) hx⟩

/-- A vertex cannot lie in unions of two different components: the original
core at that vertex is unique. -/
theorem blocks_disjoint (hc : Family S E h C) : ((blocks E C q : Finset VSet) : Set VSet).PairwiseDisjoint id := by
  intro D hD T hT hne
  obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hD
  obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hT
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨I, hi, hxi⟩ := mem_support.mp hx
  obtain ⟨J, hj, hxj⟩ := mem_support.mp hy
  obtain ⟨hi, hAI⟩ := mem_component.mp hi
  obtain ⟨hj, hBJ⟩ := mem_component.mp hj
  by_cases hij : I = J
  · subst J
    exact hne (congrArg support (component_eq (hAI.trans hBJ.symm)))
  · exact Finset.disjoint_left.mp (hc.disj hi hj hij) hxi hxj

theorem two_le_block (hc : Family S E h C) (hd : D ∈ blocks E C q) : 2 ≤ D.card := by
  obtain ⟨A, ha, rfl⟩ := Finset.mem_image.mp hd
  exact (hc.two_le A ha).trans (Finset.card_le_card (subset_support (self_mem_component ha)))

/-- A nonconstant two-coloring of a component separates a heavy pair. -/
theorem component_boundary {P : VSet → Prop}
    (hl : ∃ I ∈ component E C q A, P I) (hr : ∃ J ∈ component E C q A, ¬ P J) :
    ∃ I ∈ component E C q A, ∃ J ∈ component E C q A,
      P I ∧ ¬ P J ∧ (graph E C q).Adj I J := by
  obtain ⟨I, hi, hp⟩ := hl
  obtain ⟨J, hj, hnp⟩ := hr
  obtain ⟨_, hAI⟩ := mem_component.mp hi
  obtain ⟨p⟩ := hAI.symm.trans (mem_component.mp hj).2
  obtain ⟨d, hd, h1, h2⟩ := p.exists_boundary_dart {B | P B} hp hnp
  have hfst := hAI.trans (p.takeUntil _ (p.dart_fst_mem_support_of_mem_darts hd)).reachable
  exact ⟨_, mem_component.mpr ⟨d.adj.1, hfst⟩, _, mem_component.mpr ⟨d.adj.2.1, hfst.trans d.adj.reachable⟩,
    h1, h2, d.adj⟩

end EG.Heavy
