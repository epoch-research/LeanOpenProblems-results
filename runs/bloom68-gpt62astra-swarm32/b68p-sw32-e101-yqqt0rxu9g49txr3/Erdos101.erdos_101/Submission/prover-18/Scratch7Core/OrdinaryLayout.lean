import Submission.Scratch7Core.ComponentBound
import Submission.OrdinaryRosterAPI29

/-! # Restricting a physical layout to one connected component

Connectivity is generated only by the named true events. Every event on a retained
line is retained with its original name. The restricted graph itself is connected,
not just included in one connected component of the old graph.
-/

open Set Filter MeasureTheory Erdos101.ComponentSelection Relation

namespace Erdos101.Ordinary29.Layout

variable {Ω : Type*} [MeasurableSpace Ω] (L : Layout Ω)

abbrev graph : RelField Ω := Connectivity.rowGraph (fun x e => e ∈ L.event x) L.edge L.hevent L.hedge

abbrev Selected := L.graph.Selected

/-- Every active vertex of the graph is an actual (non-dummy) line. There may
also be unrelated lines in the original layout. -/
theorem graphActive_live {w : Ω} {i : ℕ} (hi : i ∈ L.graph.active w) : i ∈ L.line w := by
  obtain ⟨e,he,k,rfl⟩ := (Connectivity.rowGraph_active L.hevent L.hedge w i).mp hi
  exact L.live w e he k

abbrev selectedLines (z : L.Selected) : Set ℕ := L.graph.component z

def selectedEvents (z : L.Selected) : Set ℕ :=
  {e | e ∈ L.event z.val.1 ∧ L.edge z.val.1 e 0 ∈ L.selectedLines z}

theorem selectedLine_live {z : L.Selected} {i : ℕ} (hi : i ∈ L.selectedLines z) :
    i ∈ L.line z.val.1 := L.graphActive_live (L.graph.component_subset_active z hi)

theorem mem_selectedEvents_iff {z : L.Selected} {e : ℕ} (he : e ∈ L.event z.val.1) (k : Fin 4) :
    e ∈ L.selectedEvents z ↔ L.edge z.val.1 e k ∈ L.selectedLines z :=
  (and_iff_right he).trans (Connectivity.select_slot_iff L.hevent L.hedge he z.val.2 0 k)

theorem measurable_base : Measurable (fun z : L.Selected => z.val.1) := measurable_fst.comp measurable_subtype_coe

theorem measurable_selectedEvents (e : ℕ) : MeasurableSet {z | e ∈ L.selectedEvents z} :=
  (L.measurable_base (L.hevent e)).inter <| (L.graph.measurable_rel_eval L.measurable_base
    ((L.hedge e 0).comp L.measurable_base) (measurable_snd.comp measurable_subtype_coe)).setOf

/-- Geometry and countable IDs are unchanged; only masks and the sample space change. -/
noncomputable def selectedLayout : Layout L.Selected where
  line := L.selectedLines
  event := L.selectedEvents
  m z := L.m z.val.1
  b z := L.b z.val.1
  u z := L.u z.val.1
  slot z := L.slot z.val.1
  pos z := L.pos z.val.1
  edge z := L.edge z.val.1
  hline i := (L.graph.measurable_rel_eval L.measurable_base measurable_const
    (measurable_snd.comp measurable_subtype_coe) (i := fun _ => i)).setOf
  hevent := L.measurable_selectedEvents
  hm i := (L.hm i).comp L.measurable_base
  hb i := (L.hb i).comp L.measurable_base
  hu i := (L.hu i).comp L.measurable_base
  hslot i := (L.hslot i).comp L.measurable_base
  hpos e := (L.hpos e).comp L.measurable_base
  hedge e k := (L.hedge e k).comp L.measurable_base
  live _ _ he k := (L.mem_selectedEvents_iff he.1 k).mp he
  finiteLines z R := (L.finiteLines z.val.1 R).subset fun _ h => ⟨L.selectedLine_live h.1,h.2⟩
  finiteEvents z R := (L.finiteEvents z.val.1 R).subset fun _ h => ⟨h.1.1,h.2⟩

theorem selectedSlab_subset (z : L.Selected) (R : ℝ) :
    L.selectedLayout.slab z R ⊆ L.slab z.val.1 R := by
  intro i hi
  obtain ⟨hi,hb⟩ := (L.selectedLayout.mem_slab).mp hi
  exact (L.mem_slab).mpr ⟨L.selectedLine_live hi,hb⟩

theorem selectedCell_eq (z : L.Selected) :
    (L.selectedLayout.cell z : Set ℕ) = {e | e ∈ L.cell z.val.1 ∧ L.graph.rel z.val.1 (L.edge z.val.1 e 0) z.val.2} := by
  ext e
  simp only [Finset.mem_coe, Set.mem_ofPred_eq, Layout.mem_cell]
  change (_ ∧ _) ∧ _ ↔ (_ ∧ _) ∧ _
  tauto

theorem selectedCell_subset (z : L.Selected) : L.selectedLayout.cell z ⊆ L.cell z.val.1 := by
  intro i hi
  exact (L.selectedCell_eq z ▸ (show i ∈ (L.selectedLayout.cell z : Set ℕ) from hi)).1

/-- Bilateral clocks, including arbitrary half-open, signed, or moving windows, are
identical on retained lines. There is no dilution factor from the number of components. -/
theorem selectedLine_eventSet_eq (z : L.Selected) (i : ℕ) (hi : i ∈ L.selectedLayout.line z)
    (B : Set ℕ) : {e | e ∈ L.selectedLayout.event z ∧ i ∈ range (L.selectedLayout.edge z e) ∧ e ∈ B} =
      {e | e ∈ L.event z.val.1 ∧ i ∈ range (L.edge z.val.1 e) ∧ e ∈ B} := by
  ext e
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun ⟨he,hk,hB⟩ => ⟨(L.mem_selectedEvents_iff he hk.choose).mpr
    (hk.choose_spec.symm ▸ hi), hk,hB⟩⟩

theorem selectedCapLift (z : L.Selected) (h : (L.sample z.val.1).CapLift) :
    (L.selectedLayout.sample z).CapLift := by
  apply h.of_embedding (f := Set.embeddingOfSubset _ _ (fun _ hi => L.selectedLine_live hi))
    (g := Set.embeddingOfSubset _ _ (fun _ he => he.1)) _ _ _ <;> intros <;> rfl

/-- The connectivity relation on the restricted layout has exactly ONE class.
Positive-length paths on old vertices restrict to paths made of actual retained events. -/
theorem connected_selected (z : L.Selected) {i j : ℕ} (hi : i ∈ L.selectedLayout.line z)
    (hj : j ∈ L.selectedLayout.line z) : L.selectedLayout.graph.rel z i j := by
  let O := Connectivity.sibling (fun w e => e ∈ L.event w) L.edge z.val.1
  let N := Connectivity.sibling (fun w e => e ∈ L.selectedLayout.event w) L.selectedLayout.edge z
  have h : TransGen O i j := L.graph.rel_of_mem_component hi hj
  have one {a b} (ha : a ∈ L.selectedLines z) : O a b → N a b := by
    rintro ⟨e,he,⟨k,hk⟩,hl⟩
    exact ⟨e,(L.mem_selectedEvents_iff he k).mpr (hk ▸ ha),⟨k,hk⟩,hl⟩
  have aux {b} (p : TransGen O i b) : TransGen N i b ∧ b ∈ L.selectedLines z := by
    induction p with
    | single q => exact ⟨.single (one hi q),L.graph.trans (L.graph.symm (TransGen.single q)) hi⟩
    | tail p q ih => exact ⟨ih.1.tail (one ih.2 q),L.graph.trans (L.graph.symm (TransGen.single q)) ih.2⟩
  exact (aux h).1

/-- Same assertion on active subtype IDs, in the form used by rational class propagation.
The steps mention no inactive or virtual names. -/
theorem connected_sample (z : L.Selected) (a b : L.selectedLayout.line z) :
    TransGen (fun (i j : L.selectedLayout.line z) => ∃ e : L.selectedLayout.event z,
      i ∈ range ((L.selectedLayout.sample z).edge e) ∧ j ∈ range ((L.selectedLayout.sample z).edge e)) a b := by
  let N := Connectivity.sibling (fun w e => e ∈ L.selectedLayout.event w) L.selectedLayout.edge z
  have h : TransGen N a.val b.val := L.connected_selected z a.property b.property
  let r := fun (i j : L.selectedLayout.line z) => ∃ e : L.selectedLayout.event z,
    i ∈ range ((L.selectedLayout.sample z).edge e) ∧ j ∈ range ((L.selectedLayout.sample z).edge e)
  have one {i j : ℕ} (p : N i j) : ∃ hi hj, r ⟨i,hi⟩ ⟨j,hj⟩ := by
    obtain ⟨e,he,⟨k,rfl⟩,l,rfl⟩ := p
    exact ⟨L.selectedLayout.live z _ he k,L.selectedLayout.live z _ he l,⟨e,he⟩,⟨k,rfl⟩,l,rfl⟩
  generalize hb : b.val = j at h
  suffices hh : ∃ hj, TransGen r a ⟨j,hj⟩ by
    subst j; exact hh.choose_spec
  clear hb
  induction h with
  | single q => obtain ⟨hi,hj,q⟩ := one q; exact ⟨hj,.single q⟩
  | tail _ q ih => obtain ⟨hi,hj,q⟩ := one q; exact ⟨hj,ih.choose_spec.tail q⟩

end Erdos101.Ordinary29.Layout
