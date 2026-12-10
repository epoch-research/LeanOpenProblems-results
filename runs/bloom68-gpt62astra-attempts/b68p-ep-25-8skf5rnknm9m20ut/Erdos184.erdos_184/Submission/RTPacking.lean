import Submission.RTEdges
import Submission.RTClose

/-! Close all the paths at once and sum the edge-disjoint cycles. -/
namespace EG184.RT
open Finset

private theorem cost_family {ι : Type*} (S : Finset ι) (Z : ι → Edges)
    (hc : ∀ p, Cost (Z p) 1) (hu : ∀ {p q e}, e ∈ Z p → e ∈ Z q → p = q) :
    Cost (S.biUnion Z) S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Cost.empty
  | @insert p S hp ih =>
    have hd : Disjoint (Z p) (S.biUnion Z) := by
      rw [disjoint_left]; intro e he h
      obtain ⟨q,hq,h⟩ := mem_biUnion.mp h
      exact hp (hu he h ▸ hq)
    simpa [card_insert_of_notMem hp,Nat.add_comm] using Cost.union hd (hc p) ih

theorem routed_pack {V H : Finset ℕ} {E : Edges} {t : ℕ} {K : Clusters V H E t}
    {R : Reserve V K.X E K.g t} {P : Finset (List ℕ)} (ht : 16 ≤ t) (hX : K.X ⊆ V)
    (pack : PathPack R.A (ind R.A E) P) :
    ∃ D ⊆ E, Cost D P.card ∧ P.biUnion pe ⊆ D ∧ Disjoint D (ind R.A E \ P.biUnion pe) := by
  classical
  have trace (p : ↥P) : Nonempty (Trace K.g K.I p.val) := by
    have hp := pack.paths p.val p.property
    exact make_trace hp.2.1 (fun x hx => K.label x (R.Asub (hp.2.2 (List.mem_toFinset.mpr hx))))
  let T : Family P K.g K.I := fun p => Classical.choice (trace p)
  obtain ⟨L⟩ := allocate R pack T
  obtain ⟨C⟩ := centers L hX pack ht
  have hF : R.F ⊆ E := fun _ he => (mem_filter.mp (R.Fsub he)).1
  have cycle (p : ↥P) :=
    let hp := pack.paths p.val p.property
    close hp.1 hp.2.1 hp.2.2 (C.reach hF p) (fun {_ _} => C.protect hX pack)
  choose Z hc core within using cycle
  have inner (p : ↥P) : pe p.val ⊆ ind R.A E := fun _ h => pack.edges (mem_biUnion.mpr ⟨_,p.2,h⟩)
  have outer (p : ↥P) {e : Sym2 ℕ} (he : e ∈ C.route p) : e ∉ ind R.A E :=
    disjoint_left.mp (C.avoid_core hX pack p) he
  have unique {p q : ↥P} {e : Sym2 ℕ} (hp : e ∈ Z p) (hq : e ∈ Z q) : p = q := by
    rcases mem_union.mp (within p hp) with hp | hp <;>
      rcases mem_union.mp (within q hq) with hq | hq
    · by_contra hn
      exact disjoint_left.mp (pack.disjoint p.2 q.2 (fun h => hn (Subtype.ext h))) hp hq
    · exact (outer q hq (inner p hp)).elim
    · exact (outer p hp (inner q hq)).elim
    · exact C.unique hX pack hp hq
  let D := univ.biUnion Z
  refine ⟨D, ?_, by simpa [D] using cost_family univ Z hc @unique, ?_, ?_⟩
  · intro e he
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp he
    rcases mem_union.mp (within p hp) with h | h
    · exact (mem_filter.mp (inner p h)).1
    · exact C.sub h
  · intro e he
    obtain ⟨p,hp,he⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨⟨p,hp⟩,mem_univ _,core ⟨p,hp⟩ he⟩
  · rw [disjoint_left]; intro e he hex
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp he
    obtain ⟨hin,hmiss⟩ := mem_sdiff.mp hex
    rcases mem_union.mp (within p hp) with h | h
    · exact hmiss (mem_biUnion.mpr ⟨_,p.property,h⟩)
    · exact outer p h hin

end EG184.RT
