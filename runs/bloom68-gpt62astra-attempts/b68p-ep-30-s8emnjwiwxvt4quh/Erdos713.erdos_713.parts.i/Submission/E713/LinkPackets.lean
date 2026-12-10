import Submission.E713.PackCore

/-! # Reserving linked pairs of certificates

A request contributes at most 84 labels besides its pivots. All pivots can
be reserved at the outset; in particular a pivot used by several requests is
never placed as an interior or partner by another request.
-/
namespace E713.Pack.Link
open SimpleGraph Finset Gadget
variable {V : Type*} {G : SimpleGraph V} {u y : V}

open scoped Classical in
/-- Both nonpivot ports and their whole certificates, with the matching edge. -/
structure Packet (G : SimpleGraph V) (u y : V) where
  x : V
  v : V
  pin : PinAt G u x
  plus : PlusAt G y v
  edge : G.Adj x v
  separate : Disjoint (insert x (univ.map pin.inside)) (insert v (univ.map plus.inside))

namespace Packet
variable (p : Packet G u y)

open scoped Classical in
noncomputable def leftSet := insert p.x (univ.map p.pin.inside)
open scoped Classical in
noncomputable def rightSet := insert p.v (univ.map p.plus.inside)
open scoped Classical in
noncomputable def foot := p.leftSet ∪ p.rightSet

theorem size : p.foot.card ≤ 84 := by
  classical
  have h₁ : p.leftSet.card ≤ 20 := (card_insert_le ..).trans (by rw [card_map,card_univ]; decide)
  have h₂ : p.rightSet.card ≤ 64 := (card_insert_le ..).trans (by rw [card_map,card_univ]; decide)
  exact (card_union_le ..).trans (by omega)

theorem exists_away (h : Linked G u y) (Z : Finset V) (hZ : Z.card ≤ 5000) :
    ∃ p : Packet G u y, Disjoint p.foot Z := by
  classical
  obtain ⟨x,v,P,Q,adj,hP,hQ,sep⟩ := h.2 Z hZ
  refine ⟨⟨x,v,P,Q,adj,sep⟩,disjoint_union_left.mpr ?_⟩
  have sub : Z ⊆ insert y (insert u Z) := fun _ hz => mem_insert_of_mem (mem_insert_of_mem hz)
  exact ⟨disjoint_of_subset_right sub hP,disjoint_of_subset_right sub hQ⟩

end Packet

/-- Greedy reservation over the requested indices only. Values of the family
outside `I` need not satisfy any global disjointness requirement. -/
theorem reserve {ι : Type*} (a b : ι → V) (linked : ∀ i, Linked G (a i) (b i))
    (Z : Finset V) (I : Finset ι) (budget : Z.card + I.card*84 ≤ 5000) :
    ∃ f : ∀ i, Packet G (a i) (b i), (∀ i ∈ I, Disjoint (f i).foot Z) ∧
      (I : Set ι).PairwiseDisjoint (fun i => (f i).foot) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨fun i => (Packet.exists_away (linked i) ∅ (by simp)).choose,by simp,by simp⟩
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi] at budget
    obtain ⟨f,out,sep⟩ := ih (by omega)
    let used := I.biUnion fun j => (f j).foot
    have size : used.card ≤ I.card*84 := card_biUnion_le.trans (by
      simpa using sum_le_sum (s := I) fun j _ => (f j).size)
    obtain ⟨p,hp⟩ := Packet.exists_away (linked i) (Z ∪ used) ((card_union_le ..).trans (by omega))
    obtain ⟨out',sep'⟩ := disjoint_union_right.mp hp
    let g := Function.update f i p
    have gi : g i = p := Function.update_self ..
    have old {j : ι} (hj : j ∈ I) : g j = f j := Function.update_of_ne (show j ≠ i from fun he => hi (he ▸ hj)) ..
    refine ⟨g,?_,?_⟩
    · intro j hj; rcases mem_insert.mp hj with rfl|hj
      · rw [gi]; exact out'
      · rw [old hj]; exact out j hj
    · rw [coe_insert,Set.pairwiseDisjoint_insert]
      refine ⟨?_,?_⟩
      · intro j hj k hk ne; change Disjoint (g j).foot (g k).foot
        rw [old hj,old hk]; exact sep hj hk ne
      · intro j hj _; rw [gi,old hj]
        exact disjoint_of_subset_right (subset_biUnion_of_mem (fun k => (f k).foot) hj) sep'

end E713.Pack.Link
