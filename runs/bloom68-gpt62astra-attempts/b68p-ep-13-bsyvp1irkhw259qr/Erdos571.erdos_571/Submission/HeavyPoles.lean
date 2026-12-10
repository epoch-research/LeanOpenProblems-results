import Submission.HeavyCount

/-! Choose distinct pole sets for a complete rectangle in a dense relation.
The two domains need not be disjoint, and both anchors can be excluded. -/
namespace T571.HeavyAux
open Finset
open scoped Classical
variable {X : Type}

theorem pole_rectangle (S T Z : Finset X) (R : X → X → Prop) (s q : ℕ) (hq : 0 < q)
    (hS : (2*q)*(Z.card+s+1) ≤ S.card) (hT : (2*q)^s*(2*s+Z.card+1) ≤ T.card)
    (hd : ∀ y ∈ T, S.card ≤ q*(col S R y).card) :
    ∃ I ⊆ S, ∃ J ⊆ T, I.card = s ∧ J.card = s ∧ Disjoint I Z ∧ Disjoint J Z ∧ Disjoint I J ∧
      ∀ x ∈ I, ∀ y ∈ J, R x y := by
  classical
  have aux (l : ℕ) (hl : l ≤ s) : ∃ I ⊆ S, I.card = l ∧ Disjoint I Z ∧
      ∃ U ⊆ T, T.card ≤ (2*q)^l*U.card ∧ ∀ x ∈ I, ∀ y ∈ U, R x y := by
    induction l with
    | zero => exact ⟨∅,empty_subset _,by simp,by simp,T,Subset.rfl,by simp,by simp⟩
    | succ l ih =>
      obtain ⟨I,hIS,hIc,hIZ,U,hUT,hUc,hIU⟩ := ih (by omega)
      let E := I ∪ Z
      let V := S \ E
      have hE : E.card ≤ l+Z.card := (card_union_le ..).trans_eq (by rw [hIc])
      have hES : E.card < S.card := calc
        _ < Z.card+s+1 := by omega
        _ ≤ (2*q)*(Z.card+s+1) := Nat.le_mul_of_pos_left _ (by omega)
        _ ≤ _ := hS
      obtain ⟨u,hu,hu'⟩ := exists_mem_notMem_of_card_lt_card hES
      have hV : V.Nonempty := ⟨u,mem_sdiff.mpr ⟨hu,hu'⟩⟩
      have hcol (y : X) (hy : y ∈ U) : V.card ≤ (2*q)*(col V R y).card := by
        have h₁ := hd y (hUT hy)
        have hsub : (col S R y) \ E ⊆ col V R y := by
          intro z hz
          obtain ⟨h,h'⟩ := mem_sdiff.mp hz
          exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp h).1,h'⟩,(mem_filter.mp h).2⟩
        have h₂ : (col S R y).card ≤ (col V R y).card + E.card :=
          card_le_card_sdiff_add_card.trans (Nat.add_le_add_right (card_le_card hsub) _)
        have h₃ : (2*q)*E.card ≤ S.card := (Nat.mul_le_mul_left _ (show E.card ≤ Z.card+s+1 by omega)).trans hS
        have h₄ : 2*S.card ≤ (2*q)*(col V R y).card + (2*q)*E.card := calc
          _ ≤ 2*(q*((col V R y).card+E.card)) := Nat.mul_le_mul_left _ (h₁.trans (Nat.mul_le_mul_left _ h₂))
          _ = _ := by ring
        have h₅ : V.card ≤ S.card := card_le_card sdiff_subset
        omega
      obtain ⟨x,hx,hx'⟩ := best_row V U R hV hcol
      obtain ⟨hxS,hxE⟩ := mem_sdiff.mp hx
      have hxI : x ∉ I := fun h ↦ hxE (mem_union_left _ h)
      have hxZ : x ∉ Z := fun h ↦ hxE (mem_union_right _ h)
      refine ⟨insert x I,insert_subset hxS hIS,by rw [card_insert_of_notMem hxI,hIc],
        disjoint_left.mpr ?_,row U R x,(filter_subset ..).trans hUT,?_,?_⟩
      · intro z hz hz'
        rcases mem_insert.mp hz with rfl | h
        · exact hxZ hz'
        · exact disjoint_left.mp hIZ h hz'
      · exact (hUc.trans (Nat.mul_le_mul_left _ hx')).trans_eq (by rw [pow_succ]; ring)
      · intro z hz y hy
        rcases mem_insert.mp hz with rfl | h
        · exact (mem_filter.mp hy).2
        · exact hIU z h y (mem_filter.mp hy).1
  obtain ⟨I,hIS,hIc,hIZ,U,hUT,hUc,hIU⟩ := aux s le_rfl
  have hspace := Nat.le_of_mul_le_mul_left (hT.trans hUc) (Nat.pow_pos (by omega))
  let E := I ∪ Z
  have hEc : E.card ≤ s+Z.card := (card_union_le ..).trans_eq (by rw [hIc])
  have hrem := card_le_card_sdiff_add_card (s := U) (t := E)
  obtain ⟨J,hJ,hJc⟩ := exists_subset_card_eq (s := U \ E) (n := s) (by omega)
  refine ⟨I,hIS,J,(hJ.trans sdiff_subset).trans hUT,hIc,hJc,hIZ,disjoint_left.mpr ?_,
    disjoint_left.mpr ?_,fun x hx y hy ↦ hIU x hx y (mem_sdiff.mp (hJ hy)).1⟩
  · intro z hz h
    exact (mem_sdiff.mp (hJ hz)).2 (mem_union_right _ h)
  · intro z hz h
    exact (mem_sdiff.mp (hJ h)).2 (mem_union_left _ hz)

end T571.HeavyAux
