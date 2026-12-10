import Submission.DispatchJoin
import Submission.DemandRouter

/-! # Routing two populations of demands in a single bounded-load pass -/

namespace Erdos184.Dispatch

open Finset SimpleGraph
open scoped Classical
variable {V I J K : Type*} [Fintype I] [Fintype J] [Fintype V]

/-- Simultaneously route `I`-indexed cyclic stick-bin demands and `J`-indexed isolated
portal-attachment demands.  Distinct subfamilies get disjoint edges, and their combined usage
obeys the single common incidence cap.  A request is allowed to have equal endpoints. -/
theorem route_together (G : SimpleGraph V) (C : Finset V) (s t : I → V) (a b : J → V)
    (bin : I → K) (avoid : I → Finset V) {N D T0 T1 z w H : ℕ} (hw : 0 < w) (hn : 0 < N)
    (hbin : ∀ i, (Finset.univ.filter fun j => bin j=bin i).card ≤ N)
    (hbload : ∀ v, (Finset.univ.filter fun i => s i=v).card + (Finset.univ.filter fun i => t i=v).card ≤ T0)
    (hpload : ∀ v, (Finset.univ.filter fun j => a j=v).card + (Finset.univ.filter fun j => b j=v).card ≤ T1)
    (hbcore : ∀ i, s i ∈ C ∧ t i ∈ C) (hpcore : ∀ j, a j ∈ C ∧ b j ∈ C)
    (havoid : ∀ i, (avoid i).card ≤ z)
    (hbound : z + N * ((D+1)+2) + (Fintype.card I + Fintype.card J) * (D+1) / w ≤ H)
    (oracle : ∀ x ∈ C, ∀ y ∈ C, ∀ (X : Finset V) (U : Finset (Sym2 V)), X.card ≤ H →
      (∀ v, (U.filter fun e => v ∈ e).card ≤ 2*(w+(T0+T1))) →
      ∃ p : G.Walk x y, p.IsPath ∧ p.length < D+1 ∧ (∀ v ∈ p.support, v ∈ C) ∧
        Disjoint p.edges.toFinset U ∧ Disjoint (DemandRouting.interior p) X) :
    Nonempty (Combined G C s t a b bin avoid D (2*(w+(T0+T1)))) := by
  classical
  let src := Sum.elim s a
  let dst := Sum.elim t b
  let avoid' : I ⊕ J → Finset V := Sum.elim avoid (fun _ => ∅)
  let ok := fun (i : I ⊕ J) (p : G.Walk (src i) (dst i)) => ∀ v ∈ p.support, v ∈ C
  obtain ⟨P, hp, hedge, ha, hs, hinc⟩ := DemandRouting.route_walks G src dst
    (mergeBin (J := J) bin) avoid' ok (b := N) (L := D+1) (T := T0+T1) (z := z) (H := H) hw
    (fun r => by
      rcases r with i | j
      · convert! (batch_card_inl (J := J) bin i).le.trans (hbin i) using 2
      · convert! (batch_card_inr bin j).le.trans hn using 2)
    (fun v => by
      convert! (meet_sum_le s t a b v).trans (Nat.add_le_add (hbload v) (hpload v)) using 2
      congr 1; ext; simp [src,dst])
    (fun r => by cases r <;> simp_all [avoid'])
    (by simpa only [Fintype.card_sum] using hbound)
    (fun r X U hX _ hi => by
      cases r with
      | inl i => exact oracle _ (hbcore i).1 _ (hbcore i).2 X U hX hi
      | inr j => exact oracle _ (hpcore j).1 _ (hpcore j).2 X U hX hi)
  exact distribute P hp hedge (fun i => ha (.inl i))
    (fun i k h hk => hs (.inl i) (.inl k) (Sum.inl_injective.ne h) (congrArg Sum.inl hk)) hinc

end Erdos184.Dispatch
