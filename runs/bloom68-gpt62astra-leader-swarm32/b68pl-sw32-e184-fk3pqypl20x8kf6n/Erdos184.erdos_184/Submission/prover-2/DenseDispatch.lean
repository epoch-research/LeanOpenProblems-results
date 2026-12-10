import Submission.DispatchRouter
import Submission.DenseDispatchBudget
import Submission.DenseOracle

/-! # Routing two populations of demands in a single bounded-load pass -/

namespace Erdos184.Dispatch

open Finset SimpleGraph
open scoped Classical
variable {V I J K : Type*} [Fintype I] [Fintype J] [Fintype V]

/-- Simultaneously route `I`-indexed cyclic stick-bin demands and `J`-indexed isolated
portal-attachment demands.  Distinct subfamilies get disjoint edges, and their combined usage
obeys the single common incidence cap.  A request is allowed to have equal endpoints. -/
private theorem route_together_hits (G : SimpleGraph V) (C : Finset V) (s t : I → V) (a b : J → V)
    (bin : I → K) (avoid : I → Finset V) {N D T0 T1 z w H : ℕ} (hw : 0 < w) (hn : 0 < N)
    (hbin : ∀ i, (Finset.univ.filter fun j => bin j=bin i).card ≤ N)
    (hbload : ∀ v, (Finset.univ.filter fun i => v=s i ∨ v=t i).card ≤ T0)
    (hpload : ∀ v, (Finset.univ.filter fun j => v=a j ∨ v=b j).card ≤ T1)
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
      have hn' : count (fun r : I ⊕ J => v=src r ∨ v=dst r) ≤ T0+T1 := by
        rw [count_sum]
        convert! Nat.add_le_add (hbload v) (hpload v) using 2 <;>
          unfold count <;> congr 1 <;> ext k <;> simp [src,dst]
      convert! hn' using 2
      congr 1; ext k; simp)
    (fun r => by cases r <;> simp_all [avoid'])
    (by simpa only [Fintype.card_sum] using hbound)
    (fun r X U hX _ hi => by
      cases r with
      | inl i => exact oracle _ (hbcore i).1 _ (hbcore i).2 X U hX hi
      | inr j => exact oracle _ (hpcore j).1 _ (hpcore j).2 X U hX hi)
  exact distribute P hp hedge (fun i => ha (.inl i))
    (fun i k h hk => hs (.inl i) (.inl k) (Sum.inl_injective.ne h) (congrArg Sum.inl hk)) hinc


end Erdos184.Dispatch
namespace Erdos184.DenseDispatch
open Finset SimpleGraph DenseBudget Dispatch
open scoped Classical

private lemma cap_double {a b c d k : ℕ} (hm : 4*(a+b+c+d) ≤ k) : 2*c ≤ k := by omega
private lemma cap_sub {a b b' c d k : ℕ} (hm : 4*(a+b+c+d) ≤ k) (hbb : b'≤b) : a+b'+c+d≤k := by omega

/-- Simultaneous, quantitatively bounded linking of the sticks and residual portal demands in
a cut-expanding core. No connectivity or routeability hypothesis beyond the cut bound is needed.
The second conclusion is the margin for all edges removed from the core before using it as an
expander once again. -/
theorem simultaneous {V I J K : Type*} [Fintype I] [Fintype J] [Fintype V]
    (G : SimpleGraph V) (C H : Finset V) (s t : I → V) (a b : J → V)
    (bin : I → K) (avoid : I → Finset V) {q A k m : ℕ}
    (hq : Fintype.card V ≤ q) (h : Room q A) (hk : scale q A 1 ≤ k) (hc : k ≤ C.card)
    (hcut : ∀ X ⊆ C, k * min X.card (C \ X).card ≤ (G.interedges X (C\X)).card)
    (hm : m ≤ q * scale q A 100) (hM : Fintype.card I + Fintype.card J ≤ 2*m+q)
    (hH : H.card ≤ scale q A 79)
    (hbin : ∀ i, (univ.filter fun j => bin j=bin i).card ≤ scale q A 10)
    (havoid : ∀ i, (avoid i).card ≤ 3 * scale q A 10)
    (hbload : ∀ v, (univ.filter fun i => v=s i ∨ v=t i).card ≤ scale q A 20)
    (hpload : ∀ v, (univ.filter fun j => v=a j ∨ v=b j).card ≤ scale q A 20)
    (hbulk : ∀ i, s i ∈ C\H ∧ t i ∈ C\H) (hspoke : ∀ j, a j ∈ C\H ∧ b j ∈ C\H) :
    Nonempty (Combined G (C\H) s t a b bin avoid (A^3) (2*(scale q A 10 +(scale q A 20 +scale q A 20)))) ∧
      2*(2*(scale q A 10+(scale q A 20+scale q A 20))) ≤ k := by
  classical
  let N := scale q A 10
  let T := scale q A 20
  let HH := 3*N + N*((A^3+1)+2) + (Fintype.card I + Fintype.card J)*(A^3+1)/N
  have hmargin : 4*(H.card + HH + 2*(N+(T+T)) + scale q A 2) ≤ k :=
    (dispatch_margin h hm hM hH (le_refl (A^3)) (Nat.le_succ N)
      (show 3*N ≤ 8*(N+1)+8 by omega) (show T+T ≤ 8*T+8 by omega)).trans hk
  refine ⟨?_, cap_double hmargin⟩
  have hn := scale_pos h (show 10 ≤ 100 by decide)
  refine Dispatch.route_together_hits G (C\H) s t a b bin avoid (N := N) (w := N) (H := HH)
    hn hn hbin hbload hpload hbulk hspoke havoid le_rfl ?_
  intro x hx y hy X U hX hinc
  have Hm : H.card + X.card + 2*(N+(T+T)) + scale q A 2 ≤ k := cap_sub hmargin hX
  exact DenseOracle.connect hq h hk hc hcut hx hy Hm hinc

end Erdos184.DenseDispatch
