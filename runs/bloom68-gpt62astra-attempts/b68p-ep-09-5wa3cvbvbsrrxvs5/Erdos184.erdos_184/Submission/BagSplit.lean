import Submission.BagOwnership
import Submission.BagPeel

/-! The circumference split, with a separate ledger for the fresh vertices and
the short fence duplicated by each batch. -/
namespace EG
open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace Bags

/-- Recurse only on the exact complement of the current edge owner. If `a` is
the order weight, each nonterminal batch deletes at least `(t+2)*a` vertices,
enough to pay `a` times its extra boundary. -/
theorem divide (t a : ℕ) (ha : 0 < a) (X : Model) (hc : ShortCycles X.graph t) :
    ∃ bs : List Model,
      (∀ Y ∈ bs, Y.n ≤ 2*((t+2)*a)+(t+2)) ∧
      a * (bs.map Model.n).sum ≤ (a+1)*X.n ∧ X.val ≤ (bs.map Model.val).sum := by
  classical
  let k := (t+2)*a
  by_cases hsmall : X.n ≤ 2*k
  · refine ⟨[X], ?_, ?_, by simp⟩
    · simpa only [List.mem_singleton, forall_eq] using (show X.n ≤ 2*k+(t+2) by omega)
    · simp [Nat.add_mul]
  have hk : 0 < k := by dsimp [k]; positivity
  obtain ⟨S,B,hkS,hS,hB,hh⟩ := separator hk hc (by simpa using lt_of_not_ge hsmall)
  obtain ⟨Y,Z,hY,hZ,hcost,hshort⟩ := own X S B hc hh
  obtain ⟨bs,hmax,hsum,hval⟩ := divide t a ha Z hshort
  refine ⟨Y :: bs, ?_, ?_, ?_⟩
  · intro M hM
    rcases List.mem_cons.mp hM with rfl | h
    · exact hY.trans (add_le_add hS hB)
    · exact hmax _ h
  · have hextra : a*B.card ≤ S.card := (Nat.mul_le_mul_left a hB).trans
        (by simpa [k, Nat.mul_comm] using hkS)
    have hbatch : a*Y.n ≤ (a+1)*S.card := calc
      _ ≤ a*(S.card+B.card) := Nat.mul_le_mul_left _ hY
      _ ≤ _ := by rw [Nat.mul_add,Nat.add_mul,one_mul]; omega
    rw [List.map_cons,List.sum_cons,Nat.mul_add]
    exact (add_le_add hbatch hsum).trans_eq (by rw [← Nat.mul_add, Nat.add_comm S.card, hZ])
  · simpa using hcost.trans (Nat.add_le_add_left hval Y.val)
termination_by X.n
 decreasing_by omega

end Bags

/-- Buy the long cycles at the current degree scale, then divide the residue
into edge owners. No edge among the duplicated fence vertices is bought twice. -/
theorem bagSplit : BagSplit := by
  intro X i hdeg
  let d := 2^i
  let a := (1+i)^2
  let t := d*a
  have hd : 0 < d := by dsimp [d]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have ht : 0 < t := Nat.mul_pos hd ha
  obtain ⟨J,c,_,hshort,hpaid,hlen⟩ := Bags.peel X.graph t
  let Z : Model := ⟨X.n,J⟩
  obtain ⟨bs,hmax,hsum,hval⟩ := Bags.divide t a ha Z hshort
  have hlen' : c*t ≤ X.m := by simpa only [Model.m,edgeFinset_card,Set.fintypeCard_eq_ncard] using hlen
  change 2*X.m ≤ X.n*d at hdeg
  have hcharge : a*c ≤ X.n := Nat.le_of_mul_le_mul_right (calc
    (a*c)*d = c*t := by dsimp only [t]; ring
    _ ≤ X.m := hlen'
    _ ≤ X.n*d := by omega) hd
  have hbound : 2*((t+2)*a)+(t+2) ≤ 10*d*(1+i)^4 := calc
    _ ≤ 2*((t+2)*a)+(t+2)*a := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ ha) _
    _ = 3*((t+2)*a) := by ring
    _ ≤ 3*((3*t)*a) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right a (by omega))
    _ = 9*d*(1+i)^4 := by dsimp only [t,a]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 9 ≤ 10))
  refine ⟨bs,fun Y hY ↦ (hmax Y hY).trans hbound,hsum,?_⟩
  calc
    a*X.val ≤ a*(c+(bs.map Model.val).sum) := Nat.mul_le_mul_left a
      (hpaid.trans (Nat.add_le_add_left hval _))
    _ = a*(bs.map Model.val).sum+a*c := by ring
    _ ≤ _ := Nat.add_le_add_left hcharge _

end
end EG
