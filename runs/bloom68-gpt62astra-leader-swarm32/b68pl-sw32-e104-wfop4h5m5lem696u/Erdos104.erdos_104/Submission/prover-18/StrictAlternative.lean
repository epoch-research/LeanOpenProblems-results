import Submission.StrictSpokes
import Submission.TagLock

/-! # Three strict spoke magnitudes: fixed scale or distinct additive tags -/

namespace Erdos104.StrictAlternative
open Finset StarLock StrictSpokes
attribute [local instance] Classical.decEq Classical.propDecidable

private theorem cap_pair {I A B : Type*} [DecidableEq A] [DecidableEq B]
    (E:Finset I) (a:I→A) (b:I→B) {k:ℕ} (ab:Cap E a b k) :
    TriangleGauge.cap E (fun e ↦ (a e,b e)) k ∧ TriangleGauge.cap E (fun e ↦ (b e,a e)) k := by
  classical
  constructor
  · rintro ⟨i,j⟩; simpa [Prod.mk.injEq] using ab i j
  · rintro ⟨j,i⟩; simpa [Prod.mk.injEq,and_comm] using ab i j

/-- Uniform in the valuation and labels. At any fixed positive density,
three strictly ordered true spokes yield either an arbitrarily large
fixed-median block of positive density in its own roles (independent of
the cutoff), or an injectively additively tagged positive-density subgraph
of true marks on original labels. -/
theorem main {I A B C F Γ : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Field F] [IsAlgClosed F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) (E:Finset I) (a:I→A) (b:I→B) (c:I→C)
    (x:A→F×F) (y:B→F×F) (z:C→F×F) (q:I→F×F) {k J n : ℕ} (hk:0<k) (hJ:0<J)
    (hn : nextSize k J≤n) (hden:n^2≤J*E.card) (ab:Cap E a b k) (cb:Cap E c b k) (ac:Cap E a c k)
    (hA:Fintype.card A≤n) (hB:Fintype.card B≤n) (hC:Fintype.card C≤n)
    (hq:Set.InjOn q (E:Set I)) (data:∀e∈E,Ordered v (x (a e)) (y (b e)) (z (c e)) (q e))
    (h : ℕ) (hcut:h<n) :
    let D := (6*k*cost k J)^2
    ∃M⊆E, (h^2<D*M.card ∧ (TagLock.width M a b c)^2≤D*M.card ∧ ∃t,∀e∈M,radius v (y (b e)) (q e)=t) ∨
      (n^2≤(cost k J*(2*(h+1)^3))*M.card ∧ ∃u:A→Additive Γˣ,∃t:B→Additive Γˣ,∃w:C→Additive Γˣ,
       Set.InjOn u (M.image a) ∧ Set.InjOn t (M.image b) ∧ Set.InjOn w (M.image c) ∧
       ∀e∈M,u (a e)+t (b e)+w (c e)=0) := by
  classical
  let d := cost k J
  have hd : 0<d := by dsimp [d,cost,middleCost,firstSize,nextSize]; positivity
  obtain ⟨M,hM,hc,hcase⟩ := varying v E a b c x y z q hk hJ hn hden ab cb ac
    ((card_le_univ _).trans hA) ((card_le_univ _).trans hB) ((card_le_univ _).trans hC) hq data
  rcases hcase with hsame|⟨X,Y,Z,hxyz⟩
  · have d1 : d≤6*k*d := by simpa only [one_mul] using Nat.mul_le_mul_right d (show 1≤6*k by omega)
    have dg : d≤(6*k*d)^2 := d1.trans (by rw [pow_two]; apply Nat.le_mul_of_pos_right; positivity)
    refine ⟨M,hM,Or.inl ⟨?_,?_,hsame⟩⟩
    · exact (Nat.pow_lt_pow_left hcut (by decide : 2≠0)).trans_le (hc.trans (Nat.mul_le_mul_right _ dg))
    · have wm : TagLock.width M a b c ≤ n := max_le ((card_le_univ _).trans hA)
        (max_le ((card_le_univ _).trans hB) ((card_le_univ _).trans hC))
      exact (Nat.pow_le_pow_left wm 2).trans (hc.trans (Nat.mul_le_mul_right _ dg))
  · let T (i:C) := -Z i
    obtain ⟨G,hG,hh|hh⟩ := TagLock.lock_or_injective M a b c X Y T (fun e ↦ radius v (y (b e)) (q e))
      hk hd hA hB hC hc (cap_pair _ _ _ (cap_subset hM ab)).1 (cap_pair _ _ _ (cap_subset hM cb)).2
      (cap_pair _ _ _ (cap_subset hM ac)).2 (by intro e he; rw [(hxyz e he).1]; exact add_neg_cancel _)
      (fun e he f hf _ hy ↦ ((hxyz e he).2.trans (congrArg decode hy)).trans (hxyz f hf).2.symm) h
    · exact ⟨G,hG.trans hM,Or.inl hh⟩
    · obtain ⟨hc,hX,hY,hT⟩ := hh
      exact ⟨G,hG.trans hM,Or.inr ⟨hc,X,Y,T,hX,hY,hT,fun e he ↦ by rw [(hxyz e (hG he)).1]; exact add_neg_cancel _⟩⟩

end Erdos104.StrictAlternative
