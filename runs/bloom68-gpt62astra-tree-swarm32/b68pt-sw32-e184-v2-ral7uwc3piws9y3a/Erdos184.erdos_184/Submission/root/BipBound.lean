import Submission.BipColor
import Submission.BipCount
import Submission.BipSwap
import Submission.BipBridge
import Submission.BipTransport
import Submission.TrailSimplify

/-! ## From a low-winding bipartite successor permutation to a small decomposition -/
open SimpleGraph Equiv Equiv.Perm Finset

namespace Erdos184.Bip

open scoped Classical in
private theorem simplify_bip {A B E : Type*} [Fintype E] [LinearOrder A] [LinearOrder B]
    (a : E → A) (b : E → B) (hij : Function.Injective (fun e => (a e,b e))) (R : E → Bool)
    (p : Perm E) (hf : ∀e, R (p e) = !(R e))
    (hi : ∀e, if R e then b (p e) = b e else a (p e) = a e) :
    ∃ q : Perm E, (∀e, R (q e) = !(R e)) ∧
      (∀e, if R e then b (q e) = b e else a (q e) = a e) ∧
      (∀e f, q.SameCycle e f → bipHead a b R e = bipHead a b R f → e = f) ∧
      TrailSwitch.count q ≤ BipCount.W a b R p := by
  classical
  let Adm (q : Perm E) := (∀e, R (q e) = !(R e)) ∧
                           ∀e, if R e then b (q e) = b e else a (q e) = a e
  let Bad (_ : Perm E) (e f : E) := bipHead a b R e = bipHead a b R f
  let W := BipCount.W a b R
  have hW (q : Perm E) (hq : Adm q) : 2*TrailSwitch.count q ≤ W q := by
    let key : E → TrailSwitch.Orbit q := Quotient.mk _
    have hi' (e) : key (q e) = key e := Quotient.sound SameCycle.rfl.apply_left
    have hg' : Function.Surjective key := by rintro ⟨x⟩; exact ⟨x,rfl⟩
    simpa only [TrailSwitch.count, Nat.card_eq_fintype_card, W] using
      BipCount.twice_card_le_W a b hij R q hq.1 hq.2 key hg' hi'
  have hs (q : Perm E) (x y) (hq : Adm q) (hne : x≠y) (_ : q.SameCycle x y)
      (hh : Bad q x y) : Adm (q * swap x y) ∧ W (q * swap x y) ≤ W q + 1 := by
    change bipHead a b R x = bipHead a b R y at hh
    have hr : R x = R y := by cases h : R x <;> cases h' : R y <;> simp_all [bipHead]
    refine ⟨⟨?_,?_⟩, BipSwap.desc_swap a b R q hne hr⟩
    · intro e
      by_cases hx : e = x
      · simpa only [hx, mul_apply, swap_apply_left, hr] using hq.1 y
      by_cases hy : e = y
      · simpa only [hy, mul_apply, swap_apply_right, ← hr] using hq.1 x
      simpa only [mul_apply, swap_apply_of_ne_of_ne hx hy] using hq.1 e
    · intro e
      by_cases hx : e = x
      · rw [hx,mul_apply,swap_apply_left]
        cases hc : R x <;> have hc' := hr.symm.trans hc <;>
          have hy := hq.2 y <;> simp [bipHead,hc,hc'] at hh hy ⊢ <;> grind
      by_cases hy : e = y
      · rw [hy,mul_apply,swap_apply_right]
        cases hc : R y <;> have hc' := hr.trans hc <;>
          have hy' := hq.2 x <;> simp [bipHead,hc,hc'] at hh hy' ⊢ <;> grind
      simpa only [mul_apply, swap_apply_of_ne_of_ne hx hy] using hq.2 e
  obtain ⟨q,hqa,hgood,hbound,_⟩ := TrailSwitch.simplify Adm Bad W hW hs p ⟨hf,hi⟩
  exact ⟨q,hqa.1,hqa.2, fun e f hcy heq => Classical.byContradiction fun ne =>
    hgood e f ne hcy heq, hbound.trans (Nat.sub_le ..)⟩

open scoped Classical in
protected theorem has_of_transition {A B : Type*} [Fintype A] [Fintype B]
    [LinearOrder A] [LinearOrder B] (G : SimpleGraph (A ⊕ B))
    (hG : G ≤ completeBipartiteGraph A B)
    (R : BipEdge G → Bool) (p : Perm (BipEdge G)) (hf : ∀e, R (p e) = !R e)
    (hi : ∀e, if R e then (p e).1.2 = e.1.2 else (p e).1.1 = e.1.1)
    {k} (hk : (univ.filter fun e => if R e then (p e).1.1 < e.1.1 else (p e).1.2 < e.1.2).card ≤ k) :
    Has G k := by
  classical
  let a (e : BipEdge G) := e.1.1
  let b (e : BipEdge G) := e.1.2
  have hij : Function.Injective fun e => (a e,b e) := Subtype.val_injective
  obtain ⟨q,hqf,hqi,hs,hk'⟩ := simplify_bip a b hij R p hf hi
  let reps : Finset (BipEdge G) := univ.image (Quotient.out (s := SameCycle.setoid q))
  have hrep : ∀e, ∃r ∈ reps, q.SameCycle r e := by
    intro e
    let z : TrailSwitch.Orbit q := Quotient.mk _ e
    exact ⟨z.out, (mem_image.mpr ⟨z,mem_univ _,rfl⟩),Quotient.exact z.out_eq⟩
  obtain ⟨D,hD,hd,hr⟩ := bipOrbitDecomp G a b hij (bipEdge_range G hG) R q hqf hqi hs reps hrep
  have hrepr : reps.card ≤ TrailSwitch.count q := by
    simpa only [TrailSwitch.count, Nat.card_eq_fintype_card, card_univ] using
      (card_image_le (s := (univ : Finset (TrailSwitch.Orbit q))) (f := Quotient.out))
  refine ⟨D,fun H hH => Or.inl ⟨(hD H hH).1, ?_⟩,hd,hr.trans (hrepr.trans (hk'.trans hk))⟩
  convert! (hD H hH).2 using 1
end Erdos184.Bip
