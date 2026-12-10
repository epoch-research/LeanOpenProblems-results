import Submission.Upper.Goals

/-!
An integer-counting form of the union bound for independent uniform choices
from a finite set. Swapping two coordinates of an assignment with an auxiliary
ordered pair exhibits the uniform pair marginal, without any division.
-/
namespace TuranLift.LargeProof
open Finset Function

noncomputable def pairs {A : Type} (s : Finset A) (Q : A → A → Prop) : Finset (A × A) := by
  classical exact (s ×ˢ s).filter fun p => Q p.1 p.2

theorem mem_pairs {A : Type} {s : Finset A} {Q : A → A → Prop} {p : A × A} :
    p ∈ pairs s Q ↔ p.1 ∈ s ∧ p.2 ∈ s ∧ Q p.1 p.2 := by
  classical simp [pairs, and_assoc]

theorem card_pairs_le {A : Type} (s : Finset A) (Q : A → A → Prop) :
    (pairs s Q).card ≤ s.card ^ 2 := by
  classical
  simpa only [pairs, card_product, sq] using card_filter_le (s ×ˢ s) (fun p => Q p.1 p.2)

private noncomputable def hits {I A : Type} [Fintype I] (s : Finset A)
    (i j : I) (Q : A → A → Prop) : Finset (I → s) := by
  classical exact univ.filter fun f => Q (f i).val (f j).val

private def swapPair {I B : Type} [DecidableEq I] (i j : I)
    (u : (I → B) × (B × B)) : (I → B) × (B × B) :=
  (fun l => if l = i then u.2.1 else if l = j then u.2.2 else u.1 l, u.1 i, u.1 j)

private theorem swapPair_inv {I B : Type} [DecidableEq I] {i j : I} (hij : i ≠ j) :
    Involutive (swapPair (B := B) i j) := by
  rintro ⟨f, p, q⟩
  apply Prod.ext
  · funext l
    by_cases hi : l = i <;> by_cases hj : l = j <;> simp [swapPair, hij.symm, *]
  · simp [swapPair, hij.symm]

/-- Cross-multiplied upper bound on one two-coordinate event. -/
private theorem hits_bound {I A : Type} [Fintype I] [DecidableEq I] (s : Finset A) {i j : I}
    (hij : i ≠ j) (Q : A → A → Prop) :
    (hits s i j Q).card * s.card ^ 2 ≤ Fintype.card (I → s) * (pairs s Q).card := by
  classical
  let enc (u : ↥(hits s i j Q) × (s × s)) : (I → s) × ↥(pairs s Q) :=
    ((swapPair i j (u.1.val, u.2)).1,
     ⟨((u.1.val i).val, (u.1.val j).val), by
       have hQ : Q (u.1.val i).val (u.1.val j).val := (mem_filter.mp u.1.property).2
       simp [pairs, hQ]⟩)
  have hinj : Injective enc := by
    rintro ⟨⟨f, hf⟩, a⟩ ⟨⟨g, hg⟩, b⟩ he
    have hs : swapPair i j (f, a) = swapPair i j (g, b) := by
      refine Prod.ext (congrArg (fun z : (I → s) × ↥(pairs s Q) => z.1) he) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
      · exact congrArg (fun z : (I → s) × ↥(pairs s Q) => z.2.val.1) he
      · exact congrArg (fun z : (I → s) × ↥(pairs s Q) => z.2.val.2) he
    have he' := (swapPair_inv hij).injective hs
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he')) (congrArg (fun z : (I → s) × (s × s) => z.2) he')
  simpa only [Fintype.card_prod, Fintype.card_coe, sq] using Fintype.card_le_of_injective enc hinj

/-- If the sum of the forbidden pair counts is less than the number of ordered
pairs, there is a single assignment avoiding every forbidden event. -/
theorem avoid {I T A : Type} [Fintype I] [Fintype T] (s : Finset A)
    (a b : T → I) (hne : ∀ t, a t ≠ b t) (Q : T → A → A → Prop)
    (h : ∑ t, (pairs s (Q t)).card < s.card ^ 2) :
    ∃ f : I → s, ∀ t, ¬ Q t (f (a t)).val (f (b t)).val := by
  classical
  have hs : s.Nonempty := by
    by_contra! hempty
    simp [hempty] at h
  obtain ⟨v, hv⟩ := hs
  let _ : Nonempty (I → s) := ⟨fun _ => ⟨v, hv⟩⟩
  by_contra! hcover
  let H (t : T) := hits s (a t) (b t) (Q t)
  have cover : (univ : Finset (I → s)) ⊆ univ.biUnion H := by
    intro f _
    obtain ⟨t, ht⟩ := hcover f
    exact mem_biUnion.mpr ⟨t, mem_univ _, mem_filter.mpr ⟨mem_univ _, ht⟩⟩
  have hc : Fintype.card (I → s) ≤ ∑ t, (H t).card :=
    (by simpa only [card_univ] using card_le_card cover :
      Fintype.card (I → s) ≤ (univ.biUnion H).card).trans (card_biUnion_le ..)
  have hb := calc
    Fintype.card (I → s) * s.card ^ 2 ≤ (∑ t, (H t).card) * s.card ^ 2 := Nat.mul_le_mul_right _ hc
    _ = ∑ t, (H t).card * s.card ^ 2 := sum_mul ..
    _ ≤ ∑ t, Fintype.card (I → s) * (pairs s (Q t)).card :=
      sum_le_sum fun t _ => hits_bound s (hne t) (Q t)
    _ = Fintype.card (I → s) * ∑ t, (pairs s (Q t)).card := (mul_sum ..).symm
  exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left h Fintype.card_pos)) hb

/-- Separate an all-distinct-index condition from the conditions indexed by
pattern edges. Only the crude square bound on the number of index pairs is needed. -/
theorem avoid_pairs_edges {I T A : Type} [Fintype I] [Fintype T] (s : Finset A)
    (a b : T → I) (hne : ∀ t, a t ≠ b t) (C D : A → A → Prop)
    (h : Fintype.card I ^ 2 * (pairs s C).card + Fintype.card T * (pairs s D).card < s.card ^ 2) :
    ∃ f : I → s, (∀ i j, i ≠ j → ¬ C (f i).val (f j).val) ∧
      ∀ t, ¬ D (f (a t)).val (f (b t)).val := by
  classical
  let O := {p : I × I // p.1 ≠ p.2}
  let a' : O ⊕ T → I := Sum.elim (fun o => o.val.1) a
  let b' : O ⊕ T → I := Sum.elim (fun o => o.val.2) b
  let Q : O ⊕ T → A → A → Prop := Sum.elim (fun _ => C) (fun _ => D)
  have ho : Fintype.card O ≤ Fintype.card I ^ 2 := by
    simpa only [O, Fintype.card_prod, sq] using Fintype.card_subtype_le (fun p : I × I => p.1 ≠ p.2)
  have hs : ∑ t : O ⊕ T, (pairs s (Q t)).card < s.card ^ 2 := by
    rw [Fintype.sum_sum_type]
    simp only [Q, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, nsmul_eq_mul]
    exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right _ ho) _) h
  obtain ⟨f, hf⟩ := avoid s a' b' (fun t => by cases t with
    | inl o => exact o.property
    | inr e => exact hne e) Q hs
  exact ⟨f, fun i j hij => hf (.inl ⟨(i, j), hij⟩), fun t => hf (.inr t)⟩

end TuranLift.LargeProof
