import Submission.Frame

/-! Finite counting tools for separating vertex roles and packing paths. -/

namespace E571.ExtractTools
open Finset
open scoped Classical

/-- Assign roles to vertices so that at least the reciprocal `r^r` fraction of
an arbitrary family of injective `r`-tuples receives the prescribed roles. -/
theorem choose_colors {I V : Type} [Fintype I] [Nonempty I] [Fintype V]
    (A : Finset (I → V)) (hinj : ∀ p ∈ A, Function.Injective p) :
    ∃ c : V → I, A.card ≤ (Fintype.card I) ^ (Fintype.card I) *
      (A.filter (fun p => ∀ i, c (p i) = i)).card := by
  let U : Finset (V → I) := univ
  let T : Finset (I → I) := univ
  let ok (p : I → V) (c : V → I) := ∀ i, c (p i) = i
  -- Overwrite the colors of the vertices of `p` with their positions. The
  -- overwritten colors, in order, and the new coloring recover the old one.
  have hrow (p : I → V) (hp : p ∈ A) : U.card ≤ T.card * (U.filter (ok p)).card := by
    rw [← card_product]
    refine card_le_card_of_injOn (fun c => (c ∘ p, Function.extend p id c)) ?_ ?_
    · intro c _; exact mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _,
        fun i => (hinj p hp).extend_apply id c i⟩⟩
    · intro c _ c' _ h
      funext v
      by_cases hv : ∃ i, p i = v
      · obtain ⟨i, rfl⟩ := hv; exact congrFun (congrArg Prod.fst h) i
      · simpa only [Function.extend_apply' id _ v hv] using congrFun (congrArg Prod.snd h) v
  obtain ⟨c, hmax⟩ := Finite.exists_max fun c : V → I => (A.filter (fun p => ok p c)).card
  have hpos : 0 < U.card := card_pos.mpr univ_nonempty
  have h : U.card * A.card ≤ U.card * (T.card * (A.filter (fun p => ok p c)).card) := calc
    _ = ∑ _p ∈ A, U.card := by simp [Nat.mul_comm]
    _ ≤ ∑ p ∈ A, T.card * (U.filter (ok p)).card := sum_le_sum hrow
    _ = T.card * ∑ p ∈ A, (U.filter (ok p)).card := (mul_sum ..).symm
    _ = T.card * ∑ c' ∈ U, (A.filter (fun p => ok p c')).card := by
      congr 1; exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow ok
    _ ≤ T.card * ∑ _c' ∈ U, (A.filter (fun p => ok p c)).card :=
      Nat.mul_le_mul_left _ (sum_le_sum fun c' _ => hmax c')
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ac_rfl
  exact ⟨c, by simpa only [T, card_univ, Fintype.card_fun] using Nat.le_of_mul_le_mul_left h hpos⟩

/-- Fix the value of a map to a finite nonempty type at a largest fiber. -/
theorem choose_fiber {α β : Type} [Fintype β] [Nonempty β] (A : Finset α) (f : α → β) :
    ∃ b, A.card ≤ Fintype.card β * (A.filter (fun p => f p = b)).card := by
  obtain ⟨b, hb⟩ := Finite.exists_max fun b => (A.filter (fun p => f p = b)).card
  refine ⟨b, ?_⟩
  calc
    _ = ∑ x : β, (A.filter (fun p => f p = x)).card :=
      card_eq_sum_card_fiberwise fun _ _ => mem_univ _
    _ ≤ ∑ _x : β, (A.filter (fun p => f p = b)).card := sum_le_sum fun x _ => hb x
    _ = _ := by simp

/-- Packing with conflicts, counting the selected element itself as a conflict.
A maximum conflict-free family covers the ground set by its conflict neighborhoods. -/
theorem pack {α : Type} (B : Finset α) (R : α → α → Prop)
    (hrefl : ∀ p, R p p) (hsymm : ∀ p q, R p q → R q p) {L : ℕ}
    (hbound : ∀ p ∈ B, (B.filter (R p)).card ≤ L) :
    ∃ P ⊆ B, (∀ p ∈ P, ∀ q ∈ P, R p q → p = q) ∧ B.card ≤ L * P.card := by
  let good (S : Finset α) := ∀ p ∈ S, ∀ q ∈ S, R p q → p = q
  let U := B.powerset.filter good
  have hne : U.Nonempty := ⟨∅, by simp [U, good]⟩
  obtain ⟨P, hP, hmax⟩ := U.exists_max_image card hne
  obtain ⟨hsub, hgood⟩ := mem_filter.mp hP
  have hPB : P ⊆ B := mem_powerset.mp hsub
  let N (p : α) := B.filter (R p)
  have hcover : B ⊆ P.biUnion N := by
    intro x hx
    by_contra hnot
    have hav (p : α) (hp : p ∈ P) : ¬ R p x :=
      fun hr => hnot (mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hx, hr⟩⟩)
    have hxP : x ∉ P := fun hp => hav x hp (hrefl x)
    have hnew : good (insert x P) := by
      intro p hp q hq hr
      rcases mem_insert.mp hp with he | hpP
      · rcases mem_insert.mp hq with he' | hqP
        · exact he.trans he'.symm
        · exact (hav q hqP (hsymm _ _ (he ▸ hr))).elim
      · rcases mem_insert.mp hq with he' | hqP
        · exact (hav p hpP (he' ▸ hr)).elim
        · exact hgood p hpP q hqP hr
    have hsmall := hmax (insert x P) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hPB), hnew⟩)
    rw [card_insert_of_notMem hxP] at hsmall; omega
  exact ⟨P, hPB, hgood, (card_le_card hcover).trans
    ((card_biUnion_le_card_mul P N L fun p hp => hbound p (hPB hp)).trans_eq (Nat.mul_comm ..))⟩

end E571.ExtractTools
