import Submission.Pair

/-!
# A necessary condition on extensions of Ramsey colourings

A colouring admitting no further vertex at a given clique bound has a strict
weighted obstruction in every nonzero direction. Zero weights are dealt with
using a row of the old colouring, rather than arbitrary tie breaking.
-/

open Combinatorics Finset
namespace Erdos812.Pressure

local notation "R" => hypergraphRamsey 2
variable {α : Type} {g : α → α → Bool} {k : ℕ}

def Closed (g : α → α → Bool) (k : ℕ) : Prop :=
  ∀ p : α → Bool, ∃ b : Bool, ∃ S : Finset α, S.card = k ∧ Clan g b S ∧ ∀ x ∈ S, p x = b

/-- For every nonzero vector some top clique has strictly wrong signed sum. -/
theorem obstruction (hs : Reversible g) (hc : Capped g k) (ht : Closed g k)
    (w : α → ℝ) (hw : ∃ x, w x ≠ 0) :
    (∃ S : Finset α, S.card = k ∧ Clan g true S ∧ (∑ i ∈ S, w i) < 0) ∨
    (∃ S : Finset α, S.card = k ∧ Clan g false S ∧ 0 < ∑ i ∈ S, w i) := by
  classical
  obtain ⟨v,hv⟩ := hw
  let p (x : α) := if w x = 0 then g x v else decide (w x < 0)
  obtain ⟨b,S,hk,hS,hp⟩ := ht p
  have ne : ∃ i ∈ S, w i ≠ 0 := by
    by_contra! he
    have hn : v ∉ S := fun h => hv (he _ h)
    have hin : Clan g b (insert v S) := hS.insert hs (by
      intro x hx
      simpa [p, he x hx] using hp x hx)
    have hh := hc b _ hin
    rw [card_insert_of_notMem hn, hk] at hh
    omega
  obtain ⟨i,hi,hi'⟩ := ne
  cases b
  · right
    refine ⟨S,hk,hS,sum_pos' ?_ ⟨i,hi,?_⟩⟩
    · intro x hx
      by_cases hz : w x = 0
      · exact hz.ge
      · simpa [p,hz] using hp x hx
    · exact lt_of_le_of_ne (by simpa [p,hi'] using hp i hi) (Ne.symm hi')
  · left
    refine ⟨S,hk,hS,sum_neg' ?_ ⟨i,hi,?_⟩⟩
    · intro x hx
      by_cases hz : w x = 0
      · exact hz.le
      · exact (show w x < 0 by simpa [p,hz] using hp x hx).le
    · simpa [p,hi'] using hp i hi

private def extend (g : α → α → Bool) (p : α → Bool) : Option α → Option α → Bool
  | some x, some y => g x y
  | some x, none | none, some x => p x
  | none, none => false

private lemma add_one [Fintype α] (hs : Reversible g) (hc : Capped g k)
    (ht : ¬ Closed g k) : ∃ p, Reversible (extend g p) ∧ Capped (extend g p) k := by
  classical
  unfold Closed at ht
  push Not at ht
  obtain ⟨p,hp⟩ := ht
  refine ⟨p, ?_, ?_⟩
  · rintro (_ | x) (_ | y) <;> simp [extend]
    exact hs x y
  intro b S hS
  let T : Finset α := {x | some x ∈ S}
  have ht : Clan g b T := hS.preimage some (Option.some_injective α)
  have bound := hc b _ ht
  have hcard := card_image_of_injective T (Option.some_injective α)
  by_cases hn : none ∈ S
  · have hne : T.card ≠ k := by
      intro he
      obtain ⟨x,hx,hbad⟩ := hp b T he ht
      exact hbad (hS (some x) (mem_filter.mp hx).2 none hn (by simp))
    have hsub : S ⊆ insert none (T.image some) := by
      rintro (_ | x) hx <;> simp [T,hx]
    have := (card_le_card hsub).trans (card_insert_le _ _)
    omega
  · have hsub : S ⊆ T.image some := by
      rintro (_ | x) hx
      · exact (hn hx).elim
      · exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hx⟩)
    exact (card_le_card hsub).trans (hcard.le.trans bound)

private theorem close {α : Type} {g : α → α → Bool} [Fintype α] (hs : Reversible g) (hc : Capped g k) :
    ∃ (β : Type) (_ : Fintype β) (f : β → β → Bool) (i : α ↪ β),
      Reversible f ∧ Capped f k ∧ Closed f k ∧ ∀ x y, f (i x) (i y) = g x y := by
  classical
  by_cases ht : Closed g k
  · exact ⟨α,inferInstance,g,Function.Embedding.refl α,hs,hc,ht,fun _ _ => rfl⟩
  obtain ⟨p,hs',hc'⟩ := add_one hs hc ht
  obtain ⟨β,b,f,i,hf,hk,ht,hi⟩ := close hs' hc'
  exact ⟨β,b,f, (⟨some, Option.some_injective α⟩ : α ↪ Option α).trans i,
    hf,hk,ht,fun x y => hi (some x) (some y)⟩
termination_by R (k+1) - Fintype.card α
decreasing_by
  have hh := hc.lt_R hs
  rw [Fintype.card_option]
  omega

/-- A top-clique transversal no larger than the Ramsey gap in a colouring
with the strict weighted obstruction in every nonzero direction. -/
theorem gap_obstruction (k : ℕ) :
    ∃ (β : Type) (inst : Fintype β) (f : β → β → Bool) (W : Finset β),
      Reversible f ∧ Capped f (k+1) ∧
      (R (k+1) + W.card = @Fintype.card β inst + 1 ∧ R (k+1) + W.card ≤ R (k+2)) ∧
      (∀ b (S : Finset β), S.card = k+1 → Clan f b S → ∃ x ∈ S, x ∈ W) ∧
      ∀ w : β → ℝ, (∃ x, w x ≠ 0) →
        (∃ S : Finset β, S.card = k+1 ∧ Clan f true S ∧ (∑ x ∈ S, w x) < 0) ∨
        (∃ S : Finset β, S.card = k+1 ∧ Clan f false S ∧ 0 < ∑ x ∈ S, w x) := by
  classical
  have hr := self_le_R (k+1)
  obtain ⟨g,hs,hc⟩ := exists_coloring_of_lt (k := k)
    (show R (k+1) - 1 < R (k+1) by omega)
  have hc' : Capped g (k+1) := fun b S h => (hc b S h).trans (Nat.le_succ _)
  obtain ⟨β,inst,f,i,hf,hk,ht,hi⟩ := close hs hc'
  let U := univ.image i
  refine ⟨β,inst,f,univ \ U,hf,hk,?_,?_,obstruction hf hk ht⟩
  · have hh := hk.lt_R hf
    change Fintype.card β < R (k+2) at hh
    have hle := Fintype.card_le_of_injective i i.injective
    rw [Fintype.card_fin] at hle
    rw [card_sdiff_of_subset (subset_univ _),card_univ,
      card_image_of_injective _ i.injective,card_univ,Fintype.card_fin]
    omega
  · intro b S he hS
    by_contra! h
    let T : Finset (Fin (R (k+1) - 1)) := {x | i x ∈ S}
    have hcT : Clan g b T := by
      intro x hx y hy hn
      rw [← hi]
      exact hS _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2 (i.injective.ne hn)
    have hsub : S ⊆ T.image i := by
      intro x hx
      have hu : x ∈ U := by simpa using h x hx
      obtain ⟨y,_,rfl⟩ := mem_image.mp hu
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hx⟩)
    have := (card_le_card hsub).trans (card_image_le.trans (hc b T hcT))
    omega

end Erdos812.Pressure
