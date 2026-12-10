import Submission.D713LightCount

/-! Double-count paths by middle name. Either a sparse positive relation has
many distinct pairs, or a single live rectangle is half full of rich pairs. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Pack.Light
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {t : ℕ} (R : Beds V t)

def rich (x y : V) := 56 ≤ (R.M x y).card

set_option exponentiation.threshold 512 in
theorem alternative (ht : 112 ≤ t) :
    t^500 ≤ (univ.filter fun p : V × V ↦ (R.M p.1 p.2).Nonempty).card ∨
      ∃ a ∈ R.mid, let P := R.X a ×ˢ R.Y a;
                    P.card ≤ 2*(P.filter fun p ↦ rich R p.1 p.2).card := by
  let P a := R.X a ×ˢ R.Y a
  let big (p : V × V) := rich R p.1 p.2
  let E := univ.filter fun p : V × V ↦ (R.M p.1 p.2).Nonempty
  by_cases rect : ∃ a ∈ R.mid, (P a).card ≤ 2*((P a).filter big).card
  · exact Or.inr rect
  left; push Not at rect
  let rel (a : V) (p : V × V) := p ∈ P a ∧ ¬big p
  have eqn a : E.bipartiteAbove rel a = (P a).filter (fun p ↦ ¬big p) ∨ a ∉ R.mid := by
    by_cases ha : a ∈ R.mid
    · left; ext p
      constructor
      · intro h; exact mem_filter.mpr (mem_filter.mp h).2
      · intro h; obtain ⟨hp,hn⟩ := mem_filter.mp h; apply mem_filter.mpr
        exact ⟨mem_filter.mpr ⟨mem_univ _,a,mem_filter.mpr ⟨ha,mem_product.mp hp⟩⟩,hp,hn⟩
    · exact Or.inr ha
  have lower a (ha : a ∈ R.mid) : t^249 ≤ 2*(E.bipartiteAbove rel a).card := by
    have b := Nat.mul_le_mul (R.xlo a ha) (R.ylo a ha); rw [← pow_add,← card_product] at b
    rw [(eqn a).resolve_right (not_not.mpr ha)]
    have h := card_filter_add_card_filter_not (s := P a) big; have := rect a ha; change t^249 ≤ (P a).card at b; omega
  have bd p (_ : p ∈ E) : (R.mid.bipartiteBelow rel p).card ≤ 56 := by
    by_cases h : big p
    · have eqn : R.mid.bipartiteBelow rel p = ∅ := eq_empty_iff_forall_notMem.mpr fun a ha ↦ (mem_filter.mp ha).2.2 h
      simp [eqn]
    · have sub : R.mid.bipartiteBelow rel p ⊆ R.M p.1 p.2 := by intro a ha; obtain ⟨ha,hp,_⟩ := mem_filter.mp ha; exact mem_filter.mpr ⟨ha,mem_product.mp hp⟩
      exact (card_le_card sub).trans (le_of_not_ge h)
  have b := sum_le_sum lower; simp only [sum_const,nsmul_eq_mul,← mul_sum,sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow rel] at b
  have cap := sum_le_card_nsmul E _ 56 bd
  have cnt := (Nat.mul_le_mul_right (t^249) R.many).trans (b.trans (Nat.mul_le_mul_left 2 cap))
  rw [← pow_add] at cnt; change t^501 ≤ 2*(E.card*56) at cnt
  change t^500 ≤ E.card
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 112); exact (slack (by omega) ht (by decide : 500<501)).trans (by omega)
end
end D713.Pack.Light
