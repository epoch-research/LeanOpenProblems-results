import Submission.CleanFromHeavy
import Submission.HeavyPinned

/-! # Selecting a pin for exceptional paths -/

namespace Erdos571

open Finset SimpleGraph

open scoped Classical in
/-- If exceptional paths have sufficiently large total mass, some second vertex `w`
sees many distinct heavy endpoint pairs in its neighbor and reach sets. -/
theorem pin_from_exceptional {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (j r B C d K : ℕ) (hj : 2 ≤ j) (S : Finset (Fin (j+1) → V))
    (hw : ∀ p ∈ S, PathCount.IsWalk G p ∧ Function.Injective p)
    (hb : CleanAbund.bounded S (j-1) B)
    (hm : Fintype.card V * d^j < r*(CleanAbund.exceptional S C).card) :
    ∃ w : V, (K*d)^j ≤ (K^j*r*(B*B)) *
      E571.pairCount (fun x y : V => C < (endFiber S x y).card)
        (G.neighborFinset w) (PathCount.reach G w (j-1)) := by
  classical
  let i : Fin (j+1) := ⟨1, by omega⟩
  let T := CleanAbund.exceptional S C
  let P (w : V) := T.filter fun p => p i = w
  have hT : T.card = ∑ w : V, (P w).card :=
    card_eq_sum_card_fiberwise (s := T) (f := fun p => p i) (fun _ _ => mem_univ _)
  have havg : (∑ _w : V, d^j) < ∑ w : V, r*(P w).card := calc
    (∑ _w : V, d^j) = Fintype.card V * d^j := by simp
    _ < r*T.card := hm
    _ = _ := by rw [hT, mul_sum]
  obtain ⟨w, -, hpin⟩ := exists_lt_of_sum_lt havg
  let R (x y : V) := C < (endFiber S x y).card
  let X := G.neighborFinset w
  let Y := PathCount.reach G w (j-1)
  let good := (X ×ˢ Y).filter fun xy => R xy.1 xy.2
  let ends (p : Fin (j+1) → V) := (p 0, p (Fin.last j))
  have hgood : good.card = E571.pairCount R X Y := by
    simp only [good, E571.pairCount, card_filter, sum_product_right]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    by_cases h : R x y <;> simp [h]
  have hmap (p) (hp : p ∈ P w) : ends p ∈ good := by
    obtain ⟨hpT, hi⟩ := mem_filter.mp hp
    obtain ⟨hpS, hr⟩ := mem_filter.mp hpT
    have hwalk := (hw p hpS).1
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, hr⟩
    · apply (G.mem_neighborFinset _ _).mpr
      rw [← hi]
      exact (hwalk ⟨0, by omega⟩).symm
    · apply PathCount.mem_reach.mpr
      refine ⟨_, hwalk.slice 1 (j-1) (by omega), hi, ?_⟩
      exact congrArg p (Fin.ext (by change 1 + (j-1) = j; omega))
  have hsplit (x y : V) : ((endFiber S x y).filter fun p => p i = w).card ≤ B*B :=
    (card_split_le S i x w y).trans <| Nat.mul_le_mul
      (hb 0 1 (by omega) (by omega) x w) (hb 1 (j-1) (by omega) le_rfl w y)
  have hcount : (P w).card ≤ (B*B)*good.card := by
    apply card_le_mul_card_image_of_maps_to hmap
    rintro ⟨x, y⟩ _
    refine (card_le_card ?_).trans (hsplit x y)
    intro p hp
    obtain ⟨hpP, he⟩ := mem_filter.mp hp
    obtain ⟨hpT, hi⟩ := mem_filter.mp hpP
    exact mem_filter.mpr ⟨mem_endFiber.mpr ⟨(mem_filter.mp hpT).1,
      congrArg Prod.fst he, congrArg Prod.snd he⟩, hi⟩
  refine ⟨w, ?_⟩
  calc
    (K*d)^j = K^j*d^j := mul_pow ..
    _ ≤ K^j*(r*(P w).card) := Nat.mul_le_mul_left _ hpin.le
    _ ≤ K^j*(r*((B*B)*good.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcount)
    _ = _ := by rw [hgood]; ring

end Erdos571
