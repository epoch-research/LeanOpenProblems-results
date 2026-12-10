import Submission.HeavyMarks

namespace E571.HeavyTools
open Finset SimpleGraph
open scoped Classical

/-- With both endpoints fixed, a prescribed internal visit determines a split
into two proper pieces. There are at most `D²` choices for the pair. -/
private theorem through_le {V : Type} {G : SimpleGraph V} {j D : ℕ} {A : Finset (Word V j)}
    (hA : Prepared G j D A) (x y v : V) (i : Fin (j+1)) (hi : 0 < i.val) (hi' : i.val < j) :
    ((between A x y).filter (fun p => p i = v)).card ≤ D*D := by
  have hl : 0+i.val ≤ j := by omega
  have hr : i.val + (j-i.val) ≤ j := by omega
  have he : i.val + (j-i.val) = j := by omega
  let left (p : Word V j) := piece p 0 i.val hl
  let right (p : Word V j) := piece p i.val (j-i.val) hr
  let P := (A.image left).filter (fun q => q 0 = x ∧ q (Fin.last i.val) = v)
  let Q := (A.image right).filter (fun q => q 0 = v ∧ q (Fin.last (j-i.val)) = y)
  have hP : P.card ≤ D := hA.2 i.val 0 hi hi' hl x v
  have hQ : Q.card ≤ D := hA.2 (j-i.val) i.val (by omega) (by omega) hr v y
  suffices h : _ ≤ (P ×ˢ Q).card by exact h.trans ((card_product ..).le.trans (Nat.mul_le_mul hP hQ))
  refine card_le_card_of_injOn (fun p => (left p, right p)) ?_ ?_
  · intro p hp
    obtain ⟨hp, hv⟩ := mem_filter.mp hp
    obtain ⟨hp, hx, hy⟩ := mem_filter.mp hp
    apply mem_product.mpr
    refine ⟨mem_filter.mpr ⟨mem_image_of_mem _ hp, ?_, ?_⟩,
      mem_filter.mpr ⟨mem_image_of_mem _ hp, ?_, ?_⟩⟩
    · exact hx
    · simpa [left, piece] using hv
    · simpa [right, piece] using hv
    · simpa [right, piece, he, Fin.last] using hy
  · intro p _ q _ hpq; funext a
    by_cases h : a.val ≤ i.val
    · have heq := congrFun (congrArg Prod.fst hpq) (⟨a.val, by omega⟩ : Fin (i.val+1))
      simpa [left, piece] using heq
    · have hs : i.val + (a.val-i.val) = a.val := by omega
      have heq := congrFun (congrArg Prod.snd hpq) (⟨a.val-i.val, by have := a.isLt; omega⟩ : Fin ((j-i.val)+1))
      simpa [right, piece, hs] using heq

/-- A sufficiently rich pair can avoid any specified bounded set of internal vertices. -/
theorem between_avoiding {V : Type} {G : SimpleGraph V} {j D : ℕ} {A : Finset (Word V j)}
    (hA : Prepared G j D A) (x y : V) (S : Finset V)
    (h : (j+1)*S.card*(D*D) < (between A x y).card) :
    ∃ p : Word V j, WalkWord G p ∧ Function.Injective p ∧ p 0 = x ∧ p (Fin.last j) = y ∧
      ∀ i : Fin (j+1), 0 < i.val → i.val < j → p i ∉ S := by
  suffices hex : ∃ p ∈ between A x y, ∀ i : Fin (j+1), 0 < i.val → i.val < j → p i ∉ S by
    obtain ⟨p, hp, hav⟩ := hex
    obtain ⟨hp, hx, hy⟩ := mem_filter.mp hp
    exact ⟨p, (hA.1 p hp).1, (hA.1 p hp).2, hx, hy, hav⟩
  by_contra! hn
  let J := univ.filter (fun i : Fin (j+1) => 0 < i.val ∧ i.val < j)
  let C (iv : Fin (j+1) × V) := (between A x y).filter (fun p => p iv.1 = iv.2)
  have hsub : between A x y ⊆ (J ×ˢ S).biUnion C := by
    intro p hp; obtain ⟨i, hi, hi', hv⟩ := hn p hp
    exact mem_biUnion.mpr ⟨(i,p i), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hi, hi'⟩, hv⟩, mem_filter.mpr ⟨hp,rfl⟩⟩
  have hJ : J.card ≤ j+1 := by simpa only [card_univ, Fintype.card_fin] using (card_filter_le _ _ : J.card ≤ univ.card)
  have hu := card_biUnion_le_card_mul (J ×ˢ S) C (D*D) (fun iv hiv =>
    through_le hA x y iv.2 iv.1 (mem_filter.mp (mem_product.mp hiv).1).2.1
      (mem_filter.mp (mem_product.mp hiv).1).2.2)
  rw [card_product] at hu
  exact h.not_ge ((card_le_card hsub).trans (hu.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hJ))))

end E571.HeavyTools
