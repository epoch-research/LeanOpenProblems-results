import FormalConjecturesUtil

/-! # Extracting rectangles from dense finite bipartite relations -/

open Finset
open scoped Classical
namespace Erdos571.Rect

variable {X Y : Type*}

lemma pick_left (A : Finset X) (B : Finset Y) (R : X → Y → Prop) {D C : ℕ}
    (hn : 0 < D) (hB : B.Nonempty) (hA : A.card ≤ D)
    (h : ∀ y ∈ B, D ≤ C * #(bipartiteBelow R A y)) :
    ∃ x ∈ A, B.card ≤ C * #(bipartiteAbove R B x) := by
  classical
  have ha : A.Nonempty := by
    obtain ⟨y,hy⟩ := hB
    by_contra! hh
    simpa [hh,bipartiteBelow,hn.not_ge] using h y hy
  by_contra! bad
  have hh : ∑ x ∈ A, C * #(bipartiteAbove R B x) < ∑ _ ∈ A, B.card := sum_lt_sum_of_nonempty ha bad
  rw [←mul_sum,sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, mul_sum] at hh
  have hh' := (sum_le_sum h).trans_lt hh
  simp only [sum_const, nsmul_eq_mul] at hh'
  exact (not_lt_of_ge (Nat.mul_le_mul_right B.card hA)) (by simpa [mul_comm] using hh')

/-- For a prescribed number of left vertices, a dense relation has a rectangle
where the right side still has positive density. All constants are explicit.
The optional parameter `N` can dominate the actual right ground set cardinality. -/
lemma dense_rectangle (A : Finset X) (B : Finset Y) (R : X → Y → Prop) {D N t m : ℕ}
    (hD : 0 < D) (hN : 0 < N) (hA : A.card ≤ D) (hB : B.card ≤ N)
    (ht : 4*t*m ≤ D) (h : D*N ≤ t * ∑ y ∈ B, #(bipartiteBelow R A y)) :
    ∃ (S : Finset X) (P : Finset Y), S ⊆ A ∧ S.card=m ∧ P ⊆ B ∧
      N ≤ (2*t*(4*t)^m)*P.card ∧ ∀ x ∈ S, ∀ y ∈ P, R x y := by
  classical
  let H := B.filter fun y => D ≤ 2*t*#(bipartiteBelow R A y)
  have hHB : H ⊆ B := filter_subset ..
  have hNH : N ≤ 2*t*H.card := by
    have hsum : (∑ y ∈ B\H, 2*t*#(bipartiteBelow R A y)) ≤ (∑ _ ∈ B\H, D) := by
      apply sum_le_sum; intro y hy
      have := not_and.mp (fun h => (mem_sdiff.mp hy).2 (mem_filter.mpr h : y∈H)) (mem_sdiff.mp hy).1
      omega
    have hsum' : (∑ y ∈ H, 2*t*#(bipartiteBelow R A y)) ≤ (∑ _ ∈ H, 2*t*D) :=
      sum_le_sum (fun y _ => Nat.mul_le_mul_left _ ((card_le_card (filter_subset _ A)).trans hA))
    have htot := Nat.add_le_add hsum hsum'
    rw [sum_sdiff hHB] at htot
    simp only [sum_const, nsmul_eq_mul, ←mul_sum] at htot
    have hx := (card_le_card (sdiff_subset (s := B) (t := H))).trans hB
    apply Nat.le_of_mul_le_mul_left _ hD
    nlinarith [Nat.mul_le_mul_right D hx]
  have hrec (i : ℕ) (hi : i ≤ m) : ∃ (S : Finset X) (P : Finset Y), S ⊆ A ∧ S.card=i ∧ P ⊆ H ∧
      H.card ≤ (4*t)^i * P.card ∧ ∀ x ∈ S, ∀ y ∈ P, R x y := by
    induction i with
    | zero => exact ⟨∅,H, by simp,by simp,Subset.rfl,by simp,by simp⟩
    | succ i ih =>
      obtain ⟨S,P,hSA,rfl',hPH,hsize,hrel⟩ := ih (by omega)
      have hp : P.Nonempty := by
        rw [←card_pos]; by_contra! hz; have : P.card=0 := by omega
        rw [this,mul_zero] at hsize; have : H.card=0 := by omega
        rw [this,mul_zero] at hNH; omega
      have hdeg (y) (hy : y ∈ P) : D ≤ (4*t)*#(bipartiteBelow R (A\S) y) := by
        have hy' := (mem_filter.mp (hPH hy)).2
        have hs : (bipartiteBelow R A y).card ≤ (bipartiteBelow R (A\S) y).card+S.card := by
          apply (card_le_card_sdiff_add_card (t := S)).trans
          apply Nat.add_le_add_right
          apply card_le_card; intro a ha
          simp_all [mem_bipartiteBelow]
        rw [rfl'] at hs
        have hm := Nat.mul_le_mul_left (4*t) hi
        nlinarith [Nat.mul_le_mul_left (2*t) hs]
      obtain ⟨x,hx,hxP⟩ := pick_left (A\S) P R hD hp ((card_le_card sdiff_subset).trans hA) hdeg
      refine ⟨insert x S,bipartiteAbove R P x, insert_subset (mem_sdiff.mp hx).1 hSA,
        by rw [card_insert_of_notMem (mem_sdiff.mp hx).2,rfl'], (filter_subset ..).trans hPH, ?_, ?_⟩
      · simpa [pow_succ, mul_assoc] using hsize.trans (Nat.mul_le_mul_left ((4*t)^i) hxP)
      · intro z hz y hy
        obtain rfl|hz := mem_insert.mp hz
        · exact (mem_filter.mp hy).2
        · exact hrel z hz y (mem_filter.mp hy).1
  obtain ⟨S,P,hSA,hm,hPH,hsize,hAll⟩ := hrec m le_rfl
  refine ⟨S,P,hSA,hm,hPH.trans hHB,?_,hAll⟩
  simpa [mul_assoc] using hNH.trans (Nat.mul_le_mul_left (2*t) hsize)

end Erdos571.Rect
