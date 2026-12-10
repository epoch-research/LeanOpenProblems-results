import Submission.EG.ScreenCore
import Submission.EG.ScreenBounds
import Submission.EG.Interface

/-! # Screening the high-degree boundary of a buffered patch

Rows of excessive boundary degree and all private ends are marked. Successful
columns move their *whole* star to the protected graph. A failed column keeps
its original identity outside; after the singleton exceptions, it meets only
marks. The `Screened` certificate accounts for physical edge sets throughout.
-/

namespace EG.Screen
open Finset

/-- Only the size of the boundary pool and robustness of the protected graph
are needed. Disjointness of the two sides gives the edge counts. -/
theorem screened_of_thin {V Q : Vs} {H K : Ed} {n scale : ℕ} (hk : 2 ≤ lg n)
    (hscale : initialWidth n ≤ scale) (hthin : H.card ≤ Q.card*scale*(lg n)^8)
    (hr : Robust Q K (betaDen n) (scale^8/3)) : Nonempty (Screened V Q H K n (scale^2)) := by
  classical
  let U := V \ Q
  let d := scale^2
  let t := 10*cleanWidth n
  let I := high H Q U d
  let A := high H U Q d
  let M := max I.card A.card
  let c := 1000000*(1+3*betaDen n)
  have hQU : Disjoint Q U := disjoint_sdiff
  have hAQ : Disjoint A Q := hQU.symm.mono_left (filter_subset ..)
  have hM : d*M ≤ H.card := by
    rcases le_total I.card A.card with h | h
    · simp only [M,max_eq_right h]; exact high_cost H hQU.symm d
    · simp only [M,max_eq_left h]; exact high_cost H hQU d
  have hbudget : c*((1+t)*M) ≤ Q.card := by
    rw [← Nat.mul_assoc]; exact scale_budget hk hscale (hM.trans hthin)
  have hc : 10000 ≤ c := by dsimp only [c]; omega
  have hcost : (1+t)*M ≤ Q.card := (Nat.le_mul_of_pos_left _ (by omega : 0 < c)).trans hbudget
  obtain ⟨r⟩ := reserve A (nbr H Q) t
  let L := r.Y.biUnion r.fan
  let B := I ∪ L
  let taken := cross H r.Y Q
  let single := cross H (A \ r.Y) (Q \ L)
  have hYU : r.Y ⊆ U := r.sub.trans (filter_subset ..)
  have hQY := hQU.mono_right hYU
  have hYcnt : r.Y.card ≤ M := (card_le_card r.sub).trans (le_max_right ..)
  have hYs : 10000*r.Y.card ≤ Q.card :=
    (Nat.mul_le_mul hc (hYcnt.trans (Nat.le_mul_of_pos_left M (by omega : 0 < 1+t)))).trans hbudget
  have hLQ : L ⊆ Q := by
    intro x hx
    obtain ⟨y,hy,hx⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp (r.allowed y hy hx)).1
  have hLcnt : L.card ≤ r.Y.card*t := by
    apply card_biUnion_le_card_mul; exact fun y hy => (r.fanCard y hy).le
  have hBcnt : B.card ≤ (1+t)*M := calc
    _ ≤ I.card + L.card := card_union_le ..
    _ ≤ M + M*t := Nat.add_le_add (le_max_left ..) (hLcnt.trans (Nat.mul_le_mul_right _ hYcnt))
    _ = _ := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm M t]
  have hs : single.card ≤ Q.card := calc
    _ ≤ t*A.card := r.exception_cost hAQ
    _ ≤ (1+t)*M := Nat.mul_le_mul (by omega) (le_max_right ..)
    _ ≤ _ := hcost
  have hsep : Disjoint single taken := by
    apply disjoint_left.mpr
    intro e he ht
    obtain ⟨_,y,hy,x,hx,rfl⟩ := mem_filter.mp he
    rcases (adj_cross.mp ht).2 with ⟨hyY,_⟩ | ⟨hxY,_⟩
    · exact (mem_sdiff.mp hy).2 hyY
    · exact disjoint_left.mp hQY (mem_sdiff.mp hx).1 hxY
  have hOn : On (Q ∪ r.Y) taken := by
    intro x y he
    rcases (adj_cross.mp he).2 with ⟨hx,hy⟩ | ⟨hy,hx⟩
    · exact ⟨mem_union_right _ hx,mem_union_left _ hy,fun h => disjoint_left.mp hQY hy (h ▸ hx)⟩
    · exact ⟨mem_union_left _ hx,mem_union_right _ hy,fun h => disjoint_left.mp hQY (h ▸ hx) hy⟩
  have hfan (y : ℕ) (hy : y ∈ r.Y) : r.fan y ⊆ nbr taken Q y := by
    intro x hx
    obtain ⟨hxQ,he⟩ := mem_filter.mp (r.allowed y hy hx)
    exact mem_filter.mpr ⟨hxQ,adj_cross.mpr ⟨he,.inl ⟨hy,hxQ⟩⟩⟩
  obtain ⟨row,col⟩ := residual_degrees H Q U r.Y L B d subset_union_left subset_union_right
  exact ⟨{
    Y := r.Y, marks := B, Ys := hYU, ms := union_subset (filter_subset ..) hLQ
    YsSmall := hYs, marksSmall := (Nat.mul_le_mul_left c hBcnt).trans hbudget
    single := single, taken := taken, apart := hsep
    singleSub := filter_subset .., takenSub := filter_subset .., singleCost := hs, takenOn := hOn
    core := robust_with_fans hQY hYs hr (pow_pos (by omega) 12) (pow_pos (by omega) 500)
      (core_width hk hscale) r.fan hfan r.fanCard r.privateEnds
    row := row, col := col }⟩

/-- The high-degree star screen for a buffered child and its protected half.
The usual order hypotheses already imply the binary-log cutoff `2 ≤ lg n`. -/
theorem exists_screened {V Q : Vs} {R H K : Ed} {n scale : ℕ}
    (hn : V.card ≤ n) (hQ : Q ⊆ V) (hq : 2 ≤ Q.card) (_hR : On V R)
    (_hH : H = cross R Q (V \ Q)) (hscale : initialWidth n ≤ scale)
    (hthin : H.card ≤ Q.card*scale*(lg n)^8) (_hK : On Q K)
    (hr : Robust Q K (betaDen n) (scale^8/3)) : Nonempty (Screened V Q H K n (scale^2)) := by
  have hn' := hq.trans ((card_le_card hQ).trans hn)
  have hlog := (Nat.le_log2 (by omega : n ≠ 0)).2 (show 2^1 ≤ n from hn')
  exact screened_of_thin (by unfold lg; omega) hscale hthin hr

end EG.Screen
