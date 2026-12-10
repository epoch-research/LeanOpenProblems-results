import Submission.Erdos713.Link

/-! # Finding a mate safe from a finite set of old marks -/
open Finset SimpleGraph
namespace E713
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- For a safe mate `z` of `a`, all potential partners reached via an already marked
neighbor of `a` either coincide with `a` or have large codegree with `a`. -/
def MateSafe (K : ℕ) (S : Finset V) (a z : V) : Prop :=
  ∀ w ∈ S, G.Adj a w → ∀ r, G.Adj w r → G.Adj z r → r ≠ a → K < (commonF G a r).card

open scoped Classical in
private lemma mate_bound_at_mark {s K : ℕ} (hf : LinkFree G s) (a w : V) :
    ((G.neighborFinset a).filter (fun z => G.Adj a w ∧ ∃ r,
      G.Adj w r ∧ G.Adj z r ∧ r ≠ a ∧ (commonF G a r).card ≤ K)).card ≤ 1+2*s*(K+1) := by
  by_cases haw : G.Adj a w
  · obtain ⟨W,hW,hcover⟩ := link_cover G hf haw
    let T := W.filter (fun r => (commonF G a r).card ≤ K)
    let U := T.biUnion (commonF G a)
    have hU : U.card ≤ 2*s*K := by
      calc _ ≤ ∑ r ∈ T, (commonF G a r).card := card_biUnion_le
           _ ≤ ∑ _r ∈ T, K := sum_le_sum fun r hr => (mem_filter.mp hr).2
           _ = T.card * K := by simp
           _ ≤ _ := Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hW)
    calc
      _ ≤ (insert w (W ∪ U)).card := by
        apply card_le_card; intro z hz
        obtain ⟨hz, _,r,hwr,hzr,hra,hrsmall⟩ := mem_filter.mp hz
        rcases eq_or_ne z w with rfl|hzw
        · exact mem_insert_self ..
        rcases hcover z r ((G.mem_neighborFinset _ _).mp hz) hzr hwr hzw hra with h | h
        · exact mem_insert_of_mem (mem_union_left _ h)
        · exact mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr
            ⟨r,mem_filter.mpr ⟨h,hrsmall⟩,(mem_commonF G).mpr ⟨(G.mem_neighborFinset _ _).mp hz,hzr.symm⟩⟩))
      _ ≤ (W ∪ U).card+1 := card_insert_le _ _
      _ ≤ W.card + U.card + 1 := Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ _ := by nlinarith
  · simp [haw]

open scoped Classical in
theorem unsafe_mate_count {s K : ℕ} (hf : LinkFree G s) (S : Finset V) (a : V) :
    ((G.neighborFinset a).filter (fun z => ¬ MateSafe G K S a z)).card ≤
      S.card * (1+2*s*(K+1)) := by
  let P (w z : V) := G.Adj a w ∧ ∃ r, G.Adj w r ∧ G.Adj z r ∧ r ≠ a ∧ (commonF G a r).card ≤ K
  let B (w : V) := (G.neighborFinset a).filter (P w)
  calc
    _ ≤ (S.biUnion B).card := by
      apply card_le_card; intro z hz
      obtain ⟨hz, hnot⟩ := mem_filter.mp hz
      unfold MateSafe at hnot; push Not at hnot
      obtain ⟨w,hw,haw,r,hwr,hzr,hra,hc⟩ := hnot
      exact mem_biUnion.mpr ⟨w,hw,mem_filter.mpr ⟨hz,haw,r,hwr,hzr,hra,hc⟩⟩
    _ ≤ ∑ w ∈ S, (B w).card := card_biUnion_le
    _ ≤ ∑ _w ∈ S, (1+2*s*(K+1)) := sum_le_sum fun w _ => mate_bound_at_mark G hf a w
    _ = _ := by simp

open scoped Classical in
theorem exists_safe_mate {s K : ℕ} (hf : LinkFree G s) (S U : Finset V) (a : V)
    (pool : Finset V) (hpool : pool ⊆ G.neighborFinset a)
    (hlen : S.card*(1+2*s*(K+1))+U.card < pool.card) :
    ∃ z ∈ pool, z ∉ U ∧ MateSafe G K S a z := by
  let bad := (G.neighborFinset a).filter (fun z => ¬ MateSafe G K S a z)
  obtain ⟨z,hz,hn⟩ := exists_mem_notMem_of_card_lt_card (s := bad ∪ U) (t := pool) <|
    lt_of_le_of_lt (card_union_le _ _) (lt_of_le_of_lt (Nat.add_le_add_right (unsafe_mate_count G hf S a) _) hlen)
  have hb := not_or.mp (fun h => hn (mem_union.mpr h))
  refine ⟨z,hz,hb.2, ?_⟩
  by_contra hnot; exact hb.1 (mem_filter.mpr ⟨hpool hz,hnot⟩)

end E713
