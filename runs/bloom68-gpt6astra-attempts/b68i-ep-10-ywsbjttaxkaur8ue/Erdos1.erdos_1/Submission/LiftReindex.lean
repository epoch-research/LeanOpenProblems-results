import Submission.Anchored

/-! A finite-index reindexing lemma used by the integer lift. -/
namespace Audit4c

/-- A finite indexed anchored family can be reindexed by `Fin`, preserving its span. -/
theorem lift_smallAnchored_of_finite {α : Type*} [Fintype α]
    (ε : ℝ) (D : ℕ) (w : α → ℤ) (c : ℤ)
    (hD : 2 ≤ D) (ha : SumDistinct.Anchored w c)
    (hn : (∑ i, |w i|)+|c| ≤ (D : ℤ)-1)
    (hb : (D : ℝ) ≤ (1+ε)*(2 : ℝ)^(Fintype.card α)) :
    SumDistinct.SmallAnchored ε := by
  classical
  let e := (Fintype.equivFin α).symm
  refine ⟨Fintype.card α,D,(fun i => w (e i)),c,hD,?_,?_,hb⟩
  · constructor
    · intro s t hst
      apply Finset.map_injective e.toEmbedding
      apply ha.injective
      simpa only [SumDistinct.subsetValue, Finset.sum_map, Equiv.toEmbedding_apply] using hst
    · intro s t hst
      have h := ha.rank (s.map e.toEmbedding) (t.map e.toEmbedding) (by
        simpa only [SumDistinct.subsetValue, Finset.sum_map, Equiv.toEmbedding_apply] using hst)
      simpa only [Finset.card_map] using h
  · have he := e.sum_comp (fun i => |w i|)
    rw [he]
    exact hn

end Audit4c
