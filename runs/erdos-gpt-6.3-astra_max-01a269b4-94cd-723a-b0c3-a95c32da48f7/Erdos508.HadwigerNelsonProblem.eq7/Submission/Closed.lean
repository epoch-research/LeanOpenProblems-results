import Submission.Interval

/-! # A localized unit-distance obstruction for closed covers

The mesh may extend very far, but only labels within radius 82 are needed
in the separation hypothesis. Thus one can take a compact limit of the
witnesses. This does not assume a closedness property of arbitrary colorings.
-/

namespace Erdos508.Parity
open Set Metric

/-- A covering by six closed sets, even of just a fixed disk, has a unit pair. -/
theorem unit_of_closed_cover (Q : Color → Set ℂ) (hc : ∀ i, IsClosed (Q i))
    (cover : ∀ x, ‖x‖ ≤ 82 → ∃ i, x ∈ Q i) :
    ∃ i x y, ‖x‖ ≤ 80 ∧ x ∈ Q i ∧ y ∈ Q i ∧ dist x y = 1 := by
  let K := (closedBall (0:ℂ) 80 ×ˢ closedBall (0:ℂ) 82) ∩ ⋃ i, (Q i ×ˢ Q i)
  have cp : IsCompact K :=
    ((isCompact_closedBall ..).prod (isCompact_closedBall ..)).inter_right
      (isClosed_iUnion_of_finite (fun i => (hc i).prod (hc i)))
  obtain ⟨i,hi⟩ := cover 0 (by simp)
  have ne : K.Nonempty := ⟨(0,0),⟨by simp,by simp⟩,mem_iUnion.mpr ⟨i,hi,hi⟩⟩
  let d (p : ℂ × ℂ) := |dist p.1 p.2 - 1|
  obtain ⟨p,⟨⟨hp,_⟩,hq⟩,m⟩ := cp.exists_isMinOn ne (f := d) (by unfold d; fun_prop)
  obtain ⟨j,hx,hy⟩ := mem_iUnion.mp hq
  refine ⟨j,p.1,p.2,mem_closedBall_zero_iff.mp hp,hx,hy,?_⟩
  by_contra h
  have e : 0 < d p := abs_pos.mpr (sub_ne_zero.mpr h)
  choose! f hf using cover
  obtain ⟨x,y,nx,heq,hy'⟩ := near_one_local f (lt_min e zero_lt_one)
  have ny : ‖y‖ ≤ 82 := by
    linarith [Patch.offset x y,abs_lt.mp (lt_min_iff.mp hy').2]
  have q : (x,y) ∈ K := by
    refine ⟨⟨mem_closedBall_zero_iff.mpr nx,mem_closedBall_zero_iff.mpr ny⟩,
      mem_iUnion.mpr ⟨f x,hf x (by linarith),?_⟩⟩
    rw [heq]
    exact hf y ny
  exact (lt_min_iff.mp hy').1.not_ge (isMinOn_iff.mp m _ q)

/-- Every six-coloring has a class whose closure has a unit pair.
The pair has its first endpoint within distance 80 of any prescribed center. -/
theorem unit_in_closure (f : ℂ → Color) (p : ℂ) :
    ∃ i x y, dist x p ≤ 80 ∧ x ∈ closure {z | f z = i} ∧
      y ∈ closure {z | f z = i} ∧ dist x y = 1 := by
  let Q (i : Color) : Set ℂ := (p + ·) ⁻¹' closure {z | f z = i}
  have hc (i) : IsClosed (Q i) := isClosed_closure.preimage (by fun_prop)
  obtain ⟨i,x,y,hx,h1,h2,e⟩ := unit_of_closed_cover Q hc
    (fun x _ => ⟨f (p+x),subset_closure rfl⟩)
  exact ⟨i,p+x,p+y,by simpa [dist_eq_norm] using hx,h1,h2,by simpa using e⟩

end Erdos508.Parity
