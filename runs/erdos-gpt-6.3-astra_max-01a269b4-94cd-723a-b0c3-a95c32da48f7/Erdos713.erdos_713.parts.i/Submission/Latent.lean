import Submission.Tracks

namespace EP713.Route
open Finset
open scoped Classical
variable {V : Type} {d : Finset V → ℝ} {r : Route V} {m n : ℕ}

/-- After adding `Z` to the boundary `C`, the two parts can be charged
separately over their respective boundaries `A` and `B`. -/
private lemma split_cost (D : IsDim d) {A B C X Y Z U : Finset V}
    (hX : A ⊆ Z ∪ C) (hY : B ⊆ Z ∪ C) (hU : U ⊆ X ∪ Y ∪ (Z ∪ C)) :
    relD d C U ≤ relD d A X + relD d B Y + relD d C Z := by
  dcalc [(D.rel C).mono hU, (D.rel (Z ∪ C)).sub X Y, D.more hX X, D.more hY Y]

lemma point_pivot (D : IsDim d) (h : relD d (r.boundary (m+n)) {r.p m} = 0) :
    r.latent d (m+n) ≤ r.latent d m + (r.shift m).latent d n := by
  rw [← add_zero (r.latent d m + _), ← h]
  unfold latent
  refine split_cost D ?_ ?_ ?_
  · rw [boundary, boundary, colors_add]
    dsub
  · rw [boundary, boundary, colors_add, shift_p, shift_p, Nat.add_zero]
    dsub
  · rw [support_add]
    exact subset_union_left

lemma box_pivot (D : IsDim d) (h : relD d (r.boundary (m+1+n)) {r.t m} = 0) :
    let s := r.shift (m+1)
    r.latent d (m+1+n) ≤ r.latent d m + s.latent d n +
      relD d (insert (r.t m) (r.front m)) {r.p m} +
      relD d (insert (r.t m) (s.back n)) {r.p (m+1)} := by
  intro s
  have hc : r.colors (m+1+n) = r.colors m ∪ {r.c m} ∪ s.colors n := by
    rw [colors_add, colors_add, colors_one]
    rfl
  -- The transversal is free, so only the two positions of the central step cost rank.
  have cost : relD d (r.boundary (m+1+n)) {r.p m, r.p (m+1), r.t m} ≤
      relD d (insert (r.t m) (r.front m)) {r.p m} +
      relD d (insert (r.t m) (s.back n)) {r.p (m+1)} := by
    rw [← add_zero (relD d _ _ + _), ← h]
    refine split_cost D ?_ ?_ ?_
    · rw [front, boundary, hc]
      dsub
    · rw [back, boundary, hc]
      dsub
    · dsub
  rw [add_assoc (r.latent d m + s.latent d n)]
  refine le_trans ?_ (add_le_add le_rfl cost)
  unfold latent
  refine split_cost D ?_ ?_ ?_
  · rw [boundary, boundary, hc]
    dsub
  · rw [boundary, boundary, hc]
    dsub
  · rw [support_add, support_add, support_one, boundary, hc]
    dsub

end EP713.Route
