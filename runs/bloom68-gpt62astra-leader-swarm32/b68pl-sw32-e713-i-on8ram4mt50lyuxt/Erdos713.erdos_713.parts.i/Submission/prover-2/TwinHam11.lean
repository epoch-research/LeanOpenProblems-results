import Submission.Book17.Extract
import Submission.BookIndex11
import Submission.CloneClusters

/-! # Exact distance and ball adapters between Book17 and clone clustering

`Clustering.ballR` in the post-balls interface is a closed real-radius filter of `univ`.
The finite packing primitive `Clustering.ball` instead takes a usable set and a natural radius.
-/

namespace Erdos713.BookStability

open Finset
open scoped symmDiff

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- Counting the two differences in ℝ is exactly the cast of the symmetric-difference count. -/
theorem ham_nbr_eq_labelDist (i j : V) :
    ham (BookCount.nbr G) i j = (Clustering.labelDist (BookCount.nbr G) i j : ℝ) := by
  simp only [ham, labelDist_nbr_eq_card_symmDiff, Finset.symmDiff_def,
    Finset.card_union_of_disjoint
      (Finset.disjoint_of_subset_right Finset.sdiff_subset Finset.sdiff_disjoint), Nat.cast_add]

/-- The exact closed real-radius filter, including at integral radii. -/
theorem hamBall_nbr_eq_labelDist_filter (i : V) (R : ℝ) :
    hamBall (BookCount.nbr G) i R = univ.filter (fun j =>
      (Clustering.labelDist (BookCount.nbr G) i j : ℝ) ≤ R) := by
  simp only [hamBall, ham_nbr_eq_labelDist]

/-- Right side is the definition of agent 3's `Clustering.ballR G i R`. -/
theorem hamBall_nbr_eq_neighbor_filter [DecidableRel G.Adj] (i : V) (R : ℝ) :
    hamBall (BookCount.nbr G) i R = univ.filter (fun j =>
      (Clustering.labelDist (fun v => G.neighborFinset v) i j : ℝ) ≤ R) :=
  (hamBall_nbr_eq_labelDist_filter G i R).trans (by rw [nbr_fun_eq_neighborFinset G])

/-- For nonnegative radii, flooring is exact; restricting usable vertices means intersection. -/
theorem ball_nbr_floor_eq_inter (T : Finset V) (i : V) {R : ℝ} (hR : 0 ≤ R) :
    Clustering.ball (BookCount.nbr G) T ⌊R⌋₊ i = T ∩ hamBall (BookCount.nbr G) i R := by
  ext j
  simp [Clustering.ball, hamBall, ham_nbr_eq_labelDist, Nat.le_floor_iff hR]

/-- A doubled *floored* small radius gives inclusion, not in general equality at `8*e*D`. -/
theorem double_floor_ball_subset_hamBall [DecidableRel G.Adj] (i : V) {e D : ℝ}
    (hR : 0 ≤ 4 * e * D) :
    Clustering.ball (fun v => G.neighborFinset v) univ (2 * ⌊4 * e * D⌋₊) i ⊆
      hamBall (BookCount.nbr G) i (8 * e * D) := by
  rw [hamBall_nbr_eq_neighbor_filter G]
  intro j hj
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have h := (Clustering.mem_ball.mp hj).2
  calc
    _ ≤ ((2 * ⌊4 * e * D⌋₊ : ℕ) : ℝ) := by exact_mod_cast h
    _ ≤ 8 * e * D := by push_cast; linarith [Nat.floor_le hR]

/-- The two `Fin n` cardinal bounds from `twin_estimate`, in the post-balls filter convention.
No rounding of either the radius or the cardinality bounds is needed here. -/
theorem fin_ball_bounds_4_8 {n b : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : Fin n) {e D : ℝ}
    (h : (1 - 4 * e) * (b : ℝ) ≤ ((hamBall (BookCount.nbr G) i (4 * e * D)).card : ℝ) ∧
      ((hamBall (BookCount.nbr G) i (8 * e * D)).card : ℝ) ≤ (1 + 10 * e) * (b : ℝ)) :
    (1 - 4 * e) * (b : ℝ) ≤ ((univ.filter (fun j =>
      (Clustering.labelDist (fun v => G.neighborFinset v) i j : ℝ) ≤ 4 * e * D)).card : ℝ) ∧
    ((univ.filter (fun j =>
      (Clustering.labelDist (fun v => G.neighborFinset v) i j : ℝ) ≤ 8 * e * D)).card : ℝ) ≤
        (1 + 10 * e) * (b : ℝ) := by
  simpa only [hamBall_nbr_eq_neighbor_filter G] using h

end Erdos713.BookStability
