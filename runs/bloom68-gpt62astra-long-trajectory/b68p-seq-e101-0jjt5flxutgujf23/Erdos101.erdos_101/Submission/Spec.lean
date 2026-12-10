import FormalConjecturesUtil
import Submission.E101.Geometry.PlaneInput
import Submission.E101.Solution

/-!
# Erdős Problem 101

*Reference:* [erdosproblems.com/101](https://www.erdosproblems.com/101)
-/

namespace Erdos101

open EuclideanGeometry Filter Asymptotics

/--
The set of lines in $\mathbb{R}^2$ containing exactly $k$ points from a given set $S$.
-/
noncomputable def linesWithPointsFor (k : ℕ) (S : Set ℝ²) : Set (AffineSubspace ℝ ℝ²) :=
  let determined_lines := { affineSpan ℝ {p, q} | (p ∈ S) (q ∈ S) (_ : p ≠ q) }
  { L ∈ determined_lines | (↑L ∩ S).ncard = k }

/--
The maximum number of lines containing exactly $4$ points among all sets $S$ of $n$
points in $\mathbb{R}^2$ satisfying the condition that no five points are collinear.
-/
noncomputable def numLinesWithFourPointMax (n : ℕ) : ℕ :=
  sSup {((linesWithPointsFor 4 S).ncard)| (S : Set ℝ²)
    (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor 5 S)}

/--
Given $n$ points in $\mathbb{R}^2$, no five of which are on a line, the number of
lines containing four points is $o(n^2)$.
-/
theorem erdos_101 : (fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n : ℝ)^2) := by
  classical
  by_contra h
  apply E101.not_denseFailure
  simp only [isLittleO_iff, eventually_atTop] at h
  push Not at h
  obtain ⟨δ, hδ, bad⟩ := h
  refine ⟨δ, hδ, fun K => ?_⟩
  obtain ⟨n, hn, hbad⟩ := bad K
  refine ⟨n, hn, ?_⟩
  -- A strict threshold below the supremum is beaten by an actual point set.
  have hlt : δ * (n : ℝ)^2 < numLinesWithFourPointMax n := by simpa using hbad
  have hnat := (Nat.floor_lt (mul_nonneg hδ.le (sq_nonneg (n : ℝ)))).mpr hlt
  unfold numLinesWithFourPointMax at hnat
  obtain ⟨_, ⟨S, rfl, hS, hcap, rfl⟩, hm⟩ := exists_lt_of_lt_csSup' hnat
  have hF := Set.finite_of_ncard_pos (Nat.zero_lt_of_lt hm)
  refine ⟨_, (Nat.lt_of_floor_lt hm).le, ?_⟩
  rw [Set.ncard_eq_toFinset_card S hS, Set.ncard_eq_toFinset_card _ hF]
  apply E101.PlaneInput.nonempty_fourDiagram hS.toFinset hF.toFinset
  · simpa only [hS.coe_toFinset] using hcap
  · intro L hL
    obtain ⟨p, hp, q, hq, hpq, he⟩ := (hF.mem_toFinset.mp hL).1
    exact ⟨p, hS.mem_toFinset.mpr hp, q, hS.mem_toFinset.mpr hq, hpq, he⟩
  · intro L hL
    rw [hS.coe_toFinset]
    exact (hF.mem_toFinset.mp hL).2

-- TODO(firsching): formalize other results from the additional material

end Erdos101

theorem Erdos101.erdos_101.disproof : ¬ (type_of% @Erdos101.erdos_101) := sorry
