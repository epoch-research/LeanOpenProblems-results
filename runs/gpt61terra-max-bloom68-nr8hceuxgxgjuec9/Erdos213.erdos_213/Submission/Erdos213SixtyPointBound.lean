import Submission.Erdos213OddEdge
import Submission.Erdos213TwelveEdge

/-!
# An unconditional necessary condition for sixty points

A nontrilinear integral-distance set with a shortest edge at most fifteen
has at most 59 points. Equivalently, any set of at least sixty points has
all nonzero distances at least sixteen. This is not an absolute upper bound.
-/
namespace Erdos213SixtyPointBound
open EuclideanGeometry Erdos213ParityResearch Erdos213LacunaryGeometry
  Erdos213ShortestEdgeBound Erdos213EightEdge Erdos213FifteenEdge
  Erdos213TwelveEdge Erdos213OddEdge
open scoped EuclideanGeometry
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- Uniform shortest-edge estimate through fifteen. -/
theorem cardinality_le_four_shortest {S : Set ℝ²} (hf : S.Finite)
    (htri : NonTrilinear S) (hint : DistanceIntegral S)
    (a b : S) (hab : a ≠ b) (d : ℕ)
    (hdist : dist a.1 b.1 = (d : ℝ))
    (hshort : ∀ u v : S, u ≠ v → dist a.1 b.1 ≤ dist u.1 v.1)
    (hdsmall : d ≤ 15) : S.ncard ≤ 4+4*(d-1) := by
  by_cases h8 : d ≤ 8
  · have h := cardinality_le_eight_shortest_edge hf htri hint a b hab d hdist hshort h8
    omega
  · by_cases h4 : 4 ∣ d
    · obtain ⟨k,hk⟩ := h4
      have h12 : d=12 := by omega
      exact cardinality_le_twelve_shortest_edge hf htri hint a b hab d hdist hshort h12
    · exact cardinality_le_fifteen_shortest_edge hf htri hint a b hab d hdist hshort
        hdsmall h4

/-- Even the extremal case d=15 has at most 59 points, since 15 is odd. -/
theorem cardinality_le_59_of_shortest_at_most_fifteen {S : Set ℝ²} (hf : S.Finite)
    (htri : NonTrilinear S) (hint : DistanceIntegral S)
    (a b : S) (hab : a ≠ b) (d : ℕ)
    (hdist : dist a.1 b.1 = (d : ℝ))
    (hshort : ∀ u v : S, u ≠ v → dist a.1 b.1 ≤ dist u.1 v.1)
    (hdsmall : d ≤ 15) : S.ncard ≤ 59 := by
  by_cases h15 : d=15
  · subst d
    have h := cardinality_le_odd_shortest_edge hf htri hint a b hab 15 hdist hshort
      (by norm_num) (by norm_num)
    norm_num at h
    exact h
  · have h := cardinality_le_four_shortest hf htri hint a b hab d hdist hshort hdsmall
    omega

/-- If any nonzero distance is at most fifteen, the whole set has at most
59 points. The shortest edge is chosen within the theorem. -/
theorem cardinality_le_59_of_distance_at_most_fifteen {S : Set ℝ²}
    (hf : S.Finite) (htri : NonTrilinear S) (hint : DistanceIntegral S)
    (u v : S) (huv : u ≠ v) (huv15 : dist u.1 v.1 ≤ 15) : S.ncard ≤ 59 := by
  classical
  letI : Fintype S := hf.fintype
  let F : Finset (S × S) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have hF : F.Nonempty := ⟨(u,v),by simp [F,huv]⟩
  obtain ⟨ab,habF,hmin⟩ := Finset.exists_min_image F
    (fun p => dist p.1.1 p.2.1) hF
  let a : S := ab.1
  let b : S := ab.2
  have hab : a ≠ b := (Finset.mem_filter.mp habF).2
  have hshort (p q : S) (hpq : p ≠ q) : dist a.1 b.1 ≤ dist p.1 q.1 :=
    hmin (p,q) (by simp [F,hpq])
  let d : ℕ := natDist a.1 b.1
  have hdist : dist a.1 b.1 = (d : ℝ) := (natDist_cast hint a.property b.property).symm
  have hsmall : d ≤ 15 := by
    have hh : (d : ℝ) ≤ 15 := by rw [←hdist]; exact (hshort u v huv).trans huv15
    exact_mod_cast hh
  exact cardinality_le_59_of_shortest_at_most_fifteen hf htri hint a b hab d
    hdist hshort hsmall

/-- Every nonzero distance in an integral-distance, nontrilinear set with
at least sixty points is at least sixteen. -/
theorem sixty_points_distance_at_least_sixteen {S : Set ℝ²}
    (hf : S.Finite) (htri : NonTrilinear S) (hint : DistanceIntegral S)
    (hcard : 60 ≤ S.ncard) (u v : S) (huv : u ≠ v) : 16 ≤ dist u.1 v.1 := by
  have hnat : 16 ≤ natDist u.1 v.1 := by
    by_contra hn
    have hnsmall : natDist u.1 v.1 ≤ 15 := by omega
    have hh : (natDist u.1 v.1 : ℝ) ≤ 15 := by exact_mod_cast hnsmall
    rw [natDist_cast hint u.property v.property] at hh
    have hc := cardinality_le_59_of_distance_at_most_fifteen hf htri hint u v huv hh
    omega
  rw [←natDist_cast hint u.property v.property]
  exact_mod_cast hnat

#print axioms cardinality_le_four_shortest
#print axioms cardinality_le_59_of_shortest_at_most_fifteen
#print axioms cardinality_le_59_of_distance_at_most_fifteen
#print axioms sixty_points_distance_at_least_sixteen
end Erdos213SixtyPointBound
