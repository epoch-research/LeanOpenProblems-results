import FormalConjecturesUtil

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

lemma linesWithPointsFor_subset_image (k : ℕ) (S : Set ℝ²) :
    linesWithPointsFor k S ⊆
      (fun pq : ℝ² × ℝ² => affineSpan ℝ {pq.1, pq.2}) '' (S ×ˢ S) := by
  rintro L ⟨⟨p, hp, q, hq, hpq, rfl⟩, hL⟩
  exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩

lemma linesWithPointsFor_finite (k : ℕ) {S : Set ℝ²} (hS : S.Finite) :
    (linesWithPointsFor k S).Finite :=
  ((hS.prod hS).image _).subset (linesWithPointsFor_subset_image k S)

lemma linesWithPointsFor_ncard_le (k : ℕ) {S : Set ℝ²} (hS : S.Finite) :
    (linesWithPointsFor k S).ncard ≤ S.ncard ^ 2 := by
  calc
    (linesWithPointsFor k S).ncard ≤
        ((fun pq : ℝ² × ℝ² => affineSpan ℝ {pq.1, pq.2}) '' (S ×ˢ S)).ncard :=
      Set.ncard_le_ncard (linesWithPointsFor_subset_image k S) ((hS.prod hS).image _)
    _ ≤ (S ×ˢ S).ncard := Set.ncard_image_le (hS.prod hS)
    _ = S.ncard ^ 2 := by rw [Set.ncard_prod, pow_two]

lemma numLinesWithFourPointMax_le (n : ℕ) : numLinesWithFourPointMax n ≤ n ^ 2 := by
  apply csSup_le'
  rintro _ ⟨S, hSn, hSf, hS5, rfl⟩
  simpa [hSn] using linesWithPointsFor_ncard_le 4 hSf

lemma linesWithPointsFor_le_numLinesWithFourPointMax {S : Set ℝ²} (hS : S.Finite)
    (hS5 : NonCollinearFor 5 S) :
    (linesWithPointsFor 4 S).ncard ≤ numLinesWithFourPointMax S.ncard := by
  apply le_csSup
  · refine ⟨S.ncard ^ 2, ?_⟩
    rintro _ ⟨T, hTn, hTf, hT5, rfl⟩
    simpa [hTn] using linesWithPointsFor_ncard_le 4 hTf
  · exact ⟨S, rfl, hS, hS5, rfl⟩


/--
Given $n$ points in $\mathbb{R}^2$, no five of which are on a line, the number of
lines containing four points is $o(n^2)$.
-/
theorem erdos_101 : (fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n : ℝ)^2) := by
  sorry

-- TODO(firsching): formalize other results from the additional material

end Erdos101

theorem Erdos101.erdos_101.disproof : ¬ (type_of% @Erdos101.erdos_101) := sorry
