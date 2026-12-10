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

lemma linesWithPointsFor_finite (k : ℕ) {S : Set ℝ²} (hS : S.Finite) :
    (linesWithPointsFor k S).Finite := by
  apply ((hS.prod hS).image (fun pq : ℝ² × ℝ² => affineSpan ℝ {pq.1, pq.2})).subset
  rintro L ⟨⟨p, hp, q, hq, hpq, rfl⟩, hL⟩
  exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩

lemma linesWithPointsFor_exact_pair_bound (k : ℕ) {S : Set ℝ²} (hS : S.Finite) :
    (k * k - k) * (linesWithPointsFor k S).ncard ≤ S.ncard * S.ncard - S.ncard := by
  classical
  let ls := (linesWithPointsFor_finite k hS).toFinset
  let pts (L : AffineSubspace ℝ ℝ²) := hS.toFinset.filter (fun p => p ∈ L)
  have hpts (L : AffineSubspace ℝ ℝ²) : (pts L : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [pts, and_comm]
  have hcard (L : AffineSubspace ℝ ℝ²) (hL : L ∈ ls) : (pts L).card = k := by
    have hm : L ∈ linesWithPointsFor k S := by simpa [ls] using hL
    rw [← Set.ncard_coe_finset, hpts]
    exact hm.2
  have hdisj : (ls : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
      (fun L => (pts L).offDiag) := by
    intro L hL M hM hne
    apply Finset.disjoint_left.mpr
    intro pq hpqL hpqM
    rcases Finset.mem_offDiag.mp hpqL with ⟨hpL, hqL, hpq⟩
    rcases Finset.mem_offDiag.mp hpqM with ⟨hpM, hqM, _⟩
    have hLm : L ∈ linesWithPointsFor k S := by simpa [ls] using hL
    have hMm : M ∈ linesWithPointsFor k S := by simpa [ls] using hM
    rcases hLm.1 with ⟨a, ha, b, hb, hab, rfl⟩
    rcases hMm.1 with ⟨c, hc, d, hd, hcd, rfl⟩
    apply hne
    exact (affineSpan_pair_eq_of_mem_of_mem_of_ne
      (Finset.mem_filter.mp hpL).2 (Finset.mem_filter.mp hqL).2 hpq).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne
        (Finset.mem_filter.mp hpM).2 (Finset.mem_filter.mp hqM).2 hpq)
  have hsub : ls.biUnion (fun L => (pts L).offDiag) ⊆ hS.toFinset.offDiag := by
    intro pq hpq
    rcases Finset.mem_biUnion.mp hpq with ⟨L, hL, hpqL⟩
    exact Finset.offDiag_mono (Finset.filter_subset _ _) hpqL
  have hbound := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj] at hbound
  simp_rw [Finset.offDiag_card] at hbound
  have hsum : (∑ L ∈ ls, ((pts L).card * (pts L).card - (pts L).card)) =
      ls.card * (k * k - k) := by
    calc
      _ = ∑ L ∈ ls, (k * k - k) := Finset.sum_congr rfl (fun L hL => by rw [hcard L hL])
      _ = _ := by simp
  rw [hsum] at hbound
  simpa [ls, ← Set.ncard_eq_toFinset_card, Nat.mul_comm] using hbound

lemma linesWithPointsFor_four_exact_bound {S : Set ℝ²} (hS : S.Finite) :
    (linesWithPointsFor 4 S).ncard ≤ (S.ncard * (S.ncard - 1)) / 12 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 12)).2
  simpa [Nat.mul_sub_left_distrib, Nat.mul_comm] using linesWithPointsFor_exact_pair_bound 4 hS

lemma numLinesWithFourPointMax_exact_bound (n : ℕ) :
    numLinesWithFourPointMax n ≤ (n * (n - 1)) / 12 := by
  apply csSup_le'
  rintro _ ⟨S, hSn, hSf, hS5, rfl⟩
  simpa [hSn] using linesWithPointsFor_four_exact_bound hSf

/--
Given $n$ points in $\mathbb{R}^2$, no five of which are on a line, the number of
lines containing four points is $o(n^2)$.
-/
theorem erdos_101 : (fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n : ℝ)^2) := by
  sorry

-- TODO(firsching): formalize other results from the additional material

end Erdos101

theorem Erdos101.erdos_101.disproof : ¬ (type_of% @Erdos101.erdos_101) := sorry
