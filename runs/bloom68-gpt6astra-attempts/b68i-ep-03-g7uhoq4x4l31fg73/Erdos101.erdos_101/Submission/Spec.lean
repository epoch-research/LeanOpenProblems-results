import FormalConjecturesUtil
import Submission.LineCounting
import Submission.Parabola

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

lemma lines_subset_image (k : ℕ) (S : Set ℝ²) :
    linesWithPointsFor k S ⊆
      (fun pq : ℝ² × ℝ² => affineSpan ℝ {pq.1, pq.2}) '' (S ×ˢ S) := by
  rintro L ⟨⟨p, hp, q, hq, hpq, rfl⟩, _⟩
  exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩

lemma lines_finite (k : ℕ) (S : Set ℝ²) (hS : S.Finite) :
    (linesWithPointsFor k S).Finite :=
  ((hS.prod hS).image _).subset (lines_subset_image k S)

lemma lines_ncard_le (k : ℕ) (S : Set ℝ²) (hS : S.Finite) :
    (linesWithPointsFor k S).ncard ≤ S.ncard ^ 2 := by
  calc
    (linesWithPointsFor k S).ncard ≤
        ((fun pq : ℝ² × ℝ² => affineSpan ℝ {pq.1, pq.2}) '' (S ×ˢ S)).ncard :=
      Set.ncard_le_ncard (lines_subset_image k S) ((hS.prod hS).image _)
    _ ≤ (S ×ˢ S).ncard := Set.ncard_image_le (hS.prod hS)
    _ = S.ncard ^ 2 := by rw [Set.ncard_prod, pow_two]

lemma counts_bddAbove (n : ℕ) :
    BddAbove {((linesWithPointsFor 4 S).ncard) | (S : Set ℝ²)
      (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor 5 S)} := by
  refine ⟨n ^ 2, ?_⟩
  rintro m ⟨S, hcard, hS, _, rfl⟩
  simpa [hcard] using lines_ncard_le 4 S hS

lemma counts_nonempty (n : ℕ) :
    {((linesWithPointsFor 4 S).ncard) | (S : Set ℝ²)
      (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor 5 S)}.Nonempty := by
  obtain ⟨S, hc, hf, h5⟩ := exists_admissible n
  exact ⟨_, S, hc, hf, h5, rfl⟩

lemma max_attained (n : ℕ) :
    ∃ S : Set ℝ², S.ncard = n ∧ S.Finite ∧ NonCollinearFor 5 S ∧
      (linesWithPointsFor 4 S).ncard = numLinesWithFourPointMax n := by
  have hfinite : {((linesWithPointsFor 4 S).ncard) | (S : Set ℝ²)
      (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor 5 S)}.Finite := by
    apply (Set.finite_Iic (n ^ 2)).subset
    rintro m ⟨S, hc, hfin, _, rfl⟩
    simpa [hc] using lines_ncard_le 4 S hfin
  obtain ⟨S, hc, hf, h5, heq⟩ := (counts_nonempty n).csSup_mem hfinite
  exact ⟨S, hc, hf, h5, heq⟩

lemma count_le_max (S : Set ℝ²) (hS : S.Finite) (h5 : NonCollinearFor 5 S) :
    (linesWithPointsFor 4 S).ncard ≤ numLinesWithFourPointMax S.ncard := by
  exact le_csSup (counts_bddAbove _) ⟨S, rfl, hS, h5, rfl⟩

lemma max_le_sq (n : ℕ) : numLinesWithFourPointMax n ≤ n ^ 2 := by
  refine csSup_le' ?_
  rintro m ⟨S, hcard, hS, _, rfl⟩
  simpa [hcard] using lines_ncard_le 4 S hS

lemma not_littleO_of_counterexamples
    (c : ℝ) (hc : 0 < c)
    (h : ∀ N : ℕ, ∃ S : Set ℝ², S.Finite ∧ NonCollinearFor 5 S ∧
      N ≤ S.ncard ∧ 0 < S.ncard ∧
      c * (S.ncard : ℝ) ^ 2 ≤ ((linesWithPointsFor 4 S).ncard : ℝ)) :
    ¬ (fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n : ℝ)^2) := by
  intro hlo
  have hb := hlo.def (show 0 < c / 2 by positivity)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hb
  obtain ⟨S, hS, h5, hcard, hpos, hlower⟩ := h N
  have hupper := hN S.ncard hcard
  have hmax : ((linesWithPointsFor 4 S).ncard : ℝ) ≤
      (numLinesWithFourPointMax S.ncard : ℝ) :=
    Nat.cast_le.mpr (count_le_max S hS h5)
  have hnpos : (0 : ℝ) < S.ncard := Nat.cast_pos.mpr hpos
  have hsqpos : (0 : ℝ) < (S.ncard : ℝ) ^ 2 := sq_pos_of_pos hnpos
  simp only [Real.norm_eq_abs, Nat.abs_cast, abs_pow] at hupper
  nlinarith

lemma isLittleO_iff_uniform_bound :
    ((fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n : ℝ)^2)) ↔
    ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ S : Set ℝ²,
      S.Finite → NonCollinearFor 5 S → N ≤ S.ncard →
        ((linesWithPointsFor 4 S).ncard : ℝ) ≤ c * (S.ncard : ℝ)^2 := by
  constructor
  · intro hlo c hc
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hlo.def hc)
    refine ⟨N, fun S hS h5 hcard => ?_⟩
    have hmax : ((linesWithPointsFor 4 S).ncard : ℝ) ≤
        (numLinesWithFourPointMax S.ncard : ℝ) :=
      Nat.cast_le.mpr (count_le_max S hS h5)
    exact hmax.trans (by simpa using hN S.ncard hcard)
  · intro h
    apply Asymptotics.IsLittleO.of_bound
    intro c hc
    obtain ⟨N, hN⟩ := h c hc
    refine Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    let A : Set ℕ := {((linesWithPointsFor 4 S).ncard) | (S : Set ℝ²)
      (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor 5 S)}
    suffices hs : ((sSup A : ℕ) : ℝ) ≤ c * (n : ℝ)^2 by
      simpa [numLinesWithFourPointMax, A] using hs
    by_cases hA : A.Nonempty
    · have hfinite : A.Finite := by
        apply (Set.finite_Iic (n ^ 2)).subset
        rintro m ⟨S, hcard, hS, h5, rfl⟩
        change (linesWithPointsFor 4 S).ncard ≤ n ^ 2
        simpa [hcard] using lines_ncard_le 4 S hS
      obtain ⟨S, hcard, hS, h5, hmaxeq⟩ := hA.csSup_mem hfinite
      rw [← hmaxeq]
      simpa [hcard] using hN S hS h5 (by simpa [hcard] using hn)
    · have he : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hA
      rw [he]
      simp only [csSup_empty, bot_eq_zero, Nat.cast_zero]
      positivity

/-- Failure of the conjectured estimate is equivalent to a single fixed positive
quadratic density occurring in arbitrarily large admissible configurations. -/
lemma not_littleO_iff_counterexamples :
    (¬ (fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop]
      (fun n => (n : ℝ)^2)) ↔
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ S : Set ℝ²,
      S.Finite ∧ NonCollinearFor 5 S ∧ N ≤ S.ncard ∧ 0 < S.ncard ∧
      c * (S.ncard : ℝ)^2 ≤ ((linesWithPointsFor 4 S).ncard : ℝ) := by
  constructor
  · intro h
    rw [isLittleO_iff_uniform_bound] at h
    push Not at h
    obtain ⟨c, hc, h⟩ := h
    refine ⟨c, hc, fun N => ?_⟩
    obtain ⟨S, hf, h5, hN, hs⟩ := h (max N 1)
    exact ⟨S, hf, h5, (le_max_left N 1).trans hN,
      lt_of_lt_of_le (by omega : 0 < max N 1) hN, le_of_lt hs⟩
  · rintro ⟨c, hc, h⟩
    exact not_littleO_of_counterexamples c hc h

/-- Every counted line is genuinely the span of two distinct points. -/
lemma line_witness {k : ℕ} {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor k S) :
    ∃ a b : ℝ², a ≠ b ∧ L = affineSpan ℝ ({a, b} : Set ℝ²) := by
  obtain ⟨⟨a, _, b, _, hab, rfl⟩, _⟩ := hL
  exact ⟨a, b, hab, rfl⟩

lemma lines_pair_bound (k : ℕ) (S : Set ℝ²) (hS : S.Finite) :
    k * (k - 1) * (linesWithPointsFor k S).ncard ≤ S.ncard * (S.ncard - 1) := by
  apply Counting.line_count_bound_of_finite S (linesWithPointsFor k S)
    hS (lines_finite k S hS) k
  · exact fun _ hL => line_witness hL
  · exact fun _ hL => hL.2

lemma four_lines_pair_bound (S : Set ℝ²) (hS : S.Finite) :
    12 * (linesWithPointsFor 4 S).ncard ≤ S.ncard * (S.ncard - 1) := by
  simpa using lines_pair_bound 4 S hS

lemma four_lines_point_bound (S : Set ℝ²) (hS : S.Finite) {p : ℝ²} (hp : p ∈ S) :
    3 * {L ∈ linesWithPointsFor 4 S | p ∈ L}.ncard ≤ S.ncard - 1 := by
  apply Counting.four_point_incidence_bound_of_finite S (linesWithPointsFor 4 S)
    hS (lines_finite 4 S hS)
  · exact fun _ hL => line_witness hL
  · exact fun _ hL => hL.2
  · exact hp

lemma max_pair_bound (n : ℕ) :
    12 * numLinesWithFourPointMax n ≤ n * (n - 1) := by
  suffices h : numLinesWithFourPointMax n ≤ n * (n - 1) / 12 by
    simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (by decide : 0 < 12)).mp h
  apply csSup_le'
  rintro m ⟨S, hc, hS, _, rfl⟩
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 12)).mpr
  simpa [hc, Nat.mul_comm] using four_lines_pair_bound S hS

lemma collinear_coe_line (p q : ℝ²) :
    Collinear ℝ (affineSpan ℝ ({p, q} : Set ℝ²) : Set ℝ²) := by
  change Module.rank ℝ (vectorSpan ℝ _) ≤ 1
  rw [← AffineSubspace.direction_eq_vectorSpan, direction_affineSpan]
  exact collinear_pair ℝ p q

lemma nonCollinearFor_five_inter_le (S : Set ℝ²) (hS : S.Finite)
    (h5 : NonCollinearFor 5 S) (L : AffineSubspace ℝ ℝ²)
    (hL : ∃ a b : ℝ², a ≠ b ∧ L = affineSpan ℝ ({a, b} : Set ℝ²)) :
    ((L : Set ℝ²) ∩ S).ncard ≤ 4 := by
  by_contra h
  have hn : 5 ≤ ((L : Set ℝ²) ∩ S).ncard := by omega
  obtain ⟨A, hA, hc⟩ := Set.exists_subset_card_eq hn
  have hfin : A.Finite := (hS.subset Set.inter_subset_right).subset hA
  apply h5 A (hA.trans Set.inter_subset_right) hfin hc
  obtain ⟨a, b, _, rfl⟩ := hL
  exact (collinear_coe_line a b).subset (hA.trans Set.inter_subset_left)

/-- Adding points without creating a five-point line preserves every existing four-point line. -/
lemma four_lines_mono {S T : Set ℝ²} (hST : S ⊆ T) (hT : T.Finite)
    (h5 : NonCollinearFor 5 T) :
    linesWithPointsFor 4 S ⊆ linesWithPointsFor 4 T := by
  intro L hL
  refine ⟨?_, le_antisymm (nonCollinearFor_five_inter_le T hT h5 L (line_witness hL)) ?_⟩
  · obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, _⟩ := hL
    exact ⟨a, hST ha, b, hST hb, hab, rfl⟩
  · rw [← hL.2]
    exact Set.ncard_le_ncard (Set.inter_subset_inter_right _ hST)
      (hT.subset Set.inter_subset_right)

/--
Given $n$ points in $\mathbb{R}^2$, no five of which are on a line, the number of
lines containing four points is $o(n^2)$.
-/
theorem erdos_101 : (fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n : ℝ)^2) := by
  sorry

-- TODO(firsching): formalize other results from the additional material

end Erdos101

theorem Erdos101.erdos_101.disproof : ¬ (type_of% @Erdos101.erdos_101) := sorry
