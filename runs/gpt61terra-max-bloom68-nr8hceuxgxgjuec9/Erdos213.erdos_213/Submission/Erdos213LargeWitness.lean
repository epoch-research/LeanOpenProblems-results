import Submission.Spec
import Submission.Erdos213SixtyPointBound
import Submission.Erdos213DiameterBound

/-!
# A necessary condition for large Erdős 213 witnesses

For `n ≥ 60`, adding the lower distance bound does not change the
existence statement. This does not assert that a witness exists.
-/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos213

/-- In a finite nontrilinear integer-distance set, the square of its
cardinality is at most 64 times the cube of any nonzero distance. -/
theorem witness_pair_distance_cubic_bound {n : ℕ} {S : Set ℝ²}
    (hf : S.Finite) (hc : S.ncard = n) (ht : NonTrilinear S)
    (hi : S.Pairwise fun p q => dist p q ∈ Set.range (Int.cast : ℤ → ℝ))
    (p q : S) (hpq : p ≠ q) :
    (n : ℝ)^2 ≤ 64 * (dist p.1 q.1)^3 := by
  classical
  letI : Fintype S := hf.fintype
  let F : Finset (S × S) := Finset.univ.filter (fun x => x.1 ≠ x.2)
  have hF : F.Nonempty := ⟨(p,q), by simp [F, hpq]⟩
  obtain ⟨ab, habF, hmin⟩ := Finset.exists_min_image F
    (fun x => dist x.1.1 x.2.1) hF
  let a : S := ab.1
  let b : S := ab.2
  have hab : a ≠ b := (Finset.mem_filter.mp habF).2
  have hshort (u v : S) (huv : u ≠ v) : dist a.1 b.1 ≤ dist u.1 v.1 :=
    hmin (u,v) (by simp [F, huv])
  let d : ℕ := Erdos213ShortestEdgeBound.natDist a.1 b.1
  have hdist : dist a.1 b.1 = (d : ℝ) :=
    (Erdos213ShortestEdgeBound.natDist_cast hi a.property b.property).symm
  have hn : n^2 ≤ 64*d^3 := by
    simpa [hc] using Erdos213DiameterBound.card_sq_le_shortest_cube
      hf ht hi a b hab d hdist hshort
  have hnr : (n : ℝ)^2 ≤ 64*(d : ℝ)^3 := by exact_mod_cast hn
  have hd_le : (d : ℝ) ≤ dist p.1 q.1 := by rw [←hdist]; exact hshort p q hpq
  calc
    (n : ℝ)^2 ≤ 64*(d : ℝ)^3 := hnr
    _ ≤ 64*(dist p.1 q.1)^3 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd_le 3) (by norm_num)

/-- In any integral-distance nontrilinear set with at least eight points,
every distinct pair is separated by at least three. -/
theorem witness_eight_distances_at_least_three {n : ℕ} (hn : 8 ≤ n) {S : Set ℝ²}
    (hf : S.Finite) (hc : S.ncard = n) (ht : NonTrilinear S)
    (hi : S.Pairwise fun p q => dist p q ∈ Set.range (Int.cast : ℤ → ℝ)) :
    S.Pairwise (fun p q => 3 ≤ dist p q) := by
  intro p hp q hq hpq
  have hcard : 8 ≤ S.ncard := by simpa [hc] using hn
  apply Erdos213SmallEdge.eight_points_distance_at_least_three
    hf ht hi hcard ⟨p, hp⟩ ⟨q, hq⟩
  intro heq
  exact hpq (congrArg Subtype.val heq)

/-- Every distinct pair in a large witness has distance at least sixteen.
The no-four-on-a-circle condition is not needed for this conclusion. -/
theorem witness_distances_at_least_sixteen {n : ℕ} (hn : 60 ≤ n) {S : Set ℝ²}
    (hf : S.Finite) (hc : S.ncard = n) (ht : NonTrilinear S)
    (hi : S.Pairwise fun p q => dist p q ∈ Set.range (Int.cast : ℤ → ℝ)) :
    S.Pairwise (fun p q => 16 ≤ dist p q) := by
  intro p hp q hq hpq
  have hcard : 60 ≤ S.ncard := by simpa [hc] using hn
  apply Erdos213SixtyPointBound.sixty_points_distance_at_least_sixteen
    hf ht hi hcard ⟨p, hp⟩ ⟨q, hq⟩
  intro heq
  exact hpq (congrArg Subtype.val heq)

/-- In particular, a large witness has no distance at most fifteen between
any two distinct points. -/
theorem witness_no_distance_at_most_fifteen {n : ℕ} (hn : 60 ≤ n) {S : Set ℝ²}
    (hf : S.Finite) (hc : S.ncard = n) (ht : NonTrilinear S)
    (hi : S.Pairwise fun p q => dist p q ∈ Set.range (Int.cast : ℤ → ℝ)) :
    S.Pairwise (fun p q => ¬ dist p q ≤ 15) := by
  intro p hp q hq hpq hd
  have h := witness_distances_at_least_sixteen hn hf hc ht hi hp hq hpq
  linarith

/-- For at least sixty points, an Erdős 213 witness can equivalently be
required to have all pairwise distances at least sixteen. -/
theorem erdos213For_iff_exists_witness_with_distances_at_least_sixteen
    {n : ℕ} (hn : 60 ≤ n) :
    Erdos213For n ↔ ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧
      NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ EuclideanGeometry.Cospherical Q) ∧
      (S.Pairwise fun p q => dist p q ∈ Set.range (Int.cast : ℤ → ℝ)) ∧
      (S.Pairwise fun p q => 16 ≤ dist p q) := by
  constructor
  · rintro ⟨S, hf, hc, ht, hcirc, hi⟩
    exact ⟨S, hf, hc, ht, hcirc, hi,
      witness_distances_at_least_sixteen hn hf hc ht hi⟩
  · rintro ⟨S, hf, hc, ht, hcirc, hi, _⟩
    exact ⟨S, hf, hc, ht, hcirc, hi⟩

/-- Every diameter bound for a witness must grow at least as the four-thirds
power of its cardinality. The circle condition is not needed. -/
theorem witness_cardinality_diameter_bound {n : ℕ} (hn : 4 ≤ n) {S : Set ℝ²}
    (hf : S.Finite) (hc : S.ncard = n) (ht : NonTrilinear S)
    (hi : S.Pairwise fun p q => dist p q ∈ Set.range (Int.cast : ℤ → ℝ))
    (D : ℝ) (hD : ∀ u v : S, dist u.1 v.1 ≤ D) :
    (n : ℝ)^4 ≤ 4096 * D^3 := by
  have hc4 : 4 ≤ S.ncard := by omega
  have h := Erdos213DiameterBound.fourth_power_le_diameter_cube hf ht hi D hD hc4
  simpa only [hc] using h

/-- For any fixed noncollinear triangle there is a bound on the sizes of all
integer-distance sets containing that triangle, even without position hypotheses. -/
theorem fixed_triangle_witness_cardinality_bounded (a b c : ℝ²)
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set ℝ²)) :
    ∃ M : ℕ, ∀ S : Set ℝ², a ∈ S → b ∈ S → c ∈ S →
      (S.Pairwise fun p q => dist p q ∈ Set.range (Int.cast : ℤ → ℝ)) →
      S.ncard ≤ M := by
  let U : Set ℝ² := {p | dist p a ∈ Set.range (Int.cast : ℤ → ℝ) ∧
    dist p b ∈ Set.range (Int.cast : ℤ → ℝ) ∧
    dist p c ∈ Set.range (Int.cast : ℤ → ℝ)}
  have hU : U.Finite := Anchor213.integral_neighbors_finite_of_noncollinear a b c hnc
  refine ⟨U.ncard, ?_⟩
  intro S ha hb hc hi
  have hsub : S ⊆ U := by
    intro p hp
    have hdist (q : ℝ²) (hq : q ∈ S) :
        dist p q ∈ Set.range (Int.cast : ℤ → ℝ) := by
      by_cases hpq : p = q
      · subst q
        exact ⟨0, by simp⟩
      · exact hi hp hq hpq
    exact ⟨hdist a ha, hdist b hb, hdist c hc⟩
  exact Set.ncard_le_ncard hsub hU

/-- Any sufficiently large integral-distance set must omit at least one
vertex of a specified noncollinear triangle. -/
theorem large_witness_avoids_fixed_triangle (a b c : ℝ²)
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set ℝ²)) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n → ∀ S : Set ℝ², S.ncard = n →
      (S.Pairwise fun p q => dist p q ∈ Set.range (Int.cast : ℤ → ℝ)) →
      ¬ (a ∈ S ∧ b ∈ S ∧ c ∈ S) := by
  obtain ⟨N, hN⟩ := fixed_triangle_witness_cardinality_bounded a b c hnc
  refine ⟨N+1, ?_⟩
  intro n hn S hcard hi hmem
  obtain ⟨ha, hb, hc⟩ := hmem
  have h := hN S ha hb hc hi
  rw [hcard] at h
  omega

/-- The witnesses cannot be chosen as a nested family with one additional
point at each size. The unrestricted conjecture does not require nesting. -/
theorem no_monotone_witness_family (T : ℕ → Set ℝ²) (hmono : Monotone T)
    (hcard : ∀ n : ℕ, 4 ≤ n → (T n).ncard = n)
    (ht : ∀ n : ℕ, 4 ≤ n → NonTrilinear (T n))
    (hi : ∀ n : ℕ, 4 ≤ n →
      (T n).Pairwise (fun p q => dist p q ∈ Set.range (Int.cast : ℤ → ℝ))) : False := by
  have h4 : (T 4).ncard = 4 := hcard 4 (by omega)
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hEq⟩ := Set.ncard_eq_four.mp h4
  have ha : a ∈ T 4 := by rw [hEq]; simp
  have hb : b ∈ T 4 := by rw [hEq]; simp
  have hc : c ∈ T 4 := by rw [hEq]; simp
  have hnc : ¬ Collinear ℝ ({a, b, c} : Set ℝ²) :=
    (ht 4 (by omega)) ha hb hc hab hbc hac
  have hABC (n : ℕ) : a ∈ T (n+4) ∧ b ∈ T (n+4) ∧ c ∈ T (n+4) := by
    have hsub : T 4 ⊆ T (n+4) := hmono (by omega)
    exact ⟨hsub ha, hsub hb, hsub hc⟩
  have hunbounded : ∀ N : ℕ, ∃ n, N < (T (n+4)).ncard := by
    intro N
    refine ⟨N, ?_⟩
    rw [hcard (N+4) (by omega)]
    omega
  exact Anchor213.no_unbounded_extensions a b c hnc
    (fun n => T (n+4)) hABC (fun n => hi (n+4) (by omega)) hunbounded

#print axioms large_witness_avoids_fixed_triangle
#print axioms fixed_triangle_witness_cardinality_bounded
#print axioms witness_pair_distance_cubic_bound
#print axioms witness_eight_distances_at_least_three
#print axioms no_monotone_witness_family
#print axioms witness_cardinality_diameter_bound
#print axioms Erdos213SixtyPointBound.sixty_points_distance_at_least_sixteen
#print axioms witness_distances_at_least_sixteen
#print axioms witness_no_distance_at_most_fifteen
#print axioms erdos213For_iff_exists_witness_with_distances_at_least_sixteen

end Erdos213
