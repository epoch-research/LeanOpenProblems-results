import FormalConjecturesUtil

/-!
# Basic Distance Geometry and Quadruple Bounds in `ℝ²`

This file establishes foundational results on distance multiplicities, the low/high
multiplicity dichotomy, two-circle intersections in `ℝ²`, and upper bounds on
opposite-sides-equal quadruples `Q_opp`.
-/

open scoped Finset EuclideanGeometry

namespace Erdos89

/-- Ordered pairs of distinct points in `P` at distance `d`. -/
noncomputable def orderedPairsAtDist (P : Finset ℝ²) (d : ℝ) : Finset (ℝ² × ℝ²) :=
  P.offDiag.filter fun pair => dist pair.1 pair.2 = d

/-- The number of ordered pairs at distance `d`. -/
noncomputable def orderedDistMult (P : Finset ℝ²) (d : ℝ) : ℕ :=
  #(orderedPairsAtDist P d)

theorem orderedDistMult_eq_two_mul_distanceMultiplicity (P : Finset ℝ²) (d : ℝ) :
    orderedDistMult P d = 2 * distanceMultiplicity P d := by
  unfold orderedDistMult orderedPairsAtDist distanceMultiplicity
  have h := even_card_offDiag_filter_dist_eq P d
  obtain ⟨k, hk⟩ := even_iff_two_dvd.mp h
  omega

/-- The sum of `orderedDistMult P d` over all `d ∈ distanceSet P` equals `#P * (#P - 1)`. -/
theorem sum_orderedDistMult (P : Finset ℝ²) :
    ∑ d ∈ distanceSet P, orderedDistMult P d = #P * (#P - 1) := by
  unfold orderedDistMult orderedPairsAtDist distanceSet
  rw [← Finset.card_eq_sum_card_image (fun pair : ℝ² × ℝ² => dist pair.1 pair.2) P.offDiag,
    Finset.offDiag_card, ← Nat.mul_sub_one]

/-- Cauchy-Schwarz lower bound on `distinctDistances P` from `∑ (orderedDistMult P d)^2`. -/
theorem sq_card_offDiag_le_distinctDistances_mul_sum_sq (P : Finset ℝ²) :
    (#P * (#P - 1)) ^ 2 ≤ distinctDistances P * ∑ d ∈ distanceSet P, (orderedDistMult P d) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (distanceSet P) (fun _ => (1 : ℝ))
    (fun d => (orderedDistMult P d : ℝ))
  simp only [ one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at hcs
  have hsum : (∑ x ∈ distanceSet P, (orderedDistMult P x : ℝ)) = (#P * (#P - 1) : ℕ) := by
    exact_mod_cast sum_orderedDistMult P
  rw [hsum] at hcs
  exact_mod_cast hcs

/-- If a subset `S ⊆ distanceSet P` has every multiplicity bounded by `M` and total ordered pair
count at least `L`, then `L ≤ distinctDistances P * M`. -/
theorem le_distinctDistances_mul_of_subset_le (P : Finset ℝ²) (S : Finset ℝ)
    (hS : S ⊆ distanceSet P) (M L : ℕ)
    (hM : ∀ d ∈ S, orderedDistMult P d ≤ M)
    (hL : L ≤ ∑ d ∈ S, orderedDistMult P d) :
    L ≤ distinctDistances P * M := by
  calc
    L ≤ ∑ d ∈ S, orderedDistMult P d := hL
    _ ≤ ∑ _d ∈ S, M := Finset.sum_le_sum hM
    _ = #S * M := by simp
    _ ≤ #(distanceSet P) * M := Nat.mul_le_mul_right M (Finset.card_le_card hS)
    _ = distinctDistances P * M := rfl

/-- Two circles in `ℝ²` with distinct centers `c₁ ≠ c₂` intersect any finite point set `P`
in at most `2` points. -/
theorem card_filter_dist_eq_dist_eq_le_two (P : Finset ℝ²) {c₁ c₂ : ℝ²} (hc : c₁ ≠ c₂)
    (r₁ r₂ : ℝ) :
    #(P.filter fun p => dist p c₁ = r₁ ∧ dist p c₂ = r₂) ≤ 2 := by
  classical
  set S := P.filter fun p => dist p c₁ = r₁ ∧ dist p c₂ = r₂
  by_contra! hgt
  obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, hp12, hp13, hp23⟩ :
      ∃ p₁ ∈ S, ∃ p₂ ∈ S, ∃ p₃ ∈ S, p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := by
    obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq hgt
    rw [Finset.card_eq_three] at hAcard
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := hAcard
    refine ⟨x, hAS (by simp), y, hAS (by simp), z, hAS (by simp), hxy, hxz, hyz⟩
  have h1 : dist p₁ c₁ = r₁ ∧ dist p₁ c₂ = r₂ := (Finset.mem_filter.mp hp₁).2
  have h2 : dist p₂ c₁ = r₁ ∧ dist p₂ c₂ = r₂ := (Finset.mem_filter.mp hp₂).2
  have h3 : dist p₃ c₁ = r₁ ∧ dist p₃ c₂ = r₂ := (Finset.mem_filter.mp hp₃).2
  have hd : Module.finrank ℝ ℝ² = 2 := Fact.out
  have heq := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hd hc hp12
    h1.1 h2.1 h3.1 h1.2 h2.2 h3.2
  rcases heq with rfl | rfl
  · exact hp13 rfl
  · exact hp23 rfl

/-- Given distinct centers `c₁ ≠ c₂` in `ℝ²` and radii `r₁, r₂`, the number of points in `P`
at distance `r₁` from `c₁` and `r₂` from `c₂` (written `dist c₁ p = r₁ ∧ dist c₂ p = r₂`)
is at most `2`. -/
theorem card_filter_dist_center_le_two (P : Finset ℝ²) {c₁ c₂ : ℝ²} (hc : c₁ ≠ c₂)
    (r₁ r₂ : ℝ) :
    #(P.filter fun p => dist c₁ p = r₁ ∧ dist c₂ p = r₂) ≤ 2 := by
  have h : (P.filter fun p => dist c₁ p = r₁ ∧ dist c₂ p = r₂) =
      (P.filter fun p => dist p c₁ = r₁ ∧ dist p c₂ = r₂) := by
    ext p
    simp [dist_comm]
  rw [h]
  exact card_filter_dist_eq_dist_eq_le_two P hc r₁ r₂

/-- For any fixed triple `(p₁, p₂, p₃)` with `p₁ ≠ p₂`, the number of points `p₄ ∈ P`
such that `dist p₃ p₄ = dist p₁ p₂` and `dist p₂ p₄ = dist p₁ p₃` is at most `2` when `p₂ ≠ p₃`,
and at most `#P` when `p₂ = p₃`. -/
theorem card_fourth_point_le (P : Finset ℝ²) (p₁ p₂ p₃ : ℝ²) :
    #(P.filter fun p₄ => dist p₃ p₄ = dist p₁ p₂ ∧ dist p₂ p₄ = dist p₁ p₃) ≤
      if p₃ = p₂ then #P else 2 := by
  split_ifs with h
  · exact Finset.card_filter_le P _
  · exact card_filter_dist_center_le_two P h (dist p₁ p₂) (dist p₁ p₃)

/-- For any fixed ordered pair `(p₁, p₃)` in `P`, the number of pairs `(p₂, p₄) ∈ P × P`
with `p₂ ≠ p₁`, `dist p₃ p₄ = dist p₁ p₂`, and `dist p₂ p₄ = dist p₁ p₃` is at most `3 * #P`. -/
theorem card_opp_quads_given_first_third_le (P : Finset ℝ²) (p₁ p₃ : ℝ²) :
    #(((P.erase p₁) ×ˢ P).filter fun q : ℝ² × ℝ² =>
        dist p₃ q.2 = dist p₁ q.1 ∧ dist q.1 q.2 = dist p₁ p₃) ≤ 3 * #P := by
  classical
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_product]
  have hinner : ∀ p₂ ∈ P.erase p₁,
      (∑ p₄ ∈ P, if dist p₃ p₄ = dist p₁ p₂ ∧ dist p₂ p₄ = dist p₁ p₃ then 1 else 0) =
        #(P.filter fun p₄ => dist p₃ p₄ = dist p₁ p₂ ∧ dist p₂ p₄ = dist p₁ p₃) := by
    intro p₂ _
    rw [Finset.card_filter]
  rw [Finset.sum_congr rfl hinner]
  calc
    ∑ p₂ ∈ P.erase p₁, #(P.filter fun p₄ => dist p₃ p₄ = dist p₁ p₂ ∧ dist p₂ p₄ = dist p₁ p₃)
      ≤ ∑ p₂ ∈ P.erase p₁, (if p₃ = p₂ then #P else 2) := by
        exact Finset.sum_le_sum fun p₂ _ => card_fourth_point_le P p₁ p₂ p₃
    _ ≤ ∑ p₂ ∈ P, (if p₃ = p₂ then #P else 0) + ∑ _p₂ ∈ P, 2 := by
        calc
          ∑ p₂ ∈ P.erase p₁, (if p₃ = p₂ then #P else 2)
            ≤ ∑ p₂ ∈ P, (if p₃ = p₂ then #P else 2) :=
              Finset.sum_le_sum_of_subset (Finset.erase_subset p₁ P)
          _ ≤ ∑ p₂ ∈ P, ((if p₃ = p₂ then #P else 0) + 2) := by
              refine Finset.sum_le_sum fun p₂ _ => ?_
              split_ifs <;> omega
          _ = ∑ p₂ ∈ P, (if p₃ = p₂ then #P else 0) + ∑ _p₂ ∈ P, 2 := Finset.sum_add_distrib
    _ ≤ #P + 2 * #P := by
        have h1 : ∑ p₂ ∈ P, (if p₃ = p₂ then #P else 0) ≤ #P := by
          by_cases hp3 : p₃ ∈ P
          · simp [hp3]
          · have : ∀ x ∈ P, p₃ ≠ x := fun x hx h => hp3 (h ▸ hx)
            rw [Finset.sum_eq_zero]
            · exact Nat.zero_le _
            · intro x hx
              simp [this x hx]
        have h2 : (∑ _p₂ ∈ P, 2) = 2 * #P := by
          simp [mul_comm]
        omega
    _ = 3 * #P := by omega

/-- The set of opposite-sides-equal quadruples `((p₁, p₃), (p₂, p₄))` where `(p₁, p₃)` is at
distance `d`, `p₂ ∈ P.erase p₁`, `p₄ ∈ P`, `dist p₃ p₄ = dist p₁ p₂`, and `dist p₂ p₄ = d`. -/
noncomputable def Q_opp_dist (P : Finset ℝ²) (d : ℝ) : Finset ((ℝ² × ℝ²) × (ℝ² × ℝ²)) :=
  (orderedPairsAtDist P d).biUnion fun p13 =>
    (((P.erase p13.1) ×ˢ P).filter fun p24 =>
      dist p13.2 p24.2 = dist p13.1 p24.1 ∧ dist p24.1 p24.2 = dist p13.1 p13.2).map
      ⟨fun p24 => (p13, p24), fun _ _ h => (Prod.ext_iff.mp h).2⟩

/-- For every distance `d`, `#(Q_opp_dist P d) ≤ 3 * #P * orderedDistMult P d`. -/
theorem card_Q_opp_dist_le (P : Finset ℝ²) (d : ℝ) :
    #(Q_opp_dist P d) ≤ 3 * #P * orderedDistMult P d := by
  unfold Q_opp_dist orderedDistMult
  calc
    #_ ≤ ∑ p13 ∈ orderedPairsAtDist P d,
        #((((P.erase p13.1) ×ˢ P).filter fun p24 =>
          dist p13.2 p24.2 = dist p13.1 p24.1 ∧ dist p24.1 p24.2 = dist p13.1 p13.2).map
          ⟨fun p24 => (p13, p24), fun _ _ h => (Prod.ext_iff.mp h).2⟩) :=
      Finset.card_biUnion_le
    _ = ∑ p13 ∈ orderedPairsAtDist P d,
        #(((P.erase p13.1) ×ˢ P).filter fun p24 =>
          dist p13.2 p24.2 = dist p13.1 p24.1 ∧ dist p24.1 p24.2 = dist p13.1 p13.2) := by
      simp
    _ ≤ ∑ _p13 ∈ orderedPairsAtDist P d, (3 * #P) :=
      Finset.sum_le_sum fun p13 _ => card_opp_quads_given_first_third_le P p13.1 p13.2
    _ = 3 * #P * #(orderedPairsAtDist P d) := by
      simp [mul_comm]

/-- The full set of opposite-sides-equal quadruples `((p₁, p₃), (p₂, p₄))` with `p₁ ≠ p₃`,
`p₂ ≠ p₁`, `dist p₃ p₄ = dist p₁ p₂`, and `dist p₂ p₄ = dist p₁ p₃`. -/
noncomputable def Q_opp (P : Finset ℝ²) : Finset ((ℝ² × ℝ²) × (ℝ² × ℝ²)) :=
  (distanceSet P).biUnion (Q_opp_dist P)

/-- Total opposite-sides-equal quadruples `#(Q_opp P) ≤ 3 * #P ^ 3`. -/
theorem card_Q_opp_le (P : Finset ℝ²) :
    #(Q_opp P) ≤ 3 * #P * (#P * (#P - 1)) := by
  unfold Q_opp
  calc
    #_ ≤ ∑ d ∈ distanceSet P, #(Q_opp_dist P d) := Finset.card_biUnion_le
    _ ≤ ∑ d ∈ distanceSet P, (3 * #P * orderedDistMult P d) :=
      Finset.sum_le_sum fun d _ => card_Q_opp_dist_le P d
    _ = 3 * #P * ∑ d ∈ distanceSet P, orderedDistMult P d := by
      rw [← Finset.mul_sum]
    _ = 3 * #P * (#P * (#P - 1)) := by
      rw [sum_orderedDistMult]

end Erdos89
