import Submission.Incidence

/-!
# Non-Collision Quadruple Decomposition & Internal-Displacement Product Bounds
-/

open scoped EuclideanGeometry
open Finset

namespace Erdos89

/-- For any non-translation proper rotation `gp` (`gp.proper = true`, `gp.c ≠ 1`),
`#(overlapSet P gp) * (#(overlapSet P gp) - 1) ≤
  2 * #(overlapSet P gp) * #(dispDistSet P gp) * distinctDistances (overlapSet P gp)`. -/
theorem offDiag_card_overlapSet_le_of_proper (P : Finset ℝ²) {gp : RigidMotion}
    (hprop : gp.proper = true) (hc : gp.c ≠ 1) :
    #(overlapSet P gp) * (#(overlapSet P gp) - 1) ≤
      2 * #(overlapSet P gp) * #(dispDistSet P gp) * distinctDistances (overlapSet P gp) := by
  let S := overlapSet P gp
  calc
    #S * (#S - 1)
      = ∑ r ∈ distanceSet S, orderedDistMult S r := (sum_orderedDistMult S).symm
    _ ≤ ∑ _r ∈ distanceSet S, (2 * #S * #(dispDistSet P gp)) :=
        Finset.sum_le_sum (fun r _ => orderedDistMult_overlapSet_le P hprop hc r)
    _ = 2 * #S * #(dispDistSet P gp) * distinctDistances S := by
        unfold distinctDistances
        simp only [Finset.sum_const, smul_eq_mul]
        ring

/-- For any non-translation proper rotation `gp` (`gp.proper = true`, `gp.c ≠ 1`),
`#(overlapSet P gp) - 1 ≤ 2 * #(dispDistSet P gp) * distinctDistances (overlapSet P gp)`. -/
theorem card_overlapSet_sub_one_le_of_proper (P : Finset ℝ²) {gp : RigidMotion}
    (hprop : gp.proper = true) (hc : gp.c ≠ 1) :
    #(overlapSet P gp) - 1 ≤
      2 * #(dispDistSet P gp) * distinctDistances (overlapSet P gp) := by
  let S := overlapSet P gp
  rcases Nat.eq_zero_or_pos #S with h0 | hpos
  · simp [S, h0]
  · have hmul := offDiag_card_overlapSet_le_of_proper P hprop hc
    have hmul' : #S * (#S - 1) ≤ #S * (2 * #(dispDistSet P gp) * distinctDistances S) := by
      calc #S * (#S - 1)
        ≤ 2 * #S * #(dispDistSet P gp) * distinctDistances S := hmul
        _ = #S * (2 * #(dispDistSet P gp) * distinctDistances S) := by ring
    exact Nat.le_of_mul_le_mul_left hmul' hpos

/-- For any improper rigid motion `gm` (`gm.proper = false`),
`#(overlapSet P gm) * (#(overlapSet P gm) - 1) ≤
  4 * #(overlapSet P gm) * #(dispDistSet P gm) * distinctDistances (overlapSet P gm)`. -/
theorem offDiag_card_overlapSet_le_of_improper (P : Finset ℝ²) {gm : RigidMotion}
    (himp : gm.proper = false) :
    #(overlapSet P gm) * (#(overlapSet P gm) - 1) ≤
      4 * #(overlapSet P gm) * #(dispDistSet P gm) * distinctDistances (overlapSet P gm) := by
  let S := overlapSet P gm
  calc
    #S * (#S - 1)
      = ∑ r ∈ distanceSet S, orderedDistMult S r := (sum_orderedDistMult S).symm
    _ ≤ ∑ _r ∈ distanceSet S, (4 * #S * #(dispDistSet P gm)) :=
        Finset.sum_le_sum (fun r _ => orderedDistMult_overlapSet_le_of_improper P himp r)
    _ = 4 * #S * #(dispDistSet P gm) * distinctDistances S := by
        unfold distinctDistances
        simp only [Finset.sum_const, smul_eq_mul]
        ring

/-- For any improper rigid motion `gm` (`gm.proper = false`),
`#(overlapSet P gm) - 1 ≤ 4 * #(dispDistSet P gm) * distinctDistances (overlapSet P gm)`. -/
theorem card_overlapSet_sub_one_le_of_improper (P : Finset ℝ²) {gm : RigidMotion}
    (himp : gm.proper = false) :
    #(overlapSet P gm) - 1 ≤
      4 * #(dispDistSet P gm) * distinctDistances (overlapSet P gm) := by
  let S := overlapSet P gm
  rcases Nat.eq_zero_or_pos #S with h0 | hpos
  · simp [S, h0]
  · have hmul := offDiag_card_overlapSet_le_of_improper P himp
    have hmul' : #S * (#S - 1) ≤ #S * (4 * #(dispDistSet P gm) * distinctDistances S) := by
      calc #S * (#S - 1)
        ≤ 4 * #S * #(dispDistSet P gm) * distinctDistances S := hmul
        _ = #S * (4 * #(dispDistSet P gm) * distinctDistances S) := by ring
    exact Nat.le_of_mul_le_mul_left hmul' hpos

/-- The set of non-collision quadruples `((p₁, p₂), (p₃, p₄))` at internal distance `r`:
both `(p₁, p₂)` and `(p₃, p₄)` belong to `orderedPairsAtDist P r`, `p₁ ≠ p₃`, `p₂ ≠ p₄`,
and `dist p₁ p₃ ≠ dist p₂ p₄`. -/
noncomputable def Q_non_coll_dist (P : Finset ℝ²) (r : ℝ) :
    Finset ((ℝ² × ℝ²) × (ℝ² × ℝ²)) :=
  ((orderedPairsAtDist P r) ×ˢ (orderedPairsAtDist P r)).filter fun q =>
    q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2 ∧ dist q.1.1 q.2.1 ≠ dist q.1.2 q.2.2

/-- Every quadruple `q ∈ Q_non_coll_dist P r` has `motionOfSegments true` with `c ≠ 1`
(it can never be a pure translation because `dist p₁ p₃ ≠ dist p₂ p₄`). -/
theorem motionOfSegments_c_ne_one_of_mem_Q_non_coll_dist {P : Finset ℝ²} {r : ℝ}
    {q : (ℝ² × ℝ²) × (ℝ² × ℝ²)} (hq : q ∈ Q_non_coll_dist P r) :
    (motionOfSegments true q.1.1 q.1.2 q.2.1 q.2.2).c ≠ 1 := by
  rcases q with ⟨⟨p₁, p₂⟩, ⟨p₃, p₄⟩⟩
  simp only [Q_non_coll_dist, orderedPairsAtDist, Finset.mem_filter, Finset.mem_product,
    Finset.mem_offDiag] at hq
  rcases hq with ⟨⟨⟨⟨_, _, hp12⟩, hr12⟩, ⟨⟨_, _, _⟩, hr34⟩⟩, _, _, hdne⟩
  let gp := motionOfSegments true p₁ p₂ p₃ p₄
  have hprop : gp.proper = true := motionOfSegments_proper true p₁ p₂ p₃ p₄
  have h1 : gp.apply p₁ = p₃ :=
    motionOfSegments_apply_left true hp12 (hr12.trans hr34.symm)
  have h2 : gp.apply p₂ = p₄ :=
    motionOfSegments_apply_right true hp12 (hr12.trans hr34.symm)
  intro hc
  have hsq := dist_sq_dispVec_of_proper hprop p₁ p₂
  rw [hc, sub_self, mul_zero, zero_mul, sq_eq_zero_iff, dist_eq_zero] at hsq
  have hd : dist p₁ (gp.apply p₁) = dist p₂ (gp.apply p₂) := by
    have hdv : ∀ x, dist x (gp.apply x) = dist (0 : ℝ²) (dispVec gp x) := by
      intro x
      have : dist x (gp.apply x) ^ 2 = dist (0 : ℝ²) (dispVec gp x) ^ 2 := by
        rw [dist_sq_eq, dist_sq_eq]
        simp only [dispVec_apply, PiLp.zero_apply]
        ring
      nlinarith [dist_nonneg (x := x) (y := gp.apply x),
        dist_nonneg (x := (0 : ℝ²)) (y := dispVec gp x)]
    rw [hdv p₁, hdv p₂, hsq]
  rw [h1, h2] at hd
  exact hdne hd

/-- For every distance `r`, the number of pairs `(p₃, p₄) ∈ orderedPairsAtDist P r` with `p₃ = p₁`
is at most `#P`. -/
theorem card_orderedPairsAtDist_fst_eq_le (P : Finset ℝ²) (r : ℝ) (p₁ : ℝ²) :
    #((orderedPairsAtDist P r).filter fun q => q.1 = p₁) ≤ #P := by
  classical
  have hinj : #((orderedPairsAtDist P r).filter fun q => q.1 = p₁) =
      #(((orderedPairsAtDist P r).filter fun q => q.1 = p₁).image Prod.snd) := by
    symm
    apply Finset.card_image_of_injOn
    intro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb heq
    simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
    exact Prod.ext (ha.2.trans hb.2.symm) heq
  have hsub : (((orderedPairsAtDist P r).filter fun q => q.1 = p₁).image Prod.snd) ⊆ P := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨⟨a₁, a₂⟩, ha, rfl⟩
    simp only [orderedPairsAtDist, Finset.mem_filter, Finset.mem_offDiag] at ha
    exact ha.1.1.2.1
  rw [hinj]
  exact Finset.card_le_card hsub

/-- For every distance `r`, the number of pairs `(p₃, p₄) ∈ orderedPairsAtDist P r` with `p₄ = p₂`
is at most `#P`. -/
theorem card_orderedPairsAtDist_snd_eq_le (P : Finset ℝ²) (r : ℝ) (p₂ : ℝ²) :
    #((orderedPairsAtDist P r).filter fun q => q.2 = p₂) ≤ #P := by
  classical
  have hinj : #((orderedPairsAtDist P r).filter fun q => q.2 = p₂) =
      #(((orderedPairsAtDist P r).filter fun q => q.2 = p₂).image Prod.fst) := by
    symm
    apply Finset.card_image_of_injOn
    intro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb heq
    simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
    exact Prod.ext heq (ha.2.trans hb.2.symm)
  have hsub : (((orderedPairsAtDist P r).filter fun q => q.2 = p₂).image Prod.fst) ⊆ P := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨⟨a₁, a₂⟩, ha, rfl⟩
    simp only [orderedPairsAtDist, Finset.mem_filter, Finset.mem_offDiag] at ha
    exact ha.1.1.1
  rw [hinj]
  exact Finset.card_le_card hsub

/-- Per-distance quadruple decomposition: for every `r : ℝ`,
`(orderedDistMult P r) ^ 2 ≤ 5 * #P * orderedDistMult P r + #(Q_non_coll_dist P r)`. -/
theorem sq_orderedDistMult_le_five_mul_add_Q_non_coll_dist (P : Finset ℝ²) (r : ℝ) :
    (orderedDistMult P r) ^ 2 ≤
      5 * #P * orderedDistMult P r + #(Q_non_coll_dist P r) := by
  classical
  let Pairs := orderedPairsAtDist P r
  let AllQ := Pairs ×ˢ Pairs
  let Deg1 := AllQ.filter fun q => q.1.1 = q.2.1
  let Deg2 := AllQ.filter fun q => q.1.2 = q.2.2
  let Opp := AllQ.filter fun q => q.1.1 ≠ q.2.1 ∧ dist q.1.1 q.2.1 = dist q.1.2 q.2.2
  have hcov : AllQ ⊆ Deg1 ∪ Deg2 ∪ Opp ∪ Q_non_coll_dist P r := by
    intro q hq
    simp only [Deg1, Deg2, Opp, Q_non_coll_dist, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : q.1.1 = q.2.1
    · left; left; left; exact ⟨hq, h1⟩
    · by_cases h2 : q.1.2 = q.2.2
      · left; left; right; exact ⟨hq, h2⟩
      · by_cases hd : dist q.1.1 q.2.1 = dist q.1.2 q.2.2
        · left; right; exact ⟨hq, h1, hd⟩
        · right; exact ⟨hq, h1, h2, hd⟩
  have hDeg1 : #Deg1 ≤ #P * orderedDistMult P r := by
    have hbij : Deg1 = Pairs.biUnion (fun p12 =>
        (Pairs.filter fun p34 => p34.1 = p12.1).map
          ⟨fun p34 => (p12, p34), fun _ _ h => (Prod.ext_iff.mp h).2⟩) := by
      ext ⟨p12, p34⟩
      simp only [Deg1, AllQ, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_map]
      constructor
      · rintro ⟨⟨h1, h2⟩, heq⟩
        exact ⟨p12, h1, p34, ⟨h2, heq.symm⟩, rfl⟩
      · rintro ⟨p12', h1, p34', ⟨h2, heq⟩, hpair⟩
        injection hpair with hp12 hp34
        subst hp12 hp34
        exact ⟨⟨h1, h2⟩, heq.symm⟩
    rw [hbij]
    calc
      #_ ≤ ∑ p12 ∈ Pairs, #((Pairs.filter fun p34 => p34.1 = p12.1).map
            ⟨fun p34 => (p12, p34), fun _ _ h => (Prod.ext_iff.mp h).2⟩) :=
        Finset.card_biUnion_le
      _ = ∑ p12 ∈ Pairs, #(Pairs.filter fun p34 => p34.1 = p12.1) := by simp
      _ ≤ ∑ _p12 ∈ Pairs, #P :=
        Finset.sum_le_sum (fun p12 _ => card_orderedPairsAtDist_fst_eq_le P r p12.1)
      _ = #P * orderedDistMult P r := by
        unfold orderedDistMult Pairs
        simp [mul_comm]
  have hDeg2 : #Deg2 ≤ #P * orderedDistMult P r := by
    have hbij : Deg2 = Pairs.biUnion (fun p12 =>
        (Pairs.filter fun p34 => p34.2 = p12.2).map
          ⟨fun p34 => (p12, p34), fun _ _ h => (Prod.ext_iff.mp h).2⟩) := by
      ext ⟨p12, p34⟩
      simp only [Deg2, AllQ, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_map]
      constructor
      · rintro ⟨⟨h1, h2⟩, heq⟩
        exact ⟨p12, h1, p34, ⟨h2, heq.symm⟩, rfl⟩
      · rintro ⟨p12', h1, p34', ⟨h2, heq⟩, hpair⟩
        injection hpair with hp12 hp34
        subst hp12 hp34
        exact ⟨⟨h1, h2⟩, heq.symm⟩
    rw [hbij]
    calc
      #_ ≤ ∑ p12 ∈ Pairs, #((Pairs.filter fun p34 => p34.2 = p12.2).map
            ⟨fun p34 => (p12, p34), fun _ _ h => (Prod.ext_iff.mp h).2⟩) :=
        Finset.card_biUnion_le
      _ = ∑ p12 ∈ Pairs, #(Pairs.filter fun p34 => p34.2 = p12.2) := by simp
      _ ≤ ∑ _p12 ∈ Pairs, #P :=
        Finset.sum_le_sum (fun p12 _ => card_orderedPairsAtDist_snd_eq_le P r p12.2)
      _ = #P * orderedDistMult P r := by
        unfold orderedDistMult Pairs
        simp [mul_comm]
  have hOpp : #Opp ≤ 3 * #P * orderedDistMult P r := by
    have hsub : Opp ⊆ Q_opp_dist P r := by
      intro ⟨⟨p₁, p₂⟩, ⟨p₃, p₄⟩⟩ hq
      simp only [Opp, AllQ, Pairs, orderedPairsAtDist, Finset.mem_filter, Finset.mem_product,
        Finset.mem_offDiag] at hq
      rcases hq with ⟨⟨⟨⟨hp₁P, hp₂P, hp12⟩, hr12⟩, ⟨⟨hp₃P, hp₄P, _⟩, hr34⟩⟩, hp13, hd⟩
      unfold Q_opp_dist orderedPairsAtDist
      rw [Finset.mem_biUnion]
      refine ⟨(p₁, p₂), Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hp₁P, hp₂P, hp12⟩, hr12⟩, ?_⟩
      rw [Finset.mem_map]
      refine ⟨(p₃, p₄), ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨Ne.symm hp13, hp₃P⟩, hp₄P⟩, ?_, ?_⟩
      · exact hd.symm
      · exact hr34.trans hr12.symm
    exact (Finset.card_le_card hsub).trans (card_Q_opp_dist_le P r)
  have hAll : #AllQ = (orderedDistMult P r) ^ 2 := by
    unfold AllQ Pairs orderedDistMult
    rw [Finset.card_product, sq]
  have hu1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  have hu2 := Finset.card_union_le (Deg1 ∪ Deg2) Opp
  have hu3 := Finset.card_union_le Deg1 Deg2
  have h5 : #P * orderedDistMult P r + #P * orderedDistMult P r + 3 * #P * orderedDistMult P r =
      5 * #P * orderedDistMult P r := by ring
  omega

/-- Global Δ(P)-free quadruple decomposition: dividing by `orderedDistMult P r` at each
`r ∈ distanceSet P` and summing over `r ∈ distanceSet P` gives
`#P * (#P - 1) ≤ 5 * #P * distinctDistances P + ∑ r ∈ distanceSet P, #(Q_non_coll_dist P r) / orderedDistMult P r`. -/
theorem card_offDiag_le_five_mul_distinctDistances_add_sum_Q_non_coll (P : Finset ℝ²) :
    (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) ≤
      5 * (#P : ℝ) * (distinctDistances P : ℝ) +
        ∑ r ∈ distanceSet P, (#(Q_non_coll_dist P r) : ℝ) / (orderedDistMult P r : ℝ) := by
  have hterm : ∀ r ∈ distanceSet P,
      (orderedDistMult P r : ℝ) ≤
        5 * (#P : ℝ) + (#(Q_non_coll_dist P r) : ℝ) / (orderedDistMult P r : ℝ) := by
    intro r hr
    have hpos : (0 : ℝ) < orderedDistMult P r := by
      unfold distanceSet at hr
      rcases Finset.mem_image.mp hr with ⟨pq, hpq, rfl⟩
      have hmem : pq ∈ orderedPairsAtDist P (dist pq.1 pq.2) :=
        Finset.mem_filter.mpr ⟨hpq, rfl⟩
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨pq, hmem⟩)
    have hsq := sq_orderedDistMult_le_five_mul_add_Q_non_coll_dist P r
    have hsqR : ((orderedDistMult P r : ℝ)) ^ 2 ≤
        5 * (#P : ℝ) * (orderedDistMult P r : ℝ) + (#(Q_non_coll_dist P r) : ℝ) := by
      exact_mod_cast hsq
    have hdiv : (orderedDistMult P r : ℝ) - 5 * (#P : ℝ) ≤
        (#(Q_non_coll_dist P r) : ℝ) / (orderedDistMult P r : ℝ) := by
      rw [le_div_iff₀ hpos]
      linarith [sq (orderedDistMult P r : ℝ)]
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib] at hsum
  have h1 : (∑ r ∈ distanceSet P, (orderedDistMult P r : ℝ)) =
      (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) := by
    rw [← Nat.cast_sum, sum_orderedDistMult]
    push_cast
    rfl
  have h2 : (∑ _r ∈ distanceSet P, (5 * (#P : ℝ))) =
      5 * (#P : ℝ) * (distinctDistances P : ℝ) := by
    unfold distinctDistances
    simp [mul_comm]
  linarith

/-- The set of high-multiplicity distances
`Δ_high(P) = {r ∈ Δ(P) : #P * (#P - 1) ≤ 2 * distinctDistances P * orderedDistMult P r}`. -/
noncomputable def highMultDistSet (P : Finset ℝ²) : Finset ℝ :=
  (distanceSet P).filter fun r =>
    #P * (#P - 1) ≤ 2 * distinctDistances P * orderedDistMult P r

theorem highMultDistSet_subset_distanceSet (P : Finset ℝ²) :
    highMultDistSet P ⊆ distanceSet P :=
  Finset.filter_subset _ _

theorem card_highMultDistSet_le (P : Finset ℝ²) :
    #(highMultDistSet P) ≤ distinctDistances P :=
  Finset.card_filter_le _ _

/-- For every `r ∈ highMultDistSet P`,
`(#P : ℝ) * (#P - 1) ≤ 2 * distinctDistances P * orderedDistMult P r`. -/
theorem mul_le_two_mul_distinctDistances_mul_orderedDistMult {P : Finset ℝ²} {r : ℝ}
    (hr : r ∈ highMultDistSet P) :
    (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) ≤
      2 * (distinctDistances P : ℝ) * (orderedDistMult P r : ℝ) := by
  have h := (Finset.mem_filter.mp hr).2
  exact_mod_cast h

/-- At least half of all ordered pairs of distinct points in `P` have distance in `highMultDistSet P`:
`#P * (#P - 1) ≤ 2 * ∑ r ∈ highMultDistSet P, orderedDistMult P r`. -/
theorem card_offDiag_le_two_mul_sum_highMultDistSet (P : Finset ℝ²) :
    #P * (#P - 1) ≤ 2 * ∑ r ∈ highMultDistSet P, orderedDistMult P r := by
  classical
  let p : ℝ → Prop := fun r => #P * (#P - 1) ≤ 2 * distinctDistances P * orderedDistMult P r
  have hsplit := Finset.sum_filter_add_sum_filter_not (distanceSet P) p (orderedDistMult P)
  rw [sum_orderedDistMult P] at hsplit
  have hlow : ∀ r ∈ (distanceSet P).filter (fun r => ¬ p r),
      2 * distinctDistances P * orderedDistMult P r ≤ #P * (#P - 1) := by
    intro r hr
    have hnot : ¬ (#P * (#P - 1) ≤ 2 * distinctDistances P * orderedDistMult P r) :=
      (Finset.mem_filter.mp hr).2
    omega
  have hsum_low := Finset.sum_le_sum hlow
  rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hsum_low
  have hcard_low : #((distanceSet P).filter (fun r => ¬ p r)) ≤ distinctDistances P :=
    Finset.card_filter_le _ _
  have hle_low : 2 * distinctDistances P *
      (∑ r ∈ (distanceSet P).filter (fun r => ¬ p r), orderedDistMult P r) ≤
      distinctDistances P * (#P * (#P - 1)) :=
    hsum_low.trans (Nat.mul_le_mul_right _ hcard_low)
  by_cases hD : distinctDistances P = 0
  · have h0 : distanceSet P = ∅ := Finset.card_eq_zero.mp hD
    have hsum0 := sum_orderedDistMult P
    rw [h0, Finset.sum_empty] at hsum0
    omega
  · have hDpos : 0 < distinctDistances P := Nat.pos_of_ne_zero hD
    change #P * (#P - 1) ≤ 2 * ∑ r ∈ (distanceSet P).filter p, orderedDistMult P r
    nlinarith

/-- High-multiplicity quadruple decomposition:
`#P * (#P - 1) ≤ 10 * #P * distinctDistances P + 2 * ∑ r ∈ highMultDistSet P, #(Q_non_coll_dist P r) / orderedDistMult P r`. -/
theorem card_offDiag_le_ten_mul_distinctDistances_add_two_mul_sum_highMult (P : Finset ℝ²) :
    (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) ≤
      10 * (#P : ℝ) * (distinctDistances P : ℝ) +
        2 * ∑ r ∈ highMultDistSet P, (#(Q_non_coll_dist P r) : ℝ) / (orderedDistMult P r : ℝ) := by
  have hterm : ∀ r ∈ highMultDistSet P,
      (orderedDistMult P r : ℝ) ≤
        5 * (#P : ℝ) + (#(Q_non_coll_dist P r) : ℝ) / (orderedDistMult P r : ℝ) := by
    intro r hr
    have hr_dist : r ∈ distanceSet P := highMultDistSet_subset_distanceSet P hr
    have hpos : (0 : ℝ) < orderedDistMult P r := by
      unfold distanceSet at hr_dist
      rcases Finset.mem_image.mp hr_dist with ⟨pq, hpq, rfl⟩
      have hmem : pq ∈ orderedPairsAtDist P (dist pq.1 pq.2) :=
        Finset.mem_filter.mpr ⟨hpq, rfl⟩
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨pq, hmem⟩)
    have hsq := sq_orderedDistMult_le_five_mul_add_Q_non_coll_dist P r
    have hsqR : ((orderedDistMult P r : ℝ)) ^ 2 ≤
        5 * (#P : ℝ) * (orderedDistMult P r : ℝ) + (#(Q_non_coll_dist P r) : ℝ) := by
      exact_mod_cast hsq
    have hdiv : (orderedDistMult P r : ℝ) - 5 * (#P : ℝ) ≤
        (#(Q_non_coll_dist P r) : ℝ) / (orderedDistMult P r : ℝ) := by
      rw [le_div_iff₀ hpos]
      linarith [sq (orderedDistMult P r : ℝ)]
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib] at hsum
  have h1 : (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) ≤
      2 * ∑ r ∈ highMultDistSet P, (orderedDistMult P r : ℝ) := by
    exact_mod_cast card_offDiag_le_two_mul_sum_highMultDistSet P
  have h2 : (∑ _r ∈ highMultDistSet P, (5 * (#P : ℝ))) ≤
      5 * (#P : ℝ) * (distinctDistances P : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm (#(highMultDistSet P) : ℝ)]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_highMultDistSet_le P)) (by positivity)
  linarith

/-- Pointwise Collision-Fiber Degree Bound: for any finite set `G` of rigid motions all sharing
the same orientation flag `b`, and any `p₁, p₃ : ℝ²`,
`∑ g ∈ G.filter (fun g => g.apply p₁ = p₃), (#(dispFiber P g (dist p₁ p₃)) - 1) ≤ 3 * #P`. -/
theorem sum_dispFiber_sub_one_given_first_third_le (P : Finset ℝ²) (G : Finset RigidMotion)
    (b : Bool) (hG : ∀ g ∈ G, g.proper = b) (p₁ p₃ : ℝ²) :
    ∑ g ∈ G.filter (fun g => g.apply p₁ = p₃),
      (#(dispFiber P g (dist p₁ p₃)) - 1) ≤ 3 * #P := by
  classical
  let d₁ := dist p₁ p₃
  let G13 := G.filter (fun g => g.apply p₁ = p₃)
  let F := fun g => ((dispFiber P g d₁).erase p₁).image (fun p₂ => (p₂, g.apply p₂))
  let Target := ((P.erase p₁) ×ˢ P).filter fun q : ℝ² × ℝ² =>
    dist p₃ q.2 = dist p₁ q.1 ∧ dist q.1 q.2 = dist p₁ p₃
  have hsub : G13.biUnion F ⊆ Target := by
    intro q hq
    rcases Finset.mem_biUnion.mp hq with ⟨g, hg, hqF⟩
    rcases Finset.mem_image.mp hqF with ⟨p₂, hp₂, rfl⟩
    simp only [G13, dispFiber, overlapSet, Finset.mem_erase, Finset.mem_filter] at hg hp₂
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_erase]
    refine ⟨⟨⟨hp₂.1, hp₂.2.1.1⟩, hp₂.2.1.2.1⟩, ?_, hp₂.2.2⟩
    rw [← hg.2]
    exact g.dist_apply p₁ p₂
  have hdisj : (G13 : Set RigidMotion).PairwiseDisjoint F := by
    intro g₁ hg₁ g₂ hg₂ hne
    change Disjoint (F g₁) (F g₂)
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    rcases Finset.mem_image.mp hq₁ with ⟨p₂, hp₂, rfl⟩
    rcases Finset.mem_image.mp hq₂ with ⟨p₂', _, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨hp2_eq, hgp₂⟩
    subst hp2_eq
    simp only [G13, Finset.mem_coe, Finset.mem_filter] at hg₁ hg₂
    have hp12 : p₁ ≠ p₂' := (Finset.mem_erase.mp hp₂).1.symm
    exact hne (RigidMotion.eq_of_apply_eq ((hG g₁ hg₁.1).trans (hG g₂ hg₂.1).symm)
      hp12 (hg₁.2.trans hg₂.2.symm) hgp₂.symm)
  have hcard : ∀ g ∈ G13, #(dispFiber P g d₁) - 1 ≤ #(F g) := by
    intro g _
    have hinj : #(F g) = #((dispFiber P g d₁).erase p₁) := by
      apply Finset.card_image_of_injective
      intro a₁ a₂ h
      exact (Prod.ext_iff.mp h).1
    rw [hinj]
    by_cases hp₁ : p₁ ∈ dispFiber P g d₁
    · rw [Finset.card_erase_of_mem hp₁]
    · rw [Finset.erase_eq_of_notMem hp₁]
      omega
  calc
    ∑ g ∈ G13, (#(dispFiber P g d₁) - 1)
      ≤ ∑ g ∈ G13, #(F g) := Finset.sum_le_sum hcard
    _ = #(G13.biUnion F) := (Finset.card_biUnion hdisj).symm
    _ ≤ #Target := Finset.card_le_card hsub
    _ ≤ 3 * #P := card_opp_quads_given_first_third_le P p₁ p₃

/-- For any finite set `G` of rigid motions all sharing orientation `b`, and any `p₁, p₃ : ℝ²`,
at most `3 * #P` motions `g ∈ G` satisfy `g.apply p₁ = p₃` and `#(dispFiber P g (dist p₁ p₃)) ≥ 2`. -/
theorem card_filter_dispFiber_ge_two_given_first_third_le (P : Finset ℝ²) (G : Finset RigidMotion)
    (b : Bool) (hG : ∀ g ∈ G, g.proper = b) (p₁ p₃ : ℝ²) :
    #(G.filter fun g => g.apply p₁ = p₃ ∧ 2 ≤ #(dispFiber P g (dist p₁ p₃))) ≤ 3 * #P := by
  classical
  let G13 := G.filter (fun g => g.apply p₁ = p₃)
  let G2 := G.filter (fun g => g.apply p₁ = p₃ ∧ 2 ≤ #(dispFiber P g (dist p₁ p₃)))
  have hsub : G2 ⊆ G13 := fun g hg =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hg).1, (Finset.mem_filter.mp hg).2.1⟩
  calc
    #G2 = ∑ _g ∈ G2, 1 := by simp
    _ ≤ ∑ g ∈ G2, (#(dispFiber P g (dist p₁ p₃)) - 1) := by
        apply Finset.sum_le_sum
        intro g hg
        have h2 := (Finset.mem_filter.mp hg).2.2
        omega
    _ ≤ ∑ g ∈ G13, (#(dispFiber P g (dist p₁ p₃)) - 1) :=
        Finset.sum_le_sum_of_subset hsub
    _ ≤ 3 * #P := sum_dispFiber_sub_one_given_first_third_le P G b hG p₁ p₃

/-- For any non-translation proper rotation `gp` (`gp.proper = true`, `gp.c ≠ 1`), any improper
motion `gm` (`gm.proper = false`), any center `p₀ : ℝ²`, and any distance `r : ℝ`, at most 2
points in `overlapSet P gp` satisfy both `gp.apply p = gm.apply p` and `dist p₀ p = r`. -/
theorem card_agreement_inter_internalDist_le_two (P : Finset ℝ²) {gp gm : RigidMotion}
    (hprop : gp.proper = true) (hc : gp.c ≠ 1) (himp : gm.proper = false) (p₀ : ℝ²) (r : ℝ) :
    #((overlapSet P gp).filter fun p => gp.apply p = gm.apply p ∧ dist p₀ p = r) ≤ 2 := by
  classical
  set S := (overlapSet P gp).filter fun p => gp.apply p = gm.apply p ∧ dist p₀ p = r
  by_contra! hgt
  obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, hp12, hp13, hp23⟩ :
      ∃ p₁ ∈ S, ∃ p₂ ∈ S, ∃ p₃ ∈ S, p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := by
    obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq hgt
    rw [Finset.card_eq_three] at hAcard
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := hAcard
    refine ⟨x, hAS (by simp), y, hAS (by simp), z, hAS (by simp), hxy, hxz, hyz⟩
  simp only [S, Finset.mem_filter] at hp₁ hp₂ hp₃
  let u₁ : ℝ² := dispVec gp p₁ - dispVec gp p₀
  let u₂ : ℝ² := dispVec gp p₂ - dispVec gp p₀
  let u₃ : ℝ² := dispVec gp p₃ - dispVec gp p₀
  have hnorm : ∀ p : ℝ², dist p₀ p = r →
      (dispVec gp p 0 - dispVec gp p₀ 0) ^ 2 + (dispVec gp p 1 - dispVec gp p₀ 1) ^ 2 =
        2 * (1 - gp.c) * r ^ 2 := by
    intro p hpr
    have hsq := dist_sq_dispVec_of_proper hprop p₀ p
    rw [hpr, dist_comm, dist_sq_eq] at hsq
    exact hsq
  have hu1 : u₁ 0 ^ 2 + u₁ 1 ^ 2 = 2 * (1 - gp.c) * r ^ 2 := hnorm p₁ hp₁.2.2
  have hu2 : u₂ 0 ^ 2 + u₂ 1 ^ 2 = 2 * (1 - gp.c) * r ^ 2 := hnorm p₂ hp₂.2.2
  have hu3 : u₃ 0 ^ 2 + u₃ 1 ^ 2 = 2 * (1 - gp.c) * r ^ 2 := hnorm p₃ hp₃.2.2
  have hdv1 : dispVec gp p₁ = dispVec gm p₁ := by ext i; simp [dispVec, hp₁.2.1]
  have hdv2 : dispVec gp p₂ = dispVec gm p₂ := by ext i; simp [dispVec, hp₂.2.1]
  have hdv3 : dispVec gp p₃ = dispVec gm p₃ := by ext i; simp [dispVec, hp₃.2.1]
  have hcol : (u₂ 0 - u₁ 0) * (u₃ 1 - u₁ 1) - (u₂ 1 - u₁ 1) * (u₃ 0 - u₁ 0) = 0 := by
    have hc_gm := dispVec_collinear_of_improper himp p₁ p₂ p₃
    change ((dispVec gp p₂ 0 - dispVec gp p₀ 0) - (dispVec gp p₁ 0 - dispVec gp p₀ 0)) *
        ((dispVec gp p₃ 1 - dispVec gp p₀ 1) - (dispVec gp p₁ 1 - dispVec gp p₀ 1)) -
      ((dispVec gp p₂ 1 - dispVec gp p₀ 1) - (dispVec gp p₁ 1 - dispVec gp p₀ 1)) *
        ((dispVec gp p₃ 0 - dispVec gp p₀ 0) - (dispVec gp p₁ 0 - dispVec gp p₀ 0)) = 0
    rw [hdv1, hdv2, hdv3]
    linarith
  rcases eq_of_norm_sq_eq_of_collinear (hu2.trans hu1.symm) (hu3.trans hu2.symm) hcol with
    heq12 | heq13 | heq23
  · exact hp12 (dispVec_injective_of_proper hprop hc (sub_left_inj.mp heq12))
  · exact hp13 (dispVec_injective_of_proper hprop hc (sub_left_inj.mp heq13))
  · exact hp23 (dispVec_injective_of_proper hprop hc (sub_left_inj.mp heq23))

/-- Every quadruple `q = ((p₁, p₂), (p₃, p₄)) ∈ Q_non_coll_dist P r` automatically has `p₂ ≠ p₃`
and `p₁ ≠ p₄` (so all 4 points are pairwise distinct). -/
theorem ne_cross_of_mem_Q_non_coll_dist {P : Finset ℝ²} {r : ℝ}
    {q : (ℝ² × ℝ²) × (ℝ² × ℝ²)} (hq : q ∈ Q_non_coll_dist P r) :
    q.1.2 ≠ q.2.1 ∧ q.1.1 ≠ q.2.2 := by
  rcases q with ⟨⟨p₁, p₂⟩, ⟨p₃, p₄⟩⟩
  simp only [Q_non_coll_dist, orderedPairsAtDist, Finset.mem_filter, Finset.mem_product,
    Finset.mem_offDiag] at hq
  rcases hq with ⟨⟨⟨_, hr12⟩, ⟨_, hr34⟩⟩, _, _, hdne⟩
  dsimp only
  refine ⟨?_, ?_⟩
  · intro h23
    subst h23
    exact hdne (hr12.trans hr34.symm)
  · intro h14
    subst h14
    have h1 : dist p₁ p₃ = r := by rw [dist_comm]; exact hr34
    have h2 : dist p₂ p₁ = r := by rw [dist_comm]; exact hr12
    exact hdne (h1.trans h2.symm)

/-- General fourth-point bound for any target displacement distance `d : ℝ`: for any `p₁, p₂, p₃`,
the number of `p₄ ∈ P` with `dist p₃ p₄ = dist p₁ p₂` and `dist p₂ p₄ = d` is at most
`if p₃ = p₂ then #P else 2`. -/
theorem card_fourth_point_dist_le (P : Finset ℝ²) (p₁ p₂ p₃ : ℝ²) (d : ℝ) :
    #(P.filter fun p₄ => dist p₃ p₄ = dist p₁ p₂ ∧ dist p₂ p₄ = d) ≤
      if p₃ = p₂ then #P else 2 := by
  split_ifs with h
  · exact Finset.card_filter_le P _
  · exact card_filter_dist_center_le_two P h (dist p₁ p₂) d

/-- For any `p₁, p₃ : ℝ²` and any distance `d : ℝ`, the number of pairs `(p₂, p₄) ∈ (P.erase p₁) ×ˢ P`
with `dist p₃ p₄ = dist p₁ p₂` and `dist p₂ p₄ = d` is at most `3 * #P`. -/
theorem card_quads_given_first_third_dist_le (P : Finset ℝ²) (p₁ p₃ : ℝ²) (d : ℝ) :
    #(((P.erase p₁) ×ˢ P).filter fun q : ℝ² × ℝ² =>
        dist p₃ q.2 = dist p₁ q.1 ∧ dist q.1 q.2 = d) ≤ 3 * #P := by
  classical
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  have hinner : ∀ p₂ ∈ P.erase p₁,
      (∑ p₄ ∈ P, if dist p₃ p₄ = dist p₁ p₂ ∧ dist p₂ p₄ = d then 1 else 0) =
        #(P.filter fun p₄ => dist p₃ p₄ = dist p₁ p₂ ∧ dist p₂ p₄ = d) := by
    intro p₂ _
    rw [Finset.card_filter]
  rw [Finset.sum_congr rfl hinner]
  calc
    ∑ p₂ ∈ P.erase p₁, #(P.filter fun p₄ => dist p₃ p₄ = dist p₁ p₂ ∧ dist p₂ p₄ = d)
      ≤ ∑ p₂ ∈ P.erase p₁, (if p₃ = p₂ then #P else 2) :=
        Finset.sum_le_sum fun p₂ _ => card_fourth_point_dist_le P p₁ p₂ p₃ d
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
            · intro x hx; simp [this x hx]
        have h2 : (∑ _p₂ ∈ P, 2) = 2 * #P := by simp [mul_comm]
        omega
    _ = 3 * #P := by omega

/-- Pointwise Cross-Fiber Degree Bound: for any finite set `G` of rigid motions all sharing
orientation flag `b`, any `p₁, p₃ : ℝ²`, and any distance `d ≠ dist p₁ p₃`,
`∑ g ∈ G.filter (fun g => g.apply p₁ = p₃), #(dispFiber P g d) ≤ 3 * #P` (without `- 1`!). -/
theorem sum_dispFiber_given_first_third_le_of_ne (P : Finset ℝ²) (G : Finset RigidMotion)
    (b : Bool) (hG : ∀ g ∈ G, g.proper = b) (p₁ p₃ : ℝ²) {d : ℝ} (hd : d ≠ dist p₁ p₃) :
    ∑ g ∈ G.filter (fun g => g.apply p₁ = p₃), #(dispFiber P g d) ≤ 3 * #P := by
  classical
  let G13 := G.filter (fun g => g.apply p₁ = p₃)
  let F := fun g => (dispFiber P g d).image (fun p₂ => (p₂, g.apply p₂))
  let Target := ((P.erase p₁) ×ˢ P).filter fun q : ℝ² × ℝ² =>
    dist p₃ q.2 = dist p₁ q.1 ∧ dist q.1 q.2 = d
  have hp1_not_mem : ∀ g ∈ G13, p₁ ∉ dispFiber P g d := by
    intro g hg hp1
    simp only [G13, dispFiber, Finset.mem_filter] at hg hp1
    rw [hg.2] at hp1
    exact hd hp1.2.symm
  have hsub : G13.biUnion F ⊆ Target := by
    intro q hq
    rcases Finset.mem_biUnion.mp hq with ⟨g, hg, hqF⟩
    rcases Finset.mem_image.mp hqF with ⟨p₂, hp₂, rfl⟩
    have hp2_ne : p₂ ≠ p₁ := fun h => hp1_not_mem g hg (h ▸ hp₂)
    simp only [G13, dispFiber, overlapSet, Finset.mem_filter] at hg hp₂
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_erase]
    refine ⟨⟨⟨hp2_ne, hp₂.1.1⟩, hp₂.1.2.1⟩, ?_, hp₂.2⟩
    rw [← hg.2]
    exact g.dist_apply p₁ p₂
  have hdisj : (G13 : Set RigidMotion).PairwiseDisjoint F := by
    intro g₁ hg₁ g₂ hg₂ hne
    change Disjoint (F g₁) (F g₂)
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    rcases Finset.mem_image.mp hq₁ with ⟨p₂, hp₂, rfl⟩
    rcases Finset.mem_image.mp hq₂ with ⟨p₂', _, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨hp2_eq, hgp₂⟩
    subst hp2_eq
    have hp12 : p₁ ≠ p₂' := fun h => hp1_not_mem g₁ hg₁ (h ▸ hp₂)
    simp only [G13, Finset.mem_coe, Finset.mem_filter] at hg₁ hg₂
    exact hne (RigidMotion.eq_of_apply_eq ((hG g₁ hg₁.1).trans (hG g₂ hg₂.1).symm)
      hp12 (hg₁.2.trans hg₂.2.symm) hgp₂.symm)
  have hcard : ∀ g ∈ G13, #(dispFiber P g d) = #(F g) := by
    intro g _
    symm
    apply Finset.card_image_of_injective
    intro a₁ a₂ h
    exact (Prod.ext_iff.mp h).1
  calc
    ∑ g ∈ G13, #(dispFiber P g d)
      = ∑ g ∈ G13, #(F g) := Finset.sum_congr rfl hcard
    _ = #(G13.biUnion F) := (Finset.card_biUnion hdisj).symm
    _ ≤ #Target := Finset.card_le_card hsub
    _ ≤ 3 * #P := card_quads_given_first_third_dist_le P p₁ p₃ d

/-- For any rigid motion `g` and distance `d`, `#(dispFiber P g d)` equals the number of ordered
pairs `(p₁, p₃) ∈ orderedPairsAtDist P d` such that `g.apply p₁ = p₃`. -/
theorem card_dispFiber_eq_card_filter_orderedPairsAtDist (P : Finset ℝ²) (g : RigidMotion) (d : ℝ) :
    #(dispFiber P g d) =
      #((orderedPairsAtDist P d).filter fun pair => g.apply pair.1 = pair.2) := by
  classical
  have heq : (orderedPairsAtDist P d).filter (fun pair => g.apply pair.1 = pair.2) =
      (dispFiber P g d).image (fun p₁ => (p₁, g.apply p₁)) := by
    ext ⟨p₁, p₃⟩
    simp only [orderedPairsAtDist, dispFiber, overlapSet, Finset.mem_filter,
      Finset.mem_offDiag, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hp₁, hp₃, hne⟩, hd⟩, rfl⟩
      exact ⟨p₁, ⟨⟨hp₁, hp₃, Ne.symm hne⟩, hd⟩, rfl, rfl⟩
    · rintro ⟨p₁', ⟨⟨hp₁', hgp₁', hne⟩, hd⟩, rfl, rfl⟩
      exact ⟨⟨⟨hp₁', hgp₁', Ne.symm hne⟩, hd⟩, rfl⟩
  rw [heq, Finset.card_image_of_injective]
  intro a₁ a₂ h
  exact (Prod.ext_iff.mp h).1

/-- Global Cross-Fiber Product Bound (left version): for any finite set `G` of rigid motions all
sharing orientation flag `b` and any `d₁ ≠ d₂`,
`∑ g ∈ G, #(dispFiber P g d₁) * #(dispFiber P g d₂) ≤ 3 * #P * orderedDistMult P d₁`. -/
theorem sum_mul_dispFiber_le_left (P : Finset ℝ²) (G : Finset RigidMotion) (b : Bool)
    (hG : ∀ g ∈ G, g.proper = b) {d₁ d₂ : ℝ} (hne : d₁ ≠ d₂) :
    ∑ g ∈ G, #(dispFiber P g d₁) * #(dispFiber P g d₂) ≤
      3 * #P * orderedDistMult P d₁ := by
  classical
  have h1 : ∀ g ∈ G, #(dispFiber P g d₁) * #(dispFiber P g d₂) =
      ∑ pair ∈ orderedPairsAtDist P d₁,
        if g.apply pair.1 = pair.2 then #(dispFiber P g d₂) else 0 := by
    intro g _
    rw [card_dispFiber_eq_card_filter_orderedPairsAtDist P g d₁,
      Finset.card_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun pair _ => ?_
    split_ifs <;> simp
  calc
    ∑ g ∈ G, #(dispFiber P g d₁) * #(dispFiber P g d₂)
      = ∑ g ∈ G, ∑ pair ∈ orderedPairsAtDist P d₁,
          if g.apply pair.1 = pair.2 then #(dispFiber P g d₂) else 0 :=
        Finset.sum_congr rfl h1
    _ = ∑ pair ∈ orderedPairsAtDist P d₁,
          ∑ g ∈ G, (if g.apply pair.1 = pair.2 then #(dispFiber P g d₂) else 0) :=
        Finset.sum_comm
    _ = ∑ pair ∈ orderedPairsAtDist P d₁,
          ∑ g ∈ G.filter (fun g => g.apply pair.1 = pair.2), #(dispFiber P g d₂) := by
        refine Finset.sum_congr rfl fun pair _ => ?_
        rw [Finset.sum_filter]
    _ ≤ ∑ _pair ∈ orderedPairsAtDist P d₁, (3 * #P) := by
        refine Finset.sum_le_sum fun pair hpair => ?_
        simp only [orderedPairsAtDist, Finset.mem_filter] at hpair
        have hd : d₂ ≠ dist pair.1 pair.2 := by
          rw [hpair.2]
          exact hne.symm
        exact sum_dispFiber_given_first_third_le_of_ne P G b hG pair.1 pair.2 hd
    _ = 3 * #P * orderedDistMult P d₁ := by
        simp [orderedDistMult, mul_comm]

/-- Global Cross-Fiber Product Bound: for any finite set `G` of rigid motions all sharing
orientation flag `b` and any `d₁ ≠ d₂`,
`∑ g ∈ G, #(dispFiber P g d₁) * #(dispFiber P g d₂) ≤ 3 * #P * min (orderedDistMult P d₁) (orderedDistMult P d₂)`. -/
theorem sum_mul_dispFiber_le (P : Finset ℝ²) (G : Finset RigidMotion) (b : Bool)
    (hG : ∀ g ∈ G, g.proper = b) {d₁ d₂ : ℝ} (hne : d₁ ≠ d₂) :
    ∑ g ∈ G, #(dispFiber P g d₁) * #(dispFiber P g d₂) ≤
      3 * #P * min (orderedDistMult P d₁) (orderedDistMult P d₂) := by
  rcases min_cases (orderedDistMult P d₁) (orderedDistMult P d₂) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin]
    exact sum_mul_dispFiber_le_left P G b hG hne
  · rw [hmin]
    have hcomm : (∑ g ∈ G, #(dispFiber P g d₁) * #(dispFiber P g d₂)) =
        ∑ g ∈ G, #(dispFiber P g d₂) * #(dispFiber P g d₁) :=
      Finset.sum_congr rfl fun g _ => mul_comm _ _
    rw [hcomm]
    exact sum_mul_dispFiber_le_left P G b hG hne.symm

/-- The canonical rigid motion of orientation `b` associated to a quadruple `q = ((p₁, p₂), (p₃, p₄))`. -/
noncomputable def quadMotion (b : Bool) (q : (ℝ² × ℝ²) × (ℝ² × ℝ²)) : RigidMotion :=
  motionOfSegments b q.1.1 q.1.2 q.2.1 q.2.2

/-- Every quadruple `q ∈ Q_non_coll_dist P r` has `1 ≤ #(overlapSet P (quadMotion b q))`. -/
theorem one_le_card_overlapSet_quadMotion {P : Finset ℝ²} {r : ℝ} (b : Bool)
    {q : (ℝ² × ℝ²) × (ℝ² × ℝ²)} (hq : q ∈ Q_non_coll_dist P r) :
    1 ≤ #(overlapSet P (quadMotion b q)) := by
  rcases q with ⟨⟨p₁, p₂⟩, ⟨p₃, p₄⟩⟩
  simp only [Q_non_coll_dist, orderedPairsAtDist, Finset.mem_filter, Finset.mem_product,
    Finset.mem_offDiag] at hq
  rcases hq with ⟨⟨⟨⟨hp₁, hp₂, hp12⟩, hr12⟩, ⟨⟨hp₃, _, _⟩, hr34⟩⟩, hp13, _, _⟩
  have hmem : p₁ ∈ overlapSet P (quadMotion b ((p₁, p₂), (p₃, p₄))) := by
    unfold overlapSet quadMotion
    rw [Finset.mem_filter]
    have hap : (motionOfSegments b p₁ p₂ p₃ p₄).apply p₁ = p₃ :=
      motionOfSegments_apply_left b hp12 (hr12.trans hr34.symm)
    dsimp only
    rw [hap]
    exact ⟨hp₁, hp₃, Ne.symm hp13⟩
  exact Finset.card_pos.mpr ⟨p₁, hmem⟩

/-- Every quadruple `q = ((p₁, p₂), (p₃, p₄)) ∈ Q_non_coll_dist P r` has both `p₁` and `p₂` in
`overlapSet P (quadMotion b q)`, so `q.1 ∈ orderedPairsAtDist (overlapSet P (quadMotion b q)) r`. -/
theorem fst_mem_orderedPairsAtDist_overlapSet_of_mem_Q_non_coll_dist {P : Finset ℝ²} {r : ℝ}
    (b : Bool) {q : (ℝ² × ℝ²) × (ℝ² × ℝ²)} (hq : q ∈ Q_non_coll_dist P r) :
    q.1 ∈ orderedPairsAtDist (overlapSet P (quadMotion b q)) r := by
  rcases q with ⟨⟨p₁, p₂⟩, ⟨p₃, p₄⟩⟩
  simp only [Q_non_coll_dist, orderedPairsAtDist, Finset.mem_filter, Finset.mem_product,
    Finset.mem_offDiag] at hq
  rcases hq with ⟨⟨⟨⟨hp₁, hp₂, hp12⟩, hr12⟩, ⟨⟨hp₃, hp₄, _⟩, hr34⟩⟩, hp13, hp24, _⟩
  have hap1 : (quadMotion b ((p₁, p₂), (p₃, p₄))).apply p₁ = p₃ :=
    motionOfSegments_apply_left b hp12 (hr12.trans hr34.symm)
  have hap2 : (quadMotion b ((p₁, p₂), (p₃, p₄))).apply p₂ = p₄ :=
    motionOfSegments_apply_right b hp12 (hr12.trans hr34.symm)
  simp only [orderedPairsAtDist, overlapSet, Finset.mem_filter, Finset.mem_offDiag]
  refine ⟨⟨⟨hp₁, ?_, ?_⟩, ⟨hp₂, ?_, ?_⟩, hp12⟩, hr12⟩
  · rw [hap1]; exact hp₃
  · rw [hap1]; exact Ne.symm hp13
  · rw [hap2]; exact hp₄
  · rw [hap2]; exact Ne.symm hp24

open Classical in
/-- For any rigid motion `g`, the number of quadruples `q ∈ Q_non_coll_dist P r` with
`quadMotion b q = g` is at most `orderedDistMult (overlapSet P g) r`. -/
theorem card_filter_quadMotion_eq_le_orderedDistMult_overlapSet (P : Finset ℝ²) (r : ℝ)
    (b : Bool) (g : RigidMotion) :
    #((Q_non_coll_dist P r).filter (fun q => quadMotion b q = g)) ≤
      orderedDistMult (overlapSet P g) r := by
  classical
  let Q_g := (Q_non_coll_dist P r).filter (fun q => quadMotion b q = g)
  have hinj : #Q_g = #(Q_g.image Prod.fst) := by
    symm
    apply Finset.card_image_of_injOn
    intro ⟨⟨p₁, p₂⟩, ⟨p₃, p₄⟩⟩ hq₁ ⟨⟨p₁', p₂'⟩, ⟨p₃', p₄'⟩⟩ hq₂ heq
    dsimp only at heq
    injection heq with hp1_eq hp2_eq
    subst hp1_eq hp2_eq
    simp only [Q_g, Q_non_coll_dist, orderedPairsAtDist, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_product, Finset.mem_offDiag] at hq₁ hq₂
    rcases hq₁ with ⟨⟨⟨⟨⟨_, _, hp12⟩, hr12⟩, ⟨_, hr34⟩⟩, _⟩, hg₁⟩
    rcases hq₂ with ⟨⟨⟨_, ⟨_, hr34'⟩⟩, _⟩, hg₂⟩
    have hap1 : g.apply p₁ = p₃ := by
      rw [← hg₁]; exact motionOfSegments_apply_left b hp12 (hr12.trans hr34.symm)
    have hap2 : g.apply p₂ = p₄ := by
      rw [← hg₁]; exact motionOfSegments_apply_right b hp12 (hr12.trans hr34.symm)
    have hap1' : g.apply p₁ = p₃' := by
      rw [← hg₂]; exact motionOfSegments_apply_left b hp12 (hr12.trans hr34'.symm)
    have hap2' : g.apply p₂ = p₄' := by
      rw [← hg₂]; exact motionOfSegments_apply_right b hp12 (hr12.trans hr34'.symm)
    rw [← hap1, ← hap1', ← hap2, ← hap2']
  have hsub : Q_g.image Prod.fst ⊆ orderedPairsAtDist (overlapSet P g) r := by
    intro pair hpair
    rcases Finset.mem_image.mp hpair with ⟨q, hq, rfl⟩
    rcases Finset.mem_filter.mp hq with ⟨hq_mem, rfl⟩
    exact fst_mem_orderedPairsAtDist_overlapSet_of_mem_Q_non_coll_dist b hq_mem
  rw [hinj]
  exact Finset.card_le_card hsub

/-- Since `overlapSet P g ⊆ P`, `orderedDistMult (overlapSet P g) r ≤ orderedDistMult P r`. -/
theorem orderedDistMult_overlapSet_le_orderedDistMult (P : Finset ℝ²) (g : RigidMotion) (r : ℝ) :
    orderedDistMult (overlapSet P g) r ≤ orderedDistMult P r := by
  apply Finset.card_le_card
  intro pq hpq
  simp only [orderedPairsAtDist, overlapSet, Finset.mem_filter, Finset.mem_offDiag] at hpq ⊢
  exact ⟨⟨hpq.1.1.1, hpq.1.2.1.1, hpq.1.2.2⟩, hpq.2⟩

/-- Pointwise Overlap Degree Bound: for any finite set `G` of rigid motions all sharing orientation
flag `b`, and any `p₁, p₃ : ℝ²`,
`∑ g ∈ G.filter (fun g => g.apply p₁ = p₃), (#(overlapSet P g) - 1) ≤ 3 * #P * distinctDistances P`. -/
theorem sum_overlapSet_sub_one_given_first_third_le (P : Finset ℝ²) (G : Finset RigidMotion)
    (b : Bool) (hG : ∀ g ∈ G, g.proper = b) (p₁ p₃ : ℝ²) :
    ∑ g ∈ G.filter (fun g => g.apply p₁ = p₃),
      (#(overlapSet P g) - 1) ≤ 3 * #P * distinctDistances P := by
  classical
  let G13 := G.filter (fun g => g.apply p₁ = p₃)
  let F := fun g => ((overlapSet P g).erase p₁).image (fun p₂ => (p₂, g.apply p₂))
  let Target := (distanceSet P).biUnion fun d =>
    (((P.erase p₁) ×ˢ P).filter fun q : ℝ² × ℝ² =>
      dist p₃ q.2 = dist p₁ q.1 ∧ dist q.1 q.2 = d)
  have hsub : G13.biUnion F ⊆ Target := by
    intro q hq
    rcases Finset.mem_biUnion.mp hq with ⟨g, hg, hqF⟩
    rcases Finset.mem_image.mp hqF with ⟨p₂, hp₂, rfl⟩
    simp only [G13, overlapSet, Finset.mem_erase, Finset.mem_filter] at hg hp₂
    rw [Finset.mem_biUnion]
    refine ⟨dist p₂ (g.apply p₂), ?_, ?_⟩
    · unfold distanceSet
      exact Finset.mem_image.mpr ⟨(p₂, g.apply p₂),
        Finset.mem_offDiag.mpr ⟨hp₂.2.1, hp₂.2.2.1, hp₂.2.2.2.symm⟩, rfl⟩
    · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_erase]
      refine ⟨⟨⟨hp₂.1, hp₂.2.1⟩, hp₂.2.2.1⟩, ?_, rfl⟩
      rw [← hg.2]
      exact g.dist_apply p₁ p₂
  have hdisj : (G13 : Set RigidMotion).PairwiseDisjoint F := by
    intro g₁ hg₁ g₂ hg₂ hne
    change Disjoint (F g₁) (F g₂)
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    rcases Finset.mem_image.mp hq₁ with ⟨p₂, hp₂, rfl⟩
    rcases Finset.mem_image.mp hq₂ with ⟨p₂', _, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨hp2_eq, hgp₂⟩
    subst hp2_eq
    simp only [G13, Finset.mem_coe, Finset.mem_filter] at hg₁ hg₂
    have hp12 : p₁ ≠ p₂' := (Finset.mem_erase.mp hp₂).1.symm
    exact hne (RigidMotion.eq_of_apply_eq ((hG g₁ hg₁.1).trans (hG g₂ hg₂.1).symm)
      hp12 (hg₁.2.trans hg₂.2.symm) hgp₂.symm)
  have hcard : ∀ g ∈ G13, #(overlapSet P g) - 1 ≤ #(F g) := by
    intro g _
    have hinj : #(F g) = #((overlapSet P g).erase p₁) := by
      apply Finset.card_image_of_injective
      intro a₁ a₂ h
      exact (Prod.ext_iff.mp h).1
    rw [hinj]
    by_cases hp₁ : p₁ ∈ overlapSet P g
    · rw [Finset.card_erase_of_mem hp₁]
    · rw [Finset.erase_eq_of_notMem hp₁]
      omega
  calc
    ∑ g ∈ G13, (#(overlapSet P g) - 1)
      ≤ ∑ g ∈ G13, #(F g) := Finset.sum_le_sum hcard
    _ = #(G13.biUnion F) := (Finset.card_biUnion hdisj).symm
    _ ≤ #Target := Finset.card_le_card hsub
    _ ≤ ∑ d ∈ distanceSet P,
          #(((P.erase p₁) ×ˢ P).filter fun q : ℝ² × ℝ² =>
            dist p₃ q.2 = dist p₁ q.1 ∧ dist q.1 q.2 = d) :=
        Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ distanceSet P, (3 * #P) :=
        Finset.sum_le_sum fun d _ => card_quads_given_first_third_dist_le P p₁ p₃ d
    _ = 3 * #P * distinctDistances P := by
        unfold distinctDistances
        simp [mul_comm]

/-- Pointwise Displacement-Distance Degree Bound: for any finite set `G` of rigid motions all
sharing orientation flag `b`, and any `p₁, p₃ : ℝ²`,
`∑ g ∈ G.filter (fun g => g.apply p₁ = p₃), (#(dispDistSet P g) - 1) ≤ 3 * #P * distinctDistances P`. -/
theorem sum_dispDistSet_sub_one_given_first_third_le (P : Finset ℝ²) (G : Finset RigidMotion)
    (b : Bool) (hG : ∀ g ∈ G, g.proper = b) (p₁ p₃ : ℝ²) :
    ∑ g ∈ G.filter (fun g => g.apply p₁ = p₃),
      (#(dispDistSet P g) - 1) ≤ 3 * #P * distinctDistances P := by
  refine (Finset.sum_le_sum fun g _ => ?_).trans
    (sum_overlapSet_sub_one_given_first_third_le P G b hG p₁ p₃)
  exact Nat.sub_le_sub_right Finset.card_image_le 1

/-- Pointwise Displacement-Collision Ratio Inequality: for any rigid motion `g` with
`1 ≤ #(overlapSet P g)`,
`1 ≤ (#(dispDistSet P g) : ℝ) / #(overlapSet P g) + √((#(dispDistSet P g) : ℝ) / #(overlapSet P g)) * √((#(collPairs P g) : ℝ) / #(overlapSet P g))`. -/
theorem one_le_dispRatio_add_sqrt_mul_collRatio (P : Finset ℝ²) (g : RigidMotion)
    (hpos : 1 ≤ #(overlapSet P g)) :
    (1 : ℝ) ≤ (#(dispDistSet P g) : ℝ) / (#(overlapSet P g) : ℝ) +
      Real.sqrt ((#(dispDistSet P g) : ℝ) / (#(overlapSet P g) : ℝ)) *
        Real.sqrt ((#(collPairs P g) : ℝ) / (#(overlapSet P g) : ℝ)) := by
  let S : ℝ := (#(overlapSet P g) : ℝ)
  let D : ℝ := (#(dispDistSet P g) : ℝ)
  let C : ℝ := (#(collPairs P g) : ℝ)
  have hSpos : 0 < S := Nat.cast_pos.mpr hpos
  have hDnonneg : 0 ≤ D := Nat.cast_nonneg _
  have hCnonneg : 0 ≤ C := Nat.cast_nonneg _
  have hle_nat : #(dispDistSet P g) ≤ #(overlapSet P g) := by
    unfold dispDistSet
    exact Finset.card_image_le
  have hDS : D ≤ S := Nat.cast_le.mpr hle_nat
  have hsq_nat := sq_sub_card_le_card_dispDistSet_mul_collPairs P g
  have hsq : (S - D) ^ 2 ≤ D * C := by
    have hsub_cast : (((#(overlapSet P g) - #(dispDistSet P g) : ℕ) : ℝ)) = S - D :=
      Nat.cast_sub hle_nat
    have hsq_cast : ((((#(overlapSet P g) - #(dispDistSet P g)) ^ 2 : ℕ) : ℝ)) ≤
        (((#(dispDistSet P g) * #(collPairs P g) : ℕ) : ℝ)) :=
      Nat.cast_le.mpr hsq_nat
    rw [Nat.cast_pow, hsub_cast, Nat.cast_mul] at hsq_cast
    exact hsq_cast
  have hsub_le : S - D ≤ Real.sqrt (D * C) := by
    rw [← Real.sqrt_sq (sub_nonneg.mpr hDS)]
    exact Real.sqrt_le_sqrt hsq
  have hdiv : (S - D) / S ≤ Real.sqrt (D * C) / S :=
    div_le_div_of_nonneg_right hsub_le (le_of_lt hSpos)
  have h1 : (S - D) / S = 1 - D / S := by
    rw [sub_div, div_self (ne_of_gt hSpos)]
  have h2 : Real.sqrt (D * C) / S = Real.sqrt (D / S) * Real.sqrt (C / S) := by
    rw [← Real.sqrt_mul (div_nonneg hDnonneg (le_of_lt hSpos))]
    have hS2 : S = Real.sqrt (S ^ 2) := (Real.sqrt_sq (le_of_lt hSpos)).symm
    conv_lhs => rw [hS2, ← Real.sqrt_div (mul_nonneg hDnonneg hCnonneg)]
    congr 1
    field_simp
  change 1 ≤ D / S + Real.sqrt (D / S) * Real.sqrt (C / S)
  rw [h1, h2] at hdiv
  linarith

/-- The global weighted displacement-ratio sum `f₁^b(P)` over `Q_non_coll_dist P r`. -/
noncomputable def f1_quad (P : Finset ℝ²) (b : Bool) : ℝ :=
  ∑ r ∈ distanceSet P,
    (∑ q ∈ Q_non_coll_dist P r,
      (#(dispDistSet P (quadMotion b q)) : ℝ) / (#(overlapSet P (quadMotion b q)) : ℝ)) /
      (orderedDistMult P r : ℝ)

/-- The global weighted collision-ratio sum `f₂^b(P)` over `Q_non_coll_dist P r`. -/
noncomputable def f2_quad (P : Finset ℝ²) (b : Bool) : ℝ :=
  ∑ r ∈ distanceSet P,
    (∑ q ∈ Q_non_coll_dist P r,
      (#(collPairs P (quadMotion b q)) : ℝ) / (#(overlapSet P (quadMotion b q)) : ℝ)) /
      (orderedDistMult P r : ℝ)

/-- Global Cauchy-Schwarz Decomposition of `Σ_{non-coll}(P)`: for either orientation `b`,
`∑ r ∈ distanceSet P, #(Q_non_coll_dist P r) / orderedDistMult P r ≤ f1_quad P b + √(f1_quad P b * f2_quad P b)`. -/
theorem sum_Q_non_coll_le_f1_add_sqrt_f1_mul_f2 (P : Finset ℝ²) (b : Bool) :
    ∑ r ∈ distanceSet P,
      (#(Q_non_coll_dist P r) : ℝ) / (orderedDistMult P r : ℝ) ≤
      f1_quad P b + Real.sqrt (f1_quad P b * f2_quad P b) := by
  classical
  let α : (ℝ² × ℝ²) × (ℝ² × ℝ²) → ℝ := fun q =>
    Real.sqrt ((#(dispDistSet P (quadMotion b q)) : ℝ) / (#(overlapSet P (quadMotion b q)) : ℝ))
  let γ : (ℝ² × ℝ²) × (ℝ² × ℝ²) → ℝ := fun q =>
    Real.sqrt ((#(collPairs P (quadMotion b q)) : ℝ) / (#(overlapSet P (quadMotion b q)) : ℝ))
  have hinner : ∀ r ∈ distanceSet P,
      (#(Q_non_coll_dist P r) : ℝ) / (orderedDistMult P r : ℝ) ≤
        (∑ q ∈ Q_non_coll_dist P r, α q ^ 2) / (orderedDistMult P r : ℝ) +
          (∑ q ∈ Q_non_coll_dist P r, α q * γ q) / (orderedDistMult P r : ℝ) := by
    intro r _
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q hq => ?_
    have hpos := one_le_card_overlapSet_quadMotion b hq
    have h1 := one_le_dispRatio_add_sqrt_mul_collRatio P (quadMotion b q) hpos
    have hsq : α q ^ 2 =
        (#(dispDistSet P (quadMotion b q)) : ℝ) / (#(overlapSet P (quadMotion b q)) : ℝ) :=
      Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    rw [hsq]
    exact h1
  have hsum1 : ∑ r ∈ distanceSet P, (#(Q_non_coll_dist P r) : ℝ) / (orderedDistMult P r : ℝ) ≤
      f1_quad P b +
        ∑ r ∈ distanceSet P,
          (∑ q ∈ Q_non_coll_dist P r, α q * γ q) / (orderedDistMult P r : ℝ) := by
    calc
      ∑ r ∈ distanceSet P, (#(Q_non_coll_dist P r) : ℝ) / (orderedDistMult P r : ℝ)
        ≤ ∑ r ∈ distanceSet P,
            ((∑ q ∈ Q_non_coll_dist P r, α q ^ 2) / (orderedDistMult P r : ℝ) +
              (∑ q ∈ Q_non_coll_dist P r, α q * γ q) / (orderedDistMult P r : ℝ)) :=
          Finset.sum_le_sum hinner
      _ = (∑ r ∈ distanceSet P, (∑ q ∈ Q_non_coll_dist P r, α q ^ 2) / (orderedDistMult P r : ℝ)) +
          ∑ r ∈ distanceSet P, (∑ q ∈ Q_non_coll_dist P r, α q * γ q) / (orderedDistMult P r : ℝ) :=
          Finset.sum_add_distrib
      _ = f1_quad P b +
          ∑ r ∈ distanceSet P, (∑ q ∈ Q_non_coll_dist P r, α q * γ q) / (orderedDistMult P r : ℝ) := by
          congr 1
          unfold f1_quad
          refine Finset.sum_congr rfl fun r _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun q _ => ?_
          exact Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  refine hsum1.trans (add_le_add le_rfl ?_)
  have hcs_inner : ∀ r ∈ distanceSet P,
      (∑ q ∈ Q_non_coll_dist P r, α q * γ q) / (orderedDistMult P r : ℝ) ≤
        Real.sqrt ((∑ q ∈ Q_non_coll_dist P r, α q ^ 2) / (orderedDistMult P r : ℝ)) *
          Real.sqrt ((∑ q ∈ Q_non_coll_dist P r, γ q ^ 2) / (orderedDistMult P r : ℝ)) := by
    intro r _
    have hcs_q := Finset.sum_mul_sq_le_sq_mul_sq (Q_non_coll_dist P r) α γ
    have hle_sqrt : ∑ q ∈ Q_non_coll_dist P r, α q * γ q ≤
        Real.sqrt (∑ q ∈ Q_non_coll_dist P r, α q ^ 2) *
          Real.sqrt (∑ q ∈ Q_non_coll_dist P r, γ q ^ 2) := by
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun q _ => sq_nonneg _)]
      exact Real.le_sqrt_of_sq_le hcs_q
    have hm_nonneg : 0 ≤ (orderedDistMult P r : ℝ) := Nat.cast_nonneg _
    calc
      (∑ q ∈ Q_non_coll_dist P r, α q * γ q) / (orderedDistMult P r : ℝ)
        ≤ (Real.sqrt (∑ q ∈ Q_non_coll_dist P r, α q ^ 2) *
            Real.sqrt (∑ q ∈ Q_non_coll_dist P r, γ q ^ 2)) / (orderedDistMult P r : ℝ) :=
          div_le_div_of_nonneg_right hle_sqrt hm_nonneg
      _ = (Real.sqrt (∑ q ∈ Q_non_coll_dist P r, α q ^ 2) / Real.sqrt (orderedDistMult P r : ℝ)) *
            (Real.sqrt (∑ q ∈ Q_non_coll_dist P r, γ q ^ 2) / Real.sqrt (orderedDistMult P r : ℝ)) := by
          rw [div_mul_div_comm, Real.mul_self_sqrt hm_nonneg]
      _ = Real.sqrt ((∑ q ∈ Q_non_coll_dist P r, α q ^ 2) / (orderedDistMult P r : ℝ)) *
            Real.sqrt ((∑ q ∈ Q_non_coll_dist P r, γ q ^ 2) / (orderedDistMult P r : ℝ)) := by
          rw [← Real.sqrt_div (Finset.sum_nonneg fun q _ => sq_nonneg _),
              ← Real.sqrt_div (Finset.sum_nonneg fun q _ => sq_nonneg _)]
  let A : ℝ → ℝ := fun r => Real.sqrt ((∑ q ∈ Q_non_coll_dist P r, α q ^ 2) / (orderedDistMult P r : ℝ))
  let B : ℝ → ℝ := fun r => Real.sqrt ((∑ q ∈ Q_non_coll_dist P r, γ q ^ 2) / (orderedDistMult P r : ℝ))
  have hcs_outer := Finset.sum_mul_sq_le_sq_mul_sq (distanceSet P) A B
  have hA2 : (∑ r ∈ distanceSet P, A r ^ 2) = f1_quad P b := by
    unfold f1_quad
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun q _ => sq_nonneg _) (Nat.cast_nonneg _))]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    exact Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hB2 : (∑ r ∈ distanceSet P, B r ^ 2) = f2_quad P b := by
    unfold f2_quad
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun q _ => sq_nonneg _) (Nat.cast_nonneg _))]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    exact Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  rw [hA2, hB2] at hcs_outer
  calc
    ∑ r ∈ distanceSet P, (∑ q ∈ Q_non_coll_dist P r, α q * γ q) / (orderedDistMult P r : ℝ)
      ≤ ∑ r ∈ distanceSet P, A r * B r := Finset.sum_le_sum hcs_inner
    _ ≤ Real.sqrt (f1_quad P b * f2_quad P b) := Real.le_sqrt_of_sq_le hcs_outer

/-- Combining `card_offDiag_le_five_mul_distinctDistances_add_sum_Q_non_coll` and
`sum_Q_non_coll_le_f1_add_sqrt_f1_mul_f2` gives the master bound on `#P * (#P - 1)` in terms of
`distinctDistances P`, `f1_quad P b`, and `f2_quad P b`. -/
theorem card_offDiag_le_five_mul_add_f1_add_sqrt_f1_mul_f2 (P : Finset ℝ²) (b : Bool) :
    (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) ≤
      5 * (#P : ℝ) * (distinctDistances P : ℝ) +
        f1_quad P b + Real.sqrt (f1_quad P b * f2_quad P b) := by
  have h1 := card_offDiag_le_five_mul_distinctDistances_add_sum_Q_non_coll P
  have h2 := sum_Q_non_coll_le_f1_add_sqrt_f1_mul_f2 P b
  linarith

/-- Both `f1_quad P b` and `f2_quad P b` are nonnegative. -/
theorem f1_quad_nonneg (P : Finset ℝ²) (b : Bool) : 0 ≤ f1_quad P b := by
  unfold f1_quad
  refine Finset.sum_nonneg fun r _ => div_nonneg ?_ (Nat.cast_nonneg _)
  exact Finset.sum_nonneg fun q _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem f2_quad_nonneg (P : Finset ℝ²) (b : Bool) : 0 ≤ f2_quad P b := by
  unfold f2_quad
  refine Finset.sum_nonneg fun r _ => div_nonneg ?_ (Nat.cast_nonneg _)
  exact Finset.sum_nonneg fun q _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- If `f1_quad P b ≤ C₁ * #P * distinctDistances P` and
`f2_quad P b ≤ C₂ * #P * distinctDistances P * Real.log #P` for `#P ≥ 2`, then
`#P / √(log #P) ≤ C * distinctDistances P`. -/
theorem div_sqrt_log_le_distinctDistances_of_f1_f2_le (P : Finset ℝ²) (b : Bool)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hP : 2 ≤ #P)
    (hf1 : f1_quad P b ≤ C₁ * (#P : ℝ) * (distinctDistances P : ℝ))
    (hf2 : f2_quad P b ≤ C₂ * (#P : ℝ) * (distinctDistances P : ℝ) * Real.log (#P : ℝ)) :
    (#P : ℝ) / Real.sqrt (Real.log (#P : ℝ)) ≤
      2 * ((5 + C₁) / Real.sqrt (Real.log 2) + Real.sqrt (C₁ * C₂)) *
        (distinctDistances P : ℝ) := by
  let N : ℝ := (#P : ℝ)
  let D : ℝ := (distinctDistances P : ℝ)
  let L : ℝ := Real.sqrt (Real.log N)
  have hN2 : (2 : ℝ) ≤ (#P : ℝ) := by exact_mod_cast hP
  have hNpos : 0 < N := by linarith
  have hDnonneg : 0 ≤ D := Nat.cast_nonneg _
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogN : Real.log (2 : ℝ) ≤ Real.log N := Real.log_le_log (by norm_num) hN2
  have hL2 : Real.sqrt (Real.log 2) ≤ L := Real.sqrt_le_sqrt hlogN
  have hLpos : 0 < L := lt_of_lt_of_le (Real.sqrt_pos.mpr hlog2) hL2
  have hsqrt_prod : Real.sqrt (f1_quad P b * f2_quad P b) ≤
      Real.sqrt (C₁ * C₂) * N * D * L := by
    have hmul : f1_quad P b * f2_quad P b ≤
        (C₁ * C₂) * (N * D * L) ^ 2 := by
      have hLsq : L ^ 2 = Real.log N := Real.sq_sqrt (le_of_lt (lt_of_lt_of_le hlog2 hlogN))
      calc
        f1_quad P b * f2_quad P b
          ≤ (C₁ * N * D) * (C₂ * N * D * Real.log N) :=
            mul_le_mul hf1 hf2 (f2_quad_nonneg P b) (by positivity)
        _ = (C₁ * C₂) * N ^ 2 * D ^ 2 * L ^ 2 := by rw [hLsq]; ring
        _ = (C₁ * C₂) * (N * D * L) ^ 2 := by ring
    calc
      Real.sqrt (f1_quad P b * f2_quad P b)
        ≤ Real.sqrt ((C₁ * C₂) * (N * D * L) ^ 2) := Real.sqrt_le_sqrt hmul
      _ = Real.sqrt (C₁ * C₂) * Real.sqrt ((N * D * L) ^ 2) :=
          Real.sqrt_mul (mul_nonneg hC₁ hC₂) _
      _ = Real.sqrt (C₁ * C₂) * (N * D * L) := by
          rw [Real.sqrt_sq (by positivity)]
      _ = Real.sqrt (C₁ * C₂) * N * D * L := by ring
  have hmaster := card_offDiag_le_five_mul_add_f1_add_sqrt_f1_mul_f2 P b
  have hNsub : (#P : ℝ) ≤ 2 * ((#P - 1 : ℕ) : ℝ) := by
    have hnat : #P ≤ 2 * (#P - 1) := by omega
    exact_mod_cast hnat
  have hN2_le : N * N ≤ 2 * (N * ((#P - 1 : ℕ) : ℝ)) := by nlinarith
  have hcomb : N * ((#P - 1 : ℕ) : ℝ) ≤
      ((5 + C₁) + Real.sqrt (C₁ * C₂) * L) * N * D := by
    change N * ((#P - 1 : ℕ) : ℝ) ≤ 5 * N * D + f1_quad P b + Real.sqrt (f1_quad P b * f2_quad P b) at hmaster
    nlinarith
  have hdivN : ((#P - 1 : ℕ) : ℝ) ≤ ((5 + C₁) + Real.sqrt (C₁ * C₂) * L) * D := by
    nlinarith
  have hN_le : N ≤ 2 * ((5 + C₁) + Real.sqrt (C₁ * C₂) * L) * D := by
    linarith
  rw [div_le_iff₀ hLpos]
  have h1 : (5 + C₁) ≤ ((5 + C₁) / Real.sqrt (Real.log 2)) * L := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hlog2)]
    exact mul_le_mul_of_nonneg_left hL2 (by linarith)
  nlinarith

/-- For every `n : ℕ`, there exists a finite set `P : Finset ℝ²` with `#P = n`. -/
theorem exists_finset_card_eq_R2 (n : ℕ) : ∃ P : Finset ℝ², #P = n := by
  have hinj : Function.Injective (fun k : ℕ => (!₂[(k : ℝ), 0] : ℝ²)) := by
    intro a b hab
    have h0 := congr_arg (fun p : ℝ² => p 0) hab
    simp only [Matrix.cons_val_zero] at h0
    exact Nat.cast_injective h0
  refine ⟨(Finset.range n).map ⟨_, hinj⟩, ?_⟩
  simp

/-- If `(#P : ℝ) / √(log #P) ≤ C * distinctDistances P` holds for all finite sets `P ⊂ ℝ²` with
`2 ≤ #P`, then `(fun n : ℕ => n / (n : ℝ).log.sqrt) =O[atTop] (fun n => (minimalDistinctDistances ℝ² n : ℝ))`. -/
theorem isBigO_minimalDistinctDistances_of_pointwise (C : ℝ)
    (hpt : ∀ P : Finset ℝ², 2 ≤ #P →
      (#P : ℝ) / Real.sqrt (Real.log (#P : ℝ)) ≤ C * (distinctDistances P : ℝ)) :
    (fun (n : ℕ) => (n : ℝ) / (n : ℝ).log.sqrt) =O[Filter.atTop]
      (fun n => (minimalDistinctDistances ℝ² n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨2, fun n hn => ?_⟩⟩
  have hne : {m : ℕ | ∃ P : Finset ℝ², #P = n ∧ distinctDistances P = m}.Nonempty := by
    obtain ⟨P, hP⟩ := exists_finset_card_eq_R2 n
    exact ⟨distinctDistances P, P, hP, rfl⟩
  obtain ⟨P, hPn, hPdist⟩ := Nat.sInf_mem hne
  have hle : (n : ℝ) / (n : ℝ).log.sqrt ≤ C * (minimalDistinctDistances ℝ² n : ℝ) := by
    unfold minimalDistinctDistances
    rw [← hPdist, ← hPn]
    exact hpt P (hPn.symm ▸ hn)
  have hnonneg_lhs : 0 ≤ (n : ℝ) / (n : ℝ).log.sqrt :=
    div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.norm_of_nonneg hnonneg_lhs, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hle

/-- Every point set `P : Finset ℝ²` with `2 ≤ #P` determines at least 1 distinct distance. -/
theorem one_le_distinctDistances_of_two_le_card {P : Finset ℝ²} (hP : 2 ≤ #P) :
    1 ≤ distinctDistances P := by
  have h1 : 1 < #P := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1
  unfold distinctDistances distanceSet
  exact Finset.card_pos.mpr ⟨dist x y,
    Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩⟩

/-- Strong induction wrapper on `#P`: if `(N₀ : ℝ) / √(log 2) ≤ C` and the bound
`#P / √(log #P) ≤ C * distinctDistances P` holds for all `#P > N₀` assuming it holds for all
smaller point sets `S` with `2 ≤ #S < #P`, then it holds for all finite sets `P ⊂ ℝ²` with `2 ≤ #P`. -/
theorem pointwise_of_strong_induction (N₀ : ℕ) (C : ℝ)
    (hBase : (N₀ : ℝ) / Real.sqrt (Real.log 2) ≤ C)
    (hStep : ∀ P : Finset ℝ², N₀ < #P → 2 ≤ #P →
      (∀ S : Finset ℝ², 2 ≤ #S → #S < #P →
        (#S : ℝ) / Real.sqrt (Real.log (#S : ℝ)) ≤ C * (distinctDistances S : ℝ)) →
      (#P : ℝ) / Real.sqrt (Real.log (#P : ℝ)) ≤ C * (distinctDistances P : ℝ)) :
    ∀ P : Finset ℝ², 2 ≤ #P →
      (#P : ℝ) / Real.sqrt (Real.log (#P : ℝ)) ≤ C * (distinctDistances P : ℝ) := by
  have hind : ∀ n : ℕ, ∀ P : Finset ℝ², #P = n → 2 ≤ #P →
      (#P : ℝ) / Real.sqrt (Real.log (#P : ℝ)) ≤ C * (distinctDistances P : ℝ) := by
    intro n
    induction' n using Nat.strong_induction_on with n ih
    intro P hPn hP2
    by_cases hle : n ≤ N₀
    · have hN_le : (#P : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (hPn ▸ hle)
      have h2_le : (2 : ℝ) ≤ (#P : ℝ) := by exact_mod_cast hP2
      have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
      have hsqrt_pos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2_pos
      have hsqrt_le : Real.sqrt (Real.log 2) ≤ Real.sqrt (Real.log (#P : ℝ)) :=
        Real.sqrt_le_sqrt (Real.log_le_log (by norm_num) h2_le)
      have hD1 : (1 : ℝ) ≤ (distinctDistances P : ℝ) := by
        exact_mod_cast one_le_distinctDistances_of_two_le_card hP2
      have hC_nonneg : 0 ≤ C := le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt hsqrt_pos)) hBase
      calc
        (#P : ℝ) / Real.sqrt (Real.log (#P : ℝ))
          ≤ (#P : ℝ) / Real.sqrt (Real.log 2) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hsqrt_pos hsqrt_le
        _ ≤ (N₀ : ℝ) / Real.sqrt (Real.log 2) :=
            div_le_div_of_nonneg_right hN_le (le_of_lt hsqrt_pos)
        _ ≤ C := hBase
        _ = C * 1 := (mul_one C).symm
        _ ≤ C * (distinctDistances P : ℝ) := mul_le_mul_of_nonneg_left hD1 hC_nonneg
    · push Not at hle
      subst hPn
      exact hStep P hle hP2 (fun S hS2 hSP => ih #S hSP S rfl hS2)
  exact fun P hP2 => hind #P P rfl hP2

/-- Logarithmic scale-down bonus: if `(#S : ℝ) / √(log #S) ≤ C * distinctDistances S` and
`(#S : ℝ) ≤ (#P : ℝ) ^ α` with `2 ≤ #S`, `2 ≤ #P`, and `0 ≤ α`, then
`(#S : ℝ) ≤ C * √α * √(log #P) * distinctDistances S`. -/
theorem card_le_mul_sqrt_rpow_of_ih {P S : Finset ℝ²} {C α : ℝ}
    (hC : 0 ≤ C) (hα : 0 ≤ α) (hP : 2 ≤ #P) (hS : 2 ≤ #S)
    (hSP : (#S : ℝ) ≤ (#P : ℝ) ^ α)
    (hih : (#S : ℝ) / Real.sqrt (Real.log (#S : ℝ)) ≤ C * (distinctDistances S : ℝ)) :
    (#S : ℝ) ≤
      C * Real.sqrt α * Real.sqrt (Real.log (#P : ℝ)) * (distinctDistances S : ℝ) := by
  have hS2 : (2 : ℝ) ≤ (#S : ℝ) := by exact_mod_cast hS
  have hP2 : (2 : ℝ) ≤ (#P : ℝ) := by exact_mod_cast hP
  have hSpos : (0 : ℝ) < (#S : ℝ) := by linarith
  have hPpos : (0 : ℝ) < (#P : ℝ) := by linarith
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogS : 0 < Real.log (#S : ℝ) := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hS2)
  have hsqrtS_pos : 0 < Real.sqrt (Real.log (#S : ℝ)) := Real.sqrt_pos.mpr hlogS
  have hlog_le : Real.log (#S : ℝ) ≤ α * Real.log (#P : ℝ) := by
    calc
      Real.log (#S : ℝ) ≤ Real.log ((#P : ℝ) ^ α) := Real.log_le_log hSpos hSP
      _ = α * Real.log (#P : ℝ) := Real.log_rpow hPpos α
  have hsqrt_le : Real.sqrt (Real.log (#S : ℝ)) ≤
      Real.sqrt α * Real.sqrt (Real.log (#P : ℝ)) := by
    calc
      Real.sqrt (Real.log (#S : ℝ)) ≤ Real.sqrt (α * Real.log (#P : ℝ)) :=
        Real.sqrt_le_sqrt hlog_le
      _ = Real.sqrt α * Real.sqrt (Real.log (#P : ℝ)) := Real.sqrt_mul hα _
  have hmul : (#S : ℝ) ≤ C * (distinctDistances S : ℝ) * Real.sqrt (Real.log (#S : ℝ)) :=
    (div_le_iff₀ hsqrtS_pos).mp hih
  have hCD_nonneg : 0 ≤ C * (distinctDistances S : ℝ) :=
    mul_nonneg hC (Nat.cast_nonneg _)
  calc
    (#S : ℝ) ≤ C * (distinctDistances S : ℝ) * Real.sqrt (Real.log (#S : ℝ)) := hmul
    _ ≤ C * (distinctDistances S : ℝ) * (Real.sqrt α * Real.sqrt (Real.log (#P : ℝ))) :=
      mul_le_mul_of_nonneg_left hsqrt_le hCD_nonneg
    _ = C * Real.sqrt α * Real.sqrt (Real.log (#P : ℝ)) * (distinctDistances S : ℝ) := by ring

open Classical in
/-- The finite set of all rigid motions of orientation `b` generated by quadruples in `Q_non_coll_dist P r`
across `r ∈ distanceSet P`. -/
noncomputable def activeMotions (P : Finset ℝ²) (b : Bool) : Finset RigidMotion :=
  ((distanceSet P).biUnion (Q_non_coll_dist P)).image (quadMotion b)

theorem activeMotions_proper (P : Finset ℝ²) (b : Bool) :
    ∀ g ∈ activeMotions P b, g.proper = b := by
  classical
  intro g hg
  rcases Finset.mem_image.mp hg with ⟨q, _, rfl⟩
  exact motionOfSegments_proper b q.1.1 q.1.2 q.2.1 q.2.2

open Classical in
/-- The high-multiplicity quadruple weight of a rigid motion `g`:
`W_high(P, b, g) = ∑ r ∈ highMultDistSet P, #{q ∈ Q_non_coll_dist P r : quadMotion b q = g} / orderedDistMult P r`. -/
noncomputable def motionWeightHigh (P : Finset ℝ²) (b : Bool) (g : RigidMotion) : ℝ :=
  ∑ r ∈ highMultDistSet P,
    (#((Q_non_coll_dist P r).filter (fun q => quadMotion b q = g)) : ℝ) /
      (orderedDistMult P r : ℝ)

theorem motionWeightHigh_nonneg (P : Finset ℝ²) (b : Bool) (g : RigidMotion) :
    0 ≤ motionWeightHigh P b g := by
  unfold motionWeightHigh
  exact Finset.sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- For every rigid motion `g`, `motionWeightHigh P b g ≤ distinctDistances (overlapSet P g)`. -/
theorem motionWeightHigh_le_distinctDistances_overlapSet (P : Finset ℝ²) (b : Bool)
    (g : RigidMotion) :
    motionWeightHigh P b g ≤ (distinctDistances (overlapSet P g) : ℝ) := by
  classical
  unfold motionWeightHigh
  let S := overlapSet P g
  have hterm : ∀ r ∈ highMultDistSet P,
      (#((Q_non_coll_dist P r).filter (fun q => quadMotion b q = g)) : ℝ) /
        (orderedDistMult P r : ℝ) ≤
        if r ∈ distanceSet S then 1 else 0 := by
    intro r _
    split_ifs with hrS
    · have hle1 : #((Q_non_coll_dist P r).filter (fun q => quadMotion b q = g)) ≤
          orderedDistMult P r :=
        (card_filter_quadMotion_eq_le_orderedDistMult_overlapSet P r b g).trans
          (orderedDistMult_overlapSet_le_orderedDistMult P g r)
      have hleR : (#((Q_non_coll_dist P r).filter (fun q => quadMotion b q = g)) : ℝ) ≤
          (orderedDistMult P r : ℝ) := by exact_mod_cast hle1
      by_cases hm : orderedDistMult P r = 0
      · simp [hm]
      · have hpos : (0 : ℝ) < orderedDistMult P r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
        exact (div_le_one hpos).mpr hleR
    · have h0 : orderedDistMult S r = 0 := by
        unfold orderedDistMult orderedPairsAtDist
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro pq hpq hr_eq
        exact hrS (Finset.mem_image.mpr ⟨pq, hpq, hr_eq⟩)
      have hle0 := card_filter_quadMotion_eq_le_orderedDistMult_overlapSet P r b g
      rw [h0, Nat.le_zero] at hle0
      simp [hle0]
  calc
    ∑ r ∈ highMultDistSet P,
        (#((Q_non_coll_dist P r).filter (fun q => quadMotion b q = g)) : ℝ) /
          (orderedDistMult P r : ℝ)
      ≤ ∑ r ∈ highMultDistSet P, (if r ∈ distanceSet S then (1 : ℝ) else 0) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ r ∈ distanceSet S, (1 : ℝ) := by
        rw [← Finset.sum_filter]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro r hr
          exact (Finset.mem_filter.mp hr).2
        · intro _ _ _; positivity
    _ = (distinctDistances S : ℝ) := by
        unfold distinctDistances
        simp

/-- On `highMultDistSet P`, the motion weight `motionWeightHigh P b g` is at most
`2 * distinctDistances P / (#P * (#P - 1)) * #(overlapSet P g) * (#(overlapSet P g) - 1)`. -/
theorem mul_motionWeightHigh_le (P : Finset ℝ²) (b : Bool) (g : RigidMotion) :
    (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHigh P b g ≤
      2 * (distinctDistances P : ℝ) *
        (#(overlapSet P g) : ℝ) * ((#(overlapSet P g) - 1 : ℕ) : ℝ) := by
  classical
  unfold motionWeightHigh
  rw [Finset.mul_sum]
  let S := overlapSet P g
  have hterm : ∀ r ∈ highMultDistSet P,
      (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) *
        ((#((Q_non_coll_dist P r).filter (fun q => quadMotion b q = g)) : ℝ) /
          (orderedDistMult P r : ℝ)) ≤
        2 * (distinctDistances P : ℝ) * (orderedDistMult S r : ℝ) := by
    intro r hr
    have hr_dist : r ∈ distanceSet P := highMultDistSet_subset_distanceSet P hr
    have hpos : (0 : ℝ) < orderedDistMult P r := by
      unfold distanceSet at hr_dist
      rcases Finset.mem_image.mp hr_dist with ⟨pq, hpq, rfl⟩
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨pq, Finset.mem_filter.mpr ⟨hpq, rfl⟩⟩)
    have hmult := mul_le_two_mul_distinctDistances_mul_orderedDistMult hr
    have hcard : (#((Q_non_coll_dist P r).filter (fun q => quadMotion b q = g)) : ℝ) ≤
        (orderedDistMult S r : ℝ) := by
      exact_mod_cast card_filter_quadMotion_eq_le_orderedDistMult_overlapSet P r b g
    calc
      (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) *
          ((#((Q_non_coll_dist P r).filter (fun q => quadMotion b q = g)) : ℝ) /
            (orderedDistMult P r : ℝ))
        = ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ) / (orderedDistMult P r : ℝ)) *
            (#((Q_non_coll_dist P r).filter (fun q => quadMotion b q = g)) : ℝ) := by ring
      _ ≤ (2 * (distinctDistances P : ℝ)) * (orderedDistMult S r : ℝ) := by
          apply mul_le_mul ((div_le_iff₀ hpos).mpr hmult) hcard (Nat.cast_nonneg _) (by positivity)
  have hsub : distanceSet S ⊆ distanceSet P := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨pq, hpq, rfl⟩
    simp only [S, overlapSet, Finset.mem_offDiag, Finset.mem_filter] at hpq
    exact Finset.mem_image.mpr ⟨pq, Finset.mem_offDiag.mpr ⟨hpq.1.1, hpq.2.1.1, hpq.2.2⟩, rfl⟩
  calc
    ∑ r ∈ highMultDistSet P,
        (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) *
          ((#((Q_non_coll_dist P r).filter (fun q => quadMotion b q = g)) : ℝ) /
            (orderedDistMult P r : ℝ))
      ≤ ∑ r ∈ highMultDistSet P, 2 * (distinctDistances P : ℝ) * (orderedDistMult S r : ℝ) :=
        Finset.sum_le_sum hterm
    _ = 2 * (distinctDistances P : ℝ) * ∑ r ∈ highMultDistSet P, (orderedDistMult S r : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ 2 * (distinctDistances P : ℝ) * ∑ r ∈ distanceSet P, (orderedDistMult S r : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (highMultDistSet_subset_distanceSet P)
          (fun _ _ _ => Nat.cast_nonneg _)
    _ = 2 * (distinctDistances P : ℝ) * ∑ r ∈ distanceSet S, (orderedDistMult S r : ℝ) := by
        congr 1
        symm
        apply Finset.sum_subset hsub
        intro r _ hrS
        have h0 : orderedDistMult S r = 0 := by
          unfold orderedDistMult orderedPairsAtDist
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro pq hpq hr_eq
          exact hrS (Finset.mem_image.mpr ⟨pq, hpq, hr_eq⟩)
        simp [h0]
    _ = 2 * (distinctDistances P : ℝ) * (#S : ℝ) * ((#S - 1 : ℕ) : ℝ) := by
        rw [← Nat.cast_sum, sum_orderedDistMult S]
        push_cast
        ring

/-- Small-Overlap Collision Bound: for any finite set `G` of rigid motions all sharing orientation `b`
and satisfying `((#(overlapSet P g) - 1 : ℕ) : ℝ) ≤ K`, and any `2 ≤ #P`,
`∑ g ∈ G, motionWeightHigh P b g * (#(collPairs P g) : ℝ) / (#(overlapSet P g) : ℝ) ≤ 6 * K * #P * distinctDistances P`. -/
theorem sum_small_overlap_collRatio_le (P : Finset ℝ²) (G : Finset RigidMotion) (b : Bool)
    (hG : ∀ g ∈ G, g.proper = b) {K : ℝ} (hK : 0 ≤ K) (hP : 2 ≤ #P)
    (hsmall : ∀ g ∈ G, ((#(overlapSet P g) - 1 : ℕ) : ℝ) ≤ K) :
    ∑ g ∈ G, motionWeightHigh P b g *
      ((#(collPairs P g) : ℝ) / (#(overlapSet P g) : ℝ)) ≤
      6 * K * (#P : ℝ) * (distinctDistances P : ℝ) := by
  have hNpos : 0 < (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) := by
    have h1 : 1 ≤ #P - 1 := by omega
    have h1R : (1 : ℝ) ≤ ((#P - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    have h2R : (2 : ℝ) ≤ (#P : ℝ) := by exact_mod_cast hP
    positivity
  have hterm : ∀ g ∈ G,
      motionWeightHigh P b g * ((#(collPairs P g) : ℝ) / (#(overlapSet P g) : ℝ)) ≤
        (2 * K * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          (#(collPairs P g) : ℝ) := by
    intro g hg
    by_cases hS0 : #(overlapSet P g) = 0
    · simp only [hS0, Nat.cast_zero, div_zero, mul_zero]
      positivity
    · have hSpos : (0 : ℝ) < #(overlapSet P g) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
      have hmul := mul_motionWeightHigh_le P b g
      have hKg := hsmall g hg
      have hle1 : (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) *
          (motionWeightHigh P b g / (#(overlapSet P g) : ℝ)) ≤
          2 * K * (distinctDistances P : ℝ) := by
        rw [mul_div_assoc', div_le_iff₀ hSpos]
        calc
          (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHigh P b g
            ≤ 2 * (distinctDistances P : ℝ) *
                (#(overlapSet P g) : ℝ) * ((#(overlapSet P g) - 1 : ℕ) : ℝ) := hmul
          _ ≤ 2 * (distinctDistances P : ℝ) * (#(overlapSet P g) : ℝ) * K := by
            apply mul_le_mul_of_nonneg_left hKg (by positivity)
          _ = 2 * K * (distinctDistances P : ℝ) * (#(overlapSet P g) : ℝ) := by ring
      have hdiv : motionWeightHigh P b g / (#(overlapSet P g) : ℝ) ≤
          2 * K * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ)) := by
        rw [le_div_iff₀ hNpos, mul_comm]
        exact hle1
      calc
        motionWeightHigh P b g * ((#(collPairs P g) : ℝ) / (#(overlapSet P g) : ℝ))
          = (motionWeightHigh P b g / (#(overlapSet P g) : ℝ)) * (#(collPairs P g) : ℝ) := by ring
        _ ≤ (2 * K * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
              (#(collPairs P g) : ℝ) :=
            mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _)
  have hsum_coll : (∑ g ∈ G, (#(collPairs P g) : ℝ)) ≤
      3 * (#P : ℝ) * ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ)) := by
    exact_mod_cast sum_card_collPairs_le P G b hG
  calc
    ∑ g ∈ G, motionWeightHigh P b g * ((#(collPairs P g) : ℝ) / (#(overlapSet P g) : ℝ))
      ≤ ∑ g ∈ G, (2 * K * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          (#(collPairs P g) : ℝ) :=
        Finset.sum_le_sum hterm
    _ = (2 * K * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          ∑ g ∈ G, (#(collPairs P g) : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (2 * K * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          (3 * (#P : ℝ) * ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_coll (by positivity)
    _ = 6 * K * (#P : ℝ) * (distinctDistances P : ℝ) := by
        have hne : (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hNpos
        calc
          (2 * K * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
              (3 * (#P : ℝ) * ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ)))
            = 6 * K * (#P : ℝ) * (distinctDistances P : ℝ) *
                (((#P : ℝ) * ((#P - 1 : ℕ) : ℝ)) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) := by ring
          _ = 6 * K * (#P : ℝ) * (distinctDistances P : ℝ) := by rw [div_self hne, mul_one]

/-- The normalized high-multiplicity weight `Λ_high(P, b, g) = W_high(P, b, g) / #(overlapSet P g)`. -/
noncomputable def motionLambdaHigh (P : Finset ℝ²) (b : Bool) (g : RigidMotion) : ℝ :=
  motionWeightHigh P b g / (#(overlapSet P g) : ℝ)

theorem motionLambdaHigh_nonneg (P : Finset ℝ²) (b : Bool) (g : RigidMotion) :
    0 ≤ motionLambdaHigh P b g :=
  div_nonneg (motionWeightHigh_nonneg P b g) (Nat.cast_nonneg _)

theorem one_le_card_overlapSet_of_mem_activeMotions {P : Finset ℝ²} {b : Bool}
    {g : RigidMotion} (hg : g ∈ activeMotions P b) :
    1 ≤ #(overlapSet P g) := by
  classical
  unfold activeMotions at hg
  rcases Finset.mem_image.mp hg with ⟨q, hq, rfl⟩
  rcases Finset.mem_biUnion.mp hq with ⟨r, _, hqr⟩
  exact one_le_card_overlapSet_quadMotion b hqr

theorem motionLambdaHigh_mul_overlapSet {P : Finset ℝ²} {b : Bool}
    {g : RigidMotion} (hg : g ∈ activeMotions P b) :
    motionLambdaHigh P b g * (#(overlapSet P g) : ℝ) = motionWeightHigh P b g := by
  unfold motionLambdaHigh
  have hpos : (0 : ℝ) < #(overlapSet P g) :=
    Nat.cast_pos.mpr (one_le_card_overlapSet_of_mem_activeMotions hg)
  exact div_mul_cancel₀ _ (ne_of_gt hpos)

/-- Exchanging summation over `r ∈ highMultDistSet P` and `g ∈ activeMotions P b`:
`∑ r ∈ highMultDistSet P, #(Q_non_coll_dist P r) / orderedDistMult P r = ∑ g ∈ activeMotions P b, motionWeightHigh P b g`. -/
theorem sum_highMult_Q_non_coll_eq_sum_motionWeightHigh (P : Finset ℝ²) (b : Bool) :
    ∑ r ∈ highMultDistSet P,
      (#(Q_non_coll_dist P r) : ℝ) / (orderedDistMult P r : ℝ) =
      ∑ g ∈ activeMotions P b, motionWeightHigh P b g := by
  classical
  unfold motionWeightHigh
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [← Finset.sum_div]
  congr 1
  have hr_dist : r ∈ distanceSet P := highMultDistSet_subset_distanceSet P hr
  have hsub : (Q_non_coll_dist P r).image (quadMotion b) ⊆ activeMotions P b := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨q, hq, rfl⟩
    unfold activeMotions
    exact Finset.mem_image.mpr ⟨q, Finset.mem_biUnion.mpr ⟨r, hr_dist, hq⟩, rfl⟩
  have hcard : #(Q_non_coll_dist P r) =
      ∑ g ∈ activeMotions P b, #((Q_non_coll_dist P r).filter (fun q => quadMotion b q = g)) := by
    rw [Finset.card_eq_sum_card_image (quadMotion b) (Q_non_coll_dist P r)]
    apply Finset.sum_subset hsub
    intro g _ hg_not
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q hq heq
    exact hg_not (Finset.mem_image.mpr ⟨q, hq, heq⟩)
  exact_mod_cast hcard

open Classical in
/-- Collision-free Cauchy-Schwarz decomposition on `highMultDistSet P`:
`∑ r ∈ highMultDistSet P, #(Q_non_coll_dist P r) / orderedDistMult P r` is bounded by the linear-regime
first moment plus the square root of the collision-regime second moment, with `#(collPairs P g)`
completely eliminated. -/
theorem sum_highMult_le_two_mul_lin_add_sqrt_coll (P : Finset ℝ²) (b : Bool) :
    ∑ r ∈ highMultDistSet P,
      (#(Q_non_coll_dist P r) : ℝ) / (orderedDistMult P r : ℝ) ≤
      2 * (∑ g ∈ (activeMotions P b).filter (fun g => #(overlapSet P g) ≤ 2 * #(dispDistSet P g)),
            motionLambdaHigh P b g * (#(dispDistSet P g) : ℝ)) +
        Real.sqrt ((12 * (#P : ℝ) ^ 2 * ((#P - 1 : ℕ) : ℝ)) *
          ∑ g ∈ (activeMotions P b).filter (fun g => 2 * #(dispDistSet P g) ≤ #(overlapSet P g)),
            (motionLambdaHigh P b g) ^ 2 * (#(dispDistSet P g) : ℝ)) := by
  classical
  let G := activeMotions P b
  let p : RigidMotion → Prop := fun g => #(overlapSet P g) ≤ 2 * #(dispDistSet P g)
  let G_lin := G.filter p
  let G_coll := G.filter (fun g => 2 * #(dispDistSet P g) ≤ #(overlapSet P g))
  rw [sum_highMult_Q_non_coll_eq_sum_motionWeightHigh P b]
  have hrew : ∑ g ∈ G, motionWeightHigh P b g =
      ∑ g ∈ G, motionLambdaHigh P b g * (#(overlapSet P g) : ℝ) :=
    Finset.sum_congr rfl fun g hg => (motionLambdaHigh_mul_overlapSet hg).symm
  rw [hrew]
  have hsplit_eq := (Finset.sum_filter_add_sum_filter_not G p
    (fun g => motionLambdaHigh P b g * (#(overlapSet P g) : ℝ))).symm
  have hsub_coll : G.filter (fun g => ¬ p g) ⊆ G_coll := by
    intro g hg
    simp only [G_coll, p, Finset.mem_filter] at hg ⊢
    exact ⟨hg.1, by omega⟩
  have hle_coll : ∑ g ∈ G.filter (fun g => ¬ p g), motionLambdaHigh P b g * (#(overlapSet P g) : ℝ) ≤
      ∑ g ∈ G_coll, motionLambdaHigh P b g * (#(overlapSet P g) : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_coll
      (fun g _ _ => mul_nonneg (motionLambdaHigh_nonneg P b g) (Nat.cast_nonneg _))
  have hlin := sum_mul_overlapSet_le_two_mul_dispDistSet_on_lin P G (motionLambdaHigh P b)
    (fun g _ => motionLambdaHigh_nonneg P b g)
  have hcoll_sq := sq_sum_sqrt_mul_overlapSet_le_on_coll P G b (activeMotions_proper P b)
    (fun g => (motionLambdaHigh P b g) ^ 2) (fun g _ => sq_nonneg _)
  have hsqrt_eq : ∀ g ∈ G_coll,
      Real.sqrt ((motionLambdaHigh P b g) ^ 2) * (#(overlapSet P g) : ℝ) =
        motionLambdaHigh P b g * (#(overlapSet P g) : ℝ) := by
    intro g _
    rw [Real.sqrt_sq (motionLambdaHigh_nonneg P b g)]
  rw [Finset.sum_congr rfl hsqrt_eq] at hcoll_sq
  have hcoll := Real.le_sqrt_of_sq_le hcoll_sq
  change ∑ g ∈ G, motionLambdaHigh P b g * (#(overlapSet P g) : ℝ) ≤
    2 * ∑ g ∈ G_lin, motionLambdaHigh P b g * (#(dispDistSet P g) : ℝ) + _
  linarith

open Classical in
/-- If the linear-regime sum is `≤ C₁ * #P * distinctDistances P * √(log #P)` and the collision-regime
second moment is `≤ C₂ * (distinctDistances P) ^ 2 * log #P / #P` for `2 ≤ #P`, then
`#P / √(log #P) ≤ C * distinctDistances P`. -/
theorem div_sqrt_log_le_distinctDistances_of_lin_and_coll_le (P : Finset ℝ²) (b : Bool)
    {C₁ C₂ : ℝ} (_hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hP : 2 ≤ #P)
    (hlin : ∑ g ∈ (activeMotions P b).filter (fun g => #(overlapSet P g) ≤ 2 * #(dispDistSet P g)),
      motionLambdaHigh P b g * (#(dispDistSet P g) : ℝ) ≤
      C₁ * (#P : ℝ) * (distinctDistances P : ℝ) * Real.sqrt (Real.log (#P : ℝ)))
    (hcoll : ∑ g ∈ (activeMotions P b).filter (fun g => 2 * #(dispDistSet P g) ≤ #(overlapSet P g)),
      (motionLambdaHigh P b g) ^ 2 * (#(dispDistSet P g) : ℝ) ≤
      C₂ * (distinctDistances P : ℝ) ^ 2 * Real.log (#P : ℝ) / (#P : ℝ)) :
    (#P : ℝ) / Real.sqrt (Real.log (#P : ℝ)) ≤
      2 * (10 / Real.sqrt (Real.log 2) + 4 * C₁ + 2 * Real.sqrt (12 * C₂)) *
        (distinctDistances P : ℝ) := by
  let N : ℝ := (#P : ℝ)
  let D : ℝ := (distinctDistances P : ℝ)
  let L : ℝ := Real.sqrt (Real.log N)
  have hN2 : (2 : ℝ) ≤ (#P : ℝ) := by exact_mod_cast hP
  have hNpos : 0 < N := by linarith
  have hDnonneg : 0 ≤ D := Nat.cast_nonneg _
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogN : Real.log (2 : ℝ) ≤ Real.log N := Real.log_le_log (by norm_num) hN2
  have hL2 : Real.sqrt (Real.log 2) ≤ L := Real.sqrt_le_sqrt hlogN
  have hLpos : 0 < L := lt_of_lt_of_le (Real.sqrt_pos.mpr hlog2) hL2
  have hNsub_le : ((#P - 1 : ℕ) : ℝ) ≤ (#P : ℝ) := by
    have hnat : #P - 1 ≤ #P := Nat.sub_le #P 1
    exact_mod_cast hnat
  have hsqrt_coll : Real.sqrt ((12 * N ^ 2 * ((#P - 1 : ℕ) : ℝ)) *
      ∑ g ∈ (activeMotions P b).filter (fun g => 2 * #(dispDistSet P g) ≤ #(overlapSet P g)),
        (motionLambdaHigh P b g) ^ 2 * (#(dispDistSet P g) : ℝ)) ≤
      Real.sqrt (12 * C₂) * N * D * L := by
    have hLsq : L ^ 2 = Real.log N := Real.sq_sqrt (le_of_lt (lt_of_lt_of_le hlog2 hlogN))
    have hmul : (12 * N ^ 2 * ((#P - 1 : ℕ) : ℝ)) *
        (∑ g ∈ (activeMotions P b).filter (fun g => 2 * #(dispDistSet P g) ≤ #(overlapSet P g)),
          (motionLambdaHigh P b g) ^ 2 * (#(dispDistSet P g) : ℝ)) ≤
        (12 * C₂) * (N * D * L) ^ 2 := by
      calc
        (12 * N ^ 2 * ((#P - 1 : ℕ) : ℝ)) *
            (∑ g ∈ (activeMotions P b).filter (fun g => 2 * #(dispDistSet P g) ≤ #(overlapSet P g)),
              (motionLambdaHigh P b g) ^ 2 * (#(dispDistSet P g) : ℝ))
          ≤ (12 * N ^ 2 * N) * (C₂ * D ^ 2 * Real.log N / N) := by
            apply mul_le_mul _ hcoll
            · exact Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
            · positivity
            · nlinarith
        _ = 12 * C₂ * N ^ 2 * D ^ 2 * Real.log N * (N / N) := by ring
        _ = 12 * C₂ * N ^ 2 * D ^ 2 * L ^ 2 * 1 := by rw [div_self (ne_of_gt hNpos), hLsq]
        _ = (12 * C₂) * (N * D * L) ^ 2 := by ring
    calc
      Real.sqrt ((12 * N ^ 2 * ((#P - 1 : ℕ) : ℝ)) *
          ∑ g ∈ (activeMotions P b).filter (fun g => 2 * #(dispDistSet P g) ≤ #(overlapSet P g)),
            (motionLambdaHigh P b g) ^ 2 * (#(dispDistSet P g) : ℝ))
        ≤ Real.sqrt ((12 * C₂) * (N * D * L) ^ 2) := Real.sqrt_le_sqrt hmul
      _ = Real.sqrt (12 * C₂) * Real.sqrt ((N * D * L) ^ 2) :=
          Real.sqrt_mul (by positivity) _
      _ = Real.sqrt (12 * C₂) * (N * D * L) := by rw [Real.sqrt_sq (by positivity)]
      _ = Real.sqrt (12 * C₂) * N * D * L := by ring
  have h1 := card_offDiag_le_ten_mul_distinctDistances_add_two_mul_sum_highMult P
  have h2 := sum_highMult_le_two_mul_lin_add_sqrt_coll P b
  have hcomb : N * ((#P - 1 : ℕ) : ℝ) ≤
      10 * N * D + 4 * C₁ * N * D * L + 2 * Real.sqrt (12 * C₂) * N * D * L := by
    change N * ((#P - 1 : ℕ) : ℝ) ≤ 10 * N * D + 2 * _ at h1
    linarith
  have hdivN : ((#P - 1 : ℕ) : ℝ) ≤
      (10 + (4 * C₁ + 2 * Real.sqrt (12 * C₂)) * L) * D := by
    nlinarith
  have hNsub : (#P : ℝ) ≤ 2 * ((#P - 1 : ℕ) : ℝ) := by
    have hnat : #P ≤ 2 * (#P - 1) := by omega
    exact_mod_cast hnat
  have hN_le : N ≤ 2 * (10 + (4 * C₁ + 2 * Real.sqrt (12 * C₂)) * L) * D := by
    linarith
  rw [div_le_iff₀ hLpos]
  have h10 : (10 : ℝ) ≤ (10 / Real.sqrt (Real.log 2)) * L := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hlog2)]
    exact mul_le_mul_of_nonneg_left hL2 (by positivity)
  nlinarith

/-- Two rigid motions with the same orientation `proper` and linear part `(c, s)` that agree at a
single point `p : ℝ²` are equal. -/
theorem RigidMotion.eq_of_linear_eq_of_apply_eq {g₁ g₂ : RigidMotion}
    (hprop : g₁.proper = g₂.proper) (hc : g₁.c = g₂.c) (hs : g₁.s = g₂.s)
    {p : ℝ²} (hp : g₁.apply p = g₂.apply p) :
    g₁ = g₂ := by
  have h0 : (g₁.apply p) 0 = (g₂.apply p) 0 := congrArg (fun x => x 0) hp
  have h1 : (g₁.apply p) 1 = (g₂.apply p) 1 := congrArg (fun x => x 1) hp
  unfold RigidMotion.apply at h0 h1
  rw [← hprop, ← hc, ← hs] at h0 h1
  cases hflag : g₁.proper <;> {
    simp only [hflag, Bool.false_eq_true, ↓reduceIte, mkPt_zero, mkPt_one] at h0 h1
    exact RigidMotion.ext hprop hc hs (by linarith) (by linarith)
  }

/-- Fixed-Direction Overlap Sum Bound: for any finite set `G` of rigid motions all sharing the same
orientation `b` and linear part `(c, s)`,
`∑ g ∈ G, #(overlapSet P g) ≤ #P * (#P - 1)`. -/
theorem sum_card_overlapSet_of_same_linear_le (P : Finset ℝ²) (G : Finset RigidMotion)
    (b : Bool) (c s : ℝ) (hG : ∀ g ∈ G, g.proper = b ∧ g.c = c ∧ g.s = s) :
    ∑ g ∈ G, #(overlapSet P g) ≤ #P * (#P - 1) := by
  classical
  let F := fun g => (overlapSet P g).image (fun p => (p, g.apply p))
  have hsub : G.biUnion F ⊆ P.offDiag := by
    intro pq hpq
    rcases Finset.mem_biUnion.mp hpq with ⟨g, _, hpF⟩
    rcases Finset.mem_image.mp hpF with ⟨p, hp, rfl⟩
    simp only [overlapSet, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.symm⟩
  have hdisj : (G : Set RigidMotion).PairwiseDisjoint F := by
    intro g₁ hg₁ g₂ hg₂ hne
    change Disjoint (F g₁) (F g₂)
    rw [Finset.disjoint_left]
    intro pq hpq₁ hpq₂
    rcases Finset.mem_image.mp hpq₁ with ⟨p₁, _, rfl⟩
    rcases Finset.mem_image.mp hpq₂ with ⟨p₂, _, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, hgp⟩
    rcases hG g₁ hg₁ with ⟨hb₁, hc₁, hs₁⟩
    rcases hG g₂ hg₂ with ⟨hb₂, hc₂, hs₂⟩
    exact hne (RigidMotion.eq_of_linear_eq_of_apply_eq
      (hb₁.trans hb₂.symm) (hc₁.trans hc₂.symm) (hs₁.trans hs₂.symm) hgp.symm)
  have hcard : ∀ g ∈ G, #(overlapSet P g) = #(F g) := by
    intro g _
    symm
    apply Finset.card_image_of_injective
    intro a₁ a₂ h
    exact (Prod.ext_iff.mp h).1
  calc
    ∑ g ∈ G, #(overlapSet P g)
      = ∑ g ∈ G, #(F g) := Finset.sum_congr rfl hcard
    _ = #(G.biUnion F) := (Finset.card_biUnion hdisj).symm
    _ ≤ #(P.offDiag) := Finset.card_le_card hsub
    _ = #P * (#P - 1) := by rw [Finset.offDiag_card, Nat.mul_sub_one]

open Classical in
/-- Fixed-Direction Quadruple Count per Distance: for any finite set `G` of rigid motions all
sharing orientation `b` and linear part `(c, s)`, and any distance `r : ℝ`,
`#((Q_non_coll_dist P r).filter (fun q => quadMotion b q ∈ G)) ≤ #P * orderedDistMult P r`. -/
theorem card_filter_quadMotion_mem_same_linear_le (P : Finset ℝ²) (G : Finset RigidMotion)
    (b : Bool) (c s : ℝ) (hG : ∀ g ∈ G, g.proper = b ∧ g.c = c ∧ g.s = s) (r : ℝ) :
    #((Q_non_coll_dist P r).filter (fun q => quadMotion b q ∈ G)) ≤
      #P * orderedDistMult P r := by
  classical
  let QG := (Q_non_coll_dist P r).filter (fun q => quadMotion b q ∈ G)
  let proj : (ℝ² × ℝ²) × (ℝ² × ℝ²) → (ℝ² × ℝ²) × ℝ² := fun q => (q.1, q.2.1)
  have hinj : #QG = #(QG.image proj) := by
    symm
    apply Finset.card_image_of_injOn
    intro ⟨⟨p₁, p₂⟩, ⟨p₃, p₄⟩⟩ hq₁ ⟨⟨p₁', p₂'⟩, ⟨p₃', p₄'⟩⟩ hq₂ heq
    simp only [proj, Prod.mk.injEq] at heq
    rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
    simp only [QG, Q_non_coll_dist, orderedPairsAtDist, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_product, Finset.mem_offDiag] at hq₁ hq₂
    rcases hq₁ with ⟨⟨⟨⟨⟨_, _, hp12⟩, hr12⟩, ⟨_, hr34⟩⟩, _⟩, hg₁⟩
    rcases hq₂ with ⟨⟨⟨_, ⟨_, hr34'⟩⟩, _⟩, hg₂⟩
    rcases hG _ hg₁ with ⟨hb₁, hc₁, hs₁⟩
    rcases hG _ hg₂ with ⟨hb₂, hc₂, hs₂⟩
    have hap1 : (quadMotion b ((p₁, p₂), (p₃, p₄))).apply p₁ = p₃ :=
      motionOfSegments_apply_left b hp12 (hr12.trans hr34.symm)
    have hap1' : (quadMotion b ((p₁, p₂), (p₃, p₄'))).apply p₁ = p₃ :=
      motionOfSegments_apply_left b hp12 (hr12.trans hr34'.symm)
    have hgeq : quadMotion b ((p₁, p₂), (p₃, p₄)) = quadMotion b ((p₁, p₂), (p₃, p₄')) :=
      RigidMotion.eq_of_linear_eq_of_apply_eq
        (hb₁.trans hb₂.symm) (hc₁.trans hc₂.symm) (hs₁.trans hs₂.symm) (hap1.trans hap1'.symm)
    have hap2 : (quadMotion b ((p₁, p₂), (p₃, p₄))).apply p₂ = p₄ :=
      motionOfSegments_apply_right b hp12 (hr12.trans hr34.symm)
    have hap2' : (quadMotion b ((p₁, p₂), (p₃, p₄'))).apply p₂ = p₄' :=
      motionOfSegments_apply_right b hp12 (hr12.trans hr34'.symm)
    have hp4 : p₄ = p₄' := by rw [← hap2, ← hap2', hgeq]
    rw [hp4]
  have hsub : QG.image proj ⊆ (orderedPairsAtDist P r) ×ˢ P := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨⟨⟨p₁, p₂⟩, ⟨p₃, p₄⟩⟩, hq, rfl⟩
    simp only [QG, Q_non_coll_dist, Finset.mem_filter, Finset.mem_product] at hq
    have hp3 : p₃ ∈ P := (Finset.mem_offDiag.mp (Finset.mem_filter.mp hq.1.1.2).1).1
    exact Finset.mem_product.mpr ⟨hq.1.1.1, hp3⟩
  rw [hinj]
  calc
    #(QG.image proj) ≤ #((orderedPairsAtDist P r) ×ˢ P) := Finset.card_le_card hsub
    _ = #P * orderedDistMult P r := by
      rw [Finset.card_product, mul_comm]
      rfl

/-- Fixed-Direction Total Weight Bound: for any finite set `G` of rigid motions all sharing
orientation `b` and linear part `(c, s)`,
`∑ g ∈ G, motionWeightHigh P b g ≤ #P * distinctDistances P` (with exact `m(r) / m(r)` cancellation!). -/
theorem sum_motionWeightHigh_of_same_linear_le (P : Finset ℝ²) (G : Finset RigidMotion)
    (b : Bool) (c s : ℝ) (hG : ∀ g ∈ G, g.proper = b ∧ g.c = c ∧ g.s = s) :
    ∑ g ∈ G, motionWeightHigh P b g ≤ (#P : ℝ) * (distinctDistances P : ℝ) := by
  classical
  unfold motionWeightHigh
  rw [Finset.sum_comm]
  have hterm : ∀ r ∈ highMultDistSet P,
      (∑ g ∈ G, (#((Q_non_coll_dist P r).filter (fun q => quadMotion b q = g)) : ℝ) /
        (orderedDistMult P r : ℝ)) ≤ (#P : ℝ) := by
    intro r _
    rw [← Finset.sum_div, ← Nat.cast_sum]
    by_cases hm : orderedDistMult P r = 0
    · simp [hm]
    · have hpos : (0 : ℝ) < orderedDistMult P r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      rw [div_le_iff₀ hpos]
      have hdisj : (G : Set RigidMotion).PairwiseDisjoint
          (fun g => (Q_non_coll_dist P r).filter (fun q => quadMotion b q = g)) := by
        intro g₁ _ g₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro q hq₁ hq₂
        exact hne ((Finset.mem_filter.mp hq₁).2.symm.trans (Finset.mem_filter.mp hq₂).2)
      have hbi : G.biUnion (fun g => (Q_non_coll_dist P r).filter (fun q => quadMotion b q = g)) =
          (Q_non_coll_dist P r).filter (fun q => quadMotion b q ∈ G) := by
        ext q
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · rintro ⟨g, hg, hq, rfl⟩
          exact ⟨hq, hg⟩
        · rintro ⟨hq, hg⟩
          exact ⟨quadMotion b q, hg, hq, rfl⟩
      have hsum_nat : ∑ g ∈ G, #((Q_non_coll_dist P r).filter (fun q => quadMotion b q = g)) ≤
          #P * orderedDistMult P r := by
        rw [← Finset.card_biUnion hdisj, hbi]
        exact card_filter_quadMotion_mem_same_linear_le P G b c s hG r
      exact_mod_cast hsum_nat
  calc
    ∑ r ∈ highMultDistSet P,
        ∑ g ∈ G, (#((Q_non_coll_dist P r).filter (fun q => quadMotion b q = g)) : ℝ) /
          (orderedDistMult P r : ℝ)
      ≤ ∑ _r ∈ highMultDistSet P, (#P : ℝ) := Finset.sum_le_sum hterm
    _ ≤ (#P : ℝ) * (distinctDistances P : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_highMultDistSet_le P)) (Nat.cast_nonneg _)

/-- Unconditional Pointwise Overlap Degree Bound (without `distinctDistances P`):
for any finite set `G` of rigid motions all sharing orientation `b`, and any `p₁, p₃ : ℝ²`,
`∑ g ∈ G.filter (fun g => g.apply p₁ = p₃), (#(overlapSet P g) - 1) ≤ #P * (#P - 1)`. -/
theorem sum_overlapSet_sub_one_given_first_third_le_offDiag (P : Finset ℝ²) (G : Finset RigidMotion)
    (b : Bool) (hG : ∀ g ∈ G, g.proper = b) (p₁ p₃ : ℝ²) :
    ∑ g ∈ G.filter (fun g => g.apply p₁ = p₃),
      (#(overlapSet P g) - 1) ≤ #P * (#P - 1) := by
  classical
  let G13 := G.filter (fun g => g.apply p₁ = p₃)
  let F := fun g => ((overlapSet P g).erase p₁).image (fun p₂ => (p₂, g.apply p₂))
  have hsub : G13.biUnion F ⊆ P.offDiag := by
    intro q hq
    rcases Finset.mem_biUnion.mp hq with ⟨g, _, hqF⟩
    rcases Finset.mem_image.mp hqF with ⟨p₂, hp₂, rfl⟩
    simp only [overlapSet, Finset.mem_erase, Finset.mem_filter, Finset.mem_offDiag] at hp₂ ⊢
    exact ⟨hp₂.2.1, hp₂.2.2.1, hp₂.2.2.2.symm⟩
  have hdisj : (G13 : Set RigidMotion).PairwiseDisjoint F := by
    intro g₁ hg₁ g₂ hg₂ hne
    change Disjoint (F g₁) (F g₂)
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    rcases Finset.mem_image.mp hq₁ with ⟨p₂, hp₂, rfl⟩
    rcases Finset.mem_image.mp hq₂ with ⟨p₂', _, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨hp2_eq, hgp₂⟩
    subst hp2_eq
    simp only [G13, Finset.mem_coe, Finset.mem_filter] at hg₁ hg₂
    have hp12 : p₁ ≠ p₂' := (Finset.mem_erase.mp hp₂).1.symm
    exact hne (RigidMotion.eq_of_apply_eq ((hG g₁ hg₁.1).trans (hG g₂ hg₂.1).symm)
      hp12 (hg₁.2.trans hg₂.2.symm) hgp₂.symm)
  have hcard : ∀ g ∈ G13, #(overlapSet P g) - 1 ≤ #(F g) := by
    intro g _
    have hinj : #(F g) = #((overlapSet P g).erase p₁) := by
      apply Finset.card_image_of_injective
      intro a₁ a₂ h
      exact (Prod.ext_iff.mp h).1
    rw [hinj]
    by_cases hp₁ : p₁ ∈ overlapSet P g
    · rw [Finset.card_erase_of_mem hp₁]
    · rw [Finset.erase_eq_of_notMem hp₁]
      omega
  calc
    ∑ g ∈ G13, (#(overlapSet P g) - 1)
      ≤ ∑ g ∈ G13, #(F g) := Finset.sum_le_sum hcard
    _ = #(G13.biUnion F) := (Finset.card_biUnion hdisj).symm
    _ ≤ #(P.offDiag) := Finset.card_le_card hsub
    _ = #P * (#P - 1) := by rw [Finset.offDiag_card, Nat.mul_sub_one]

/-- Codegree Overlap Multiplicity Bound: if every off-diagonal pair `(p₁, p₂) ∈ P.offDiag` belongs to
at most `M` overlap sets `overlapSet P g` for `g ∈ G`, then for every distance `r : ℝ`,
`∑ g ∈ G, orderedDistMult (overlapSet P g) r ≤ M * orderedDistMult P r`. -/
theorem sum_orderedDistMult_overlapSet_of_codeg_le (P : Finset ℝ²) (G : Finset RigidMotion)
    (M : ℕ) (hcodeg : ∀ pq ∈ P.offDiag,
      #(G.filter (fun g => pq.1 ∈ overlapSet P g ∧ pq.2 ∈ overlapSet P g)) ≤ M) (r : ℝ) :
    ∑ g ∈ G, orderedDistMult (overlapSet P g) r ≤ M * orderedDistMult P r := by
  classical
  have hrew : ∀ g ∈ G, orderedDistMult (overlapSet P g) r =
      ∑ pq ∈ orderedPairsAtDist P r,
        if pq.1 ∈ overlapSet P g ∧ pq.2 ∈ overlapSet P g then 1 else 0 := by
    intro g _
    unfold orderedDistMult
    rw [← Finset.card_filter]
    congr 1
    ext ⟨p₁, p₂⟩
    simp only [orderedPairsAtDist, overlapSet, Finset.mem_filter, Finset.mem_offDiag]
    tauto
  calc
    ∑ g ∈ G, orderedDistMult (overlapSet P g) r
      = ∑ g ∈ G, ∑ pq ∈ orderedPairsAtDist P r,
          (if pq.1 ∈ overlapSet P g ∧ pq.2 ∈ overlapSet P g then 1 else 0) :=
        Finset.sum_congr rfl hrew
    _ = ∑ pq ∈ orderedPairsAtDist P r,
          ∑ g ∈ G, (if pq.1 ∈ overlapSet P g ∧ pq.2 ∈ overlapSet P g then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ pq ∈ orderedPairsAtDist P r,
          #(G.filter (fun g => pq.1 ∈ overlapSet P g ∧ pq.2 ∈ overlapSet P g)) := by
        refine Finset.sum_congr rfl fun pq _ => ?_
        rw [Finset.card_filter]
    _ ≤ ∑ _pq ∈ orderedPairsAtDist P r, M := by
        refine Finset.sum_le_sum fun pq hpq => ?_
        exact hcodeg pq (Finset.mem_filter.mp hpq).1
    _ = M * orderedDistMult P r := by
        simp [orderedDistMult, mul_comm]

/-- Codegree Total Weight Bound: if every off-diagonal pair `(p₁, p₂) ∈ P.offDiag` belongs to at most
`M` overlap sets `overlapSet P g` for `g ∈ G`, then
`∑ g ∈ G, motionWeightHigh P b g ≤ M * distinctDistances P` (with NO factor of `#P`!). -/
theorem sum_motionWeightHigh_of_codeg_le (P : Finset ℝ²) (G : Finset RigidMotion) (b : Bool)
    (M : ℕ) (hcodeg : ∀ pq ∈ P.offDiag,
      #(G.filter (fun g => pq.1 ∈ overlapSet P g ∧ pq.2 ∈ overlapSet P g)) ≤ M) :
    ∑ g ∈ G, motionWeightHigh P b g ≤ (M : ℝ) * (distinctDistances P : ℝ) := by
  classical
  unfold motionWeightHigh
  rw [Finset.sum_comm]
  have hterm : ∀ r ∈ highMultDistSet P,
      (∑ g ∈ G, (#((Q_non_coll_dist P r).filter (fun q => quadMotion b q = g)) : ℝ) /
        (orderedDistMult P r : ℝ)) ≤ (M : ℝ) := by
    intro r _
    rw [← Finset.sum_div, ← Nat.cast_sum]
    by_cases hm : orderedDistMult P r = 0
    · simp [hm]
    · have hpos : (0 : ℝ) < orderedDistMult P r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      rw [div_le_iff₀ hpos]
      have hsum_nat : ∑ g ∈ G, #((Q_non_coll_dist P r).filter (fun q => quadMotion b q = g)) ≤
          M * orderedDistMult P r := by
        calc
          ∑ g ∈ G, #((Q_non_coll_dist P r).filter (fun q => quadMotion b q = g))
            ≤ ∑ g ∈ G, orderedDistMult (overlapSet P g) r :=
              Finset.sum_le_sum fun g _ =>
                card_filter_quadMotion_eq_le_orderedDistMult_overlapSet P r b g
          _ ≤ M * orderedDistMult P r :=
              sum_orderedDistMult_overlapSet_of_codeg_le P G M hcodeg r
      exact_mod_cast hsum_nat
  calc
    ∑ r ∈ highMultDistSet P,
        ∑ g ∈ G, (#((Q_non_coll_dist P r).filter (fun q => quadMotion b q = g)) : ℝ) /
          (orderedDistMult P r : ℝ)
      ≤ ∑ _r ∈ highMultDistSet P, (M : ℝ) := Finset.sum_le_sum hterm
    _ ≤ (M : ℝ) * (distinctDistances P : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_highMultDistSet_le P)) (Nat.cast_nonneg _)

/-- Bounded-Displacement Collision Weight Bound: for any finite set `G` of rigid motions all sharing
orientation `b` and satisfying `2 * #(dispDistSet P g) ≤ #(overlapSet P g)` and `#(dispDistSet P g) ≤ K`,
and any `2 ≤ #P`,
`∑ g ∈ G, motionWeightHigh P b g ≤ 24 * K * #P * distinctDistances P`. -/
theorem sum_motionWeightHigh_on_coll_of_dispDistSet_le (P : Finset ℝ²) (G : Finset RigidMotion)
    (b : Bool) (hG : ∀ g ∈ G, g.proper = b) {K : ℝ} (hK : 0 ≤ K) (hP : 2 ≤ #P)
    (hcoll : ∀ g ∈ G, 2 * #(dispDistSet P g) ≤ #(overlapSet P g))
    (hdisp : ∀ g ∈ G, (#(dispDistSet P g) : ℝ) ≤ K) :
    ∑ g ∈ G, motionWeightHigh P b g ≤
      24 * K * (#P : ℝ) * (distinctDistances P : ℝ) := by
  have hNpos : 0 < (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) := by
    have h1 : 1 ≤ #P - 1 := by omega
    have h1R : (1 : ℝ) ≤ ((#P - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    have h2R : (2 : ℝ) ≤ (#P : ℝ) := by exact_mod_cast hP
    positivity
  have hterm : ∀ g ∈ G,
      motionWeightHigh P b g ≤
        (8 * K * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          (#(collPairs P g) : ℝ) := by
    intro g hg
    have hmul := mul_motionWeightHigh_le P b g
    have hsq_nat := sq_card_overlapSet_le_four_mul_dispDistSet_mul_collPairs P g (hcoll g hg)
    have hsq : ((#(overlapSet P g) : ℝ)) ^ 2 ≤
        4 * (#(dispDistSet P g) : ℝ) * (#(collPairs P g) : ℝ) := by exact_mod_cast hsq_nat
    have hsub_le : ((#(overlapSet P g) - 1 : ℕ) : ℝ) ≤ (#(overlapSet P g) : ℝ) := by
      exact_mod_cast Nat.sub_le (#(overlapSet P g)) 1
    have hKg := hdisp g hg
    have hle1 : (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHigh P b g ≤
        8 * K * (distinctDistances P : ℝ) * (#(collPairs P g) : ℝ) := by
      calc
        (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHigh P b g
          ≤ 2 * (distinctDistances P : ℝ) *
              (#(overlapSet P g) : ℝ) * ((#(overlapSet P g) - 1 : ℕ) : ℝ) := hmul
        _ ≤ 2 * (distinctDistances P : ℝ) *
              (#(overlapSet P g) : ℝ) * (#(overlapSet P g) : ℝ) := by
            apply mul_le_mul_of_nonneg_left hsub_le (by positivity)
        _ = 2 * (distinctDistances P : ℝ) * ((#(overlapSet P g) : ℝ)) ^ 2 := by ring
        _ ≤ 2 * (distinctDistances P : ℝ) *
              (4 * (#(dispDistSet P g) : ℝ) * (#(collPairs P g) : ℝ)) := by
            apply mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 8 * (distinctDistances P : ℝ) * (#(collPairs P g) : ℝ) * (#(dispDistSet P g) : ℝ) := by ring
        _ ≤ 8 * (distinctDistances P : ℝ) * (#(collPairs P g) : ℝ) * K := by
            apply mul_le_mul_of_nonneg_left hKg (by positivity)
        _ = 8 * K * (distinctDistances P : ℝ) * (#(collPairs P g) : ℝ) := by ring
    rw [div_mul_eq_mul_div, le_div_iff₀ hNpos]
    linarith
  have hsum_coll : (∑ g ∈ G, (#(collPairs P g) : ℝ)) ≤
      3 * (#P : ℝ) * ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ)) := by
    exact_mod_cast sum_card_collPairs_le P G b hG
  calc
    ∑ g ∈ G, motionWeightHigh P b g
      ≤ ∑ g ∈ G, (8 * K * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          (#(collPairs P g) : ℝ) := Finset.sum_le_sum hterm
    _ = (8 * K * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          ∑ g ∈ G, (#(collPairs P g) : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ (8 * K * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          (3 * (#P : ℝ) * ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) := by
        apply mul_le_mul_of_nonneg_left hsum_coll (by positivity)
    _ = 24 * K * (#P : ℝ) * (distinctDistances P : ℝ) *
          (((#P : ℝ) * ((#P - 1 : ℕ) : ℝ)) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) := by ring
    _ = 24 * K * (#P : ℝ) * (distinctDistances P : ℝ) := by
        rw [div_self (ne_of_gt hNpos), mul_one]

/-- Triple-Degree to Codegree Bound: if for every `p₁, p₂, p₃ ∈ P` with `p₁ ≠ p₂`, at most `M`
motions `g ∈ G` satisfy `g.apply p₁ = p₃ ∧ p₂ ∈ overlapSet P g`, then every off-diagonal pair
`(p₁, p₂) ∈ P.offDiag` belongs to at most `#P * M` overlap sets `overlapSet P g` for `g ∈ G`. -/
theorem card_filter_overlapSet_le_of_triple_deg_le (P : Finset ℝ²) (G : Finset RigidMotion)
    (M : ℕ) (htriple : ∀ p₁ ∈ P, ∀ p₂ ∈ P, ∀ p₃ ∈ P, p₁ ≠ p₂ →
      #(G.filter (fun g => g.apply p₁ = p₃ ∧ p₂ ∈ overlapSet P g)) ≤ M) :
    ∀ pq ∈ P.offDiag,
      #(G.filter (fun g => pq.1 ∈ overlapSet P g ∧ pq.2 ∈ overlapSet P g)) ≤ #P * M := by
  classical
  rintro ⟨p₁, p₂⟩ hpq
  rcases Finset.mem_offDiag.mp hpq with ⟨hp₁, hp₂, hp12⟩
  have hsub : G.filter (fun g => p₁ ∈ overlapSet P g ∧ p₂ ∈ overlapSet P g) ⊆
      P.biUnion (fun p₃ => G.filter (fun g => g.apply p₁ = p₃ ∧ p₂ ∈ overlapSet P g)) := by
    intro g hg
    simp only [overlapSet, Finset.mem_filter, Finset.mem_biUnion] at hg ⊢
    exact ⟨g.apply p₁, hg.2.1.2.1, hg.1, rfl, hg.2.2⟩
  calc
    #(G.filter (fun g => p₁ ∈ overlapSet P g ∧ p₂ ∈ overlapSet P g))
      ≤ #(P.biUnion (fun p₃ => G.filter (fun g => g.apply p₁ = p₃ ∧ p₂ ∈ overlapSet P g))) :=
        Finset.card_le_card hsub
    _ ≤ ∑ p₃ ∈ P, #(G.filter (fun g => g.apply p₁ = p₃ ∧ p₂ ∈ overlapSet P g)) :=
        Finset.card_biUnion_le
    _ ≤ ∑ _p₃ ∈ P, M :=
        Finset.sum_le_sum fun p₃ hp₃ => htriple p₁ hp₁ p₂ hp₂ p₃ hp₃ hp12
    _ = #P * M := by simp

/-- Triple-Degree Total Weight Bound: if for every `p₁, p₂, p₃ ∈ P` with `p₁ ≠ p₂`, at most `M`
motions `g ∈ G` satisfy `g.apply p₁ = p₃ ∧ p₂ ∈ overlapSet P g`, then
`∑ g ∈ G, motionWeightHigh P b g ≤ #P * M * distinctDistances P`. -/
theorem sum_motionWeightHigh_of_triple_deg_le (P : Finset ℝ²) (G : Finset RigidMotion) (b : Bool)
    (M : ℕ) (htriple : ∀ p₁ ∈ P, ∀ p₂ ∈ P, ∀ p₃ ∈ P, p₁ ≠ p₂ →
      #(G.filter (fun g => g.apply p₁ = p₃ ∧ p₂ ∈ overlapSet P g)) ≤ M) :
    ∑ g ∈ G, motionWeightHigh P b g ≤ (#P : ℝ) * (M : ℝ) * (distinctDistances P : ℝ) := by
  have h := sum_motionWeightHigh_of_codeg_le P G b (#P * M)
    (card_filter_overlapSet_le_of_triple_deg_le P G M htriple)
  push_cast at h
  linarith

/-- First-Third Degree Total Weight Bound: if for every `p₁, p₃ ∈ P`, at most `M` motions `g ∈ G`
satisfy `g.apply p₁ = p₃`, then
`∑ g ∈ G, motionWeightHigh P b g ≤ #P * M * distinctDistances P`. -/
theorem sum_motionWeightHigh_of_first_third_deg_le (P : Finset ℝ²) (G : Finset RigidMotion) (b : Bool)
    (M : ℕ) (hdeg : ∀ p₁ ∈ P, ∀ p₃ ∈ P, #(G.filter (fun g => g.apply p₁ = p₃)) ≤ M) :
    ∑ g ∈ G, motionWeightHigh P b g ≤ (#P : ℝ) * (M : ℝ) * (distinctDistances P : ℝ) := by
  apply sum_motionWeightHigh_of_triple_deg_le P G b M
  intro p₁ hp₁ _ _ p₃ hp₃ _
  refine (Finset.card_le_card ?_).trans (hdeg p₁ hp₁ p₃ hp₃)
  intro g hg
  simp only [Finset.mem_filter] at hg ⊢
  exact ⟨hg.1, hg.2.1⟩

/-- Fixed-Cosine Total Weight Bound: for any finite set `G` of rigid motions all sharing
orientation `b` and cosine `c`, `∑ g ∈ G, motionWeightHigh P b g ≤ 2 * #P * distinctDistances P`. -/
theorem sum_motionWeightHigh_of_c_eq_le (P : Finset ℝ²) (G : Finset RigidMotion)
    (b : Bool) (c : ℝ) (hG : ∀ g ∈ G, g.proper = b ∧ g.c = c) :
    ∑ g ∈ G, motionWeightHigh P b g ≤ 2 * (#P : ℝ) * (distinctDistances P : ℝ) := by
  classical
  let s₀ := Real.sqrt (1 - c ^ 2)
  let G₁ := G.filter (fun g => g.s = s₀)
  let G₂ := G.filter (fun g => g.s ≠ s₀)
  have hG₁ : ∀ g ∈ G₁, g.proper = b ∧ g.c = c ∧ g.s = s₀ := by
    intro g hg
    rcases Finset.mem_filter.mp hg with ⟨hgG, hs⟩
    exact ⟨(hG g hgG).1, (hG g hgG).2, hs⟩
  have hG₂ : ∀ g ∈ G₂, g.proper = b ∧ g.c = c ∧ g.s = -s₀ := by
    intro g hg
    rcases Finset.mem_filter.mp hg with ⟨hgG, hne⟩
    rcases hG g hgG with ⟨hb, hc⟩
    have hnonneg : 0 ≤ 1 - c ^ 2 := by
      have hu := g.unit_norm
      rw [hc] at hu
      nlinarith [sq_nonneg g.s]
    have hsq : g.s ^ 2 = s₀ ^ 2 := by
      dsimp [s₀]
      rw [Real.sq_sqrt hnonneg]
      have hu := g.unit_norm
      rw [hc] at hu
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hs | hs
    · exact (hne hs).elim
    · exact ⟨hb, hc, hs⟩
  have hsum : ∑ g ∈ G, motionWeightHigh P b g =
      (∑ g ∈ G₁, motionWeightHigh P b g) + ∑ g ∈ G₂, motionWeightHigh P b g := by
    dsimp [G₁, G₂]
    exact (Finset.sum_filter_add_sum_filter_not G (fun g => g.s = s₀) _).symm
  have h1 := sum_motionWeightHigh_of_same_linear_le P G₁ b c s₀ hG₁
  have h2 := sum_motionWeightHigh_of_same_linear_le P G₂ b c (-s₀) hG₂
  linarith

/-- For a non-translation proper rigid motion `gp`, `rotCenter gp` is a fixed point of `gp.apply`. -/
theorem apply_rotCenter_of_proper {gp : RigidMotion} (hprop : gp.proper = true) (hc : gp.c ≠ 1) :
    gp.apply (rotCenter gp) = rotCenter gp := by
  have h := dispVec_rotCenter_of_proper hprop hc
  ext i
  have hi := congr_arg (fun x : ℝ² => x i) h
  simp only [dispVec_apply, PiLp.zero_apply] at hi
  linarith

/-- Rotation Center Uniqueness: if two non-translation proper rigid motions `gp₁, gp₂` both map
`p₁ ↦ p₃` (`p₁ ≠ p₃`) and have the same rotation center `rotCenter gp₁ = rotCenter gp₂`, then
`gp₁ = gp₂`. -/
theorem eq_of_proper_of_apply_eq_of_rotCenter_eq {gp₁ gp₂ : RigidMotion}
    (hprop₁ : gp₁.proper = true) (hc₁ : gp₁.c ≠ 1)
    (hprop₂ : gp₂.proper = true) (hc₂ : gp₂.c ≠ 1)
    {p₁ p₃ : ℝ²} (hne : p₁ ≠ p₃)
    (hap₁ : gp₁.apply p₁ = p₃) (hap₂ : gp₂.apply p₁ = p₃)
    (hrot : rotCenter gp₁ = rotCenter gp₂) :
    gp₁ = gp₂ := by
  have hfix₁ : gp₁.apply (rotCenter gp₁) = rotCenter gp₁ := apply_rotCenter_of_proper hprop₁ hc₁
  have hfix₂ : gp₂.apply (rotCenter gp₁) = rotCenter gp₁ := by
    rw [hrot]
    exact apply_rotCenter_of_proper hprop₂ hc₂
  have hp1_ne_rot : p₁ ≠ rotCenter gp₁ := by
    intro heq
    apply hne
    rw [← hap₁, heq, hfix₁]
  exact RigidMotion.eq_of_apply_eq (hprop₁.trans hprop₂.symm) hp1_ne_rot
    (hap₁.trans hap₂.symm) (hfix₁.trans hfix₂.symm)

/-- Two-Rotation Fiber Intersection Lemma: for any two non-translation proper rigid motions
`gp₁, gp₂` with distinct rotation centers `rotCenter gp₁ ≠ rotCenter gp₂`, and any displacement
distances `d₁, d₂ : ℝ`, `#(dispFiber P gp₁ d₁ ∩ dispFiber P gp₂ d₂) ≤ 2`. -/
theorem card_dispFiber_inter_of_rotCenter_ne_le_two (P : Finset ℝ²) {gp₁ gp₂ : RigidMotion}
    (hprop₁ : gp₁.proper = true) (hc₁ : gp₁.c ≠ 1)
    (hprop₂ : gp₂.proper = true) (hc₂ : gp₂.c ≠ 1)
    (hne : rotCenter gp₁ ≠ rotCenter gp₂) (d₁ d₂ : ℝ) :
    #(dispFiber P gp₁ d₁ ∩ dispFiber P gp₂ d₂) ≤ 2 := by
  classical
  let r₁ := d₁ / Real.sqrt (2 * (1 - gp₁.c))
  let r₂ := d₂ / Real.sqrt (2 * (1 - gp₂.c))
  have hsub : dispFiber P gp₁ d₁ ∩ dispFiber P gp₂ d₂ ⊆
      P.filter (fun p => dist (rotCenter gp₁) p = r₁ ∧ dist (rotCenter gp₂) p = r₂) := by
    intro p hp
    rcases Finset.mem_inter.mp hp with ⟨hp₁, hp₂⟩
    have hpP : p ∈ P := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1
    exact Finset.mem_filter.mpr ⟨hpP,
      dist_rotCenter_of_mem_dispFiber hprop₁ hc₁ hp₁,
      dist_rotCenter_of_mem_dispFiber hprop₂ hc₂ hp₂⟩
  exact (Finset.card_le_card hsub).trans (card_filter_dist_center_le_two P hne r₁ r₂)

/-- Global Two-Rotation Overlap Intersection Bound: for any two non-translation proper rigid motions
`gp₁, gp₂` with distinct rotation centers `rotCenter gp₁ ≠ rotCenter gp₂`,
`#(overlapSet P gp₁ ∩ overlapSet P gp₂) ≤ 2 * #(dispDistSet P gp₁) * #(dispDistSet P gp₂)`. -/
theorem card_overlapSet_inter_of_rotCenter_ne_le (P : Finset ℝ²) {gp₁ gp₂ : RigidMotion}
    (hprop₁ : gp₁.proper = true) (hc₁ : gp₁.c ≠ 1)
    (hprop₂ : gp₂.proper = true) (hc₂ : gp₂.c ≠ 1)
    (hne : rotCenter gp₁ ≠ rotCenter gp₂) :
    #(overlapSet P gp₁ ∩ overlapSet P gp₂) ≤
      2 * #(dispDistSet P gp₁) * #(dispDistSet P gp₂) := by
  classical
  have hsub : overlapSet P gp₁ ∩ overlapSet P gp₂ ⊆
      (dispDistSet P gp₁).biUnion (fun d₁ =>
        (dispDistSet P gp₂).biUnion (fun d₂ =>
          dispFiber P gp₁ d₁ ∩ dispFiber P gp₂ d₂)) := by
    intro p hp
    rcases Finset.mem_inter.mp hp with ⟨hp₁, hp₂⟩
    rw [Finset.mem_biUnion]
    refine ⟨dist p (gp₁.apply p), Finset.mem_image_of_mem _ hp₁, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨dist p (gp₂.apply p), Finset.mem_image_of_mem _ hp₂, ?_⟩
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hp₁, rfl⟩,
      Finset.mem_filter.mpr ⟨hp₂, rfl⟩⟩
  calc
    #(overlapSet P gp₁ ∩ overlapSet P gp₂)
      ≤ #((dispDistSet P gp₁).biUnion (fun d₁ =>
          (dispDistSet P gp₂).biUnion (fun d₂ =>
            dispFiber P gp₁ d₁ ∩ dispFiber P gp₂ d₂))) :=
        Finset.card_le_card hsub
    _ ≤ ∑ d₁ ∈ dispDistSet P gp₁,
          #((dispDistSet P gp₂).biUnion (fun d₂ =>
            dispFiber P gp₁ d₁ ∩ dispFiber P gp₂ d₂)) :=
        Finset.card_biUnion_le
    _ ≤ ∑ d₁ ∈ dispDistSet P gp₁, ∑ d₂ ∈ dispDistSet P gp₂,
          #(dispFiber P gp₁ d₁ ∩ dispFiber P gp₂ d₂) :=
        Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
    _ ≤ ∑ _d₁ ∈ dispDistSet P gp₁, ∑ _d₂ ∈ dispDistSet P gp₂, 2 :=
        Finset.sum_le_sum (fun d₁ _ => Finset.sum_le_sum (fun d₂ _ =>
          card_dispFiber_inter_of_rotCenter_ne_le_two P hprop₁ hc₁ hprop₂ hc₂ hne d₁ d₂))
    _ = 2 * #(dispDistSet P gp₁) * #(dispDistSet P gp₂) := by
      simp only [Finset.sum_const, smul_eq_mul]
      ring

/-- Pinned Two-Rotation Overlap Intersection Bound: any two distinct non-translation proper rigid
motions `gp₁ ≠ gp₂` mapping `p₁ ↦ p₃` (`p₁ ≠ p₃`) satisfy
`#(overlapSet P gp₁ ∩ overlapSet P gp₂) ≤ 2 * #(dispDistSet P gp₁) * #(dispDistSet P gp₂)`. -/
theorem card_overlapSet_inter_of_apply_eq_le (P : Finset ℝ²) {gp₁ gp₂ : RigidMotion}
    (hprop₁ : gp₁.proper = true) (hc₁ : gp₁.c ≠ 1)
    (hprop₂ : gp₂.proper = true) (hc₂ : gp₂.c ≠ 1)
    {p₁ p₃ : ℝ²} (hne13 : p₁ ≠ p₃)
    (hap₁ : gp₁.apply p₁ = p₃) (hap₂ : gp₂.apply p₁ = p₃)
    (hne_g : gp₁ ≠ gp₂) :
    #(overlapSet P gp₁ ∩ overlapSet P gp₂) ≤
      2 * #(dispDistSet P gp₁) * #(dispDistSet P gp₂) := by
  refine card_overlapSet_inter_of_rotCenter_ne_le P hprop₁ hc₁ hprop₂ hc₂ ?_
  intro hrot
  exact hne_g (eq_of_proper_of_apply_eq_of_rotCenter_eq hprop₁ hc₁ hprop₂ hc₂ hne13 hap₁ hap₂ hrot)

/-- Universal Elimination of `#(overlapSet P g)` in Off-Diagonal Pairs: for every rigid motion `g`,
`#(overlapSet P g) * (#(overlapSet P g) - 1) ≤
  #(dispDistSet P g) * (#(dispDistSet P g) - 1) + 2 * #(dispDistSet P g) * #(collPairs P g)`. -/
theorem mul_sub_one_overlapSet_le_dispDistSet_add_two_mul_collPairs
    (P : Finset ℝ²) (g : RigidMotion) :
    #(overlapSet P g) * (#(overlapSet P g) - 1) ≤
      #(dispDistSet P g) * (#(dispDistSet P g) - 1) +
        2 * #(dispDistSet P g) * #(collPairs P g) := by
  set s := #(overlapSet P g)
  set k := #(dispDistSet P g)
  set c := #(collPairs P g)
  have hks : k ≤ s := Finset.card_image_le
  have hlin := two_mul_sub_le_collPairs P g
  have hsq := sq_sub_card_le_card_dispDistSet_mul_collPairs P g
  change 2 * (s - k) ≤ c at hlin
  change (s - k) ^ 2 ≤ k * c at hsq
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · rw [hk0, Nat.sub_zero, zero_mul, Nat.le_zero, sq_eq_zero_iff] at hsq
    simp [hsq, hk0]
  · set m := s - k
    have hs_eq : s = k + m := (Nat.add_sub_of_le hks).symm
    have hs1_eq : k + m - 1 = (k - 1) + m := by omega
    change s * (s - 1) ≤ k * (k - 1) + 2 * k * c
    rw [hs_eq, hs1_eq]
    have hmul_le : (k - 1) * m ≤ k * m := Nat.mul_le_mul_right m (Nat.sub_le k 1)
    have h2km : 2 * k * m ≤ k * c := by
      calc
        2 * k * m = k * (2 * m) := by ring
        _ ≤ k * c := Nat.mul_le_mul_left k hlin
    calc
      (k + m) * (k - 1 + m)
        = k * (k - 1) + k * m + (k - 1) * m + m ^ 2 := by ring
      _ ≤ k * (k - 1) + k * m + k * m + m ^ 2 := by omega
      _ = k * (k - 1) + 2 * k * m + m ^ 2 := by ring
      _ ≤ k * (k - 1) + k * c + k * c := by omega
      _ = k * (k - 1) + 2 * k * c := by ring

/-- Unconditional Collision-Regime Lambda Sum Bound: for any finite set `G` of rigid motions all
sharing orientation `b` and satisfying `2 * #(dispDistSet P g) ≤ #(overlapSet P g)`, and any `2 ≤ #P`,
`∑ g ∈ G, motionLambdaHigh P b g ≤ 6 * #P * distinctDistances P`. -/
theorem sum_motionLambdaHigh_on_coll_le (P : Finset ℝ²) (G : Finset RigidMotion) (b : Bool)
    (hG : ∀ g ∈ G, g.proper = b) (hP : 2 ≤ #P)
    (hcoll : ∀ g ∈ G, 2 * #(dispDistSet P g) ≤ #(overlapSet P g)) :
    ∑ g ∈ G, motionLambdaHigh P b g ≤ 6 * (#P : ℝ) * (distinctDistances P : ℝ) := by
  have hNpos : 0 < (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) := by
    have h1 : 1 ≤ #P - 1 := by omega
    have h1R : (1 : ℝ) ≤ ((#P - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    have h2R : (2 : ℝ) ≤ (#P : ℝ) := by exact_mod_cast hP
    positivity
  have hterm : ∀ g ∈ G,
      motionLambdaHigh P b g ≤
        (2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          (#(collPairs P g) : ℝ) := by
    intro g hg
    unfold motionLambdaHigh
    by_cases hS0 : #(overlapSet P g) = 0
    · simp only [hS0, Nat.cast_zero, div_zero]
      positivity
    · have hSpos : (0 : ℝ) < #(overlapSet P g) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
      have hmul := mul_motionWeightHigh_le P b g
      have hsub_le : ((#(overlapSet P g) - 1 : ℕ) : ℝ) ≤ (#(overlapSet P g) : ℝ) := by
        exact_mod_cast Nat.sub_le (#(overlapSet P g)) 1
      have hcoll_le : (#(overlapSet P g) : ℝ) ≤ (#(collPairs P g) : ℝ) := by
        exact_mod_cast card_overlapSet_le_collPairs_of_two_mul_dispDistSet_le P g (hcoll g hg)
      have hle1 : (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) *
          (motionWeightHigh P b g / (#(overlapSet P g) : ℝ)) ≤
          2 * (distinctDistances P : ℝ) * (#(collPairs P g) : ℝ) := by
        rw [mul_div_assoc', div_le_iff₀ hSpos]
        calc
          (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHigh P b g
            ≤ 2 * (distinctDistances P : ℝ) *
                (#(overlapSet P g) : ℝ) * ((#(overlapSet P g) - 1 : ℕ) : ℝ) := hmul
          _ ≤ 2 * (distinctDistances P : ℝ) *
                (#(overlapSet P g) : ℝ) * (#(overlapSet P g) : ℝ) := by
              apply mul_le_mul_of_nonneg_left hsub_le (by positivity)
          _ ≤ 2 * (distinctDistances P : ℝ) *
                (#(overlapSet P g) : ℝ) * (#(collPairs P g) : ℝ) := by
              apply mul_le_mul_of_nonneg_left hcoll_le (by positivity)
          _ = 2 * (distinctDistances P : ℝ) * (#(collPairs P g) : ℝ) * (#(overlapSet P g) : ℝ) := by ring
      rw [div_mul_eq_mul_div, le_div_iff₀ hNpos]
      linarith
  have hsum_coll : (∑ g ∈ G, (#(collPairs P g) : ℝ)) ≤
      3 * (#P : ℝ) * ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ)) := by
    exact_mod_cast sum_card_collPairs_le P G b hG
  calc
    ∑ g ∈ G, motionLambdaHigh P b g
      ≤ ∑ g ∈ G, (2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          (#(collPairs P g) : ℝ) := Finset.sum_le_sum hterm
    _ = (2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          ∑ g ∈ G, (#(collPairs P g) : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ (2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          (3 * (#P : ℝ) * ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) := by
        apply mul_le_mul_of_nonneg_left hsum_coll (by positivity)
    _ = 6 * (#P : ℝ) * (distinctDistances P : ℝ) *
          (((#P : ℝ) * ((#P - 1 : ℕ) : ℝ)) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) := by ring
    _ = 6 * (#P : ℝ) * (distinctDistances P : ℝ) := by
        rw [div_self (ne_of_gt hNpos), mul_one]

/-- Single-Fiber Internal Distance Bound (proper case): for any non-translation proper rigid motion
`gp` (`gp.proper = true`, `gp.c ≠ 1`) and any displacement distance `d : ℝ`,
`#(dispFiber P gp d) - 1 ≤ 2 * distinctDistances (overlapSet P gp)`. -/
theorem card_dispFiber_sub_one_le_two_mul_distinctDistances_of_proper
    (P : Finset ℝ²) {gp : RigidMotion} (hprop : gp.proper = true) (hc : gp.c ≠ 1) (d : ℝ) :
    #(dispFiber P gp d) - 1 ≤ 2 * distinctDistances (overlapSet P gp) := by
  classical
  set F := dispFiber P gp d
  let S := overlapSet P gp
  by_cases hne : F.Nonempty
  · obtain ⟨p₀, hp₀F⟩ := hne
    have hp₀S : p₀ ∈ S := (Finset.mem_filter.mp hp₀F).1
    have hsub : F.erase p₀ ⊆
        (distanceSet S).biUnion (fun r => F.filter (fun p => dist p₀ p = r)) := by
      intro p hp
      rcases Finset.mem_erase.mp hp with ⟨hp_ne, hpF⟩
      have hpS : p ∈ S := (Finset.mem_filter.mp hpF).1
      rw [Finset.mem_biUnion]
      refine ⟨dist p₀ p, ?_, Finset.mem_filter.mpr ⟨hpF, rfl⟩⟩
      unfold distanceSet
      exact Finset.mem_image.mpr ⟨(p₀, p), Finset.mem_offDiag.mpr ⟨hp₀S, hpS, hp_ne.symm⟩, rfl⟩
    calc
      #F - 1 = #(F.erase p₀) := (Finset.card_erase_of_mem hp₀F).symm
      _ ≤ #((distanceSet S).biUnion (fun r => F.filter (fun p => dist p₀ p = r))) :=
          Finset.card_le_card hsub
      _ ≤ ∑ r ∈ distanceSet S, #(F.filter (fun p => dist p₀ p = r)) :=
          Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ distanceSet S, 2 :=
          Finset.sum_le_sum (fun r _ =>
            card_dispFiber_inter_internalDist_le_two P hprop hc hp₀S r d)
      _ = 2 * distinctDistances S := by
          unfold distinctDistances
          simp [mul_comm]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Collision-to-Internal-Distances Bound (proper case): for any non-translation proper rigid motion
`gp` (`gp.proper = true`, `gp.c ≠ 1`),
`#(collPairs P gp) ≤ 2 * #(overlapSet P gp) * distinctDistances (overlapSet P gp)`. -/
theorem card_collPairs_le_two_mul_overlapSet_mul_distinctDistances_of_proper
    (P : Finset ℝ²) {gp : RigidMotion} (hprop : gp.proper = true) (hc : gp.c ≠ 1) :
    #(collPairs P gp) ≤ 2 * #(overlapSet P gp) * distinctDistances (overlapSet P gp) := by
  rw [card_collPairs_eq_sum P gp]
  calc
    ∑ d ∈ dispDistSet P gp, #(dispFiber P gp d) * (#(dispFiber P gp d) - 1)
      ≤ ∑ d ∈ dispDistSet P gp,
          #(dispFiber P gp d) * (2 * distinctDistances (overlapSet P gp)) := by
        refine Finset.sum_le_sum fun d _ => Nat.mul_le_mul_left _ ?_
        exact card_dispFiber_sub_one_le_two_mul_distinctDistances_of_proper P hprop hc d
    _ = (∑ d ∈ dispDistSet P gp, #(dispFiber P gp d)) *
          (2 * distinctDistances (overlapSet P gp)) := (Finset.sum_mul _ _ _).symm
    _ = 2 * #(overlapSet P gp) * distinctDistances (overlapSet P gp) := by
        rw [sum_card_dispFiber P gp]
        ring

/-- Single-Fiber Internal Distance Bound (improper case): for any improper rigid motion
`gm` (`gm.proper = false`) and any displacement distance `d : ℝ`,
`#(dispFiber P gm d) - 1 ≤ 4 * distinctDistances (overlapSet P gm)`. -/
theorem card_dispFiber_sub_one_le_four_mul_distinctDistances_of_improper
    (P : Finset ℝ²) {gm : RigidMotion} (himp : gm.proper = false) (d : ℝ) :
    #(dispFiber P gm d) - 1 ≤ 4 * distinctDistances (overlapSet P gm) := by
  classical
  set F := dispFiber P gm d
  let S := overlapSet P gm
  by_cases hne : F.Nonempty
  · obtain ⟨p₀, hp₀F⟩ := hne
    have hp₀S : p₀ ∈ S := (Finset.mem_filter.mp hp₀F).1
    have hsub : F.erase p₀ ⊆
        (distanceSet S).biUnion (fun r => F.filter (fun p => dist p₀ p = r)) := by
      intro p hp
      rcases Finset.mem_erase.mp hp with ⟨hp_ne, hpF⟩
      have hpS : p ∈ S := (Finset.mem_filter.mp hpF).1
      rw [Finset.mem_biUnion]
      refine ⟨dist p₀ p, ?_, Finset.mem_filter.mpr ⟨hpF, rfl⟩⟩
      unfold distanceSet
      exact Finset.mem_image.mpr ⟨(p₀, p), Finset.mem_offDiag.mpr ⟨hp₀S, hpS, hp_ne.symm⟩, rfl⟩
    calc
      #F - 1 = #(F.erase p₀) := (Finset.card_erase_of_mem hp₀F).symm
      _ ≤ #((distanceSet S).biUnion (fun r => F.filter (fun p => dist p₀ p = r))) :=
          Finset.card_le_card hsub
      _ ≤ ∑ r ∈ distanceSet S, #(F.filter (fun p => dist p₀ p = r)) :=
          Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ distanceSet S, 4 :=
          Finset.sum_le_sum (fun r _ =>
            card_dispFiber_inter_internalDist_le_four_of_improper P himp p₀ r d)
      _ = 4 * distinctDistances S := by
          unfold distinctDistances
          simp [mul_comm]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Collision-to-Internal-Distances Bound (improper case): for any improper rigid motion
`gm` (`gm.proper = false`),
`#(collPairs P gm) ≤ 4 * #(overlapSet P gm) * distinctDistances (overlapSet P gm)`. -/
theorem card_collPairs_le_four_mul_overlapSet_mul_distinctDistances_of_improper
    (P : Finset ℝ²) {gm : RigidMotion} (himp : gm.proper = false) :
    #(collPairs P gm) ≤ 4 * #(overlapSet P gm) * distinctDistances (overlapSet P gm) := by
  rw [card_collPairs_eq_sum P gm]
  calc
    ∑ d ∈ dispDistSet P gm, #(dispFiber P gm d) * (#(dispFiber P gm d) - 1)
      ≤ ∑ d ∈ dispDistSet P gm,
          #(dispFiber P gm d) * (4 * distinctDistances (overlapSet P gm)) := by
        refine Finset.sum_le_sum fun d _ => Nat.mul_le_mul_left _ ?_
        exact card_dispFiber_sub_one_le_four_mul_distinctDistances_of_improper P himp d
    _ = (∑ d ∈ dispDistSet P gm, #(dispFiber P gm d)) *
          (4 * distinctDistances (overlapSet P gm)) := (Finset.sum_mul _ _ _).symm
    _ = 4 * #(overlapSet P gm) * distinctDistances (overlapSet P gm) := by
        rw [sum_card_dispFiber P gm]
        ring

/-- Pinned Fiber-Family Intersection Bound: for any two non-translation proper rigid motions
`gp₁, gp₂` mapping `p₁ ↦ p₃` (`p₁ ≠ p₃`) and any `d₁, d₂ : ℝ` with `(gp₁, d₁) ≠ (gp₂, d₂)`,
`#(dispFiber P gp₁ d₁ ∩ dispFiber P gp₂ d₂) ≤ 2`. -/
theorem card_dispFiber_inter_of_apply_eq_le_two (P : Finset ℝ²) {gp₁ gp₂ : RigidMotion}
    (hprop₁ : gp₁.proper = true) (hc₁ : gp₁.c ≠ 1)
    (hprop₂ : gp₂.proper = true) (hc₂ : gp₂.c ≠ 1)
    {p₁ p₃ : ℝ²} (hne13 : p₁ ≠ p₃)
    (hap₁ : gp₁.apply p₁ = p₃) (hap₂ : gp₂.apply p₁ = p₃)
    {d₁ d₂ : ℝ} (hne : (gp₁, d₁) ≠ (gp₂, d₂)) :
    #(dispFiber P gp₁ d₁ ∩ dispFiber P gp₂ d₂) ≤ 2 := by
  by_cases hg : gp₁ = gp₂
  · subst hg
    have hd : d₁ ≠ d₂ := fun hd => hne (Prod.ext rfl hd)
    have hempty : dispFiber P gp₁ d₁ ∩ dispFiber P gp₁ d₂ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hx₁, hx₂⟩
      exact hd ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
    rw [hempty]
    simp
  · refine card_dispFiber_inter_of_rotCenter_ne_le_two P hprop₁ hc₁ hprop₂ hc₂ ?_ d₁ d₂
    intro hrot
    exact hg (eq_of_proper_of_apply_eq_of_rotCenter_eq hprop₁ hc₁ hprop₂ hc₂ hne13 hap₁ hap₂ hrot)

/-- Fixed-Rotation-Center Overlap Sum Bound: for any finite set `G` of non-translation proper rigid
motions all sharing the same rotation center `O`,
`∑ gp ∈ G, #(overlapSet P gp) ≤ #P * (#P - 1)`. -/
theorem sum_card_overlapSet_of_rotCenter_eq_le (P : Finset ℝ²) (G : Finset RigidMotion)
    (O : ℝ²) (hG : ∀ gp ∈ G, gp.proper = true ∧ gp.c ≠ 1 ∧ rotCenter gp = O) :
    ∑ gp ∈ G, #(overlapSet P gp) ≤ #P * (#P - 1) := by
  classical
  let F := fun gp => (overlapSet P gp).image (fun p => (p, gp.apply p))
  have hsub : G.biUnion F ⊆ P.offDiag := by
    intro pq hpq
    rcases Finset.mem_biUnion.mp hpq with ⟨gp, _, hpF⟩
    rcases Finset.mem_image.mp hpF with ⟨p, hp, rfl⟩
    simp only [overlapSet, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.symm⟩
  have hdisj : (G : Set RigidMotion).PairwiseDisjoint F := by
    intro gp₁ hgp₁ gp₂ hgp₂ hne
    change Disjoint (F gp₁) (F gp₂)
    rw [Finset.disjoint_left]
    intro pq hpq₁ hpq₂
    rcases Finset.mem_image.mp hpq₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hpq₂ with ⟨p₂, _, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, hgp⟩
    have hne_p : p₂ ≠ gp₁.apply p₂ := (Finset.mem_filter.mp hp₁).2.2.symm
    rcases hG gp₁ hgp₁ with ⟨hb₁, hc₁, hr₁⟩
    rcases hG gp₂ hgp₂ with ⟨hb₂, hc₂, hr₂⟩
    exact hne (eq_of_proper_of_apply_eq_of_rotCenter_eq hb₁ hc₁ hb₂ hc₂ hne_p rfl hgp
      (hr₁.trans hr₂.symm))
  have hcard : ∀ gp ∈ G, #(overlapSet P gp) = #(F gp) := by
    intro gp _
    symm
    apply Finset.card_image_of_injective
    intro a₁ a₂ h
    exact (Prod.ext_iff.mp h).1
  calc
    ∑ gp ∈ G, #(overlapSet P gp)
      = ∑ gp ∈ G, #(F gp) := Finset.sum_congr rfl hcard
    _ = #(G.biUnion F) := (Finset.card_biUnion hdisj).symm
    _ ≤ #(P.offDiag) := Finset.card_le_card hsub
    _ = #P * (#P - 1) := by rw [Finset.offDiag_card, Nat.mul_sub_one]

/-- Fixed-Rotation-Center Total Weight Bound: for any finite set `G` of non-translation proper rigid
motions all sharing the same rotation center `O`,
`∑ gp ∈ G, motionWeightHigh P true gp ≤ #P * distinctDistances P`. -/
theorem sum_motionWeightHigh_of_rotCenter_eq_le (P : Finset ℝ²) (G : Finset RigidMotion)
    (O : ℝ²) (hG : ∀ gp ∈ G, gp.proper = true ∧ gp.c ≠ 1 ∧ rotCenter gp = O) :
    ∑ gp ∈ G, motionWeightHigh P true gp ≤ (#P : ℝ) * (distinctDistances P : ℝ) := by
  classical
  apply sum_motionWeightHigh_of_codeg_le P G true #P
  rintro ⟨p₁, p₂⟩ _
  have hsub : (G.filter (fun gp => p₁ ∈ overlapSet P gp ∧ p₂ ∈ overlapSet P gp)).image
      (fun gp => gp.apply p₁) ⊆ P := by
    intro p₃ hp₃
    rcases Finset.mem_image.mp hp₃ with ⟨gp, hgp, rfl⟩
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hgp).2.1).2.1
  have hinj : #(G.filter (fun gp => p₁ ∈ overlapSet P gp ∧ p₂ ∈ overlapSet P gp)) =
      #((G.filter (fun gp => p₁ ∈ overlapSet P gp ∧ p₂ ∈ overlapSet P gp)).image
        (fun gp => gp.apply p₁)) := by
    symm
    apply Finset.card_image_of_injOn
    intro gp₁ hgp₁ gp₂ hgp₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter] at hgp₁ hgp₂
    have hne_p : p₁ ≠ gp₁.apply p₁ := (Finset.mem_filter.mp hgp₁.2.1).2.2.symm
    rcases hG gp₁ hgp₁.1 with ⟨hb₁, hc₁, hr₁⟩
    rcases hG gp₂ hgp₂.1 with ⟨hb₂, hc₂, hr₂⟩
    exact eq_of_proper_of_apply_eq_of_rotCenter_eq hb₁ hc₁ hb₂ hc₂ hne_p rfl heq.symm
      (hr₁.trans hr₂.symm)
  rw [hinj]
  exact Finset.card_le_card hsub

/-- The agreement set of a proper motion `gp` and an improper motion `gm` inside `P`:
the set of points `p ∈ overlapSet P gp` where `gp.apply p = gm.apply p`. -/
noncomputable def agreementSet (P : Finset ℝ²) (gp gm : RigidMotion) : Finset ℝ² :=
  (overlapSet P gp).filter fun p => gp.apply p = gm.apply p

theorem agreementSet_subset_overlapSet_left (P : Finset ℝ²) (gp gm : RigidMotion) :
    agreementSet P gp gm ⊆ overlapSet P gp :=
  Finset.filter_subset _ _

theorem agreementSet_subset_overlapSet_right (P : Finset ℝ²) (gp gm : RigidMotion) :
    agreementSet P gp gm ⊆ overlapSet P gm := by
  intro p hp
  simp only [agreementSet, overlapSet, Finset.mem_filter] at hp ⊢
  rw [← hp.2]
  exact hp.1

/-- Agreement Clique Internal Distance Bound (left version): for any non-translation proper motion
`gp` (`gp.proper = true`, `gp.c ≠ 1`) and any improper motion `gm` (`gm.proper = false`),
`#(agreementSet P gp gm) - 1 ≤ 2 * distinctDistances (overlapSet P gp)`. -/
theorem card_agreementSet_sub_one_le_two_mul_distinctDistances_left
    (P : Finset ℝ²) {gp gm : RigidMotion}
    (hprop : gp.proper = true) (hc : gp.c ≠ 1) (himp : gm.proper = false) :
    #(agreementSet P gp gm) - 1 ≤ 2 * distinctDistances (overlapSet P gp) := by
  classical
  set A := agreementSet P gp gm
  let S := overlapSet P gp
  by_cases hne : A.Nonempty
  · obtain ⟨p₀, hp₀A⟩ := hne
    have hp₀S : p₀ ∈ S := agreementSet_subset_overlapSet_left P gp gm hp₀A
    have hsub : A.erase p₀ ⊆
        (distanceSet S).biUnion (fun r => A.filter (fun p => dist p₀ p = r)) := by
      intro p hp
      rcases Finset.mem_erase.mp hp with ⟨hp_ne, hpA⟩
      have hpS : p ∈ S := agreementSet_subset_overlapSet_left P gp gm hpA
      rw [Finset.mem_biUnion]
      refine ⟨dist p₀ p, ?_, Finset.mem_filter.mpr ⟨hpA, rfl⟩⟩
      unfold distanceSet
      exact Finset.mem_image.mpr ⟨(p₀, p), Finset.mem_offDiag.mpr ⟨hp₀S, hpS, hp_ne.symm⟩, rfl⟩
    have hfilter_eq : ∀ r : ℝ,
        A.filter (fun p => dist p₀ p = r) =
          (overlapSet P gp).filter (fun p => gp.apply p = gm.apply p ∧ dist p₀ p = r) := by
      intro r
      ext p
      simp only [A, agreementSet, Finset.mem_filter, and_assoc]
    calc
      #A - 1 = #(A.erase p₀) := (Finset.card_erase_of_mem hp₀A).symm
      _ ≤ #((distanceSet S).biUnion (fun r => A.filter (fun p => dist p₀ p = r))) :=
          Finset.card_le_card hsub
      _ ≤ ∑ r ∈ distanceSet S, #(A.filter (fun p => dist p₀ p = r)) :=
          Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ distanceSet S, 2 := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [hfilter_eq r]
          exact card_agreement_inter_internalDist_le_two P hprop hc himp p₀ r
      _ = 2 * distinctDistances S := by
          unfold distinctDistances
          simp [mul_comm]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Agreement Clique Internal Distance Bound (right version): for any non-translation proper motion
`gp` (`gp.proper = true`, `gp.c ≠ 1`) and any improper motion `gm` (`gm.proper = false`),
`#(agreementSet P gp gm) - 1 ≤ 2 * distinctDistances (overlapSet P gm)`. -/
theorem card_agreementSet_sub_one_le_two_mul_distinctDistances_right
    (P : Finset ℝ²) {gp gm : RigidMotion}
    (hprop : gp.proper = true) (hc : gp.c ≠ 1) (himp : gm.proper = false) :
    #(agreementSet P gp gm) - 1 ≤ 2 * distinctDistances (overlapSet P gm) := by
  classical
  set A := agreementSet P gp gm
  let S := overlapSet P gm
  by_cases hne : A.Nonempty
  · obtain ⟨p₀, hp₀A⟩ := hne
    have hp₀S : p₀ ∈ S := agreementSet_subset_overlapSet_right P gp gm hp₀A
    have hsub : A.erase p₀ ⊆
        (distanceSet S).biUnion (fun r => A.filter (fun p => dist p₀ p = r)) := by
      intro p hp
      rcases Finset.mem_erase.mp hp with ⟨hp_ne, hpA⟩
      have hpS : p ∈ S := agreementSet_subset_overlapSet_right P gp gm hpA
      rw [Finset.mem_biUnion]
      refine ⟨dist p₀ p, ?_, Finset.mem_filter.mpr ⟨hpA, rfl⟩⟩
      unfold distanceSet
      exact Finset.mem_image.mpr ⟨(p₀, p), Finset.mem_offDiag.mpr ⟨hp₀S, hpS, hp_ne.symm⟩, rfl⟩
    have hfilter_eq : ∀ r : ℝ,
        A.filter (fun p => dist p₀ p = r) =
          (overlapSet P gp).filter (fun p => gp.apply p = gm.apply p ∧ dist p₀ p = r) := by
      intro r
      ext p
      simp only [A, agreementSet, Finset.mem_filter, and_assoc]
    calc
      #A - 1 = #(A.erase p₀) := (Finset.card_erase_of_mem hp₀A).symm
      _ ≤ #((distanceSet S).biUnion (fun r => A.filter (fun p => dist p₀ p = r))) :=
          Finset.card_le_card hsub
      _ ≤ ∑ r ∈ distanceSet S, #(A.filter (fun p => dist p₀ p = r)) :=
          Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ distanceSet S, 2 := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [hfilter_eq r]
          exact card_agreement_inter_internalDist_le_two P hprop hc himp p₀ r
      _ = 2 * distinctDistances S := by
          unfold distinctDistances
          simp [mul_comm]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Agreement Clique Displacement Bound: for any non-translation proper motion `gp`
(`gp.proper = true`, `gp.c ≠ 1`) and any improper motion `gm` (`gm.proper = false`),
`#(agreementSet P gp gm) ≤ 4 * min #(dispDistSet P gp) #(dispDistSet P gm)`. -/
theorem card_agreementSet_le_four_mul_dispDistSet
    (P : Finset ℝ²) {gp gm : RigidMotion}
    (hprop : gp.proper = true) (hc : gp.c ≠ 1) (himp : gm.proper = false) :
    #(agreementSet P gp gm) ≤ 4 * min #(dispDistSet P gp) #(dispDistSet P gm) := by
  classical
  have hleft : #(agreementSet P gp gm) ≤ 4 * #(dispDistSet P gp) := by
    have hsub : agreementSet P gp gm ⊆
        (dispDistSet P gp).biUnion (fun d => dispFiber P gp d ∩ dispFiber P gm d) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_gp, heq⟩
      have hp_gm : p ∈ overlapSet P gm := agreementSet_subset_overlapSet_right P gp gm hp
      rw [Finset.mem_biUnion]
      refine ⟨dist p (gp.apply p), Finset.mem_image_of_mem _ hp_gp, ?_⟩
      refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hp_gp, rfl⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨hp_gm, by rw [← heq]⟩
    calc
      #(agreementSet P gp gm)
        ≤ #((dispDistSet P gp).biUnion (fun d => dispFiber P gp d ∩ dispFiber P gm d)) :=
          Finset.card_le_card hsub
      _ ≤ ∑ d ∈ dispDistSet P gp, #(dispFiber P gp d ∩ dispFiber P gm d) :=
          Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ dispDistSet P gp, 4 :=
          Finset.sum_le_sum fun d _ =>
            card_dispFiber_proper_inter_improper_le_four P hprop hc himp d d
      _ = 4 * #(dispDistSet P gp) := by simp [mul_comm]
  have hright : #(agreementSet P gp gm) ≤ 4 * #(dispDistSet P gm) := by
    have hsub : agreementSet P gp gm ⊆
        (dispDistSet P gm).biUnion (fun d => dispFiber P gp d ∩ dispFiber P gm d) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_gp, heq⟩
      have hp_gm : p ∈ overlapSet P gm := agreementSet_subset_overlapSet_right P gp gm hp
      rw [Finset.mem_biUnion]
      refine ⟨dist p (gm.apply p), Finset.mem_image_of_mem _ hp_gm, ?_⟩
      refine Finset.mem_inter.mpr ⟨?_, Finset.mem_filter.mpr ⟨hp_gm, rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨hp_gp, by rw [heq]⟩
    calc
      #(agreementSet P gp gm)
        ≤ #((dispDistSet P gm).biUnion (fun d => dispFiber P gp d ∩ dispFiber P gm d)) :=
          Finset.card_le_card hsub
      _ ≤ ∑ d ∈ dispDistSet P gm, #(dispFiber P gp d ∩ dispFiber P gm d) :=
          Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ dispDistSet P gm, 4 :=
          Finset.sum_le_sum fun d _ =>
            card_dispFiber_proper_inter_improper_le_four P hprop hc himp d d
      _ = 4 * #(dispDistSet P gm) := by simp [mul_comm]
  rcases min_cases #(dispDistSet P gp) #(dispDistSet P gm) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin]; exact hleft
  · rw [hmin]; exact hright

/-- Since `overlapSet P g ⊆ P`, `distinctDistances (overlapSet P g) ≤ distinctDistances P`. -/
theorem distinctDistances_overlapSet_le_distinctDistances (P : Finset ℝ²) (g : RigidMotion) :
    distinctDistances (overlapSet P g) ≤ distinctDistances P := by
  unfold distinctDistances distanceSet
  apply Finset.card_le_card
  intro r hr
  rcases Finset.mem_image.mp hr with ⟨pq, hpq, rfl⟩
  simp only [overlapSet, Finset.mem_offDiag, Finset.mem_filter] at hpq
  exact Finset.mem_image.mpr ⟨pq, Finset.mem_offDiag.mpr ⟨hpq.1.1, hpq.2.1.1, hpq.2.2⟩, rfl⟩

/-- Universal Pointwise Bound on `motionLambdaHigh`: for every rigid motion `g`,
`#P * (#P - 1) * (motionLambdaHigh P b g) ^ 2 ≤ 2 * (distinctDistances P) ^ 2`
regardless of the overlap size `#(overlapSet P g)`. -/
theorem sq_motionLambdaHigh_le (P : Finset ℝ²) (b : Bool) (g : RigidMotion) :
    (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * (motionLambdaHigh P b g) ^ 2 ≤
      2 * (distinctDistances P : ℝ) ^ 2 := by
  unfold motionLambdaHigh
  by_cases hS0 : #(overlapSet P g) = 0
  · simp [hS0]
  · have hSpos : (0 : ℝ) < #(overlapSet P g) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
    have hmul := mul_motionWeightHigh_le P b g
    have hsub_le : ((#(overlapSet P g) - 1 : ℕ) : ℝ) ≤ (#(overlapSet P g) : ℝ) := by
      exact_mod_cast Nat.sub_le (#(overlapSet P g)) 1
    have hmul' : (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHigh P b g ≤
        2 * (distinctDistances P : ℝ) * (#(overlapSet P g) : ℝ) ^ 2 := by
      calc
        (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHigh P b g
          ≤ 2 * (distinctDistances P : ℝ) *
              (#(overlapSet P g) : ℝ) * ((#(overlapSet P g) - 1 : ℕ) : ℝ) := hmul
        _ ≤ 2 * (distinctDistances P : ℝ) *
              (#(overlapSet P g) : ℝ) * (#(overlapSet P g) : ℝ) := by
            apply mul_le_mul_of_nonneg_left hsub_le (by positivity)
        _ = 2 * (distinctDistances P : ℝ) * (#(overlapSet P g) : ℝ) ^ 2 := by ring
    have hW_le : motionWeightHigh P b g ≤ (distinctDistances P : ℝ) := by
      refine (motionWeightHigh_le_distinctDistances_overlapSet P b g).trans ?_
      exact_mod_cast distinctDistances_overlapSet_le_distinctDistances P g
    have hprod : (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * (motionWeightHigh P b g) ^ 2 ≤
        2 * (distinctDistances P : ℝ) ^ 2 * (#(overlapSet P g) : ℝ) ^ 2 := by
      calc
        (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * (motionWeightHigh P b g) ^ 2
          = ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHigh P b g) * motionWeightHigh P b g := by ring
        _ ≤ (2 * (distinctDistances P : ℝ) * (#(overlapSet P g) : ℝ) ^ 2) *
              (distinctDistances P : ℝ) :=
            mul_le_mul hmul' hW_le (motionWeightHigh_nonneg P b g) (by positivity)
        _ = 2 * (distinctDistances P : ℝ) ^ 2 * (#(overlapSet P g) : ℝ) ^ 2 := by ring
    rw [div_pow, mul_div_assoc', div_le_iff₀ (pow_pos hSpos 2)]
    exact hprod

/-- For any improper rigid motion `gm` (`gm.proper = false`) and any two points `x, y : ℝ²` with
`dispVec gm x = dispVec gm y`, the linear part `(gm.c, gm.s)` satisfies
`((y 0 - x 0)^2 + (y 1 - x 1)^2) * gm.c = (y 0 - x 0)^2 - (y 1 - x 1)^2` and
`((y 0 - x 0)^2 + (y 1 - x 1)^2) * gm.s = 2 * (y 0 - x 0) * (y 1 - x 1)`. -/
theorem improper_c_s_of_dispVec_eq {gm : RigidMotion} (himp : gm.proper = false)
    {x y : ℝ²} (h : dispVec gm x = dispVec gm y) :
    ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) * gm.c = (y 0 - x 0) ^ 2 - (y 1 - x 1) ^ 2 ∧
      ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) * gm.s = 2 * (y 0 - x 0) * (y 1 - x 1) := by
  have h0 : dispVec gm x 0 = dispVec gm y 0 := congrArg (fun v => v 0) h
  have h1 : dispVec gm x 1 = dispVec gm y 1 := congrArg (fun v => v 1) h
  simp only [dispVec_apply, RigidMotion.apply, himp, Bool.false_eq_true, ↓reduceIte,
    mkPt_zero, mkPt_one] at h0 h1
  constructor
  · linear_combination -(y 0 - x 0) * h0 + (y 1 - x 1) * h1
  · linear_combination -(y 1 - x 1) * h0 - (y 0 - x 0) * h1

/-- Global Same-Vector Linear Uniqueness for Improper Motions: if two improper motions `gm₁, gm₂`
both have `dispVec gmᵢ x = dispVec gmᵢ y` for some pair of distinct points `x ≠ y`, then they have
the exact same linear part `(gm₁.c, gm₁.s) = (gm₂.c, gm₂.s)`. -/
theorem linear_eq_of_improper_of_dispVec_eq {gm₁ gm₂ : RigidMotion}
    (himp₁ : gm₁.proper = false) (himp₂ : gm₂.proper = false)
    {x y : ℝ²} (hne : x ≠ y)
    (h₁ : dispVec gm₁ x = dispVec gm₁ y) (h₂ : dispVec gm₂ x = dispVec gm₂ y) :
    gm₁.c = gm₂.c ∧ gm₁.s = gm₂.s := by
  have hpos : 0 < (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := by
    have hd : 0 < dist y x ^ 2 := sq_pos_of_pos (dist_pos.mpr hne.symm)
    rw [dist_sq_eq] at hd
    exact hd
  rcases improper_c_s_of_dispVec_eq himp₁ h₁ with ⟨hc₁, hs₁⟩
  rcases improper_c_s_of_dispVec_eq himp₂ h₂ with ⟨hc₂, hs₂⟩
  exact ⟨mul_left_cancel₀ (ne_of_gt hpos) (hc₁.trans hc₂.symm),
    mul_left_cancel₀ (ne_of_gt hpos) (hs₁.trans hs₂.symm)⟩

/-- Same-Vector Motion Uniqueness: if two improper motions `gm₁, gm₂` agree at a point `p₁` and both
satisfy `dispVec gmᵢ x = dispVec gmᵢ y` for some `x ≠ y`, then `gm₁ = gm₂`. -/
theorem eq_of_improper_of_apply_eq_of_dispVec_eq {gm₁ gm₂ : RigidMotion}
    (himp₁ : gm₁.proper = false) (himp₂ : gm₂.proper = false)
    {p₁ x y : ℝ²} (hap : gm₁.apply p₁ = gm₂.apply p₁) (hne : x ≠ y)
    (h₁ : dispVec gm₁ x = dispVec gm₁ y) (h₂ : dispVec gm₂ x = dispVec gm₂ y) :
    gm₁ = gm₂ := by
  rcases linear_eq_of_improper_of_dispVec_eq himp₁ himp₂ hne h₁ h₂ with ⟨hc, hs⟩
  exact RigidMotion.eq_of_linear_eq_of_apply_eq (himp₁.trans himp₂.symm) hc hs hap

/-- For any improper rigid motion `gm` (`gm.proper = false`) and any two points `p₁, x : ℝ²`,
setting `w := dispVec gm x - dispVec gm p₁`, we have `R_gm w = -w`, so
`(w 0 ^ 2 + w 1 ^ 2) * gm.c = w 1 ^ 2 - w 0 ^ 2` and
`(w 0 ^ 2 + w 1 ^ 2) * gm.s = -2 * w 0 * w 1`. -/
theorem improper_c_s_of_dispVec_sub {gm : RigidMotion} (himp : gm.proper = false) (p₁ x : ℝ²) :
    let w : ℝ² := dispVec gm x - dispVec gm p₁
    (w 0 ^ 2 + w 1 ^ 2) * gm.c = w 1 ^ 2 - w 0 ^ 2 ∧
      (w 0 ^ 2 + w 1 ^ 2) * gm.s = -2 * w 0 * w 1 := by
  intro w
  have hw0 : w 0 = (gm.c - 1) * (x 0 - p₁ 0) + gm.s * (x 1 - p₁ 1) := by
    change dispVec gm x 0 - dispVec gm p₁ 0 = _
    simp only [dispVec_apply, RigidMotion.apply, himp, Bool.false_eq_true, ↓reduceIte, mkPt_zero]
    ring
  have hw1 : w 1 = gm.s * (x 0 - p₁ 0) - (gm.c + 1) * (x 1 - p₁ 1) := by
    change dispVec gm x 1 - dispVec gm p₁ 1 = _
    simp only [dispVec_apply, RigidMotion.apply, himp, Bool.false_eq_true, ↓reduceIte, mkPt_one]
    ring
  have hrel1 : (gm.c + 1) * w 0 + gm.s * w 1 = 0 := by
    rw [hw0, hw1]
    linear_combination (x 0 - p₁ 0) * gm.unit_norm
  have hrel2 : gm.s * w 0 + (1 - gm.c) * w 1 = 0 := by
    rw [hw0, hw1]
    linear_combination (x 1 - p₁ 1) * gm.unit_norm
  constructor
  · linear_combination w 0 * hrel1 - w 1 * hrel2
  · linear_combination w 1 * hrel1 + w 0 * hrel2

/-- Displacement-Vector Uniqueness for Improper Motions: if two improper motions `gm₁, gm₂` both map
`p₁ ↦ p₃` and share a displacement vector `dispVec gm₁ x₁ = dispVec gm₂ x₂ = v` with `v ≠ p₃ - p₁`,
then `gm₁ = gm₂`. -/
theorem eq_of_improper_of_apply_eq_of_dispVec_eq_ne {gm₁ gm₂ : RigidMotion}
    (himp₁ : gm₁.proper = false) (himp₂ : gm₂.proper = false)
    {p₁ p₃ x₁ x₂ : ℝ²} (hap₁ : gm₁.apply p₁ = p₃) (hap₂ : gm₂.apply p₁ = p₃)
    (hv : dispVec gm₁ x₁ = dispVec gm₂ x₂) (hne : dispVec gm₁ x₁ ≠ p₃ - p₁) :
    gm₁ = gm₂ := by
  have hp1_1 : dispVec gm₁ p₁ = p₃ - p₁ := by
    ext i; simp [dispVec, hap₁]
  have hp1_2 : dispVec gm₂ p₁ = p₃ - p₁ := by
    ext i; simp [dispVec, hap₂]
  let w : ℝ² := dispVec gm₁ x₁ - dispVec gm₁ p₁
  have hw_eq : dispVec gm₂ x₂ - dispVec gm₂ p₁ = w := by
    dsimp [w]
    rw [hv, hp1_1, hp1_2]
  have hw_pos : 0 < w 0 ^ 2 + w 1 ^ 2 := by
    have hd : 0 < dist (dispVec gm₁ x₁) (p₃ - p₁) ^ 2 :=
      sq_pos_of_pos (dist_pos.mpr hne)
    rw [dist_sq_eq, ← hp1_1] at hd
    exact hd
  rcases improper_c_s_of_dispVec_sub himp₁ p₁ x₁ with ⟨hc₁, hs₁⟩
  rcases improper_c_s_of_dispVec_sub himp₂ p₁ x₂ with ⟨hc₂, hs₂⟩
  dsimp only at hc₁ hs₁ hc₂ hs₂
  rw [hw_eq] at hc₂ hs₂
  have hc : gm₁.c = gm₂.c := mul_left_cancel₀ (ne_of_gt hw_pos) (hc₁.trans hc₂.symm)
  have hs : gm₁.s = gm₂.s := mul_left_cancel₀ (ne_of_gt hw_pos) (hs₁.trans hs₂.symm)
  exact RigidMotion.eq_of_linear_eq_of_apply_eq (himp₁.trans himp₂.symm) hc hs (hap₁.trans hap₂.symm)

open Classical in
/-- The set of displacement vectors of `overlapSet P g` excluding `p₃ - p₁`. -/
noncomputable def dispVecSetErase (P : Finset ℝ²) (p₁ p₃ : ℝ²) (g : RigidMotion) : Finset ℝ² :=
  ((overlapSet P g).image (dispVec g)).erase (p₃ - p₁)

/-- For any rigid motion `g`, `dispVecSetErase P p₁ p₃ g` is a subset of the difference set
`(P.offDiag).image (fun pq => pq.2 - pq.1)`. -/
theorem dispVecSetErase_subset_diffSet (P : Finset ℝ²) (p₁ p₃ : ℝ²) (g : RigidMotion) :
    dispVecSetErase P p₁ p₃ g ⊆ (P.offDiag).image (fun pq => pq.2 - pq.1) := by
  classical
  intro v hv
  rcases Finset.mem_image.mp (Finset.mem_erase.mp hv).2 with ⟨x, hx, rfl⟩
  simp only [overlapSet, Finset.mem_filter] at hx
  refine Finset.mem_image.mpr ⟨(x, g.apply x), ?_, ?_⟩
  · exact Finset.mem_offDiag.mpr ⟨hx.1, hx.2.1, hx.2.2.symm⟩
  · ext i; simp [dispVec]

/-- For any rigid motion `g`, `#(dispDistSet P g) - 1 ≤ #(dispVecSetErase P p₁ p₃ g)`. -/
theorem card_dispDistSet_sub_one_le_card_dispVecSetErase (P : Finset ℝ²) (p₁ p₃ : ℝ²)
    (g : RigidMotion) :
    #(dispDistSet P g) - 1 ≤ #(dispVecSetErase P p₁ p₃ g) := by
  classical
  have hsub : dispDistSet P g ⊆
      ((overlapSet P g).image (dispVec g)).image (fun v => dist (0 : ℝ²) v) := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨x, hx, rfl⟩
    refine Finset.mem_image.mpr ⟨dispVec g x, Finset.mem_image_of_mem _ hx, ?_⟩
    have hsq : dist (0 : ℝ²) (dispVec g x) ^ 2 = dist x (g.apply x) ^ 2 := by
      rw [dist_sq_eq, dist_sq_eq]
      simp only [dispVec_apply, PiLp.zero_apply]
      ring
    nlinarith [dist_nonneg (x := (0 : ℝ²)) (y := dispVec g x),
      dist_nonneg (x := x) (y := g.apply x)]
  have hle1 : #(dispDistSet P g) ≤ #((overlapSet P g).image (dispVec g)) :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hle2 : #((overlapSet P g).image (dispVec g)) - 1 ≤ #(dispVecSetErase P p₁ p₃ g) := by
    unfold dispVecSetErase
    exact Finset.pred_card_le_card_erase
  omega

/-- Displacement-Vector Disjointness on `G^-(p₁, p₃)`: for any finite set `G` of improper motions
and any `p₁, p₃ : ℝ²`, the sets `dispVecSetErase P p₁ p₃ gm` are pairwise disjoint across
`gm ∈ G.filter (fun gm => gm.apply p₁ = p₃)`. -/
theorem pairwiseDisjoint_dispVecSetErase_of_improper (P : Finset ℝ²) (G : Finset RigidMotion)
    (hG : ∀ gm ∈ G, gm.proper = false) (p₁ p₃ : ℝ²) :
    ((G.filter (fun gm => gm.apply p₁ = p₃) : Finset RigidMotion) : Set RigidMotion).PairwiseDisjoint
      (dispVecSetErase P p₁ p₃) := by
  classical
  intro gm₁ hgm₁ gm₂ hgm₂ hne
  change Disjoint (dispVecSetErase P p₁ p₃ gm₁) (dispVecSetErase P p₁ p₃ gm₂)
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rcases Finset.mem_erase.mp hv₁ with ⟨hv_ne, hv_im₁⟩
  rcases Finset.mem_image.mp hv_im₁ with ⟨x₁, _, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_erase.mp hv₂).2 with ⟨x₂, _, hv_eq⟩
  simp only [Finset.mem_coe, Finset.mem_filter] at hgm₁ hgm₂
  exact hne (eq_of_improper_of_apply_eq_of_dispVec_eq_ne
    (hG gm₁ hgm₁.1) (hG gm₂ hgm₂.1) hgm₁.2 hgm₂.2 hv_eq.symm hv_ne)

/-- Difference-Set Bound on Pinned Improper Displacement Distances: for any finite set `G` of
improper motions and any `p₁, p₃ : ℝ²`,
`∑ gm ∈ G.filter (fun gm => gm.apply p₁ = p₃), (#(dispDistSet P gm) - 1) ≤ #((P.offDiag).image (fun pq => pq.2 - pq.1))`. -/
theorem sum_dispDistSet_sub_one_le_card_diffSet_of_improper (P : Finset ℝ²) (G : Finset RigidMotion)
    (hG : ∀ gm ∈ G, gm.proper = false) (p₁ p₃ : ℝ²) :
    ∑ gm ∈ G.filter (fun gm => gm.apply p₁ = p₃), (#(dispDistSet P gm) - 1) ≤
      #((P.offDiag).image (fun pq => pq.2 - pq.1)) := by
  classical
  let G13 := G.filter (fun gm => gm.apply p₁ = p₃)
  have hdisj := pairwiseDisjoint_dispVecSetErase_of_improper P G hG p₁ p₃
  have hsub : G13.biUnion (dispVecSetErase P p₁ p₃) ⊆
      (P.offDiag).image (fun pq => pq.2 - pq.1) := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨gm, _, hvg⟩
    exact dispVecSetErase_subset_diffSet P p₁ p₃ gm hvg
  calc
    ∑ gm ∈ G13, (#(dispDistSet P gm) - 1)
      ≤ ∑ gm ∈ G13, #(dispVecSetErase P p₁ p₃ gm) :=
        Finset.sum_le_sum fun gm _ => card_dispDistSet_sub_one_le_card_dispVecSetErase P p₁ p₃ gm
    _ = #(G13.biUnion (dispVecSetErase P p₁ p₃)) := (Finset.card_biUnion hdisj).symm
    _ ≤ #((P.offDiag).image (fun pq => pq.2 - pq.1)) := Finset.card_le_card hsub

open Classical in
/-- The set of ordered pairs `(x, y) ∈ (overlapSet P g).offDiag` sharing the same displacement
vector `dispVec g x = dispVec g y`. -/
noncomputable def sameVecPairs (P : Finset ℝ²) (g : RigidMotion) : Finset (ℝ² × ℝ²) :=
  (overlapSet P g).offDiag.filter (fun xy => dispVec g xy.1 = dispVec g xy.2)

theorem sameVecPairs_subset_offDiag (P : Finset ℝ²) (g : RigidMotion) :
    sameVecPairs P g ⊆ P.offDiag := by
  intro xy hxy
  simp only [sameVecPairs, overlapSet, Finset.mem_filter, Finset.mem_offDiag] at hxy ⊢
  exact ⟨hxy.1.1.1, hxy.1.2.1.1, hxy.1.2.2⟩

/-- Same-Vector Collision Disjointness on `G^-(p₁, p₃)`: for any finite set `G` of improper motions
and any `p₁, p₃ : ℝ²`, the sets `sameVecPairs P gm` are pairwise disjoint across
`gm ∈ G.filter (fun gm => gm.apply p₁ = p₃)`. -/
theorem pairwiseDisjoint_sameVecPairs_of_improper (P : Finset ℝ²) (G : Finset RigidMotion)
    (hG : ∀ gm ∈ G, gm.proper = false) (p₁ p₃ : ℝ²) :
    ((G.filter (fun gm => gm.apply p₁ = p₃) : Finset RigidMotion) : Set RigidMotion).PairwiseDisjoint
      (sameVecPairs P) := by
  classical
  intro gm₁ hgm₁ gm₂ hgm₂ hne
  change Disjoint (sameVecPairs P gm₁) (sameVecPairs P gm₂)
  rw [Finset.disjoint_left]
  intro xy hxy₁ hxy₂
  simp only [sameVecPairs, Finset.mem_filter, Finset.mem_offDiag] at hxy₁ hxy₂
  simp only [Finset.mem_coe, Finset.mem_filter] at hgm₁ hgm₂
  exact hne (eq_of_improper_of_apply_eq_of_dispVec_eq
    (hG gm₁ hgm₁.1) (hG gm₂ hgm₂.1) (hgm₁.2.trans hgm₂.2.symm) hxy₁.1.2.2 hxy₁.2 hxy₂.2)

/-- For any finite set `G` of improper motions and any `p₁, p₃ : ℝ²`,
`∑ gm ∈ G.filter (fun gm => gm.apply p₁ = p₃), #(sameVecPairs P gm) ≤ #P * (#P - 1)`. -/
theorem sum_card_sameVecPairs_given_first_third_le (P : Finset ℝ²) (G : Finset RigidMotion)
    (hG : ∀ gm ∈ G, gm.proper = false) (p₁ p₃ : ℝ²) :
    ∑ gm ∈ G.filter (fun gm => gm.apply p₁ = p₃), #(sameVecPairs P gm) ≤ #P * (#P - 1) := by
  classical
  let G13 := G.filter (fun gm => gm.apply p₁ = p₃)
  have hdisj := pairwiseDisjoint_sameVecPairs_of_improper P G hG p₁ p₃
  have hsub : G13.biUnion (sameVecPairs P) ⊆ P.offDiag := by
    intro xy hxy
    rcases Finset.mem_biUnion.mp hxy with ⟨gm, _, hxyg⟩
    exact sameVecPairs_subset_offDiag P gm hxyg
  calc
    ∑ gm ∈ G13, #(sameVecPairs P gm)
      = #(G13.biUnion (sameVecPairs P)) := (Finset.card_biUnion hdisj).symm
    _ ≤ #(P.offDiag) := Finset.card_le_card hsub
    _ = #P * (#P - 1) := by rw [Finset.offDiag_card, Nat.mul_sub_one]

open Classical in
/-- Ordered pairs in `dispFiber P g d` sharing the same displacement vector. -/
noncomputable def sameVecPairsAtDist (P : Finset ℝ²) (g : RigidMotion) (d : ℝ) :
    Finset (ℝ² × ℝ²) :=
  (collPairsAtDist P g d).filter (fun xy => dispVec g xy.1 = dispVec g xy.2)

theorem dist_apply_eq_of_dispVec_eq {g : RigidMotion} {x y : ℝ²}
    (h : dispVec g x = dispVec g y) :
    dist x (g.apply x) = dist y (g.apply y) := by
  have hx0 : g.apply x 0 - x 0 = g.apply y 0 - y 0 := by
    simpa [dispVec_apply] using congr_arg (fun v : ℝ² => v 0) h
  have hx1 : g.apply x 1 - x 1 = g.apply y 1 - y 1 := by
    simpa [dispVec_apply] using congr_arg (fun v : ℝ² => v 1) h
  have hsq : dist x (g.apply x) ^ 2 = dist y (g.apply y) ^ 2 := by
    rw [dist_sq_eq, dist_sq_eq]
    linear_combination -((x 0 - g.apply x 0) + (y 0 - g.apply y 0)) * hx0 -
      ((x 1 - g.apply x 1) + (y 1 - g.apply y 1)) * hx1
  nlinarith [dist_nonneg (x := x) (y := g.apply x), dist_nonneg (x := y) (y := g.apply y)]

theorem sameVecPairs_eq_biUnion (P : Finset ℝ²) (g : RigidMotion) :
    sameVecPairs P g = (dispDistSet P g).biUnion (sameVecPairsAtDist P g) := by
  classical
  ext ⟨p₁, p₂⟩
  simp only [sameVecPairs, sameVecPairsAtDist, dispDistSet, collPairsAtDist, dispFiber,
    Finset.mem_filter, Finset.mem_offDiag, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨⟨hp₁, hp₂, hne⟩, hvec⟩
    refine ⟨dist p₁ (g.apply p₁), ⟨p₁, hp₁, rfl⟩, ⟨⟨hp₁, rfl⟩, ⟨hp₂, ?_⟩, hne⟩, hvec⟩
    exact (dist_apply_eq_of_dispVec_eq hvec).symm
  · rintro ⟨d, -, ⟨⟨hp₁, _⟩, ⟨hp₂, _⟩, hne⟩, hvec⟩
    exact ⟨⟨hp₁, hp₂, hne⟩, hvec⟩

theorem card_sameVecPairs_eq_sum (P : Finset ℝ²) (g : RigidMotion) :
    #(sameVecPairs P g) =
      ∑ d ∈ dispDistSet P g, #(sameVecPairsAtDist P g d) := by
  classical
  have hdisj : (dispDistSet P g : Set ℝ).PairwiseDisjoint (sameVecPairsAtDist P g) := by
    intro d₁ hd₁ d₂ hd₂ hne
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (pairwiseDisjoint_collPairsAtDist P g hd₁ hd₂ hne)
  rw [sameVecPairs_eq_biUnion, Finset.card_biUnion hdisj]

/-- On every displacement fiber `dispFiber P gm d` of an improper motion `gm`,
`#(dispFiber P gm d) * (#(dispFiber P gm d) - 1) ≤ 2 * #(sameVecPairsAtDist P gm d) + #(dispFiber P gm d)`. -/
theorem card_collPairsAtDist_le_two_mul_sameVecPairsAtDist_add_card_of_improper
    (P : Finset ℝ²) {gm : RigidMotion} (himp : gm.proper = false) (d : ℝ) :
    #(dispFiber P gm d) * (#(dispFiber P gm d) - 1) ≤
      2 * #(sameVecPairsAtDist P gm d) + #(dispFiber P gm d) := by
  classical
  set F := dispFiber P gm d
  rcases F.eq_empty_or_nonempty with hF | ⟨p₀, hp₀⟩
  · simp [F, hF]
  · let F₁ := F.filter (fun x => dispVec gm x = dispVec gm p₀)
    let F₂ := F.filter (fun x => dispVec gm x ≠ dispVec gm p₀)
    have hcard_sum : #F₁ + #F₂ = #F :=
      Finset.card_filter_add_card_filter_not (fun x => dispVec gm x = dispVec gm p₀)
    have hsub : F₁.offDiag ∪ F₂.offDiag ⊆ sameVecPairsAtDist P gm d := by
      intro ⟨x, y⟩ hxy
      simp only [F₁, F₂, sameVecPairsAtDist, collPairsAtDist, Finset.mem_union, Finset.mem_filter,
        Finset.mem_offDiag] at hxy ⊢
      rcases hxy with ⟨⟨hx, hx0⟩, ⟨hy, hy0⟩, hne⟩ | ⟨⟨hx, hx0⟩, ⟨hy, hy0⟩, hne⟩
      · exact ⟨⟨hx, hy, hne⟩, hx0.trans hy0.symm⟩
      · refine ⟨⟨hx, hy, hne⟩, ?_⟩
        rcases dispVec_eq_of_mem_dispFiber_improper himp hx hy hp₀ with hxy_eq | hxp₀ | hyp₀
        · exact hxy_eq
        · exact (hx0 hxp₀).elim
        · exact (hy0 hyp₀).elim
    have hdisj : Disjoint F₁.offDiag F₂.offDiag := by
      rw [Finset.disjoint_left]
      intro ⟨x, y⟩ h₁ h₂
      simp only [F₁, F₂, Finset.mem_offDiag, Finset.mem_filter] at h₁ h₂
      exact h₂.1.2 h₁.1.2
    have hsame_ge : #F₁ * (#F₁ - 1) + #F₂ * (#F₂ - 1) ≤ #(sameVecPairsAtDist P gm d) := by
      calc
        #F₁ * (#F₁ - 1) + #F₂ * (#F₂ - 1)
          = #(F₁.offDiag) + #(F₂.offDiag) := by
            rw [Finset.offDiag_card, Finset.offDiag_card, Nat.mul_sub_one, Nat.mul_sub_one]
        _ = #(F₁.offDiag ∪ F₂.offDiag) := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ #(sameVecPairsAtDist P gm d) := Finset.card_le_card hsub
    have hab : ∀ a b : ℕ, (a + b) * (a + b - 1) ≤ 2 * (a * (a - 1) + b * (b - 1)) + (a + b) := by
      intro a b
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp; omega
      · rcases Nat.eq_zero_or_pos b with rfl | hb
        · simp; omega
        · have hab_pos : 1 ≤ a + b := by omega
          zify [ha, hb, hab_pos]
          nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
    have hle := hab #F₁ #F₂
    rw [← hcard_sum]
    omega

/-- Global Collision-to-Same-Vector Bound for Improper Motions: for every improper motion `gm`,
`#(collPairs P gm) ≤ 2 * #(sameVecPairs P gm) + #(overlapSet P gm)`. -/
theorem card_collPairs_le_two_mul_sameVecPairs_add_overlapSet_of_improper
    (P : Finset ℝ²) {gm : RigidMotion} (himp : gm.proper = false) :
    #(collPairs P gm) ≤ 2 * #(sameVecPairs P gm) + #(overlapSet P gm) := by
  rw [card_collPairs_eq_sum P gm, card_sameVecPairs_eq_sum P gm, ← sum_card_dispFiber P gm,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun d _ =>
    card_collPairsAtDist_le_two_mul_sameVecPairsAtDist_add_card_of_improper P himp d

/-- Pinned Improper Collision Disjointness Bound: for any finite set `G` of improper motions and
any `p₁, p₃ : ℝ²`,
`∑ gm ∈ G.filter (fun gm => gm.apply p₁ = p₃), (#(collPairs P gm) - #(overlapSet P gm)) ≤ 2 * #P * (#P - 1)`. -/
theorem sum_collPairs_sub_overlapSet_given_first_third_le_of_improper
    (P : Finset ℝ²) (G : Finset RigidMotion) (hG : ∀ gm ∈ G, gm.proper = false) (p₁ p₃ : ℝ²) :
    ∑ gm ∈ G.filter (fun gm => gm.apply p₁ = p₃), (#(collPairs P gm) - #(overlapSet P gm)) ≤
      2 * #P * (#P - 1) := by
  classical
  let G13 := G.filter (fun gm => gm.apply p₁ = p₃)
  have hterm : ∀ gm ∈ G13, #(collPairs P gm) - #(overlapSet P gm) ≤ 2 * #(sameVecPairs P gm) := by
    intro gm hgm
    have h := card_collPairs_le_two_mul_sameVecPairs_add_overlapSet_of_improper P
      (hG gm (Finset.mem_filter.mp hgm).1)
    omega
  calc
    ∑ gm ∈ G13, (#(collPairs P gm) - #(overlapSet P gm))
      ≤ ∑ gm ∈ G13, 2 * #(sameVecPairs P gm) := Finset.sum_le_sum hterm
    _ = 2 * ∑ gm ∈ G13, #(sameVecPairs P gm) := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (#P * (#P - 1)) :=
        Nat.mul_le_mul_left 2 (sum_card_sameVecPairs_given_first_third_le P G hG p₁ p₃)
    _ = 2 * #P * (#P - 1) := by ring

open Classical in
/-- High-multiplicity quadruple weight of a motion `g` restricted to quadruples `q` whose first pair
`q.1 = (p₁, p₂)` satisfies `P_pair q.1`. -/
noncomputable def motionWeightHighFilter (P : Finset ℝ²) (b : Bool) (g : RigidMotion)
    (P_pair : ℝ² × ℝ² → Prop) : ℝ :=
  ∑ r ∈ highMultDistSet P,
    (#((Q_non_coll_dist P r).filter (fun q => quadMotion b q = g ∧ P_pair q.1)) : ℝ) /
      (orderedDistMult P r : ℝ)

theorem motionWeightHighFilter_nonneg (P : Finset ℝ²) (b : Bool) (g : RigidMotion)
    (P_pair : ℝ² × ℝ² → Prop) :
    0 ≤ motionWeightHighFilter P b g P_pair := by
  unfold motionWeightHighFilter
  exact Finset.sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

open Classical in
/-- General Filtered Quadruple Weight Bound: for any predicate `P_pair : ℝ² × ℝ² → Prop`,
`#P * (#P - 1) * motionWeightHighFilter P b g P_pair ≤ 2 * distinctDistances P * #((overlapSet P g).offDiag.filter P_pair)`. -/
theorem mul_motionWeightHighFilter_le (P : Finset ℝ²) (b : Bool) (g : RigidMotion)
    (P_pair : ℝ² × ℝ² → Prop) :
    (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHighFilter P b g P_pair ≤
      2 * (distinctDistances P : ℝ) * #((overlapSet P g).offDiag.filter P_pair) := by
  classical
  unfold motionWeightHighFilter
  rw [Finset.mul_sum]
  let S := overlapSet P g
  let F : ℝ → Finset (ℝ² × ℝ²) := fun r =>
    ((Q_non_coll_dist P r).filter (fun q => quadMotion b q = g ∧ P_pair q.1)).image Prod.fst
  have hinj : ∀ r : ℝ,
      #((Q_non_coll_dist P r).filter (fun q => quadMotion b q = g ∧ P_pair q.1)) = #(F r) := by
    intro r
    symm
    apply Finset.card_image_of_injOn
    intro ⟨⟨p₁, p₂⟩, ⟨p₃, p₄⟩⟩ hq₁ ⟨⟨p₁', p₂'⟩, ⟨p₃', p₄'⟩⟩ hq₂ heq
    dsimp only at heq
    injection heq with hp1_eq hp2_eq
    subst hp1_eq hp2_eq
    simp only [Q_non_coll_dist, orderedPairsAtDist, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_product, Finset.mem_offDiag] at hq₁ hq₂
    rcases hq₁ with ⟨⟨⟨⟨⟨_, _, hp12⟩, hr12⟩, ⟨_, hr34⟩⟩, _⟩, hg₁, _⟩
    rcases hq₂ with ⟨⟨⟨_, ⟨_, hr34'⟩⟩, _⟩, hg₂, _⟩
    have hap1 : g.apply p₁ = p₃ := by
      rw [← hg₁]; exact motionOfSegments_apply_left b hp12 (hr12.trans hr34.symm)
    have hap2 : g.apply p₂ = p₄ := by
      rw [← hg₁]; exact motionOfSegments_apply_right b hp12 (hr12.trans hr34.symm)
    have hap1' : g.apply p₁ = p₃' := by
      rw [← hg₂]; exact motionOfSegments_apply_left b hp12 (hr12.trans hr34'.symm)
    have hap2' : g.apply p₂ = p₄' := by
      rw [← hg₂]; exact motionOfSegments_apply_right b hp12 (hr12.trans hr34'.symm)
    rw [← hap1, ← hap1', ← hap2, ← hap2']
  have hterm : ∀ r ∈ highMultDistSet P,
      (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) *
        ((#((Q_non_coll_dist P r).filter (fun q => quadMotion b q = g ∧ P_pair q.1)) : ℝ) /
          (orderedDistMult P r : ℝ)) ≤
        2 * (distinctDistances P : ℝ) * (#(F r) : ℝ) := by
    intro r hr
    have hr_dist : r ∈ distanceSet P := highMultDistSet_subset_distanceSet P hr
    have hpos : (0 : ℝ) < orderedDistMult P r := by
      unfold distanceSet at hr_dist
      rcases Finset.mem_image.mp hr_dist with ⟨pq, hpq, rfl⟩
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨pq, Finset.mem_filter.mpr ⟨hpq, rfl⟩⟩)
    have hmult := mul_le_two_mul_distinctDistances_mul_orderedDistMult hr
    have hcard : (#((Q_non_coll_dist P r).filter (fun q => quadMotion b q = g ∧ P_pair q.1)) : ℝ) =
        (#(F r) : ℝ) := by exact_mod_cast hinj r
    calc
      (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) *
          ((#((Q_non_coll_dist P r).filter (fun q => quadMotion b q = g ∧ P_pair q.1)) : ℝ) /
            (orderedDistMult P r : ℝ))
        = ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ) / (orderedDistMult P r : ℝ)) *
            (#((Q_non_coll_dist P r).filter (fun q => quadMotion b q = g ∧ P_pair q.1)) : ℝ) := by ring
      _ ≤ (2 * (distinctDistances P : ℝ)) * (#(F r) : ℝ) := by
          rw [hcard]
          exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hpos).mpr hmult) (Nat.cast_nonneg _)
  have hdisj : (highMultDistSet P : Set ℝ).PairwiseDisjoint F := by
    intro r₁ _ r₂ _ hne
    change Disjoint (F r₁) (F r₂)
    rw [Finset.disjoint_left]
    intro pq hpq₁ hpq₂
    rcases Finset.mem_image.mp hpq₁ with ⟨q₁, hq₁, rfl⟩
    rcases Finset.mem_image.mp hpq₂ with ⟨q₂, hq₂, heq⟩
    have hr₁ : dist q₁.1.1 q₁.1.2 = r₁ :=
      (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).1).1).2
    have hr₂ : dist q₂.1.1 q₂.1.2 = r₂ :=
      (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).1).1).2
    rw [heq] at hr₂
    exact hne (hr₁.symm.trans hr₂)
  have hsub : (highMultDistSet P).biUnion F ⊆ S.offDiag.filter P_pair := by
    intro pq hpq
    rcases Finset.mem_biUnion.mp hpq with ⟨r, _, hpqr⟩
    rcases Finset.mem_image.mp hpqr with ⟨q, hq, rfl⟩
    rcases Finset.mem_filter.mp hq with ⟨hq_mem, rfl, hP⟩
    have hfst := fst_mem_orderedPairsAtDist_overlapSet_of_mem_Q_non_coll_dist b hq_mem
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hfst).1, hP⟩
  have hsum_card : ∑ r ∈ highMultDistSet P, #(F r) ≤ #(S.offDiag.filter P_pair) := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hsub
  calc
    ∑ r ∈ highMultDistSet P,
        (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) *
          ((#((Q_non_coll_dist P r).filter (fun q => quadMotion b q = g ∧ P_pair q.1)) : ℝ) /
            (orderedDistMult P r : ℝ))
      ≤ ∑ r ∈ highMultDistSet P, 2 * (distinctDistances P : ℝ) * (#(F r) : ℝ) :=
        Finset.sum_le_sum hterm
    _ = 2 * (distinctDistances P : ℝ) * ∑ r ∈ highMultDistSet P, (#(F r) : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ 2 * (distinctDistances P : ℝ) * (#(S.offDiag.filter P_pair) : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast hsum_card

open Classical in
/-- Fiberwise high-multiplicity quadruple weight of a motion `g` at displacement distance `d`:
quadruples `q` with `quadMotion b q = g` and `dist q.1.2 (g.apply q.1.2) = d`. -/
noncomputable def motionWeightHighFiber (P : Finset ℝ²) (b : Bool) (g : RigidMotion) (d : ℝ) : ℝ :=
  motionWeightHighFilter P b g (fun pq => dist pq.2 (g.apply pq.2) = d)

theorem motionWeightHighFiber_nonneg (P : Finset ℝ²) (b : Bool) (g : RigidMotion) (d : ℝ) :
    0 ≤ motionWeightHighFiber P b g d :=
  motionWeightHighFilter_nonneg P b g _

/-- Pointwise Fiberwise Weight Bound: for every rigid motion `g` and displacement distance `d`,
`#P * (#P - 1) * motionWeightHighFiber P b g d ≤ 2 * distinctDistances P * #(overlapSet P g) * #(dispFiber P g d)`. -/
theorem mul_motionWeightHighFiber_le (P : Finset ℝ²) (b : Bool) (g : RigidMotion) (d : ℝ) :
    (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHighFiber P b g d ≤
      2 * (distinctDistances P : ℝ) * (#(overlapSet P g) : ℝ) * (#(dispFiber P g d) : ℝ) := by
  classical
  have h1 := mul_motionWeightHighFilter_le P b g (fun pq => dist pq.2 (g.apply pq.2) = d)
  have hsub : (overlapSet P g).offDiag.filter (fun pq => dist pq.2 (g.apply pq.2) = d) ⊆
      (overlapSet P g) ×ˢ (dispFiber P g d) := by
    intro ⟨p₁, p₂⟩ hpq
    simp only [dispFiber, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_product] at hpq ⊢
    exact ⟨hpq.1.1, hpq.1.2.1, hpq.2⟩
  have hcard : (#((overlapSet P g).offDiag.filter (fun pq => dist pq.2 (g.apply pq.2) = d)) : ℝ) ≤
      (#(overlapSet P g) : ℝ) * (#(dispFiber P g d) : ℝ) := by
    have hnat : #((overlapSet P g).offDiag.filter (fun pq => dist pq.2 (g.apply pq.2) = d)) ≤
        #(overlapSet P g) * #(dispFiber P g d) := by
      simpa [Finset.card_product] using Finset.card_le_card hsub
    exact_mod_cast hnat
  calc
    (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHighFiber P b g d
      ≤ 2 * (distinctDistances P : ℝ) *
          (#((overlapSet P g).offDiag.filter (fun pq => dist pq.2 (g.apply pq.2) = d)) : ℝ) := h1
    _ ≤ 2 * (distinctDistances P : ℝ) * ((#(overlapSet P g) : ℝ) * (#(dispFiber P g d) : ℝ)) :=
        mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = 2 * (distinctDistances P : ℝ) * (#(overlapSet P g) : ℝ) * (#(dispFiber P g d) : ℝ) := by ring

/-- Summing `motionWeightHighFiber P b g d` over `d ∈ dispDistSet P g` recovers `motionWeightHigh P b g`. -/
theorem sum_motionWeightHighFiber_eq_motionWeightHigh (P : Finset ℝ²) (b : Bool) (g : RigidMotion) :
    ∑ d ∈ dispDistSet P g, motionWeightHighFiber P b g d = motionWeightHigh P b g := by
  classical
  unfold motionWeightHighFiber motionWeightHighFilter motionWeightHigh
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_div, ← Nat.cast_sum]
  congr 2
  let Q_g := (Q_non_coll_dist P r).filter (fun q => quadMotion b q = g)
  let f : (ℝ² × ℝ²) × (ℝ² × ℝ²) → ℝ := fun q => dist q.1.2 (g.apply q.1.2)
  have hsub : Q_g.image f ⊆ dispDistSet P g := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨q, hq, rfl⟩
    rcases Finset.mem_filter.mp hq with ⟨hq_mem, rfl⟩
    have hfst := fst_mem_orderedPairsAtDist_overlapSet_of_mem_Q_non_coll_dist b hq_mem
    have hp2 : q.1.2 ∈ overlapSet P (quadMotion b q) :=
      (Finset.mem_offDiag.mp (Finset.mem_filter.mp hfst).1).2.1
    exact Finset.mem_image_of_mem _ hp2
  have hfilter : ∀ d : ℝ,
      (Q_non_coll_dist P r).filter (fun q => quadMotion b q = g ∧ dist q.1.2 (g.apply q.1.2) = d) =
        Q_g.filter (fun q => f q = d) := by
    intro d
    ext q
    simp only [Q_g, f, Finset.mem_filter, and_assoc]
  simp_rw [hfilter]
  rw [Finset.card_eq_sum_card_image f Q_g]
  symm
  apply Finset.sum_subset hsub
  intro d _ hd_not
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro q hq heq
  exact hd_not (Finset.mem_image.mpr ⟨q, hq, heq⟩)

/-- Unconditional Fiberwise Collision Weight Bound: for any finite set `G` of rigid motions all
sharing orientation `b` and any `2 ≤ #P`,
`∑ g ∈ G, ∑ d ∈ dispDistSet P g, motionWeightHighFiber P b g d * ((#(dispFiber P g d) - 1) / #(overlapSet P g)) ≤ 6 * #P * distinctDistances P`
(with NO `log #P` factor!). -/
theorem sum_motionWeightHighFiber_mul_sub_one_div_overlapSet_le
    (P : Finset ℝ²) (G : Finset RigidMotion) (b : Bool)
    (hG : ∀ g ∈ G, g.proper = b) (hP : 2 ≤ #P) :
    ∑ g ∈ G, ∑ d ∈ dispDistSet P g,
      motionWeightHighFiber P b g d *
        (((#(dispFiber P g d) - 1 : ℕ) : ℝ) / (#(overlapSet P g) : ℝ)) ≤
      6 * (#P : ℝ) * (distinctDistances P : ℝ) := by
  have hNpos : 0 < (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) := by
    have h1 : 1 ≤ #P - 1 := by omega
    have h1R : (1 : ℝ) ≤ ((#P - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    have h2R : (2 : ℝ) ≤ (#P : ℝ) := by exact_mod_cast hP
    positivity
  have hterm : ∀ g ∈ G,
      ∑ d ∈ dispDistSet P g,
        motionWeightHighFiber P b g d *
          (((#(dispFiber P g d) - 1 : ℕ) : ℝ) / (#(overlapSet P g) : ℝ)) ≤
        (2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          (#(collPairs P g) : ℝ) := by
    intro g _
    by_cases hS0 : #(overlapSet P g) = 0
    · simp only [hS0, Nat.cast_zero, div_zero, mul_zero, Finset.sum_const_zero]
      positivity
    · have hSpos : (0 : ℝ) < #(overlapSet P g) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
      have hd_term : ∀ d ∈ dispDistSet P g,
          motionWeightHighFiber P b g d *
            (((#(dispFiber P g d) - 1 : ℕ) : ℝ) / (#(overlapSet P g) : ℝ)) ≤
          (2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
            ((#(dispFiber P g d) : ℝ) * ((#(dispFiber P g d) - 1 : ℕ) : ℝ)) := by
        intro d _
        have hmul := mul_motionWeightHighFiber_le P b g d
        have hdiv : motionWeightHighFiber P b g d / (#(overlapSet P g) : ℝ) ≤
            (2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
              (#(dispFiber P g d) : ℝ) := by
          rw [div_le_iff₀ hSpos, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hNpos]
          linarith
        calc
          motionWeightHighFiber P b g d *
              (((#(dispFiber P g d) - 1 : ℕ) : ℝ) / (#(overlapSet P g) : ℝ))
            = (motionWeightHighFiber P b g d / (#(overlapSet P g) : ℝ)) *
                ((#(dispFiber P g d) - 1 : ℕ) : ℝ) := by ring
          _ ≤ ((2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
                (#(dispFiber P g d) : ℝ)) * ((#(dispFiber P g d) - 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _)
          _ = (2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
                ((#(dispFiber P g d) : ℝ) * ((#(dispFiber P g d) - 1 : ℕ) : ℝ)) := by ring
      have hcoll_eq : (∑ d ∈ dispDistSet P g,
          (#(dispFiber P g d) : ℝ) * ((#(dispFiber P g d) - 1 : ℕ) : ℝ)) =
          (#(collPairs P g) : ℝ) := by
        exact_mod_cast (card_collPairs_eq_sum P g).symm
      calc
        ∑ d ∈ dispDistSet P g,
            motionWeightHighFiber P b g d *
              (((#(dispFiber P g d) - 1 : ℕ) : ℝ) / (#(overlapSet P g) : ℝ))
          ≤ ∑ d ∈ dispDistSet P g,
              (2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
                ((#(dispFiber P g d) : ℝ) * ((#(dispFiber P g d) - 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum hd_term
        _ = (2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
              (#(collPairs P g) : ℝ) := by
            rw [← Finset.mul_sum, hcoll_eq]
  have hsum_coll : (∑ g ∈ G, (#(collPairs P g) : ℝ)) ≤
      3 * (#P : ℝ) * ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ)) := by
    exact_mod_cast sum_card_collPairs_le P G b hG
  calc
    ∑ g ∈ G, ∑ d ∈ dispDistSet P g,
        motionWeightHighFiber P b g d *
          (((#(dispFiber P g d) - 1 : ℕ) : ℝ) / (#(overlapSet P g) : ℝ))
      ≤ ∑ g ∈ G,
          (2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
            (#(collPairs P g) : ℝ) := Finset.sum_le_sum hterm
    _ = (2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          ∑ g ∈ G, (#(collPairs P g) : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ (2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          (3 * (#P : ℝ) * ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_coll (by positivity)
    _ = 6 * (#P : ℝ) * (distinctDistances P : ℝ) *
          (((#P : ℝ) * ((#P - 1 : ℕ) : ℝ)) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) := by ring
    _ = 6 * (#P : ℝ) * (distinctDistances P : ℝ) := by
        rw [div_self (ne_of_gt hNpos), mul_one]

open Classical in
/-- Double-fiber high-multiplicity quadruple weight of a motion `g` at displacement distances
`(d₁, d₂)`: quadruples `q` with `quadMotion b q = g`, `dist q.1.1 (g.apply q.1.1) = d₁`, and
`dist q.1.2 (g.apply q.1.2) = d₂`. -/
noncomputable def motionWeightHighFiberPair (P : Finset ℝ²) (b : Bool) (g : RigidMotion)
    (d₁ d₂ : ℝ) : ℝ :=
  motionWeightHighFilter P b g
    (fun pq => dist pq.1 (g.apply pq.1) = d₁ ∧ dist pq.2 (g.apply pq.2) = d₂)

theorem motionWeightHighFiberPair_nonneg (P : Finset ℝ²) (b : Bool) (g : RigidMotion)
    (d₁ d₂ : ℝ) :
    0 ≤ motionWeightHighFiberPair P b g d₁ d₂ :=
  motionWeightHighFilter_nonneg P b g _

/-- Pointwise Double-Fiber Weight Bound: for every rigid motion `g` and displacement distances `d₁, d₂`,
`#P * (#P - 1) * motionWeightHighFiberPair P b g d₁ d₂ ≤ 2 * distinctDistances P * #(dispFiber P g d₁) * #(dispFiber P g d₂)`. -/
theorem mul_motionWeightHighFiberPair_le (P : Finset ℝ²) (b : Bool) (g : RigidMotion)
    (d₁ d₂ : ℝ) :
    (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHighFiberPair P b g d₁ d₂ ≤
      2 * (distinctDistances P : ℝ) * (#(dispFiber P g d₁) : ℝ) * (#(dispFiber P g d₂) : ℝ) := by
  classical
  have h1 := mul_motionWeightHighFilter_le P b g
    (fun pq => dist pq.1 (g.apply pq.1) = d₁ ∧ dist pq.2 (g.apply pq.2) = d₂)
  have hsub : (overlapSet P g).offDiag.filter
      (fun pq => dist pq.1 (g.apply pq.1) = d₁ ∧ dist pq.2 (g.apply pq.2) = d₂) ⊆
      (dispFiber P g d₁) ×ˢ (dispFiber P g d₂) := by
    intro ⟨p₁, p₂⟩ hpq
    simp only [dispFiber, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_product] at hpq ⊢
    exact ⟨⟨hpq.1.1, hpq.2.1⟩, ⟨hpq.1.2.1, hpq.2.2⟩⟩
  have hcard : (#((overlapSet P g).offDiag.filter
      (fun pq => dist pq.1 (g.apply pq.1) = d₁ ∧ dist pq.2 (g.apply pq.2) = d₂)) : ℝ) ≤
      (#(dispFiber P g d₁) : ℝ) * (#(dispFiber P g d₂) : ℝ) := by
    have hnat : #((overlapSet P g).offDiag.filter
        (fun pq => dist pq.1 (g.apply pq.1) = d₁ ∧ dist pq.2 (g.apply pq.2) = d₂)) ≤
        #(dispFiber P g d₁) * #(dispFiber P g d₂) := by
      simpa [Finset.card_product] using Finset.card_le_card hsub
    exact_mod_cast hnat
  calc
    (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHighFiberPair P b g d₁ d₂
      ≤ 2 * (distinctDistances P : ℝ) *
          (#((overlapSet P g).offDiag.filter
            (fun pq => dist pq.1 (g.apply pq.1) = d₁ ∧ dist pq.2 (g.apply pq.2) = d₂)) : ℝ) := by
          unfold motionWeightHighFiberPair; convert h1 using 5
    _ ≤ 2 * (distinctDistances P : ℝ) * ((#(dispFiber P g d₁) : ℝ) * (#(dispFiber P g d₂) : ℝ)) :=
        mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = 2 * (distinctDistances P : ℝ) * (#(dispFiber P g d₁) : ℝ) * (#(dispFiber P g d₂) : ℝ) := by ring

open Classical in
/-- Same-displacement high-multiplicity quadruple weight of a motion `g`: quadruples `q` with
`quadMotion b q = g` and `dist q.1.1 (g.apply q.1.1) = dist q.1.2 (g.apply q.1.2)`. -/
noncomputable def motionWeightHighSameDisp (P : Finset ℝ²) (b : Bool) (g : RigidMotion) : ℝ :=
  motionWeightHighFilter P b g
    (fun pq => dist pq.1 (g.apply pq.1) = dist pq.2 (g.apply pq.2))

theorem mul_motionWeightHighSameDisp_le (P : Finset ℝ²) (b : Bool) (g : RigidMotion) :
    (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHighSameDisp P b g ≤
      2 * (distinctDistances P : ℝ) * (#(collPairs P g) : ℝ) := by
  simpa [motionWeightHighSameDisp, collPairs] using
    mul_motionWeightHighFilter_le P b g
      (fun pq => dist pq.1 (g.apply pq.1) = dist pq.2 (g.apply pq.2))

/-- Single-Displacement-Distance Total Weight Bound: for any finite set `G` of rigid motions all
sharing orientation `b` and having `#(dispDistSet P g) ≤ 1`, and any `2 ≤ #P`,
`∑ g ∈ G, motionWeightHigh P b g ≤ 6 * #P * distinctDistances P`. -/
theorem sum_motionWeightHigh_of_dispDistSet_le_one
    (P : Finset ℝ²) (G : Finset RigidMotion) (b : Bool)
    (hG : ∀ g ∈ G, g.proper = b) (hP : 2 ≤ #P)
    (hdisp1 : ∀ g ∈ G, #(dispDistSet P g) ≤ 1) :
    ∑ g ∈ G, motionWeightHigh P b g ≤ 6 * (#P : ℝ) * (distinctDistances P : ℝ) := by
  have hNpos : 0 < (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) := by
    have h1 : 1 ≤ #P - 1 := by omega
    have h1R : (1 : ℝ) ≤ ((#P - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    have h2R : (2 : ℝ) ≤ (#P : ℝ) := by exact_mod_cast hP
    positivity
  have hterm : ∀ g ∈ G,
      motionWeightHigh P b g ≤
        (2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          (#(collPairs P g) : ℝ) := by
    intro g hg
    have h1 : #(dispDistSet P g) ≤ 1 := hdisp1 g hg
    have hcoll_eq : #(overlapSet P g) * (#(overlapSet P g) - 1) = #(collPairs P g) := by
      have hoff : #((overlapSet P g).offDiag) = #(overlapSet P g) * (#(overlapSet P g) - 1) := by
        rw [Finset.offDiag_card, Nat.mul_sub_one]
      rw [← hoff]
      congr 1
      ext ⟨p₁, p₂⟩
      simp only [collPairs, Finset.mem_filter, Finset.mem_offDiag]
      exact ⟨fun h => ⟨h, Finset.card_le_one.mp h1
        _ (Finset.mem_image_of_mem _ h.1) _ (Finset.mem_image_of_mem _ h.2.1)⟩, fun h => h.1⟩
    have hmul := mul_motionWeightHigh_le P b g
    have hcollR : (#(overlapSet P g) : ℝ) * ((#(overlapSet P g) - 1 : ℕ) : ℝ) =
        (#(collPairs P g) : ℝ) := by exact_mod_cast hcoll_eq
    rw [div_mul_eq_mul_div, le_div_iff₀ hNpos]
    nlinarith
  have hsum_coll : (∑ g ∈ G, (#(collPairs P g) : ℝ)) ≤
      3 * (#P : ℝ) * ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ)) := by
    exact_mod_cast sum_card_collPairs_le P G b hG
  calc
    ∑ g ∈ G, motionWeightHigh P b g
      ≤ ∑ g ∈ G,
          (2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
            (#(collPairs P g) : ℝ) := Finset.sum_le_sum hterm
    _ = (2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          ∑ g ∈ G, (#(collPairs P g) : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ (2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          (3 * (#P : ℝ) * ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_coll (by positivity)
    _ = 6 * (#P : ℝ) * (distinctDistances P : ℝ) *
          (((#P : ℝ) * ((#P - 1 : ℕ) : ℝ)) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) := by ring
    _ = 6 * (#P : ℝ) * (distinctDistances P : ℝ) := by
        rw [div_self (ne_of_gt hNpos), mul_one]

/-- Algebraic characterization of `y` being the reflection of `x` across the perpendicular bisector
of `p₁` and `p₃`: `y - x` is parallel to `p₃ - p₁` and the midpoint `(x + y) / 2` lies on the
perpendicular bisector of `p₁` and `p₃`. -/
def isPerpRefl (p₁ p₃ x y : ℝ²) : Prop :=
  (p₃ 0 - p₁ 0) * (y 1 - x 1) - (p₃ 1 - p₁ 1) * (y 0 - x 0) = 0 ∧
  (p₃ 0 - p₁ 0) * (x 0 + y 0 - p₁ 0 - p₃ 0) + (p₃ 1 - p₁ 1) * (x 1 + y 1 - p₁ 1 - p₃ 1) = 0

/-- Uniqueness of the perpendicular-bisector reflection: for `p₁ ≠ p₃` and any `x`, at most one
point `y` satisfies `isPerpRefl p₁ p₃ x y`. -/
theorem eq_of_isPerpRefl {p₁ p₃ x y₁ y₂ : ℝ²} (hne13 : p₁ ≠ p₃)
    (h₁ : isPerpRefl p₁ p₃ x y₁) (h₂ : isPerpRefl p₁ p₃ x y₂) :
    y₁ = y₂ := by
  rcases h₁ with ⟨hcol₁, hmid₁⟩
  rcases h₂ with ⟨hcol₂, hmid₂⟩
  have hr_pos : 0 < (p₃ 0 - p₁ 0) ^ 2 + (p₃ 1 - p₁ 1) ^ 2 := by
    by_contra! hle
    exact hne13 (eq_of_sub_sq_add_sub_sq_eq_zero
      (le_antisymm hle (add_nonneg (sq_nonneg _) (sq_nonneg _))))
  have hx0 : ((p₃ 0 - p₁ 0) ^ 2 + (p₃ 1 - p₁ 1) ^ 2) * (y₁ 0 - y₂ 0) = 0 := by
    linear_combination
      -(p₃ 1 - p₁ 1) * hcol₁ + (p₃ 1 - p₁ 1) * hcol₂ +
      (p₃ 0 - p₁ 0) * hmid₁ - (p₃ 0 - p₁ 0) * hmid₂
  have hx1 : ((p₃ 0 - p₁ 0) ^ 2 + (p₃ 1 - p₁ 1) ^ 2) * (y₁ 1 - y₂ 1) = 0 := by
    linear_combination
      (p₃ 0 - p₁ 0) * hcol₁ - (p₃ 0 - p₁ 0) * hcol₂ +
      (p₃ 1 - p₁ 1) * hmid₁ - (p₃ 1 - p₁ 1) * hmid₂
  have hy0 : y₁ 0 - y₂ 0 = 0 :=
    (mul_eq_zero.mp hx0).resolve_left (ne_of_gt hr_pos)
  have hy1 : y₁ 1 - y₂ 1 = 0 :=
    (mul_eq_zero.mp hx1).resolve_left (ne_of_gt hr_pos)
  exact ext_pt (by linarith) (by linarith)

/-- For a non-translation proper rigid motion `gp` (`gp.proper = true`, `gp.c ≠ 1`) mapping
`p₁ ↦ p₃`, `rotCenter gp` is equidistant from `p₁` and `p₃`. -/
theorem dist_rotCenter_eq_of_apply_eq {gp : RigidMotion}
    (hprop : gp.proper = true) (hc : gp.c ≠ 1) {p₁ p₃ : ℝ²} (hap : gp.apply p₁ = p₃) :
    dist (rotCenter gp) p₁ = dist (rotCenter gp) p₃ := by
  have hfix := apply_rotCenter_of_proper hprop hc
  calc
    dist (rotCenter gp) p₁ = dist (gp.apply (rotCenter gp)) (gp.apply p₁) :=
      (gp.dist_apply (rotCenter gp) p₁).symm
    _ = dist (rotCenter gp) p₃ := by rw [hfix, hap]

/-- For a non-translation proper rigid motion `gp` (`gp.proper = true`, `gp.c ≠ 1`) and any
collision pair `(x, y) ∈ collPairs P gp`, `rotCenter gp` is equidistant from `x` and `y`. -/
theorem dist_rotCenter_eq_of_mem_collPairs {P : Finset ℝ²} {gp : RigidMotion}
    (hprop : gp.proper = true) (hc : gp.c ≠ 1) {xy : ℝ² × ℝ²} (hxy : xy ∈ collPairs P gp) :
    dist (rotCenter gp) xy.1 = dist (rotCenter gp) xy.2 := by
  rcases xy with ⟨x, y⟩
  simp only [collPairs, Finset.mem_filter, Finset.mem_offDiag] at hxy
  let d := dist x (gp.apply x)
  have hx : x ∈ dispFiber P gp d := Finset.mem_filter.mpr ⟨hxy.1.1, rfl⟩
  have hy : y ∈ dispFiber P gp d := Finset.mem_filter.mpr ⟨hxy.1.2.1, hxy.2.symm⟩
  rw [dist_rotCenter_of_mem_dispFiber hprop hc hx, dist_rotCenter_of_mem_dispFiber hprop hc hy]

/-- Perpendicular-Bisector Collision Uniqueness on `G^+(p₁, p₃)`: if two non-translation proper
motions `gp₁, gp₂` both map `p₁ ↦ p₃` (`p₁ ≠ p₃`) and share a collision pair
`xy ∈ collPairs P gp₁ ∩ collPairs P gp₂` with `¬ isPerpRefl p₁ p₃ xy.1 xy.2`, then `gp₁ = gp₂`. -/
theorem eq_of_proper_of_apply_eq_of_collPairs_of_not_isPerpRefl {P : Finset ℝ²}
    {gp₁ gp₂ : RigidMotion}
    (hprop₁ : gp₁.proper = true) (hc₁ : gp₁.c ≠ 1)
    (hprop₂ : gp₂.proper = true) (hc₂ : gp₂.c ≠ 1)
    {p₁ p₃ : ℝ²} (hne13 : p₁ ≠ p₃)
    (hap₁ : gp₁.apply p₁ = p₃) (hap₂ : gp₂.apply p₁ = p₃)
    {xy : ℝ² × ℝ²} (hxy₁ : xy ∈ collPairs P gp₁) (hxy₂ : xy ∈ collPairs P gp₂)
    (hnot_refl : ¬ isPerpRefl p₁ p₃ xy.1 xy.2) :
    gp₁ = gp₂ := by
  by_contra hne_g
  have hrot_ne : rotCenter gp₁ ≠ rotCenter gp₂ := fun hrot =>
    hne_g (eq_of_proper_of_apply_eq_of_rotCenter_eq hprop₁ hc₁ hprop₂ hc₂ hne13 hap₁ hap₂ hrot)
  rcases xy with ⟨x, y⟩
  have hxy_ne : x ≠ y := (Finset.mem_offDiag.mp (Finset.mem_filter.mp hxy₁).1).2.2
  let O₁ := rotCenter gp₁
  let O₂ := rotCenter gp₂
  have h13_1 : (p₃ 0 - p₁ 0) * (2 * O₁ 0 - p₁ 0 - p₃ 0) +
      (p₃ 1 - p₁ 1) * (2 * O₁ 1 - p₁ 1 - p₃ 1) = 0 := by
    have hd : dist O₁ p₁ ^ 2 = dist O₁ p₃ ^ 2 := by
      rw [dist_rotCenter_eq_of_apply_eq hprop₁ hc₁ hap₁]
    rw [dist_sq_eq, dist_sq_eq] at hd
    linarith
  have h13_2 : (p₃ 0 - p₁ 0) * (2 * O₂ 0 - p₁ 0 - p₃ 0) +
      (p₃ 1 - p₁ 1) * (2 * O₂ 1 - p₁ 1 - p₃ 1) = 0 := by
    have hd : dist O₂ p₁ ^ 2 = dist O₂ p₃ ^ 2 := by
      rw [dist_rotCenter_eq_of_apply_eq hprop₂ hc₂ hap₂]
    rw [dist_sq_eq, dist_sq_eq] at hd
    linarith
  have hxy_1 : (y 0 - x 0) * (2 * O₁ 0 - x 0 - y 0) +
      (y 1 - x 1) * (2 * O₁ 1 - x 1 - y 1) = 0 := by
    have hd : dist O₁ x ^ 2 = dist O₁ y ^ 2 := by
      rw [dist_rotCenter_eq_of_mem_collPairs hprop₁ hc₁ hxy₁]
    rw [dist_sq_eq, dist_sq_eq] at hd
    linarith
  have hxy_2 : (y 0 - x 0) * (2 * O₂ 0 - x 0 - y 0) +
      (y 1 - x 1) * (2 * O₂ 1 - x 1 - y 1) = 0 := by
    have hd : dist O₂ x ^ 2 = dist O₂ y ^ 2 := by
      rw [dist_rotCenter_eq_of_mem_collPairs hprop₂ hc₂ hxy₂]
    rw [dist_sq_eq, dist_sq_eq] at hd
    linarith
  have hO_pos : 0 < (O₁ 0 - O₂ 0) ^ 2 + (O₁ 1 - O₂ 1) ^ 2 := by
    by_contra! hle
    exact hrot_ne (eq_of_sub_sq_add_sub_sq_eq_zero
      (le_antisymm hle (add_nonneg (sq_nonneg _) (sq_nonneg _)))).symm
  have hV_pos : 0 < (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := by
    by_contra! hle
    exact hxy_ne (eq_of_sub_sq_add_sub_sq_eq_zero
      (le_antisymm hle (add_nonneg (sq_nonneg _) (sq_nonneg _))))
  let det := (p₃ 0 - p₁ 0) * (y 1 - x 1) - (p₃ 1 - p₁ 1) * (y 0 - x 0)
  have hdet_O0 : (O₁ 0 - O₂ 0) * det = 0 := by
    dsimp [det]
    linear_combination
      (1 / 2) * (y 1 - x 1) * h13_1 - (1 / 2) * (y 1 - x 1) * h13_2 -
      (1 / 2) * (p₃ 1 - p₁ 1) * hxy_1 + (1 / 2) * (p₃ 1 - p₁ 1) * hxy_2
  have hdet_O1 : (O₁ 1 - O₂ 1) * det = 0 := by
    dsimp [det]
    linear_combination
      -(1 / 2) * (y 0 - x 0) * h13_1 + (1 / 2) * (y 0 - x 0) * h13_2 +
      (1 / 2) * (p₃ 0 - p₁ 0) * hxy_1 - (1 / 2) * (p₃ 0 - p₁ 0) * hxy_2
  have hdet_mul : ((O₁ 0 - O₂ 0) ^ 2 + (O₁ 1 - O₂ 1) ^ 2) * det = 0 := by
    linear_combination (O₁ 0 - O₂ 0) * hdet_O0 + (O₁ 1 - O₂ 1) * hdet_O1
  have hdet : det = 0 := (mul_eq_zero.mp hdet_mul).resolve_left (ne_of_gt hO_pos)
  let mid := (p₃ 0 - p₁ 0) * (x 0 + y 0 - p₁ 0 - p₃ 0) +
      (p₃ 1 - p₁ 1) * (x 1 + y 1 - p₁ 1 - p₃ 1)
  have hmid_mul : ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) * mid = 0 := by
    dsimp [mid, det] at hdet ⊢
    linear_combination
      ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) * h13_1 -
      ((p₃ 0 - p₁ 0) * (y 0 - x 0) + (p₃ 1 - p₁ 1) * (y 1 - x 1)) * hxy_1 -
      ((y 1 - x 1) * (2 * O₁ 0 - x 0 - y 0) - (y 0 - x 0) * (2 * O₁ 1 - x 1 - y 1)) * hdet
  have hmid : mid = 0 := (mul_eq_zero.mp hmid_mul).resolve_left (ne_of_gt hV_pos)
  exact hnot_refl ⟨hdet, hmid⟩

open Classical in
/-- Non-reflection collision pairs of `g` with respect to `(p₁, p₃)`. -/
noncomputable def nonReflCollPairs (P : Finset ℝ²) (p₁ p₃ : ℝ²) (g : RigidMotion) :
    Finset (ℝ² × ℝ²) :=
  (collPairs P g).filter (fun xy => ¬ isPerpRefl p₁ p₃ xy.1 xy.2)

theorem nonReflCollPairs_subset_offDiag (P : Finset ℝ²) (p₁ p₃ : ℝ²) (g : RigidMotion) :
    nonReflCollPairs P p₁ p₃ g ⊆ P.offDiag := by
  intro xy hxy
  simp only [nonReflCollPairs, collPairs, overlapSet, Finset.mem_filter, Finset.mem_offDiag] at hxy ⊢
  exact ⟨hxy.1.1.1.1, hxy.1.1.2.1.1, hxy.1.1.2.2⟩

/-- For any `p₁ ≠ p₃` and any rigid motion `g`, at most `#(overlapSet P g)` collision pairs in
`collPairs P g` can satisfy `isPerpRefl p₁ p₃ xy.1 xy.2`, so
`#(collPairs P g) - #(overlapSet P g) ≤ #(nonReflCollPairs P p₁ p₃ g)`. -/
theorem card_collPairs_sub_overlapSet_le_nonReflCollPairs (P : Finset ℝ²) {p₁ p₃ : ℝ²}
    (hne13 : p₁ ≠ p₃) (g : RigidMotion) :
    #(collPairs P g) - #(overlapSet P g) ≤ #(nonReflCollPairs P p₁ p₃ g) := by
  classical
  let R := (collPairs P g).filter (fun xy => isPerpRefl p₁ p₃ xy.1 xy.2)
  have hsum : #R + #(nonReflCollPairs P p₁ p₃ g) = #(collPairs P g) :=
    Finset.card_filter_add_card_filter_not (fun xy : ℝ² × ℝ² => isPerpRefl p₁ p₃ xy.1 xy.2)
  have hinj : #R = #(R.image Prod.fst) := by
    symm
    apply Finset.card_image_of_injOn
    intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
    dsimp only at heq
    subst heq
    simp only [R, Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    exact Prod.ext rfl (eq_of_isPerpRefl hne13 h₁.2 h₂.2)
  have hsub : R.image Prod.fst ⊆ overlapSet P g := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨⟨x, y⟩, hxy, rfl⟩
    exact (Finset.mem_offDiag.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hxy).1).1).1
  have hR_le : #R ≤ #(overlapSet P g) := by
    rw [hinj]
    exact Finset.card_le_card hsub
  omega

/-- Perpendicular-Bisector Collision Disjointness on `G^+(p₁, p₃)`: for any finite set `G` of
non-translation proper motions and any `p₁ ≠ p₃`, the sets `nonReflCollPairs P p₁ p₃ gp` are
pairwise disjoint across `gp ∈ G.filter (fun gp => gp.apply p₁ = p₃)`. -/
theorem pairwiseDisjoint_nonReflCollPairs_of_proper (P : Finset ℝ²) (G : Finset RigidMotion)
    (hG : ∀ gp ∈ G, gp.proper = true ∧ gp.c ≠ 1) {p₁ p₃ : ℝ²} (hne13 : p₁ ≠ p₃) :
    ((G.filter (fun gp => gp.apply p₁ = p₃) : Finset RigidMotion) : Set RigidMotion).PairwiseDisjoint
      (nonReflCollPairs P p₁ p₃) := by
  classical
  intro gp₁ hgp₁ gp₂ hgp₂ hne
  change Disjoint (nonReflCollPairs P p₁ p₃ gp₁) (nonReflCollPairs P p₁ p₃ gp₂)
  rw [Finset.disjoint_left]
  intro xy hxy₁ hxy₂
  simp only [nonReflCollPairs, Finset.mem_filter] at hxy₁ hxy₂
  simp only [Finset.mem_coe, Finset.mem_filter] at hgp₁ hgp₂
  rcases hG gp₁ hgp₁.1 with ⟨hb₁, hc₁⟩
  rcases hG gp₂ hgp₂.1 with ⟨hb₂, hc₂⟩
  exact hne (eq_of_proper_of_apply_eq_of_collPairs_of_not_isPerpRefl
    hb₁ hc₁ hb₂ hc₂ hne13 hgp₁.2 hgp₂.2 hxy₁.1 hxy₂.1 hxy₁.2)

/-- Pinned Proper Collision Disjointness Bound: for any finite set `G` of non-translation proper
motions and any `p₁ ≠ p₃`,
`∑ gp ∈ G.filter (fun gp => gp.apply p₁ = p₃), (#(collPairs P gp) - #(overlapSet P gp)) ≤ #P * (#P - 1)`. -/
theorem sum_collPairs_sub_overlapSet_given_first_third_le_of_proper
    (P : Finset ℝ²) (G : Finset RigidMotion)
    (hG : ∀ gp ∈ G, gp.proper = true ∧ gp.c ≠ 1) {p₁ p₃ : ℝ²} (hne13 : p₁ ≠ p₃) :
    ∑ gp ∈ G.filter (fun gp => gp.apply p₁ = p₃), (#(collPairs P gp) - #(overlapSet P gp)) ≤
      #P * (#P - 1) := by
  classical
  let G13 := G.filter (fun gp => gp.apply p₁ = p₃)
  have hdisj := pairwiseDisjoint_nonReflCollPairs_of_proper P G hG hne13
  have hsub : G13.biUnion (nonReflCollPairs P p₁ p₃) ⊆ P.offDiag := by
    intro xy hxy
    rcases Finset.mem_biUnion.mp hxy with ⟨gp, _, hxyg⟩
    exact nonReflCollPairs_subset_offDiag P p₁ p₃ gp hxyg
  calc
    ∑ gp ∈ G13, (#(collPairs P gp) - #(overlapSet P gp))
      ≤ ∑ gp ∈ G13, #(nonReflCollPairs P p₁ p₃ gp) :=
        Finset.sum_le_sum fun gp _ => card_collPairs_sub_overlapSet_le_nonReflCollPairs P hne13 gp
    _ = #(G13.biUnion (nonReflCollPairs P p₁ p₃)) := (Finset.card_biUnion hdisj).symm
    _ ≤ #(P.offDiag) := Finset.card_le_card hsub
    _ = #P * (#P - 1) := by rw [Finset.offDiag_card, Nat.mul_sub_one]

/-- For a proper rigid motion `gp` (`gp.proper = true`) that is not a half-turn (`gp.c ≠ -1`),
`gp.apply (gp.apply y) = y` implies `gp.apply y = y`. -/
theorem apply_eq_self_of_apply_apply_eq_self_of_proper {gp : RigidMotion}
    (hprop : gp.proper = true) (hc_neg1 : gp.c ≠ -1) {y : ℝ²}
    (h2 : gp.apply (gp.apply y) = y) :
    gp.apply y = y := by
  have h0 : gp.apply (gp.apply y) 0 - y 0 = 0 := by rw [h2, sub_self]
  have h1 : gp.apply (gp.apply y) 1 - y 1 = 0 := by rw [h2, sub_self]
  have h0_exp : (gp.c * (gp.c * y 0 - gp.s * y 1 + gp.tx) -
      gp.s * (gp.s * y 0 + gp.c * y 1 + gp.ty) + gp.tx) - y 0 = 0 := by
    simpa [RigidMotion.apply, hprop, mkPt_zero, mkPt_one] using h0
  have h1_exp : (gp.s * (gp.c * y 0 - gp.s * y 1 + gp.tx) +
      gp.c * (gp.s * y 0 + gp.c * y 1 + gp.ty) + gp.ty) - y 1 = 0 := by
    simpa [RigidMotion.apply, hprop, mkPt_zero, mkPt_one] using h1
  have hc_ne : 2 * (1 + gp.c) ≠ 0 := by
    intro h0_c
    exact hc_neg1 (by linarith)
  have hv0 : 2 * (1 + gp.c) * ((gp.c * y 0 - gp.s * y 1 + gp.tx) - y 0) = 0 := by
    linear_combination
      (1 + gp.c) * h0_exp + gp.s * h1_exp -
      ((gp.c * y 0 - gp.s * y 1 + gp.tx) - y 0) * gp.unit_norm
  have hv1 : 2 * (1 + gp.c) * ((gp.s * y 0 + gp.c * y 1 + gp.ty) - y 1) = 0 := by
    linear_combination
      -gp.s * h0_exp + (1 + gp.c) * h1_exp -
      ((gp.s * y 0 + gp.c * y 1 + gp.ty) - y 1) * gp.unit_norm
  have hy0 : (gp.c * y 0 - gp.s * y 1 + gp.tx) - y 0 = 0 :=
    (mul_eq_zero.mp hv0).resolve_left hc_ne
  have hy1 : (gp.s * y 0 + gp.c * y 1 + gp.ty) - y 1 = 0 :=
    (mul_eq_zero.mp hv1).resolve_left hc_ne
  apply ext_pt
  · simp only [RigidMotion.apply, hprop, ↓reduceIte, mkPt_zero]; linarith
  · simp only [RigidMotion.apply, hprop, ↓reduceIte, mkPt_one]; linarith

open Classical in
/-- For a proper motion `gp`, the slice of points `z ∈ P.erase p₂` equidistant from `rotCenter gp`
with `p₂` and not equal to the perpendicular-bisector reflection of `p₂` across `ℓ_⊥(p₁, p₃)`. -/
noncomputable def equiDistNonReflSlice (P : Finset ℝ²) (p₁ p₂ p₃ : ℝ²) (gp : RigidMotion) :
    Finset ℝ² :=
  (P.erase p₂).filter (fun z =>
    dist (rotCenter gp) p₂ = dist (rotCenter gp) z ∧ ¬ isPerpRefl p₁ p₃ p₂ z)

theorem equiDistNonReflSlice_subset_erase (P : Finset ℝ²) (p₁ p₂ p₃ : ℝ²) (gp : RigidMotion) :
    equiDistNonReflSlice P p₁ p₂ p₃ gp ⊆ P.erase p₂ := by
  classical
  exact Finset.filter_subset _ _

/-- If two non-translation proper motions `gp₁, gp₂` both map `p₁ ↦ p₃` (`p₁ ≠ p₃`) and share a
point `z ∈ equiDistNonReflSlice P p₁ p₂ p₃ gp₁ ∩ equiDistNonReflSlice P p₁ p₂ p₃ gp₂`, then `gp₁ = gp₂`. -/
theorem eq_of_proper_of_apply_eq_of_mem_equiDistNonReflSlice {P : Finset ℝ²}
    {gp₁ gp₂ : RigidMotion}
    (hprop₁ : gp₁.proper = true) (hc₁ : gp₁.c ≠ 1)
    (hprop₂ : gp₂.proper = true) (hc₂ : gp₂.c ≠ 1)
    {p₁ p₂ p₃ z : ℝ²} (hne13 : p₁ ≠ p₃)
    (hap₁ : gp₁.apply p₁ = p₃) (hap₂ : gp₂.apply p₁ = p₃)
    (hz₁ : z ∈ equiDistNonReflSlice P p₁ p₂ p₃ gp₁)
    (hz₂ : z ∈ equiDistNonReflSlice P p₁ p₂ p₃ gp₂) :
    gp₁ = gp₂ := by
  by_contra hne_g
  have hrot_ne : rotCenter gp₁ ≠ rotCenter gp₂ := fun hrot =>
    hne_g (eq_of_proper_of_apply_eq_of_rotCenter_eq hprop₁ hc₁ hprop₂ hc₂ hne13 hap₁ hap₂ hrot)
  simp only [equiDistNonReflSlice, Finset.mem_filter, Finset.mem_erase] at hz₁ hz₂
  have hp2z_ne : p₂ ≠ z := hz₁.1.1.symm
  let O₁ := rotCenter gp₁
  let O₂ := rotCenter gp₂
  have h13_1 : (p₃ 0 - p₁ 0) * (2 * O₁ 0 - p₁ 0 - p₃ 0) +
      (p₃ 1 - p₁ 1) * (2 * O₁ 1 - p₁ 1 - p₃ 1) = 0 := by
    have hd : dist O₁ p₁ ^ 2 = dist O₁ p₃ ^ 2 := by
      rw [dist_rotCenter_eq_of_apply_eq hprop₁ hc₁ hap₁]
    rw [dist_sq_eq, dist_sq_eq] at hd
    linarith
  have h13_2 : (p₃ 0 - p₁ 0) * (2 * O₂ 0 - p₁ 0 - p₃ 0) +
      (p₃ 1 - p₁ 1) * (2 * O₂ 1 - p₁ 1 - p₃ 1) = 0 := by
    have hd : dist O₂ p₁ ^ 2 = dist O₂ p₃ ^ 2 := by
      rw [dist_rotCenter_eq_of_apply_eq hprop₂ hc₂ hap₂]
    rw [dist_sq_eq, dist_sq_eq] at hd
    linarith
  have hxy_1 : (z 0 - p₂ 0) * (2 * O₁ 0 - p₂ 0 - z 0) +
      (z 1 - p₂ 1) * (2 * O₁ 1 - p₂ 1 - z 1) = 0 := by
    have hd : dist O₁ p₂ ^ 2 = dist O₁ z ^ 2 := by rw [hz₁.2.1]
    rw [dist_sq_eq, dist_sq_eq] at hd
    linarith
  have hxy_2 : (z 0 - p₂ 0) * (2 * O₂ 0 - p₂ 0 - z 0) +
      (z 1 - p₂ 1) * (2 * O₂ 1 - p₂ 1 - z 1) = 0 := by
    have hd : dist O₂ p₂ ^ 2 = dist O₂ z ^ 2 := by rw [hz₂.2.1]
    rw [dist_sq_eq, dist_sq_eq] at hd
    linarith
  have hO_pos : 0 < (O₁ 0 - O₂ 0) ^ 2 + (O₁ 1 - O₂ 1) ^ 2 := by
    by_contra! hle
    exact hrot_ne (eq_of_sub_sq_add_sub_sq_eq_zero
      (le_antisymm hle (add_nonneg (sq_nonneg _) (sq_nonneg _)))).symm
  have hV_pos : 0 < (z 0 - p₂ 0) ^ 2 + (z 1 - p₂ 1) ^ 2 := by
    by_contra! hle
    exact hp2z_ne (eq_of_sub_sq_add_sub_sq_eq_zero
      (le_antisymm hle (add_nonneg (sq_nonneg _) (sq_nonneg _))))
  let det := (p₃ 0 - p₁ 0) * (z 1 - p₂ 1) - (p₃ 1 - p₁ 1) * (z 0 - p₂ 0)
  have hdet_O0 : (O₁ 0 - O₂ 0) * det = 0 := by
    dsimp [det]
    linear_combination
      (1 / 2) * (z 1 - p₂ 1) * h13_1 - (1 / 2) * (z 1 - p₂ 1) * h13_2 -
      (1 / 2) * (p₃ 1 - p₁ 1) * hxy_1 + (1 / 2) * (p₃ 1 - p₁ 1) * hxy_2
  have hdet_O1 : (O₁ 1 - O₂ 1) * det = 0 := by
    dsimp [det]
    linear_combination
      -(1 / 2) * (z 0 - p₂ 0) * h13_1 + (1 / 2) * (z 0 - p₂ 0) * h13_2 +
      (1 / 2) * (p₃ 0 - p₁ 0) * hxy_1 - (1 / 2) * (p₃ 0 - p₁ 0) * hxy_2
  have hdet_mul : ((O₁ 0 - O₂ 0) ^ 2 + (O₁ 1 - O₂ 1) ^ 2) * det = 0 := by
    linear_combination (O₁ 0 - O₂ 0) * hdet_O0 + (O₁ 1 - O₂ 1) * hdet_O1
  have hdet : det = 0 := (mul_eq_zero.mp hdet_mul).resolve_left (ne_of_gt hO_pos)
  let mid := (p₃ 0 - p₁ 0) * (p₂ 0 + z 0 - p₁ 0 - p₃ 0) +
      (p₃ 1 - p₁ 1) * (p₂ 1 + z 1 - p₁ 1 - p₃ 1)
  have hmid_mul : ((z 0 - p₂ 0) ^ 2 + (z 1 - p₂ 1) ^ 2) * mid = 0 := by
    dsimp [mid, det] at hdet ⊢
    linear_combination
      ((z 0 - p₂ 0) ^ 2 + (z 1 - p₂ 1) ^ 2) * h13_1 -
      ((p₃ 0 - p₁ 0) * (z 0 - p₂ 0) + (p₃ 1 - p₁ 1) * (z 1 - p₂ 1)) * hxy_1 -
      ((z 1 - p₂ 1) * (2 * O₁ 0 - p₂ 0 - z 0) - (z 0 - p₂ 0) * (2 * O₁ 1 - p₂ 1 - z 1)) * hdet
  have hmid : mid = 0 := (mul_eq_zero.mp hmid_mul).resolve_left (ne_of_gt hV_pos)
  exact hz₁.2.2 ⟨hdet, hmid⟩

theorem pairwiseDisjoint_equiDistNonReflSlice_of_proper (P : Finset ℝ²) (G : Finset RigidMotion)
    (hG : ∀ gp ∈ G, gp.proper = true ∧ gp.c ≠ 1) {p₁ p₃ : ℝ²} (hne13 : p₁ ≠ p₃) (p₂ : ℝ²) :
    ((G.filter (fun gp => gp.apply p₁ = p₃) : Finset RigidMotion) : Set RigidMotion).PairwiseDisjoint
      (equiDistNonReflSlice P p₁ p₂ p₃) := by
  classical
  intro gp₁ hgp₁ gp₂ hgp₂ hne
  change Disjoint (equiDistNonReflSlice P p₁ p₂ p₃ gp₁) (equiDistNonReflSlice P p₁ p₂ p₃ gp₂)
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  simp only [Finset.mem_coe, Finset.mem_filter] at hgp₁ hgp₂
  rcases hG gp₁ hgp₁.1 with ⟨hb₁, hc₁⟩
  rcases hG gp₂ hgp₂.1 with ⟨hb₂, hc₂⟩
  exact hne (eq_of_proper_of_apply_eq_of_mem_equiDistNonReflSlice
    hb₁ hc₁ hb₂ hc₂ hne13 hgp₁.2 hgp₂.2 hz₁ hz₂)

/-- Extended Circle Fiber Slice Bound: for any proper motion `gp` with `gp.c ∉ {1, -1}`, any
`p₁ ≠ p₃`, and any `p₂ ∈ overlapSet P gp`,
`#(dispFiber P gp (dist p₂ (gp.apply p₂))) - 1 ≤ 2 * #(equiDistNonReflSlice P p₁ p₂ p₃ gp)`. -/
theorem card_dispFiber_sub_one_le_two_mul_equiDistNonReflSlice (P : Finset ℝ²)
    {gp : RigidMotion} (hprop : gp.proper = true) (hc₁ : gp.c ≠ 1) (hc_neg1 : gp.c ≠ -1)
    {p₁ p₃ : ℝ²} (hne13 : p₁ ≠ p₃) {p₂ : ℝ²} (hp₂_ov : p₂ ∈ overlapSet P gp) :
    #(dispFiber P gp (dist p₂ (gp.apply p₂))) - 1 ≤
      2 * #(equiDistNonReflSlice P p₁ p₂ p₃ gp) := by
  classical
  let d := dist p₂ (gp.apply p₂)
  have hp₂ : p₂ ∈ dispFiber P gp d := Finset.mem_filter.mpr ⟨hp₂_ov, rfl⟩
  let F := (dispFiber P gp d).erase p₂
  have hF_card : #F = #(dispFiber P gp d) - 1 := Finset.card_erase_of_mem hp₂
  let F₁ := F.filter (fun y => ¬ isPerpRefl p₁ p₃ p₂ y)
  let F₂ := F.filter (fun y => isPerpRefl p₁ p₃ p₂ y)
  have hF_sum : #F₂ + #F₁ = #F :=
    Finset.card_filter_add_card_filter_not (fun y => isPerpRefl p₁ p₃ p₂ y)
  have hF₁_sub : F₁ ⊆ equiDistNonReflSlice P p₁ p₂ p₃ gp := by
    intro y hy
    simp only [F₁, F, equiDistNonReflSlice, Finset.mem_filter, Finset.mem_erase] at hy ⊢
    have hy_ov : y ∈ overlapSet P gp := (Finset.mem_filter.mp hy.1.2).1
    refine ⟨⟨hy.1.1, (Finset.mem_filter.mp hy_ov).1⟩, ?_, hy.2⟩
    rw [dist_rotCenter_of_mem_dispFiber hprop hc₁ hp₂,
        dist_rotCenter_of_mem_dispFiber hprop hc₁ hy.1.2]
  have hF₁_le : #F₁ ≤ #(equiDistNonReflSlice P p₁ p₂ p₃ gp) := Finset.card_le_card hF₁_sub
  have hF₂_le_one : #F₂ ≤ 1 := by
    rw [Finset.card_le_one]
    intro y₁ hy₁ y₂ hy₂
    exact eq_of_isPerpRefl hne13 (Finset.mem_filter.mp hy₁).2 (Finset.mem_filter.mp hy₂).2
  have hF₂_le : #F₂ ≤ #(equiDistNonReflSlice P p₁ p₂ p₃ gp) := by
    rcases F₂.eq_empty_or_nonempty with hF₂_emp | ⟨y, hy⟩
    · simp [hF₂_emp]
    · simp only [F₂, F, Finset.mem_filter, Finset.mem_erase] at hy
      rcases hy with ⟨⟨_, hy_fib⟩, hy_refl⟩
      have hy_ov : y ∈ overlapSet P gp := (Finset.mem_filter.mp hy_fib).1
      have hfix := apply_rotCenter_of_proper hprop hc₁
      have hdist_y : dist (rotCenter gp) p₂ = dist (rotCenter gp) y := by
        rw [dist_rotCenter_of_mem_dispFiber hprop hc₁ hp₂,
            dist_rotCenter_of_mem_dispFiber hprop hc₁ hy_fib]
      have hnonempty : (equiDistNonReflSlice P p₁ p₂ p₃ gp).Nonempty := by
        by_cases hgpy : gp.apply y = p₂
        · refine ⟨gp.apply p₂, ?_⟩
          simp only [equiDistNonReflSlice, Finset.mem_filter, Finset.mem_erase]
          rcases Finset.mem_filter.mp hp₂_ov with ⟨_, hgp2_P, hgp2_ne⟩
          refine ⟨⟨hgp2_ne, hgp2_P⟩, ?_, ?_⟩
          · calc
              dist (rotCenter gp) p₂
                = dist (gp.apply (rotCenter gp)) (gp.apply p₂) :=
                  (gp.dist_apply (rotCenter gp) p₂).symm
              _ = dist (rotCenter gp) (gp.apply p₂) := by rw [hfix]
          · intro hrefl2
            have heq_y : gp.apply p₂ = y := eq_of_isPerpRefl hne13 hrefl2 hy_refl
            rw [← hgpy] at heq_y
            exact (Finset.mem_filter.mp hy_ov).2.2
              (apply_eq_self_of_apply_apply_eq_self_of_proper hprop hc_neg1 heq_y)
        · refine ⟨gp.apply y, ?_⟩
          simp only [equiDistNonReflSlice, Finset.mem_filter, Finset.mem_erase]
          rcases Finset.mem_filter.mp hy_ov with ⟨_, hgpy_P, hgpy_ne_y⟩
          refine ⟨⟨hgpy, hgpy_P⟩, ?_, ?_⟩
          · calc
              dist (rotCenter gp) p₂ = dist (rotCenter gp) y := hdist_y
              _ = dist (gp.apply (rotCenter gp)) (gp.apply y) :=
                  (gp.dist_apply (rotCenter gp) y).symm
              _ = dist (rotCenter gp) (gp.apply y) := by rw [hfix]
          · intro hrefl2
            exact hgpy_ne_y (eq_of_isPerpRefl hne13 hrefl2 hy_refl)
      have hpos : 1 ≤ #(equiDistNonReflSlice P p₁ p₂ p₃ gp) := Finset.card_pos.mpr hnonempty
      omega
  change #(dispFiber P gp d) - 1 ≤ 2 * #(equiDistNonReflSlice P p₁ p₂ p₃ gp)
  omega

/-- Triple-Pinned Fiber Collision Sum Bound: for any finite set `G` of proper motions with
`gp.c ∉ {1, -1}`, any `p₁ ≠ p₃`, and any `p₂ : ℝ²`,
`∑ gp ∈ G.filter (fun gp => gp.apply p₁ = p₃ ∧ p₂ ∈ overlapSet P gp), (#(dispFiber P gp (dist p₂ (gp.apply p₂))) - 1) ≤ 2 * #(P.erase p₂)`. -/
theorem sum_dispFiber_sub_one_given_triple_le_of_proper
    (P : Finset ℝ²) (G : Finset RigidMotion)
    (hG : ∀ gp ∈ G, gp.proper = true ∧ gp.c ≠ 1 ∧ gp.c ≠ -1)
    {p₁ p₃ : ℝ²} (hne13 : p₁ ≠ p₃) (p₂ : ℝ²) :
    ∑ gp ∈ G.filter (fun gp => gp.apply p₁ = p₃ ∧ p₂ ∈ overlapSet P gp),
      (#(dispFiber P gp (dist p₂ (gp.apply p₂))) - 1) ≤ 2 * #(P.erase p₂) := by
  classical
  let G123 := G.filter (fun gp => gp.apply p₁ = p₃ ∧ p₂ ∈ overlapSet P gp)
  let G13 := G.filter (fun gp => gp.apply p₁ = p₃)
  have hsub_G : G123 ⊆ G13 := by
    intro gp hgp
    simp only [G123, G13, Finset.mem_filter] at hgp ⊢
    exact ⟨hgp.1, hgp.2.1⟩
  have hdisj13 := pairwiseDisjoint_equiDistNonReflSlice_of_proper P G
    (fun gp hgp => ⟨(hG gp hgp).1, (hG gp hgp).2.1⟩) hne13 p₂
  have hdisj123 : (G123 : Set RigidMotion).PairwiseDisjoint (equiDistNonReflSlice P p₁ p₂ p₃) :=
    hdisj13.subset hsub_G
  have hsub_erase : G123.biUnion (equiDistNonReflSlice P p₁ p₂ p₃) ⊆ P.erase p₂ := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨gp, _, hzg⟩
    exact equiDistNonReflSlice_subset_erase P p₁ p₂ p₃ gp hzg
  calc
    ∑ gp ∈ G123, (#(dispFiber P gp (dist p₂ (gp.apply p₂))) - 1)
      ≤ ∑ gp ∈ G123, 2 * #(equiDistNonReflSlice P p₁ p₂ p₃ gp) := by
        refine Finset.sum_le_sum fun gp hgp => ?_
        simp only [G123, Finset.mem_filter] at hgp
        rcases hG gp hgp.1 with ⟨hb, hc₁, hc_neg1⟩
        exact card_dispFiber_sub_one_le_two_mul_equiDistNonReflSlice P hb hc₁ hc_neg1 hne13 hgp.2.2
    _ = 2 * ∑ gp ∈ G123, #(equiDistNonReflSlice P p₁ p₂ p₃ gp) := (Finset.mul_sum _ _ _).symm
    _ = 2 * #(G123.biUnion (equiDistNonReflSlice P p₁ p₂ p₃)) := by
        rw [Finset.card_biUnion hdisj123]
    _ ≤ 2 * #(P.erase p₂) := Nat.mul_le_mul_left 2 (Finset.card_le_card hsub_erase)

/-- For any rigid motion `g`, `#(collPairs P g) = ∑ x ∈ overlapSet P g, (#(dispFiber P g (dist x (g.apply x))) - 1)`. -/
theorem card_collPairs_eq_sum_overlapSet (P : Finset ℝ²) (g : RigidMotion) :
    #(collPairs P g) =
      ∑ x ∈ overlapSet P g, (#(dispFiber P g (dist x (g.apply x))) - 1) := by
  classical
  rw [card_collPairs_eq_sum P g]
  unfold dispDistSet
  rw [Finset.sum_image' (fun x => #(dispFiber P g (dist x (g.apply x))) - 1)]
  intro x _
  have hsub : (overlapSet P g).filter
      (fun y => dist y (g.apply y) = dist x (g.apply x)) =
      dispFiber P g (dist x (g.apply x)) := rfl
  rw [hsub]
  have hcongr : ∑ j ∈ dispFiber P g (dist x (g.apply x)),
      (#(dispFiber P g (dist j (g.apply j))) - 1) =
      ∑ _j ∈ dispFiber P g (dist x (g.apply x)),
        (#(dispFiber P g (dist x (g.apply x))) - 1) :=
    Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
  rw [hcongr, Finset.sum_const, smul_eq_mul]

/-- Unconditional Pinned Proper Collision Disjointness Bound (without subtracting `#(overlapSet P gp)`!):
for any finite set `G` of proper motions with `gp.c ∉ {1, -1}` and any `p₁ ≠ p₃`,
`∑ gp ∈ G.filter (fun gp => gp.apply p₁ = p₃), #(collPairs P gp) ≤ 2 * #P * (#P - 1)`. -/
theorem sum_collPairs_given_first_third_le_of_proper
    (P : Finset ℝ²) (G : Finset RigidMotion)
    (hG : ∀ gp ∈ G, gp.proper = true ∧ gp.c ≠ 1 ∧ gp.c ≠ -1)
    {p₁ p₃ : ℝ²} (hne13 : p₁ ≠ p₃) :
    ∑ gp ∈ G.filter (fun gp => gp.apply p₁ = p₃), #(collPairs P gp) ≤
      2 * #P * (#P - 1) := by
  classical
  let G13 := G.filter (fun gp => gp.apply p₁ = p₃)
  have hrew : ∀ gp ∈ G13,
      #(collPairs P gp) =
        ∑ p₂ ∈ P, if p₂ ∈ overlapSet P gp then #(dispFiber P gp (dist p₂ (gp.apply p₂))) - 1 else 0 := by
    intro gp _
    rw [card_collPairs_eq_sum_overlapSet P gp, ← Finset.sum_filter]
    congr 1
    ext p₂
    simp only [overlapSet, Finset.mem_filter]
    tauto
  calc
    ∑ gp ∈ G13, #(collPairs P gp)
      = ∑ gp ∈ G13, ∑ p₂ ∈ P,
          (if p₂ ∈ overlapSet P gp then #(dispFiber P gp (dist p₂ (gp.apply p₂))) - 1 else 0) :=
        Finset.sum_congr rfl hrew
    _ = ∑ p₂ ∈ P, ∑ gp ∈ G13,
          (if p₂ ∈ overlapSet P gp then #(dispFiber P gp (dist p₂ (gp.apply p₂))) - 1 else 0) :=
        Finset.sum_comm
    _ = ∑ p₂ ∈ P,
          ∑ gp ∈ G.filter (fun gp => gp.apply p₁ = p₃ ∧ p₂ ∈ overlapSet P gp),
            (#(dispFiber P gp (dist p₂ (gp.apply p₂))) - 1) := by
        refine Finset.sum_congr rfl fun p₂ _ => ?_
        rw [← Finset.sum_filter]
        congr 1
        ext gp
        simp only [G13, Finset.mem_filter, and_assoc]
    _ ≤ ∑ p₂ ∈ P, 2 * #(P.erase p₂) :=
        Finset.sum_le_sum fun p₂ _ => sum_dispFiber_sub_one_given_triple_le_of_proper P G hG hne13 p₂
    _ = 2 * ∑ p₂ ∈ P, #(P.erase p₂) := (Finset.mul_sum _ _ _).symm
    _ = 2 * #P * (#P - 1) := by
        have herase : ∀ p₂ ∈ P, #(P.erase p₂) = #P - 1 := fun p₂ hp₂ => Finset.card_erase_of_mem hp₂
        rw [Finset.sum_congr rfl herase, Finset.sum_const, smul_eq_mul]
        ring

/-- Improper Extended Fiber Identity: for any improper rigid motion `gm` (`gm.proper = false`) and
any two points `x, y : ℝ²` with `dist x (gm.apply x) = dist y (gm.apply y)`, either
`dispVec gm y = dispVec gm x` or `dispVec gm (gm.apply y) = dispVec gm x`. -/
theorem dispVec_eq_or_dispVec_apply_eq_of_dist_eq_of_improper {gm : RigidMotion}
    (himp : gm.proper = false) {x y : ℝ²}
    (hdist : dist x (gm.apply x) = dist y (gm.apply y)) :
    dispVec gm y = dispVec gm x ∨ dispVec gm (gm.apply y) = dispVec gm x := by
  let vx := dispVec gm x
  let vy := dispVec gm y
  let vgy := dispVec gm (gm.apply y)
  have hDelta : (vy 0 ^ 2 + vy 1 ^ 2) - (vx 0 ^ 2 + vx 1 ^ 2) = 0 := by
    have hsq : dist x (gm.apply x) ^ 2 = dist y (gm.apply y) ^ 2 := by rw [hdist]
    rw [dist_sq_eq, dist_sq_eq] at hsq
    change (dispVec gm y 0 ^ 2 + dispVec gm y 1 ^ 2) -
      (dispVec gm x 0 ^ 2 + dispVec gm x 1 ^ 2) = 0
    simp only [dispVec_apply]
    linarith
  have hvx0 : vx 0 = (gm.c - 1) * x 0 + gm.s * x 1 + gm.tx := by
    change dispVec gm x 0 = _; simp only [dispVec_apply, RigidMotion.apply, himp, Bool.false_eq_true, ↓reduceIte, mkPt_zero]; ring
  have hvx1 : vx 1 = gm.s * x 0 - (gm.c + 1) * x 1 + gm.ty := by
    change dispVec gm x 1 = _; simp only [dispVec_apply, RigidMotion.apply, himp, Bool.false_eq_true, ↓reduceIte, mkPt_one]; ring
  have hvy0 : vy 0 = (gm.c - 1) * y 0 + gm.s * y 1 + gm.tx := by
    change dispVec gm y 0 = _; simp only [dispVec_apply, RigidMotion.apply, himp, Bool.false_eq_true, ↓reduceIte, mkPt_zero]; ring
  have hvy1 : vy 1 = gm.s * y 0 - (gm.c + 1) * y 1 + gm.ty := by
    change dispVec gm y 1 = _; simp only [dispVec_apply, RigidMotion.apply, himp, Bool.false_eq_true, ↓reduceIte, mkPt_one]; ring
  have hvgy0 : vgy 0 = (gm.c - 1) * (gm.c * y 0 + gm.s * y 1 + gm.tx) +
      gm.s * (gm.s * y 0 - gm.c * y 1 + gm.ty) + gm.tx := by
    change dispVec gm (gm.apply y) 0 = _; simp only [dispVec_apply, RigidMotion.apply, himp, Bool.false_eq_true, ↓reduceIte, mkPt_zero, mkPt_one]; ring
  have hvgy1 : vgy 1 = gm.s * (gm.c * y 0 + gm.s * y 1 + gm.tx) -
      (gm.c + 1) * (gm.s * y 0 - gm.c * y 1 + gm.ty) + gm.ty := by
    change dispVec gm (gm.apply y) 1 = _; simp only [dispVec_apply, RigidMotion.apply, himp, Bool.false_eq_true, ↓reduceIte, mkPt_zero, mkPt_one]; ring
  rw [hvx0, hvx1, hvy0, hvy1] at hDelta
  have h00 : (vy 0 - vx 0) * (vgy 0 - vx 0) = 0 := by
    rw [hvx0, hvy0, hvgy0]
    linear_combination
      -((1 - gm.c) / 2) * hDelta +
      ((gm.c * x 0 ^ 2 - 2 * gm.c * x 0 * y 0 + gm.c * x 1 ^ 2 + gm.c * y 0 ^ 2 -
        gm.c * y 1 ^ 2 - 2 * gm.s * x 1 * y 0 + 2 * gm.s * y 0 * y 1 - 2 * gm.ty * x 1 +
        2 * gm.ty * y 1 - x 0 ^ 2 + 2 * x 0 * y 0 + x 1 ^ 2 - y 0 ^ 2 - y 1 ^ 2) / 2) *
        gm.unit_norm
  have h11 : (vy 1 - vx 1) * (vgy 1 - vx 1) = 0 := by
    rw [hvx1, hvy1, hvgy1]
    linear_combination
      -((1 + gm.c) / 2) * hDelta -
      ((gm.c * x 0 ^ 2 + gm.c * x 1 ^ 2 - 2 * gm.c * x 1 * y 1 - gm.c * y 0 ^ 2 +
        gm.c * y 1 ^ 2 + 2 * gm.s * x 0 * y 1 - 2 * gm.s * y 0 * y 1 + 2 * gm.tx * x 0 -
        2 * gm.tx * y 0 - x 0 ^ 2 + x 1 ^ 2 - 2 * x 1 * y 1 + y 0 ^ 2 + y 1 ^ 2) / 2) *
        gm.unit_norm
  have h01 : (vy 0 - vx 0) * (vgy 1 - vx 1) = 0 := by
    rw [hvx0, hvx1, hvy0, hvgy1]
    linear_combination
      (gm.s / 2) * hDelta +
      ((-2 * gm.c * x 0 * y 1 + 2 * gm.c * y 0 * y 1 + gm.s * x 0 ^ 2 + gm.s * x 1 ^ 2 -
        2 * gm.s * x 1 * y 1 - gm.s * y 0 ^ 2 + gm.s * y 1 ^ 2 + 2 * gm.ty * x 0 -
        2 * gm.ty * y 0 - 2 * x 0 * x 1 + 2 * x 1 * y 0) / 2) *
        gm.unit_norm
  have h10 : (vy 1 - vx 1) * (vgy 0 - vx 0) = 0 := by
    rw [hvx0, hvx1, hvy1, hvgy0]
    linear_combination
      (gm.s / 2) * hDelta +
      ((2 * gm.c * x 1 * y 0 - 2 * gm.c * y 0 * y 1 + gm.s * x 0 ^ 2 -
        2 * gm.s * x 0 * y 0 + gm.s * x 1 ^ 2 + gm.s * y 0 ^ 2 - gm.s * y 1 ^ 2 +
        2 * gm.tx * x 1 - 2 * gm.tx * y 1 - 2 * x 0 * x 1 + 2 * x 0 * y 1) / 2) *
        gm.unit_norm
  have hprod : ((vy 0 - vx 0) ^ 2 + (vy 1 - vx 1) ^ 2) *
      ((vgy 0 - vx 0) ^ 2 + (vgy 1 - vx 1) ^ 2) = 0 := by
    linear_combination
      (vy 0 - vx 0) * (vgy 0 - vx 0) * h00 +
      (vy 1 - vx 1) * (vgy 1 - vx 1) * h11 +
      (vy 0 - vx 0) * (vgy 1 - vx 1) * h01 +
      (vy 1 - vx 1) * (vgy 0 - vx 0) * h10
  rcases mul_eq_zero.mp hprod with h1 | h2
  · left; exact (eq_of_sub_sq_add_sub_sq_eq_zero h1).symm
  · right; exact (eq_of_sub_sq_add_sub_sq_eq_zero h2).symm

open Classical in
/-- For a point `p₂` and a rigid motion `gm`, the slice of points `z ∈ P.erase p₂` with
`dispVec gm z = dispVec gm p₂`. -/
noncomputable def sameVecSlice (P : Finset ℝ²) (p₂ : ℝ²) (gm : RigidMotion) : Finset ℝ² :=
  (P.erase p₂).filter (fun z => dispVec gm z = dispVec gm p₂)

theorem sameVecSlice_subset_erase (P : Finset ℝ²) (p₂ : ℝ²) (gm : RigidMotion) :
    sameVecSlice P p₂ gm ⊆ P.erase p₂ := by
  classical
  exact Finset.filter_subset _ _

theorem pairwiseDisjoint_sameVecSlice_of_improper (P : Finset ℝ²) (G : Finset RigidMotion)
    (hG : ∀ gm ∈ G, gm.proper = false) (p₁ p₂ p₃ : ℝ²) :
    ((G.filter (fun gm => gm.apply p₁ = p₃) : Finset RigidMotion) : Set RigidMotion).PairwiseDisjoint
      (sameVecSlice P p₂) := by
  classical
  intro gm₁ hgm₁ gm₂ hgm₂ hne
  change Disjoint (sameVecSlice P p₂ gm₁) (sameVecSlice P p₂ gm₂)
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  simp only [sameVecSlice, Finset.mem_filter, Finset.mem_erase] at hz₁ hz₂
  simp only [Finset.mem_coe, Finset.mem_filter] at hgm₁ hgm₂
  exact hne (eq_of_improper_of_apply_eq_of_dispVec_eq
    (hG gm₁ hgm₁.1) (hG gm₂ hgm₂.1) (hgm₁.2.trans hgm₂.2.symm) hz₁.1.1 hz₁.2 hz₂.2)

open Classical in
/-- For points `p₁, p₂` and a rigid motion `gm`, the slice of points `z ∈ P.erase p₁` with
`gm.apply z = p₂`. -/
noncomputable def preimageSlice (P : Finset ℝ²) (p₁ p₂ : ℝ²) (gm : RigidMotion) : Finset ℝ² :=
  (P.erase p₁).filter (fun z => gm.apply z = p₂)

theorem preimageSlice_subset_erase (P : Finset ℝ²) (p₁ p₂ : ℝ²) (gm : RigidMotion) :
    preimageSlice P p₁ p₂ gm ⊆ P.erase p₁ := by
  classical
  exact Finset.filter_subset _ _

theorem pairwiseDisjoint_preimageSlice (P : Finset ℝ²) (G : Finset RigidMotion)
    (b : Bool) (hG : ∀ g ∈ G, g.proper = b) (p₁ p₂ p₃ : ℝ²) :
    ((G.filter (fun g => g.apply p₁ = p₃) : Finset RigidMotion) : Set RigidMotion).PairwiseDisjoint
      (preimageSlice P p₁ p₂) := by
  classical
  intro g₁ hg₁ g₂ hg₂ hne
  change Disjoint (preimageSlice P p₁ p₂ g₁) (preimageSlice P p₁ p₂ g₂)
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  simp only [preimageSlice, Finset.mem_filter, Finset.mem_erase] at hz₁ hz₂
  simp only [Finset.mem_coe, Finset.mem_filter] at hg₁ hg₂
  exact hne (RigidMotion.eq_of_apply_eq
    ((hG g₁ hg₁.1).trans (hG g₂ hg₂.1).symm) hz₁.1.1.symm
    (hg₁.2.trans hg₂.2.symm) (hz₁.2.trans hz₂.2.symm))

/-- Extended Improper Fiber Slice Bound: for any improper motion `gm` (`gm.proper = false`) mapping
`p₁ ↦ p₃`, and any `p₂ ∈ overlapSet P gm` with `p₂ ≠ p₃`,
`#(dispFiber P gm (dist p₂ (gm.apply p₂))) - 1 ≤ 2 * #(sameVecSlice P p₂ gm) + #(preimageSlice P p₁ p₂ gm)`. -/
theorem card_dispFiber_sub_one_le_two_mul_sameVecSlice_add_preimageSlice (P : Finset ℝ²)
    {gm : RigidMotion} (himp : gm.proper = false) {p₁ p₂ p₃ : ℝ²}
    (hap₁ : gm.apply p₁ = p₃) (hne23 : p₂ ≠ p₃) (hp₂_ov : p₂ ∈ overlapSet P gm) :
    #(dispFiber P gm (dist p₂ (gm.apply p₂))) - 1 ≤
      2 * #(sameVecSlice P p₂ gm) + #(preimageSlice P p₁ p₂ gm) := by
  classical
  let d := dist p₂ (gm.apply p₂)
  let F := dispFiber P gm d
  have hp₂_F : p₂ ∈ F := Finset.mem_filter.mpr ⟨hp₂_ov, rfl⟩
  have herase_card : #(F.erase p₂) = #F - 1 := Finset.card_erase_of_mem hp₂_F
  let F₁ := (F.erase p₂).filter (fun y => dispVec gm y = dispVec gm p₂)
  let F₂ := (F.erase p₂).filter (fun y => dispVec gm y ≠ dispVec gm p₂)
  have hsplit₁ : #F₁ + #F₂ = #(F.erase p₂) :=
    Finset.card_filter_add_card_filter_not (fun y => dispVec gm y = dispVec gm p₂)
  have hsub₁ : F₁ ⊆ sameVecSlice P p₂ gm := by
    intro y hy
    simp only [F₁, F, dispFiber, overlapSet, sameVecSlice, Finset.mem_filter, Finset.mem_erase] at hy ⊢
    exact ⟨⟨hy.1.1, hy.1.2.1.1⟩, hy.2⟩
  have hle₁ : #F₁ ≤ #(sameVecSlice P p₂ gm) := Finset.card_le_card hsub₁
  let F₂_eq := F₂.filter (fun y => gm.apply y = p₂)
  let F₂_ne := F₂.filter (fun y => gm.apply y ≠ p₂)
  have hsplit₂ : #F₂_eq + #F₂_ne = #F₂ :=
    Finset.card_filter_add_card_filter_not (fun y => gm.apply y = p₂)
  have hsub₂_ne : F₂_ne.image gm.apply ⊆ sameVecSlice P p₂ gm := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    simp only [F₂_ne, F₂, F, dispFiber, overlapSet, sameVecSlice,
      Finset.mem_filter, Finset.mem_erase] at hy ⊢
    rcases dispVec_eq_or_dispVec_apply_eq_of_dist_eq_of_improper himp hy.1.1.2.2.symm with hvec | hvec_ap
    · exact (hy.1.2 hvec).elim
    · exact ⟨⟨hy.2, hy.1.1.2.1.2.1⟩, hvec_ap⟩
  have hle₂_ne : #F₂_ne ≤ #(sameVecSlice P p₂ gm) := by
    rw [← Finset.card_image_of_injective F₂_ne gm.apply_injective]
    exact Finset.card_le_card hsub₂_ne
  have hsub₂_eq : F₂_eq ⊆ preimageSlice P p₁ p₂ gm := by
    intro y hy
    simp only [F₂_eq, F₂, F, dispFiber, overlapSet, preimageSlice,
      Finset.mem_filter, Finset.mem_erase] at hy ⊢
    have hy_ne1 : y ≠ p₁ := by
      intro hyeq1
      subst hyeq1
      exact hne23 (hy.2.symm.trans hap₁)
    exact ⟨⟨hy_ne1, hy.1.1.2.1.1⟩, hy.2⟩
  have hle₂_eq : #F₂_eq ≤ #(preimageSlice P p₁ p₂ gm) := Finset.card_le_card hsub₂_eq
  change #F - 1 ≤ 2 * #(sameVecSlice P p₂ gm) + #(preimageSlice P p₁ p₂ gm)
  omega

/-- Triple-Pinned Improper Fiber Collision Sum Bound: for any finite set `G` of improper motions,
any `p₁, p₃ : ℝ²`, and any `p₂ ≠ p₃`,
`∑ gm ∈ G.filter (fun gm => gm.apply p₁ = p₃ ∧ p₂ ∈ overlapSet P gm), (#(dispFiber P gm (dist p₂ (gm.apply p₂))) - 1) ≤ 2 * #(P.erase p₂) + #(P.erase p₁)`. -/
theorem sum_dispFiber_sub_one_given_triple_le_of_improper
    (P : Finset ℝ²) (G : Finset RigidMotion)
    (hG : ∀ gm ∈ G, gm.proper = false)
    {p₁ p₂ p₃ : ℝ²} (hne23 : p₂ ≠ p₃) :
    ∑ gm ∈ G.filter (fun gm => gm.apply p₁ = p₃ ∧ p₂ ∈ overlapSet P gm),
      (#(dispFiber P gm (dist p₂ (gm.apply p₂))) - 1) ≤
      2 * #(P.erase p₂) + #(P.erase p₁) := by
  classical
  let G123 := G.filter (fun gm => gm.apply p₁ = p₃ ∧ p₂ ∈ overlapSet P gm)
  let G13 := G.filter (fun gm => gm.apply p₁ = p₃)
  have hsub_G : G123 ⊆ G13 := by
    intro gm hgm
    simp only [G123, G13, Finset.mem_filter] at hgm ⊢
    exact ⟨hgm.1, hgm.2.1⟩
  have hdisj_same : (G123 : Set RigidMotion).PairwiseDisjoint (sameVecSlice P p₂) :=
    (pairwiseDisjoint_sameVecSlice_of_improper P G hG p₁ p₂ p₃).subset hsub_G
  have hdisj_pre : (G123 : Set RigidMotion).PairwiseDisjoint (preimageSlice P p₁ p₂) :=
    (pairwiseDisjoint_preimageSlice P G false hG p₁ p₂ p₃).subset hsub_G
  have hsub_same : G123.biUnion (sameVecSlice P p₂) ⊆ P.erase p₂ := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨gm, _, hzg⟩
    exact sameVecSlice_subset_erase P p₂ gm hzg
  have hsub_pre : G123.biUnion (preimageSlice P p₁ p₂) ⊆ P.erase p₁ := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨gm, _, hzg⟩
    exact preimageSlice_subset_erase P p₁ p₂ gm hzg
  have hsum_same : ∑ gm ∈ G123, #(sameVecSlice P p₂ gm) ≤ #(P.erase p₂) := by
    rw [← Finset.card_biUnion hdisj_same]
    exact Finset.card_le_card hsub_same
  have hsum_pre : ∑ gm ∈ G123, #(preimageSlice P p₁ p₂ gm) ≤ #(P.erase p₁) := by
    rw [← Finset.card_biUnion hdisj_pre]
    exact Finset.card_le_card hsub_pre
  calc
    ∑ gm ∈ G123, (#(dispFiber P gm (dist p₂ (gm.apply p₂))) - 1)
      ≤ ∑ gm ∈ G123, (2 * #(sameVecSlice P p₂ gm) + #(preimageSlice P p₁ p₂ gm)) := by
        refine Finset.sum_le_sum fun gm hgm => ?_
        simp only [G123, Finset.mem_filter] at hgm
        exact card_dispFiber_sub_one_le_two_mul_sameVecSlice_add_preimageSlice P
          (hG gm hgm.1) hgm.2.1 hne23 hgm.2.2
    _ = 2 * (∑ gm ∈ G123, #(sameVecSlice P p₂ gm)) +
          ∑ gm ∈ G123, #(preimageSlice P p₁ p₂ gm) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 2 * #(P.erase p₂) + #(P.erase p₁) := by omega

/-- Singleton-Fiber Image Disjointness: for any rigid motion `g` and any `x ∈ overlapSet P g`,
if `#(dispFiber P g (dist x (g.apply x))) = 1`, then `g.apply x ∉ overlapSet P g` (so `g.apply (g.apply x) ∉ P`). -/
theorem not_mem_overlapSet_apply_of_card_dispFiber_eq_one {P : Finset ℝ²} {g : RigidMotion}
    {x : ℝ²} (hx : x ∈ overlapSet P g)
    (hcard : #(dispFiber P g (dist x (g.apply x))) = 1) :
    g.apply x ∉ overlapSet P g := by
  intro hg_ov
  let d := dist x (g.apply x)
  have hx_F : x ∈ dispFiber P g d := Finset.mem_filter.mpr ⟨hx, rfl⟩
  have hgx_F : g.apply x ∈ dispFiber P g d := by
    refine Finset.mem_filter.mpr ⟨hg_ov, ?_⟩
    exact g.dist_apply x (g.apply x)
  have hne : g.apply x ≠ x := (Finset.mem_filter.mp hx).2.2
  have h2 : 2 ≤ #(dispFiber P g d) := by
    have hsub : ({x, g.apply x} : Finset ℝ²) ⊆ dispFiber P g d := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hx_F
      · rw [Finset.mem_singleton.mp hz']; exact hgx_F
    have hpair : #({x, g.apply x} : Finset ℝ²) = 2 := Finset.card_pair hne.symm
    have hle := Finset.card_le_card hsub
    omega
  change #(dispFiber P g d) = 1 at hcard
  omega

/-- Double-Fiber Reciprocal-Collision Sum Bound: for any finite set `G` of rigid motions all sharing
orientation `b`, and any `2 ≤ #P`,
`∑ g ∈ G, ∑ d₁ ∈ dispDistSet P g, ∑ d₂ ∈ dispDistSet P g, motionWeightHighFiberPair P b g d₁ d₂ * ((#(dispFiber P g d₂) - 1) / (#(dispFiber P g d₁) * #(dispDistSet P g))) ≤ 6 * #P * distinctDistances P`
(with `#(dispDistSet P g)` in the denominator instead of `#(overlapSet P g)`, and NO `log #P` factor!). -/
theorem sum_motionWeightHighFiberPair_mul_sub_one_div_dispDistSet_le
    (P : Finset ℝ²) (G : Finset RigidMotion) (b : Bool)
    (hG : ∀ g ∈ G, g.proper = b) (hP : 2 ≤ #P) :
    ∑ g ∈ G, ∑ d₁ ∈ dispDistSet P g, ∑ d₂ ∈ dispDistSet P g,
      motionWeightHighFiberPair P b g d₁ d₂ *
        (((#(dispFiber P g d₂) - 1 : ℕ) : ℝ) /
          ((#(dispFiber P g d₁) : ℝ) * (#(dispDistSet P g) : ℝ))) ≤
      6 * (#P : ℝ) * (distinctDistances P : ℝ) := by
  have hNpos : 0 < (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) := by
    have h1 : 1 ≤ #P - 1 := by omega
    have h1R : (1 : ℝ) ≤ ((#P - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    have h2R : (2 : ℝ) ≤ (#P : ℝ) := by exact_mod_cast hP
    positivity
  have hterm : ∀ g ∈ G,
      ∑ d₁ ∈ dispDistSet P g, ∑ d₂ ∈ dispDistSet P g,
        motionWeightHighFiberPair P b g d₁ d₂ *
          (((#(dispFiber P g d₂) - 1 : ℕ) : ℝ) /
            ((#(dispFiber P g d₁) : ℝ) * (#(dispDistSet P g) : ℝ))) ≤
        (2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          (#(collPairs P g) : ℝ) := by
    intro g _
    by_cases hD0 : #(dispDistSet P g) = 0
    · simp only [hD0, Nat.cast_zero, mul_zero, div_zero, Finset.sum_const_zero]
      positivity
    · have hDpos : (0 : ℝ) < #(dispDistSet P g) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD0)
      have hd1_term : ∀ d₁ ∈ dispDistSet P g,
          ∑ d₂ ∈ dispDistSet P g,
            motionWeightHighFiberPair P b g d₁ d₂ *
              (((#(dispFiber P g d₂) - 1 : ℕ) : ℝ) /
                ((#(dispFiber P g d₁) : ℝ) * (#(dispDistSet P g) : ℝ))) ≤
          ((2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
            (#(collPairs P g) : ℝ)) / (#(dispDistSet P g) : ℝ) := by
        intro d₁ hd₁
        rcases Finset.mem_image.mp hd₁ with ⟨x, hx, rfl⟩
        have hc1_pos : (0 : ℝ) < #(dispFiber P g (dist x (g.apply x))) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩)
        have hd2_term : ∀ d₂ ∈ dispDistSet P g,
            motionWeightHighFiberPair P b g (dist x (g.apply x)) d₂ *
              (((#(dispFiber P g d₂) - 1 : ℕ) : ℝ) /
                ((#(dispFiber P g (dist x (g.apply x))) : ℝ) * (#(dispDistSet P g) : ℝ))) ≤
            ((2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) /
              (#(dispDistSet P g) : ℝ)) *
              ((#(dispFiber P g d₂) : ℝ) * ((#(dispFiber P g d₂) - 1 : ℕ) : ℝ)) := by
          intro d₂ _
          have hmul := mul_motionWeightHighFiberPair_le P b g (dist x (g.apply x)) d₂
          have hdiv1 : motionWeightHighFiberPair P b g (dist x (g.apply x)) d₂ /
              (#(dispFiber P g (dist x (g.apply x))) : ℝ) ≤
              (2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
                (#(dispFiber P g d₂) : ℝ) := by
            rw [div_le_iff₀ hc1_pos, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hNpos]
            linarith
          have hdiv2 : motionWeightHighFiberPair P b g (dist x (g.apply x)) d₂ /
              ((#(dispFiber P g (dist x (g.apply x))) : ℝ) * (#(dispDistSet P g) : ℝ)) ≤
              ((2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) /
                (#(dispDistSet P g) : ℝ)) * (#(dispFiber P g d₂) : ℝ) := by
            rw [← div_div]
            refine (div_le_div_of_nonneg_right hdiv1 (le_of_lt hDpos)).trans_eq ?_
            ring
          calc
            motionWeightHighFiberPair P b g (dist x (g.apply x)) d₂ *
                (((#(dispFiber P g d₂) - 1 : ℕ) : ℝ) /
                  ((#(dispFiber P g (dist x (g.apply x))) : ℝ) * (#(dispDistSet P g) : ℝ)))
              = (motionWeightHighFiberPair P b g (dist x (g.apply x)) d₂ /
                  ((#(dispFiber P g (dist x (g.apply x))) : ℝ) * (#(dispDistSet P g) : ℝ))) *
                  ((#(dispFiber P g d₂) - 1 : ℕ) : ℝ) := by ring
            _ ≤ (((2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) /
                  (#(dispDistSet P g) : ℝ)) * (#(dispFiber P g d₂) : ℝ)) *
                  ((#(dispFiber P g d₂) - 1 : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_right hdiv2 (Nat.cast_nonneg _)
            _ = ((2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) /
                  (#(dispDistSet P g) : ℝ)) *
                  ((#(dispFiber P g d₂) : ℝ) * ((#(dispFiber P g d₂) - 1 : ℕ) : ℝ)) := by ring
        have hcoll_eq : (∑ d₂ ∈ dispDistSet P g,
            (#(dispFiber P g d₂) : ℝ) * ((#(dispFiber P g d₂) - 1 : ℕ) : ℝ)) =
            (#(collPairs P g) : ℝ) := by
          exact_mod_cast (card_collPairs_eq_sum P g).symm
        calc
          ∑ d₂ ∈ dispDistSet P g,
              motionWeightHighFiberPair P b g (dist x (g.apply x)) d₂ *
                (((#(dispFiber P g d₂) - 1 : ℕ) : ℝ) /
                  ((#(dispFiber P g (dist x (g.apply x))) : ℝ) * (#(dispDistSet P g) : ℝ)))
            ≤ ∑ d₂ ∈ dispDistSet P g,
                ((2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) /
                  (#(dispDistSet P g) : ℝ)) *
                  ((#(dispFiber P g d₂) : ℝ) * ((#(dispFiber P g d₂) - 1 : ℕ) : ℝ)) :=
              Finset.sum_le_sum hd2_term
          _ = ((2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
                (#(collPairs P g) : ℝ)) / (#(dispDistSet P g) : ℝ) := by
              rw [← Finset.mul_sum, hcoll_eq, div_mul_eq_mul_div]
      calc
        ∑ d₁ ∈ dispDistSet P g, ∑ d₂ ∈ dispDistSet P g,
            motionWeightHighFiberPair P b g d₁ d₂ *
              (((#(dispFiber P g d₂) - 1 : ℕ) : ℝ) /
                ((#(dispFiber P g d₁) : ℝ) * (#(dispDistSet P g) : ℝ)))
          ≤ ∑ _d₁ ∈ dispDistSet P g,
              (((2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
                (#(collPairs P g) : ℝ)) / (#(dispDistSet P g) : ℝ)) :=
            Finset.sum_le_sum hd1_term
        _ = (2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
              (#(collPairs P g) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hDpos)]
  have hsum_coll : (∑ g ∈ G, (#(collPairs P g) : ℝ)) ≤
      3 * (#P : ℝ) * ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ)) := by
    exact_mod_cast sum_card_collPairs_le P G b hG
  calc
    ∑ g ∈ G, ∑ d₁ ∈ dispDistSet P g, ∑ d₂ ∈ dispDistSet P g,
        motionWeightHighFiberPair P b g d₁ d₂ *
          (((#(dispFiber P g d₂) - 1 : ℕ) : ℝ) /
            ((#(dispFiber P g d₁) : ℝ) * (#(dispDistSet P g) : ℝ)))
      ≤ ∑ g ∈ G,
          (2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
            (#(collPairs P g) : ℝ) := Finset.sum_le_sum hterm
    _ = (2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          ∑ g ∈ G, (#(collPairs P g) : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ (2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          (3 * (#P : ℝ) * ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_coll (by positivity)
    _ = 6 * (#P : ℝ) * (distinctDistances P : ℝ) *
          (((#P : ℝ) * ((#P - 1 : ℕ) : ℝ)) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) := by ring
    _ = 6 * (#P : ℝ) * (distinctDistances P : ℝ) := by
        rw [div_self (ne_of_gt hNpos), mul_one]

/-- Refined Universal Pointwise Bound on `motionLambdaHigh`: for every rigid motion `g`,
`#P * (#P - 1) * (motionLambdaHigh P b g) ^ 2 ≤ 2 * distinctDistances P * distinctDistances (overlapSet P g)`
(cancelling `#(overlapSet P g) ^ 2` identically without replacing `distinctDistances (overlapSet P g)` by `distinctDistances P`). -/
theorem sq_motionLambdaHigh_le_distinctDistances_overlapSet (P : Finset ℝ²) (b : Bool)
    (g : RigidMotion) :
    (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * (motionLambdaHigh P b g) ^ 2 ≤
      2 * (distinctDistances P : ℝ) * (distinctDistances (overlapSet P g) : ℝ) := by
  unfold motionLambdaHigh
  by_cases hS0 : #(overlapSet P g) = 0
  · simp [hS0]
    positivity
  · have hSpos : (0 : ℝ) < #(overlapSet P g) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
    have hmul := mul_motionWeightHigh_le P b g
    have hsub_le : ((#(overlapSet P g) - 1 : ℕ) : ℝ) ≤ (#(overlapSet P g) : ℝ) := by
      exact_mod_cast Nat.sub_le (#(overlapSet P g)) 1
    have hmul' : (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHigh P b g ≤
        2 * (distinctDistances P : ℝ) * (#(overlapSet P g) : ℝ) ^ 2 := by
      calc
        (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHigh P b g
          ≤ 2 * (distinctDistances P : ℝ) *
              (#(overlapSet P g) : ℝ) * ((#(overlapSet P g) - 1 : ℕ) : ℝ) := hmul
        _ ≤ 2 * (distinctDistances P : ℝ) *
              (#(overlapSet P g) : ℝ) * (#(overlapSet P g) : ℝ) := by
            apply mul_le_mul_of_nonneg_left hsub_le (by positivity)
        _ = 2 * (distinctDistances P : ℝ) * (#(overlapSet P g) : ℝ) ^ 2 := by ring
    have hW_le := motionWeightHigh_le_distinctDistances_overlapSet P b g
    have hprod : (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * (motionWeightHigh P b g) ^ 2 ≤
        2 * (distinctDistances P : ℝ) * (distinctDistances (overlapSet P g) : ℝ) *
          (#(overlapSet P g) : ℝ) ^ 2 := by
      calc
        (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * (motionWeightHigh P b g) ^ 2
          = ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHigh P b g) * motionWeightHigh P b g := by ring
        _ ≤ (2 * (distinctDistances P : ℝ) * (#(overlapSet P g) : ℝ) ^ 2) *
              (distinctDistances (overlapSet P g) : ℝ) :=
            mul_le_mul hmul' hW_le (motionWeightHigh_nonneg P b g) (by positivity)
        _ = 2 * (distinctDistances P : ℝ) * (distinctDistances (overlapSet P g) : ℝ) *
              (#(overlapSet P g) : ℝ) ^ 2 := by ring
    rw [div_pow, mul_div_assoc', div_le_iff₀ (pow_pos hSpos 2)]
    exact hprod

/-- For any two positive natural numbers `c₁, c₂ ≥ 1` not both equal to `1`,
`(c₂ - 1) / c₁ + (c₁ - 1) / c₂ ≥ 1`. -/
theorem one_le_sub_one_div_add_sub_one_div {c₁ c₂ : ℕ}
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hne : ¬ (c₁ = 1 ∧ c₂ = 1)) :
    (1 : ℝ) ≤ ((c₂ - 1 : ℕ) : ℝ) / (c₁ : ℝ) + ((c₁ - 1 : ℕ) : ℝ) / (c₂ : ℝ) := by
  have hc₁_pos : (0 : ℝ) < c₁ := Nat.cast_pos.mpr hc₁
  have hc₂_pos : (0 : ℝ) < c₂ := Nat.cast_pos.mpr hc₂
  have hsub₁ : ((c₁ - 1 : ℕ) : ℝ) = (c₁ : ℝ) - 1 := by
    rw [Nat.cast_sub hc₁, Nat.cast_one]
  have hsub₂ : ((c₂ - 1 : ℕ) : ℝ) = (c₂ : ℝ) - 1 := by
    rw [Nat.cast_sub hc₂, Nat.cast_one]
  have hreal : (c₁ : ℝ) * (c₂ : ℝ) ≤
      (c₂ : ℝ) * ((c₂ - 1 : ℕ) : ℝ) + (c₁ : ℝ) * ((c₁ - 1 : ℕ) : ℝ) := by
    rw [hsub₁, hsub₂]
    rcases eq_or_lt_of_le hc₁ with rfl | hgt₁
    · have h2 : (2 : ℝ) ≤ (c₂ : ℝ) := by exact_mod_cast (show 2 ≤ c₂ by omega)
      have h1 : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
      nlinarith
    · rcases eq_or_lt_of_le hc₂ with rfl | hgt₂
      · have h2 : (2 : ℝ) ≤ (c₁ : ℝ) := by exact_mod_cast (show 2 ≤ c₁ by omega)
        have h1 : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
        nlinarith
      · have h2₁ : (2 : ℝ) ≤ (c₁ : ℝ) := by exact_mod_cast (show 2 ≤ c₁ by omega)
        have h2₂ : (2 : ℝ) ≤ (c₂ : ℝ) := by exact_mod_cast (show 2 ≤ c₂ by omega)
        nlinarith [sq_nonneg ((c₁ : ℝ) - (c₂ : ℝ))]
  rw [div_add_div _ _ (ne_of_gt hc₁_pos) (ne_of_gt hc₂_pos), le_div_iff₀ (mul_pos hc₁_pos hc₂_pos)]
  linarith

/-- Universal Double-Fiber Decomposition Identity: for ANY two positive natural numbers `c₁, c₂ ≥ 1`
(including `c₁ = c₂ = 1`),
`1 ≤ 1 / (c₁ * c₂) + (c₂ - 1) / c₁ + (c₁ - 1) / c₂`. -/
theorem one_le_inv_mul_add_sub_one_div_add_sub_one_div {c₁ c₂ : ℕ}
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) :
    (1 : ℝ) ≤ 1 / ((c₁ : ℝ) * (c₂ : ℝ)) +
      ((c₂ - 1 : ℕ) : ℝ) / (c₁ : ℝ) + ((c₁ - 1 : ℕ) : ℝ) / (c₂ : ℝ) := by
  have hc₁_pos : (0 : ℝ) < c₁ := Nat.cast_pos.mpr hc₁
  have hc₂_pos : (0 : ℝ) < c₂ := Nat.cast_pos.mpr hc₂
  have hsub₁ : ((c₁ - 1 : ℕ) : ℝ) = (c₁ : ℝ) - 1 := by
    rw [Nat.cast_sub hc₁, Nat.cast_one]
  have hsub₂ : ((c₂ - 1 : ℕ) : ℝ) = (c₂ : ℝ) - 1 := by
    rw [Nat.cast_sub hc₂, Nat.cast_one]
  have h1 : (1 : ℝ) ≤ (c₁ : ℝ) := by exact_mod_cast hc₁
  have h2 : (1 : ℝ) ≤ (c₂ : ℝ) := by exact_mod_cast hc₂
  have hreal : (c₁ : ℝ) * (c₂ : ℝ) ≤
      1 + (c₂ : ℝ) * ((c₂ - 1 : ℕ) : ℝ) + (c₁ : ℝ) * ((c₁ - 1 : ℕ) : ℝ) := by
    rw [hsub₁, hsub₂]
    nlinarith [sq_nonneg ((c₁ : ℝ) - (c₂ : ℝ)),
      mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have hcomb : 1 / ((c₁ : ℝ) * (c₂ : ℝ)) +
      ((c₂ - 1 : ℕ) : ℝ) / (c₁ : ℝ) + ((c₁ - 1 : ℕ) : ℝ) / (c₂ : ℝ) =
      (1 + (c₂ : ℝ) * ((c₂ - 1 : ℕ) : ℝ) + (c₁ : ℝ) * ((c₁ - 1 : ℕ) : ℝ)) /
        ((c₁ : ℝ) * (c₂ : ℝ)) := by
    have hne₁ : (c₁ : ℝ) ≠ 0 := ne_of_gt hc₁_pos
    have hne₂ : (c₂ : ℝ) ≠ 0 := ne_of_gt hc₂_pos
    field_simp
  rw [hcomb, le_div_iff₀ (mul_pos hc₁_pos hc₂_pos)]
  linarith

/-- Unconditional Collision-Regime Displacement-Normalized Weight Sum Bound: for any finite set `G`
of rigid motions all sharing orientation `b` and satisfying `2 * #(dispDistSet P g) ≤ #(overlapSet P g)`,
and any `2 ≤ #P`,
`∑ g ∈ G, motionWeightHigh P b g / #(dispDistSet P g) ≤ 24 * #P * distinctDistances P`. -/
theorem sum_motionWeightHigh_div_dispDistSet_on_coll_le
    (P : Finset ℝ²) (G : Finset RigidMotion) (b : Bool)
    (hG : ∀ g ∈ G, g.proper = b) (hP : 2 ≤ #P)
    (hcoll : ∀ g ∈ G, 2 * #(dispDistSet P g) ≤ #(overlapSet P g)) :
    ∑ g ∈ G, motionWeightHigh P b g / (#(dispDistSet P g) : ℝ) ≤
      24 * (#P : ℝ) * (distinctDistances P : ℝ) := by
  have hNpos : 0 < (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) := by
    have h1 : 1 ≤ #P - 1 := by omega
    have h1R : (1 : ℝ) ≤ ((#P - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    have h2R : (2 : ℝ) ≤ (#P : ℝ) := by exact_mod_cast hP
    positivity
  have hterm : ∀ g ∈ G,
      motionWeightHigh P b g / (#(dispDistSet P g) : ℝ) ≤
        (8 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          (#(collPairs P g) : ℝ) := by
    intro g hg
    by_cases hD0 : #(dispDistSet P g) = 0
    · simp only [hD0, Nat.cast_zero, div_zero]
      positivity
    · have hDpos : (0 : ℝ) < #(dispDistSet P g) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD0)
      have hmul := mul_motionWeightHigh_le P b g
      have hsub_le : ((#(overlapSet P g) - 1 : ℕ) : ℝ) ≤ (#(overlapSet P g) : ℝ) := by
        exact_mod_cast Nat.sub_le (#(overlapSet P g)) 1
      have hsq_nat := sq_card_overlapSet_le_four_mul_dispDistSet_mul_collPairs P g (hcoll g hg)
      have hsq : ((#(overlapSet P g) : ℝ)) ^ 2 ≤
          4 * (#(dispDistSet P g) : ℝ) * (#(collPairs P g) : ℝ) := by
        exact_mod_cast hsq_nat
      have hle1 : (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) *
          (motionWeightHigh P b g / (#(dispDistSet P g) : ℝ)) ≤
          8 * (distinctDistances P : ℝ) * (#(collPairs P g) : ℝ) := by
        rw [mul_div_assoc', div_le_iff₀ hDpos]
        calc
          (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHigh P b g
            ≤ 2 * (distinctDistances P : ℝ) *
                (#(overlapSet P g) : ℝ) * ((#(overlapSet P g) - 1 : ℕ) : ℝ) := hmul
          _ ≤ 2 * (distinctDistances P : ℝ) *
                (#(overlapSet P g) : ℝ) * (#(overlapSet P g) : ℝ) := by
              apply mul_le_mul_of_nonneg_left hsub_le (by positivity)
          _ = 2 * (distinctDistances P : ℝ) * ((#(overlapSet P g) : ℝ)) ^ 2 := by ring
          _ ≤ 2 * (distinctDistances P : ℝ) *
                (4 * (#(dispDistSet P g) : ℝ) * (#(collPairs P g) : ℝ)) := by
              apply mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = 8 * (distinctDistances P : ℝ) * (#(collPairs P g) : ℝ) *
                (#(dispDistSet P g) : ℝ) := by ring
      rw [div_mul_eq_mul_div, le_div_iff₀ hNpos]
      linarith
  have hsum_coll : (∑ g ∈ G, (#(collPairs P g) : ℝ)) ≤
      3 * (#P : ℝ) * ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ)) := by
    exact_mod_cast sum_card_collPairs_le P G b hG
  calc
    ∑ g ∈ G, motionWeightHigh P b g / (#(dispDistSet P g) : ℝ)
      ≤ ∑ g ∈ G, (8 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          (#(collPairs P g) : ℝ) := Finset.sum_le_sum hterm
    _ = (8 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          ∑ g ∈ G, (#(collPairs P g) : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ (8 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          (3 * (#P : ℝ) * ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_coll (by positivity)
    _ = 24 * (#P : ℝ) * (distinctDistances P : ℝ) *
          (((#P : ℝ) * ((#P - 1 : ℕ) : ℝ)) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) := by ring
    _ = 24 * (#P : ℝ) * (distinctDistances P : ℝ) := by
        rw [div_self (ne_of_gt hNpos), mul_one]

open Classical in
/-- Directed segments `(y, gm.apply y) ∈ orderedPairsAtDist P d₂` from `y ∈ (dispFiber P gm d₂).erase p₂`
satisfying `dispVec gm y = dispVec gm p₂`. -/
noncomputable def sameVecSegSlice (P : Finset ℝ²) (p₂ : ℝ²) (d₂ : ℝ) (gm : RigidMotion) :
    Finset (ℝ² × ℝ²) :=
  (((dispFiber P gm d₂).erase p₂).filter (fun y => dispVec gm y = dispVec gm p₂)).image
    (fun y => (y, gm.apply y))

open Classical in
/-- Directed segments `(y, gm.apply y) ∈ orderedPairsAtDist P d₂` from `y ∈ (dispFiber P gm d₂).erase p₂`
satisfying `gm.apply y ≠ p₂ ∧ dispVec gm (gm.apply y) = dispVec gm p₂`. -/
noncomputable def applyVecSegSlice (P : Finset ℝ²) (p₂ : ℝ²) (d₂ : ℝ) (gm : RigidMotion) :
    Finset (ℝ² × ℝ²) :=
  (((dispFiber P gm d₂).erase p₂).filter
    (fun y => gm.apply y ≠ p₂ ∧ dispVec gm (gm.apply y) = dispVec gm p₂)).image
    (fun y => (y, gm.apply y))

theorem sameVecSegSlice_subset_orderedPairsAtDist (P : Finset ℝ²) (p₂ : ℝ²) (d₂ : ℝ)
    (gm : RigidMotion) :
    sameVecSegSlice P p₂ d₂ gm ⊆ orderedPairsAtDist P d₂ := by
  classical
  intro pq hpq
  rcases Finset.mem_image.mp hpq with ⟨y, hy, rfl⟩
  simp only [dispFiber, overlapSet, orderedPairsAtDist, Finset.mem_filter,
    Finset.mem_erase, Finset.mem_offDiag] at hy ⊢
  exact ⟨⟨hy.1.2.1.1, hy.1.2.1.2.1, hy.1.2.1.2.2.symm⟩, hy.1.2.2⟩

theorem applyVecSegSlice_subset_orderedPairsAtDist (P : Finset ℝ²) (p₂ : ℝ²) (d₂ : ℝ)
    (gm : RigidMotion) :
    applyVecSegSlice P p₂ d₂ gm ⊆ orderedPairsAtDist P d₂ := by
  classical
  intro pq hpq
  rcases Finset.mem_image.mp hpq with ⟨y, hy, rfl⟩
  simp only [dispFiber, overlapSet, orderedPairsAtDist, Finset.mem_filter,
    Finset.mem_erase, Finset.mem_offDiag] at hy ⊢
  exact ⟨⟨hy.1.2.1.1, hy.1.2.1.2.1, hy.1.2.1.2.2.symm⟩, hy.1.2.2⟩

/-- Global Disjointness of `sameVecSegSlice` across ALL improper motions `gm ∈ G` (without fixing
`p₁` or `p₃`!). -/
theorem pairwiseDisjoint_sameVecSegSlice_of_improper (P : Finset ℝ²) (G : Finset RigidMotion)
    (hG : ∀ gm ∈ G, gm.proper = false) (p₂ : ℝ²) (d₂ : ℝ) :
    (G : Set RigidMotion).PairwiseDisjoint (sameVecSegSlice P p₂ d₂) := by
  classical
  intro gm₁ hgm₁ gm₂ hgm₂ hne
  change Disjoint (sameVecSegSlice P p₂ d₂ gm₁) (sameVecSegSlice P p₂ d₂ gm₂)
  rw [Finset.disjoint_left]
  intro pq hpq₁ hpq₂
  rcases Finset.mem_image.mp hpq₁ with ⟨y₁, hy₁, rfl⟩
  rcases Finset.mem_image.mp hpq₂ with ⟨y₂, hy₂, heq⟩
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, hap⟩
  simp only [Finset.mem_filter, Finset.mem_erase] at hy₁ hy₂
  exact hne (eq_of_improper_of_apply_eq_of_dispVec_eq
    (hG gm₁ hgm₁) (hG gm₂ hgm₂) hap.symm hy₁.1.1 hy₁.2 hy₂.2)

/-- Global Disjointness of `applyVecSegSlice` across ALL improper motions `gm ∈ G` (without fixing
`p₁` or `p₃`!). -/
theorem pairwiseDisjoint_applyVecSegSlice_of_improper (P : Finset ℝ²) (G : Finset RigidMotion)
    (hG : ∀ gm ∈ G, gm.proper = false) (p₂ : ℝ²) (d₂ : ℝ) :
    (G : Set RigidMotion).PairwiseDisjoint (applyVecSegSlice P p₂ d₂) := by
  classical
  intro gm₁ hgm₁ gm₂ hgm₂ hne
  change Disjoint (applyVecSegSlice P p₂ d₂ gm₁) (applyVecSegSlice P p₂ d₂ gm₂)
  rw [Finset.disjoint_left]
  intro pq hpq₁ hpq₂
  rcases Finset.mem_image.mp hpq₁ with ⟨y₁, hy₁, rfl⟩
  rcases Finset.mem_image.mp hpq₂ with ⟨y₂, hy₂, heq⟩
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, hap⟩
  simp only [Finset.mem_filter, Finset.mem_erase] at hy₁ hy₂
  have hvec₂ : dispVec gm₂ (gm₁.apply y₂) = dispVec gm₂ p₂ := by
    rw [← hap]; exact hy₂.2.2
  exact hne (eq_of_improper_of_apply_eq_of_dispVec_eq
    (hG gm₁ hgm₁) (hG gm₂ hgm₂) hap.symm hy₁.2.1 hy₁.2.2 hvec₂)

/-- For any improper rigid motion `gm` (`gm.proper = false`) and any `p₂ ∈ dispFiber P gm d₂`,
`#(dispFiber P gm d₂) - 2 ≤ #(sameVecSegSlice P p₂ d₂ gm) + #(applyVecSegSlice P p₂ d₂ gm)`. -/
theorem card_dispFiber_sub_two_le_sameVecSegSlice_add_applyVecSegSlice (P : Finset ℝ²)
    {gm : RigidMotion} (himp : gm.proper = false) {p₂ : ℝ²} {d₂ : ℝ}
    (hp₂ : p₂ ∈ dispFiber P gm d₂) :
    #(dispFiber P gm d₂) - 2 ≤
      #(sameVecSegSlice P p₂ d₂ gm) + #(applyVecSegSlice P p₂ d₂ gm) := by
  classical
  let F := (dispFiber P gm d₂).erase p₂
  have hF_card : #F = #(dispFiber P gm d₂) - 1 := Finset.card_erase_of_mem hp₂
  let F_eq := F.filter (fun y => gm.apply y = p₂)
  let F_ne := F.filter (fun y => gm.apply y ≠ p₂)
  have hsplit : #F_eq + #F_ne = #F :=
    Finset.card_filter_add_card_filter_not (fun y => gm.apply y = p₂)
  have hFeq_le : #F_eq ≤ 1 := by
    refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ => ?_
    exact gm.apply_injective ((Finset.mem_filter.mp hy₁).2.trans (Finset.mem_filter.mp hy₂).2.symm)
  let A := F.filter (fun y => dispVec gm y = dispVec gm p₂)
  let B := F.filter (fun y => gm.apply y ≠ p₂ ∧ dispVec gm (gm.apply y) = dispVec gm p₂)
  have hsub : F_ne ⊆ A ∪ B := by
    intro y hy
    simp only [F_ne, F, A, B, dispFiber, Finset.mem_union, Finset.mem_filter,
      Finset.mem_erase] at hy hp₂ ⊢
    rcases dispVec_eq_or_dispVec_apply_eq_of_dist_eq_of_improper himp
      (hp₂.2.trans hy.1.2.2.symm) with h1 | h2
    · left; exact ⟨hy.1, h1⟩
    · right; exact ⟨hy.1, hy.2, h2⟩
  have hFne_le : #F_ne ≤ #A + #B := (Finset.card_le_card hsub).trans (Finset.card_union_le A B)
  have hA_card : #(sameVecSegSlice P p₂ d₂ gm) = #A :=
    Finset.card_image_of_injective A fun _ _ h => (Prod.ext_iff.mp h).1
  have hB_card : #(applyVecSegSlice P p₂ d₂ gm) = #B :=
    Finset.card_image_of_injective B fun _ _ h => (Prod.ext_iff.mp h).1
  omega

/-- Global Single-Point Pinned Improper Fiber Collision Sum Bound: for any finite set `G` of
improper motions (`∀ gm ∈ G, gm.proper = false`), any point `p₂ : ℝ²`, and any distance `d₂ : ℝ`,
`∑ gm ∈ G.filter (fun gm => p₂ ∈ dispFiber P gm d₂), (#(dispFiber P gm d₂) - 2) ≤ 2 * orderedDistMult P d₂`
(with NO `#P` factor and WITHOUT fixing `p₁` or `p₃`!). -/
theorem sum_dispFiber_sub_two_given_point_dist_le_of_improper
    (P : Finset ℝ²) (G : Finset RigidMotion)
    (hG : ∀ gm ∈ G, gm.proper = false) (p₂ : ℝ²) (d₂ : ℝ) :
    ∑ gm ∈ G.filter (fun gm => p₂ ∈ dispFiber P gm d₂),
      (#(dispFiber P gm d₂) - 2) ≤ 2 * orderedDistMult P d₂ := by
  classical
  let G2 := G.filter (fun gm => p₂ ∈ dispFiber P gm d₂)
  have hsub_G : (G2 : Set RigidMotion) ⊆ (G : Set RigidMotion) := by
    intro gm hgm
    exact (Finset.mem_filter.mp hgm).1
  have hdisj₁ : (G2 : Set RigidMotion).PairwiseDisjoint (sameVecSegSlice P p₂ d₂) :=
    (pairwiseDisjoint_sameVecSegSlice_of_improper P G hG p₂ d₂).subset hsub_G
  have hdisj₂ : (G2 : Set RigidMotion).PairwiseDisjoint (applyVecSegSlice P p₂ d₂) :=
    (pairwiseDisjoint_applyVecSegSlice_of_improper P G hG p₂ d₂).subset hsub_G
  have hsub₁ : G2.biUnion (sameVecSegSlice P p₂ d₂) ⊆ orderedPairsAtDist P d₂ := by
    intro pq hpq
    rcases Finset.mem_biUnion.mp hpq with ⟨gm, _, hpqg⟩
    exact sameVecSegSlice_subset_orderedPairsAtDist P p₂ d₂ gm hpqg
  have hsub₂ : G2.biUnion (applyVecSegSlice P p₂ d₂) ⊆ orderedPairsAtDist P d₂ := by
    intro pq hpq
    rcases Finset.mem_biUnion.mp hpq with ⟨gm, _, hpqg⟩
    exact applyVecSegSlice_subset_orderedPairsAtDist P p₂ d₂ gm hpqg
  have hsum₁ : ∑ gm ∈ G2, #(sameVecSegSlice P p₂ d₂ gm) ≤ orderedDistMult P d₂ := by
    rw [← Finset.card_biUnion hdisj₁]
    exact Finset.card_le_card hsub₁
  have hsum₂ : ∑ gm ∈ G2, #(applyVecSegSlice P p₂ d₂ gm) ≤ orderedDistMult P d₂ := by
    rw [← Finset.card_biUnion hdisj₂]
    exact Finset.card_le_card hsub₂
  calc
    ∑ gm ∈ G2, (#(dispFiber P gm d₂) - 2)
      ≤ ∑ gm ∈ G2, (#(sameVecSegSlice P p₂ d₂ gm) + #(applyVecSegSlice P p₂ d₂ gm)) := by
        refine Finset.sum_le_sum fun gm hgm => ?_
        simp only [G2, Finset.mem_filter] at hgm
        exact card_dispFiber_sub_two_le_sameVecSegSlice_add_applyVecSegSlice P (hG gm hgm.1) hgm.2
    _ = (∑ gm ∈ G2, #(sameVecSegSlice P p₂ d₂ gm)) +
          ∑ gm ∈ G2, #(applyVecSegSlice P p₂ d₂ gm) := Finset.sum_add_distrib
    _ ≤ orderedDistMult P d₂ + orderedDistMult P d₂ := add_le_add hsum₁ hsum₂
    _ = 2 * orderedDistMult P d₂ := by ring

/-- Summing `motionWeightHighFiberPair P b g d₁ d₂` over `d₁ ∈ dispDistSet P g` recovers
`motionWeightHighFiber P b g d₂`. -/
theorem sum_motionWeightHighFiberPair_eq_motionWeightHighFiber (P : Finset ℝ²) (b : Bool)
    (g : RigidMotion) (d₂ : ℝ) :
    ∑ d₁ ∈ dispDistSet P g, motionWeightHighFiberPair P b g d₁ d₂ =
      motionWeightHighFiber P b g d₂ := by
  classical
  unfold motionWeightHighFiberPair motionWeightHighFiber motionWeightHighFilter
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_div, ← Nat.cast_sum]
  congr 2
  let Q_gd := (Q_non_coll_dist P r).filter
    (fun q => quadMotion b q = g ∧ dist q.1.2 (g.apply q.1.2) = d₂)
  let f : (ℝ² × ℝ²) × (ℝ² × ℝ²) → ℝ := fun q => dist q.1.1 (g.apply q.1.1)
  have hsub : Q_gd.image f ⊆ dispDistSet P g := by
    intro d₁ hd₁
    rcases Finset.mem_image.mp hd₁ with ⟨q, hq, rfl⟩
    rcases Finset.mem_filter.mp hq with ⟨hq_mem, rfl, _⟩
    have hfst := fst_mem_orderedPairsAtDist_overlapSet_of_mem_Q_non_coll_dist b hq_mem
    have hp1 : q.1.1 ∈ overlapSet P (quadMotion b q) :=
      (Finset.mem_offDiag.mp (Finset.mem_filter.mp hfst).1).1
    exact Finset.mem_image_of_mem _ hp1
  have hfilter : ∀ d₁ : ℝ,
      (Q_non_coll_dist P r).filter
        (fun q => quadMotion b q = g ∧ (dist q.1.1 (g.apply q.1.1) = d₁ ∧ dist q.1.2 (g.apply q.1.2) = d₂)) =
        Q_gd.filter (fun q => f q = d₁) := by
    intro d₁
    ext q
    simp only [Q_gd, f, Finset.mem_filter]
    tauto
  simp_rw [hfilter]
  rw [Finset.card_eq_sum_card_image f Q_gd]
  symm
  apply Finset.sum_subset hsub
  intro d₁ _ hd₁_not
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro q hq heq
  exact hd₁_not (Finset.mem_image.mpr ⟨q, hq, heq⟩)

/-- Summing `motionWeightHighFiberPair P b g d₁ d₂` over `d₁, d₂ ∈ dispDistSet P g` recovers
`motionWeightHigh P b g`. -/
theorem sum_motionWeightHighFiberPair_eq_motionWeightHigh (P : Finset ℝ²) (b : Bool)
    (g : RigidMotion) :
    ∑ d₁ ∈ dispDistSet P g, ∑ d₂ ∈ dispDistSet P g,
      motionWeightHighFiberPair P b g d₁ d₂ = motionWeightHigh P b g := by
  rw [Finset.sum_comm]
  simp_rw [sum_motionWeightHighFiberPair_eq_motionWeightHighFiber]
  exact sum_motionWeightHighFiber_eq_motionWeightHigh P b g

/-- Pair-Pinned Proper Fiber Collision Sum Bound: for any finite set `G` of proper rotations with
`gp.c ∉ {1, -1}` and any distinct points `p₂, p₄ ∈ P` (`p₂ ≠ p₄`),
`∑ gp ∈ G.filter (fun gp => gp.apply p₂ = p₄), (#(dispFiber P gp (dist p₂ p₄)) - 1) ≤ 2 * #(P.erase p₂)`. -/
theorem sum_dispFiber_sub_one_given_pair_le_of_proper
    (P : Finset ℝ²) (G : Finset RigidMotion)
    (hG : ∀ gp ∈ G, gp.proper = true ∧ gp.c ≠ 1 ∧ gp.c ≠ -1)
    {p₂ p₄ : ℝ²} (hp₂ : p₂ ∈ P) (hp₄ : p₄ ∈ P) (hne24 : p₂ ≠ p₄) :
    ∑ gp ∈ G.filter (fun gp => gp.apply p₂ = p₄),
      (#(dispFiber P gp (dist p₂ p₄)) - 1) ≤ 2 * #(P.erase p₂) := by
  classical
  have h1 := sum_dispFiber_sub_one_given_triple_le_of_proper P G hG hne24 p₂
  have hfilt : G.filter (fun gp => gp.apply p₂ = p₄) =
      G.filter (fun gp => gp.apply p₂ = p₄ ∧ p₂ ∈ overlapSet P gp) := by
    ext gp
    simp only [overlapSet, Finset.mem_filter]
    constructor
    · rintro ⟨hgp, hap⟩
      exact ⟨hgp, hap, hp₂, hap.symm ▸ hp₄, hap.symm ▸ hne24.symm⟩
    · rintro ⟨hgp, hap, _⟩
      exact ⟨hgp, hap⟩
  rw [hfilt]
  refine (le_of_eq ?_).trans h1
  refine Finset.sum_congr rfl fun gp hgp => ?_
  rw [(Finset.mem_filter.mp hgp).2.1]

/-- Pair-Pinned Improper Fiber Collision Sum Bound: for any finite set `G` of improper motions
(`∀ gm ∈ G, gm.proper = false`) and any distinct points `p₂, p₄ ∈ P` (`p₂ ≠ p₄`),
`∑ gm ∈ G.filter (fun gm => gm.apply p₂ = p₄), (#(dispFiber P gm (dist p₂ p₄)) - 1) ≤ 3 * #(P.erase p₂)`. -/
theorem sum_dispFiber_sub_one_given_pair_le_of_improper
    (P : Finset ℝ²) (G : Finset RigidMotion)
    (hG : ∀ gm ∈ G, gm.proper = false)
    {p₂ p₄ : ℝ²} (hp₂ : p₂ ∈ P) (hp₄ : p₄ ∈ P) (hne24 : p₂ ≠ p₄) :
    ∑ gm ∈ G.filter (fun gm => gm.apply p₂ = p₄),
      (#(dispFiber P gm (dist p₂ p₄)) - 1) ≤ 3 * #(P.erase p₂) := by
  classical
  have h1 := sum_dispFiber_sub_one_given_triple_le_of_improper P G hG (p₁ := p₂) hne24
  have hfilt : G.filter (fun gm => gm.apply p₂ = p₄) =
      G.filter (fun gm => gm.apply p₂ = p₄ ∧ p₂ ∈ overlapSet P gm) := by
    ext gm
    simp only [overlapSet, Finset.mem_filter]
    constructor
    · rintro ⟨hgm, hap⟩
      exact ⟨hgm, hap, hp₂, hap.symm ▸ hp₄, hap.symm ▸ hne24.symm⟩
    · rintro ⟨hgm, hap, _⟩
      exact ⟨hgm, hap⟩
  rw [hfilt]
  have hsum_eq : ∑ gm ∈ G.filter (fun gm => gm.apply p₂ = p₄ ∧ p₂ ∈ overlapSet P gm),
      (#(dispFiber P gm (dist p₂ p₄)) - 1) =
      ∑ gm ∈ G.filter (fun gm => gm.apply p₂ = p₄ ∧ p₂ ∈ overlapSet P gm),
        (#(dispFiber P gm (dist p₂ (gm.apply p₂))) - 1) := by
    refine Finset.sum_congr rfl fun gm hgm => ?_
    rw [(Finset.mem_filter.mp hgm).2.1]
  omega

/-- For any finite set `G` of rigid motions, any point set `P`, and any distance `d : ℝ`,
`∑ g ∈ G, #(collPairsAtDist P g d) = ∑ pq ∈ orderedPairsAtDist P d, ∑ g ∈ G.filter (fun g => g.apply pq.1 = pq.2), (#(dispFiber P g d) - 1)`. -/
theorem sum_card_collPairsAtDist_eq_sum_orderedPairsAtDist
    (P : Finset ℝ²) (G : Finset RigidMotion) (d : ℝ) :
    ∑ g ∈ G, #(collPairsAtDist P g d) =
      ∑ pq ∈ orderedPairsAtDist P d,
        ∑ g ∈ G.filter (fun g => g.apply pq.1 = pq.2),
          (#(dispFiber P g d) - 1) := by
  classical
  have hfiber : ∀ g ∈ G,
      #(collPairsAtDist P g d) =
        ∑ pq ∈ orderedPairsAtDist P d,
          if g.apply pq.1 = pq.2 then #(dispFiber P g d) - 1 else 0 := by
    intro g _
    rw [card_collPairsAtDist, ← Finset.sum_filter]
    have hbij : (orderedPairsAtDist P d).filter (fun pq => g.apply pq.1 = pq.2) =
        (dispFiber P g d).image (fun x => (x, g.apply x)) := by
      ext ⟨x, y⟩
      simp only [orderedPairsAtDist, dispFiber, overlapSet, Finset.mem_filter,
        Finset.mem_offDiag, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨hx, hy, hne⟩, hd⟩, rfl⟩
        exact ⟨x, ⟨⟨hx, hy, hne.symm⟩, hd⟩, rfl, rfl⟩
      · rintro ⟨z, ⟨⟨hz, hgz, hne⟩, hd⟩, rfl, rfl⟩
        exact ⟨⟨⟨hz, hgz, hne.symm⟩, hd⟩, rfl⟩
    have hcard : #((orderedPairsAtDist P d).filter (fun pq => g.apply pq.1 = pq.2)) =
        #(dispFiber P g d) := by
      rw [hbij]
      exact Finset.card_image_of_injective _ fun _ _ h => (Prod.ext_iff.mp h).1
    rw [Finset.sum_const, smul_eq_mul, hcard]
  calc
    ∑ g ∈ G, #(collPairsAtDist P g d)
      = ∑ g ∈ G, ∑ pq ∈ orderedPairsAtDist P d,
          if g.apply pq.1 = pq.2 then #(dispFiber P g d) - 1 else 0 :=
        Finset.sum_congr rfl hfiber
    _ = ∑ pq ∈ orderedPairsAtDist P d, ∑ g ∈ G,
          if g.apply pq.1 = pq.2 then #(dispFiber P g d) - 1 else 0 := Finset.sum_comm
    _ = ∑ pq ∈ orderedPairsAtDist P d,
          ∑ g ∈ G.filter (fun g => g.apply pq.1 = pq.2),
            (#(dispFiber P g d) - 1) := by
        refine Finset.sum_congr rfl fun pq _ => ?_
        rw [← Finset.sum_filter]

/-- Per-Distance Collision Sum Bound for Proper Rotations: for any finite set `G` of proper rotations
(`∀ gp ∈ G, gp.proper = true ∧ gp.c ≠ 1 ∧ gp.c ≠ -1`) and any distance `d : ℝ`,
`∑ gp ∈ G, #(collPairsAtDist P gp d) ≤ 2 * (#P - 1) * orderedDistMult P d`. -/
theorem sum_collPairsAtDist_le_of_proper
    (P : Finset ℝ²) (G : Finset RigidMotion)
    (hG : ∀ gp ∈ G, gp.proper = true ∧ gp.c ≠ 1 ∧ gp.c ≠ -1) (d : ℝ) :
    ∑ gp ∈ G, #(collPairsAtDist P gp d) ≤ 2 * (#P - 1) * orderedDistMult P d := by
  classical
  rw [sum_card_collPairsAtDist_eq_sum_orderedPairsAtDist]
  have hterm : ∀ pq ∈ orderedPairsAtDist P d,
      ∑ gp ∈ G.filter (fun gp => gp.apply pq.1 = pq.2), (#(dispFiber P gp d) - 1) ≤
        2 * (#P - 1) := by
    rintro ⟨p₂, p₄⟩ hpq
    simp only [orderedPairsAtDist, Finset.mem_filter, Finset.mem_offDiag] at hpq ⊢
    rcases hpq with ⟨⟨hp₂, hp₄, hne24⟩, rfl⟩
    have h1 := sum_dispFiber_sub_one_given_pair_le_of_proper P G hG hp₂ hp₄ hne24
    have herase : #(P.erase p₂) = #P - 1 := Finset.card_erase_of_mem hp₂
    omega
  calc
    ∑ pq ∈ orderedPairsAtDist P d,
        ∑ gp ∈ G.filter (fun gp => gp.apply pq.1 = pq.2), (#(dispFiber P gp d) - 1)
      ≤ ∑ _pq ∈ orderedPairsAtDist P d, 2 * (#P - 1) := Finset.sum_le_sum hterm
    _ = 2 * (#P - 1) * orderedDistMult P d := by
        unfold orderedDistMult
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- For every rigid motion `g` and point set `P`,
`2 * (#(overlapSet P g) - #(dispDistSet P g)) ≤ #(collPairs P g)`. -/
theorem two_mul_card_overlapSet_sub_dispDistSet_le_collPairs
    (P : Finset ℝ²) (g : RigidMotion) :
    2 * (#(overlapSet P g) - #(dispDistSet P g)) ≤ #(collPairs P g) := by
  classical
  have h1 := (sum_card_dispFiber P g).symm
  have h2 := card_collPairs_eq_sum P g
  have h3 : #(dispDistSet P g) = ∑ _d ∈ dispDistSet P g, 1 := by simp
  have hle : ∑ d ∈ dispDistSet P g, 2 * (#(dispFiber P g d) - 1) ≤
      ∑ d ∈ dispDistSet P g, #(dispFiber P g d) * (#(dispFiber P g d) - 1) := by
    refine Finset.sum_le_sum fun d hd => ?_
    rcases Finset.mem_image.mp hd with ⟨x, hx, rfl⟩
    have hpos : 1 ≤ #(dispFiber P g (dist x (g.apply x))) :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
    rcases eq_or_lt_of_le hpos with h1_eq | h2_le
    · rw [← h1_eq]
    · exact Nat.mul_le_mul_right _ h2_le
  have hsum_sub : ∑ d ∈ dispDistSet P g, (#(dispFiber P g d) - 1) =
      #(overlapSet P g) - #(dispDistSet P g) := by
    have hadd : (∑ d ∈ dispDistSet P g, (#(dispFiber P g d) - 1)) + #(dispDistSet P g) =
        #(overlapSet P g) := by
      rw [h3, ← Finset.sum_add_distrib, h1]
      refine Finset.sum_congr rfl fun d hd => ?_
      rcases Finset.mem_image.mp hd with ⟨x, hx, rfl⟩
      have hpos : 1 ≤ #(dispFiber P g (dist x (g.apply x))) :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
      omega
    omega
  rw [← Finset.mul_sum, hsum_sub, ← h2] at hle
  exact hle

/-- Symmetric Double-Fiber Reciprocal-Collision Sum Bound (swapping `d₁` and `d₂`): for any finite
set `G` of rigid motions all sharing orientation `b`, and any `2 ≤ #P`,
`∑ g ∈ G, ∑ d₁ ∈ dispDistSet P g, ∑ d₂ ∈ dispDistSet P g, motionWeightHighFiberPair P b g d₁ d₂ * ((#(dispFiber P g d₁) - 1) / (#(dispFiber P g d₂) * #(dispDistSet P g))) ≤ 6 * #P * distinctDistances P`. -/
theorem sum_motionWeightHighFiberPair_mul_sub_one_div_dispDistSet_le_left
    (P : Finset ℝ²) (G : Finset RigidMotion) (b : Bool)
    (hG : ∀ g ∈ G, g.proper = b) (hP : 2 ≤ #P) :
    ∑ g ∈ G, ∑ d₁ ∈ dispDistSet P g, ∑ d₂ ∈ dispDistSet P g,
      motionWeightHighFiberPair P b g d₁ d₂ *
        (((#(dispFiber P g d₁) - 1 : ℕ) : ℝ) /
          ((#(dispFiber P g d₂) : ℝ) * (#(dispDistSet P g) : ℝ))) ≤
      6 * (#P : ℝ) * (distinctDistances P : ℝ) := by
  have hNpos : 0 < (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) := by
    have h1 : 1 ≤ #P - 1 := by omega
    have h1R : (1 : ℝ) ≤ ((#P - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    have h2R : (2 : ℝ) ≤ (#P : ℝ) := by exact_mod_cast hP
    positivity
  have hterm : ∀ g ∈ G,
      ∑ d₁ ∈ dispDistSet P g, ∑ d₂ ∈ dispDistSet P g,
        motionWeightHighFiberPair P b g d₁ d₂ *
          (((#(dispFiber P g d₁) - 1 : ℕ) : ℝ) /
            ((#(dispFiber P g d₂) : ℝ) * (#(dispDistSet P g) : ℝ))) ≤
        (2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          (#(collPairs P g) : ℝ) := by
    intro g _
    rw [Finset.sum_comm]
    by_cases hD0 : #(dispDistSet P g) = 0
    · simp only [hD0, Nat.cast_zero, mul_zero, div_zero, Finset.sum_const_zero]
      positivity
    · have hDpos : (0 : ℝ) < #(dispDistSet P g) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD0)
      have hd2_term : ∀ d₂ ∈ dispDistSet P g,
          ∑ d₁ ∈ dispDistSet P g,
            motionWeightHighFiberPair P b g d₁ d₂ *
              (((#(dispFiber P g d₁) - 1 : ℕ) : ℝ) /
                ((#(dispFiber P g d₂) : ℝ) * (#(dispDistSet P g) : ℝ))) ≤
          ((2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
            (#(collPairs P g) : ℝ)) / (#(dispDistSet P g) : ℝ) := by
        intro d₂ hd₂
        rcases Finset.mem_image.mp hd₂ with ⟨x, hx, rfl⟩
        have hc2_pos : (0 : ℝ) < #(dispFiber P g (dist x (g.apply x))) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩)
        have hd1_term : ∀ d₁ ∈ dispDistSet P g,
            motionWeightHighFiberPair P b g d₁ (dist x (g.apply x)) *
              (((#(dispFiber P g d₁) - 1 : ℕ) : ℝ) /
                ((#(dispFiber P g (dist x (g.apply x))) : ℝ) * (#(dispDistSet P g) : ℝ))) ≤
            ((2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) /
              (#(dispDistSet P g) : ℝ)) *
              ((#(dispFiber P g d₁) : ℝ) * ((#(dispFiber P g d₁) - 1 : ℕ) : ℝ)) := by
          intro d₁ _
          have hmul := mul_motionWeightHighFiberPair_le P b g d₁ (dist x (g.apply x))
          have hdiv1 : motionWeightHighFiberPair P b g d₁ (dist x (g.apply x)) /
              (#(dispFiber P g (dist x (g.apply x))) : ℝ) ≤
              (2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
                (#(dispFiber P g d₁) : ℝ) := by
            rw [div_le_iff₀ hc2_pos, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hNpos]
            linarith
          have hdiv2 : motionWeightHighFiberPair P b g d₁ (dist x (g.apply x)) /
              ((#(dispFiber P g (dist x (g.apply x))) : ℝ) * (#(dispDistSet P g) : ℝ)) ≤
              ((2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) /
                (#(dispDistSet P g) : ℝ)) * (#(dispFiber P g d₁) : ℝ) := by
            rw [← div_div]
            refine (div_le_div_of_nonneg_right hdiv1 (le_of_lt hDpos)).trans_eq ?_
            ring
          calc
            motionWeightHighFiberPair P b g d₁ (dist x (g.apply x)) *
                (((#(dispFiber P g d₁) - 1 : ℕ) : ℝ) /
                  ((#(dispFiber P g (dist x (g.apply x))) : ℝ) * (#(dispDistSet P g) : ℝ)))
              = (motionWeightHighFiberPair P b g d₁ (dist x (g.apply x)) /
                  ((#(dispFiber P g (dist x (g.apply x))) : ℝ) * (#(dispDistSet P g) : ℝ))) *
                  ((#(dispFiber P g d₁) - 1 : ℕ) : ℝ) := by ring
            _ ≤ (((2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) /
                  (#(dispDistSet P g) : ℝ)) * (#(dispFiber P g d₁) : ℝ)) *
                  ((#(dispFiber P g d₁) - 1 : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_right hdiv2 (Nat.cast_nonneg _)
            _ = ((2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) /
                  (#(dispDistSet P g) : ℝ)) *
                  ((#(dispFiber P g d₁) : ℝ) * ((#(dispFiber P g d₁) - 1 : ℕ) : ℝ)) := by ring
        have hcoll_eq : (∑ d₁ ∈ dispDistSet P g,
            (#(dispFiber P g d₁) : ℝ) * ((#(dispFiber P g d₁) - 1 : ℕ) : ℝ)) =
            (#(collPairs P g) : ℝ) := by
          exact_mod_cast (card_collPairs_eq_sum P g).symm
        calc
          ∑ d₁ ∈ dispDistSet P g,
              motionWeightHighFiberPair P b g d₁ (dist x (g.apply x)) *
                (((#(dispFiber P g d₁) - 1 : ℕ) : ℝ) /
                  ((#(dispFiber P g (dist x (g.apply x))) : ℝ) * (#(dispDistSet P g) : ℝ)))
            ≤ ∑ d₁ ∈ dispDistSet P g,
                ((2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) /
                  (#(dispDistSet P g) : ℝ)) *
                  ((#(dispFiber P g d₁) : ℝ) * ((#(dispFiber P g d₁) - 1 : ℕ) : ℝ)) :=
              Finset.sum_le_sum hd1_term
          _ = ((2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
                (#(collPairs P g) : ℝ)) / (#(dispDistSet P g) : ℝ) := by
              rw [← Finset.mul_sum, hcoll_eq, div_mul_eq_mul_div]
      calc
        ∑ d₂ ∈ dispDistSet P g, ∑ d₁ ∈ dispDistSet P g,
            motionWeightHighFiberPair P b g d₁ d₂ *
              (((#(dispFiber P g d₁) - 1 : ℕ) : ℝ) /
                ((#(dispFiber P g d₂) : ℝ) * (#(dispDistSet P g) : ℝ)))
          ≤ ∑ _d₂ ∈ dispDistSet P g,
              (((2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
                (#(collPairs P g) : ℝ)) / (#(dispDistSet P g) : ℝ)) :=
            Finset.sum_le_sum hd2_term
        _ = (2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
              (#(collPairs P g) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hDpos)]
  have hsum_coll : (∑ g ∈ G, (#(collPairs P g) : ℝ)) ≤
      3 * (#P : ℝ) * ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ)) := by
    exact_mod_cast sum_card_collPairs_le P G b hG
  calc
    ∑ g ∈ G, ∑ d₁ ∈ dispDistSet P g, ∑ d₂ ∈ dispDistSet P g,
        motionWeightHighFiberPair P b g d₁ d₂ *
          (((#(dispFiber P g d₁) - 1 : ℕ) : ℝ) /
            ((#(dispFiber P g d₂) : ℝ) * (#(dispDistSet P g) : ℝ)))
      ≤ ∑ g ∈ G,
          (2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
            (#(collPairs P g) : ℝ) := Finset.sum_le_sum hterm
    _ = (2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          ∑ g ∈ G, (#(collPairs P g) : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ (2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          (3 * (#P : ℝ) * ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_coll (by positivity)
    _ = 6 * (#P : ℝ) * (distinctDistances P : ℝ) *
          (((#P : ℝ) * ((#P - 1 : ℕ) : ℝ)) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) := by ring
    _ = 6 * (#P : ℝ) * (distinctDistances P : ℝ) := by
        rw [div_self (ne_of_gt hNpos), mul_one]

/-- Universal Double-Fiber Decomposition of `motionWeightHigh / #(dispDistSet P g)`: for any finite
set `G` of rigid motions all sharing orientation `b` and any `2 ≤ #P`, all collision contributions
(`#(dispFiber P g d₁) ≥ 2` or `#(dispFiber P g d₂) ≥ 2`) sum to at most `12 * #P * distinctDistances P`,
leaving only the reciprocal product term `1 / (#(dispFiber P g d₁) * #(dispFiber P g d₂) * #(dispDistSet P g))`. -/
theorem sum_motionWeightHigh_div_dispDistSet_le_inv_fiberPair_add
    (P : Finset ℝ²) (G : Finset RigidMotion) (b : Bool)
    (hG : ∀ g ∈ G, g.proper = b) (hP : 2 ≤ #P) :
    ∑ g ∈ G, motionWeightHigh P b g / (#(dispDistSet P g) : ℝ) ≤
      (∑ g ∈ G, ∑ d₁ ∈ dispDistSet P g, ∑ d₂ ∈ dispDistSet P g,
        motionWeightHighFiberPair P b g d₁ d₂ *
          (1 / ((#(dispFiber P g d₁) : ℝ) * (#(dispFiber P g d₂) : ℝ) *
            (#(dispDistSet P g) : ℝ)))) +
        12 * (#P : ℝ) * (distinctDistances P : ℝ) := by
  have hR := sum_motionWeightHighFiberPair_mul_sub_one_div_dispDistSet_le P G b hG hP
  have hL := sum_motionWeightHighFiberPair_mul_sub_one_div_dispDistSet_le_left P G b hG hP
  have hg_le : ∀ g ∈ G,
      motionWeightHigh P b g / (#(dispDistSet P g) : ℝ) ≤
        (∑ d₁ ∈ dispDistSet P g, ∑ d₂ ∈ dispDistSet P g,
          motionWeightHighFiberPair P b g d₁ d₂ *
            (1 / ((#(dispFiber P g d₁) : ℝ) * (#(dispFiber P g d₂) : ℝ) *
              (#(dispDistSet P g) : ℝ)))) +
        (∑ d₁ ∈ dispDistSet P g, ∑ d₂ ∈ dispDistSet P g,
          motionWeightHighFiberPair P b g d₁ d₂ *
            (((#(dispFiber P g d₂) - 1 : ℕ) : ℝ) /
              ((#(dispFiber P g d₁) : ℝ) * (#(dispDistSet P g) : ℝ)))) +
        (∑ d₁ ∈ dispDistSet P g, ∑ d₂ ∈ dispDistSet P g,
          motionWeightHighFiberPair P b g d₁ d₂ *
            (((#(dispFiber P g d₁) - 1 : ℕ) : ℝ) /
              ((#(dispFiber P g d₂) : ℝ) * (#(dispDistSet P g) : ℝ)))) := by
    intro g _
    rw [← sum_motionWeightHighFiberPair_eq_motionWeightHigh P b g, Finset.sum_div]
    simp_rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => ?_
    rcases Finset.mem_image.mp hd₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hd₂ with ⟨x₂, hx₂, rfl⟩
    have hc₁ : 1 ≤ #(dispFiber P g (dist x₁ (g.apply x₁))) :=
      Finset.card_pos.mpr ⟨x₁, Finset.mem_filter.mpr ⟨hx₁, rfl⟩⟩
    have hc₂ : 1 ≤ #(dispFiber P g (dist x₂ (g.apply x₂))) :=
      Finset.card_pos.mpr ⟨x₂, Finset.mem_filter.mpr ⟨hx₂, rfl⟩⟩
    have h1 := one_le_inv_mul_add_sub_one_div_add_sub_one_div hc₁ hc₂
    have hw_div : 0 ≤ motionWeightHighFiberPair P b g
        (dist x₁ (g.apply x₁)) (dist x₂ (g.apply x₂)) / (#(dispDistSet P g) : ℝ) :=
      div_nonneg (motionWeightHighFiberPair_nonneg P b g _ _) (Nat.cast_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left h1 hw_div
    linarith [show (motionWeightHighFiberPair P b g (dist x₁ (g.apply x₁)) (dist x₂ (g.apply x₂)) /
        (#(dispDistSet P g) : ℝ)) *
      (1 / ((#(dispFiber P g (dist x₁ (g.apply x₁))) : ℝ) *
          (#(dispFiber P g (dist x₂ (g.apply x₂))) : ℝ)) +
        ((#(dispFiber P g (dist x₂ (g.apply x₂))) - 1 : ℕ) : ℝ) /
          (#(dispFiber P g (dist x₁ (g.apply x₁))) : ℝ) +
        ((#(dispFiber P g (dist x₁ (g.apply x₁))) - 1 : ℕ) : ℝ) /
          (#(dispFiber P g (dist x₂ (g.apply x₂))) : ℝ)) =
      motionWeightHighFiberPair P b g (dist x₁ (g.apply x₁)) (dist x₂ (g.apply x₂)) *
        (1 / ((#(dispFiber P g (dist x₁ (g.apply x₁))) : ℝ) *
          (#(dispFiber P g (dist x₂ (g.apply x₂))) : ℝ) * (#(dispDistSet P g) : ℝ))) +
      motionWeightHighFiberPair P b g (dist x₁ (g.apply x₁)) (dist x₂ (g.apply x₂)) *
        (((#(dispFiber P g (dist x₂ (g.apply x₂))) - 1 : ℕ) : ℝ) /
          ((#(dispFiber P g (dist x₁ (g.apply x₁))) : ℝ) * (#(dispDistSet P g) : ℝ))) +
      motionWeightHighFiberPair P b g (dist x₁ (g.apply x₁)) (dist x₂ (g.apply x₂)) *
        (((#(dispFiber P g (dist x₁ (g.apply x₁))) - 1 : ℕ) : ℝ) /
          ((#(dispFiber P g (dist x₂ (g.apply x₂))) : ℝ) * (#(dispDistSet P g) : ℝ))) by ring]
  have hsum := Finset.sum_le_sum hg_le
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  linarith

/-- Per-Distance Collision Sum Bound for Improper Motions: for any finite set `G` of improper motions
(`∀ gm ∈ G, gm.proper = false`) and any distance `d : ℝ`,
`∑ gm ∈ G, #(collPairsAtDist P gm d) ≤ 3 * (#P - 1) * orderedDistMult P d`
(with ZERO exceptions on `gm.c`!). -/
theorem sum_collPairsAtDist_le_of_improper
    (P : Finset ℝ²) (G : Finset RigidMotion)
    (hG : ∀ gm ∈ G, gm.proper = false) (d : ℝ) :
    ∑ gm ∈ G, #(collPairsAtDist P gm d) ≤ 3 * (#P - 1) * orderedDistMult P d := by
  classical
  rw [sum_card_collPairsAtDist_eq_sum_orderedPairsAtDist]
  have hterm : ∀ pq ∈ orderedPairsAtDist P d,
      ∑ gm ∈ G.filter (fun gm => gm.apply pq.1 = pq.2), (#(dispFiber P gm d) - 1) ≤
        3 * (#P - 1) := by
    rintro ⟨p₂, p₄⟩ hpq
    simp only [orderedPairsAtDist, Finset.mem_filter, Finset.mem_offDiag] at hpq ⊢
    rcases hpq with ⟨⟨hp₂, hp₄, hne24⟩, rfl⟩
    have h1 := sum_dispFiber_sub_one_given_pair_le_of_improper P G hG hp₂ hp₄ hne24
    have herase : #(P.erase p₂) = #P - 1 := Finset.card_erase_of_mem hp₂
    omega
  calc
    ∑ pq ∈ orderedPairsAtDist P d,
        ∑ gm ∈ G.filter (fun gm => gm.apply pq.1 = pq.2), (#(dispFiber P gm d) - 1)
      ≤ ∑ _pq ∈ orderedPairsAtDist P d, 3 * (#P - 1) := Finset.sum_le_sum hterm
    _ = 3 * (#P - 1) * orderedDistMult P d := by
        unfold orderedDistMult
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- For any natural numbers `s, u` with `s < 2 * u`, `s * (s - 1) ≤ 4 * u * (u - 1)`. -/
theorem mul_sub_one_le_four_mul_sub_one_of_lt_two_mul {s u : ℕ} (h : s < 2 * u) :
    s * (s - 1) ≤ 4 * u * (u - 1) := by
  have h1 : s ≤ 2 * u := by omega
  have h2 : s - 1 ≤ 2 * (u - 1) := by omega
  calc
    s * (s - 1) ≤ (2 * u) * (2 * (u - 1)) := Nat.mul_le_mul h1 h2
    _ = 4 * u * (u - 1) := by ring

/-- Pointwise Strict-Linear-Regime Weight Bound: for every rigid motion `g` satisfying
`#(overlapSet P g) < 2 * #(dispDistSet P g)`,
`#P * (#P - 1) * motionWeightHigh P b g ≤ 8 * distinctDistances P * #(dispDistSet P g) * (#(dispDistSet P g) - 1)`. -/
theorem mul_motionWeightHigh_le_eight_mul_dispDistSet_of_lt_two_mul
    (P : Finset ℝ²) (b : Bool) (g : RigidMotion)
    (hlin : #(overlapSet P g) < 2 * #(dispDistSet P g)) :
    (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHigh P b g ≤
      8 * (distinctDistances P : ℝ) *
        (#(dispDistSet P g) : ℝ) * ((#(dispDistSet P g) - 1 : ℕ) : ℝ) := by
  have hmul := mul_motionWeightHigh_le P b g
  have hnat := mul_sub_one_le_four_mul_sub_one_of_lt_two_mul hlin
  have hreal : (#(overlapSet P g) : ℝ) * ((#(overlapSet P g) - 1 : ℕ) : ℝ) ≤
      4 * (#(dispDistSet P g) : ℝ) * ((#(dispDistSet P g) - 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  calc
    (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHigh P b g
      ≤ 2 * (distinctDistances P : ℝ) *
          ((#(overlapSet P g) : ℝ) * ((#(overlapSet P g) - 1 : ℕ) : ℝ)) := by linarith
    _ ≤ 2 * (distinctDistances P : ℝ) *
          (4 * (#(dispDistSet P g) : ℝ) * ((#(dispDistSet P g) - 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = 8 * (distinctDistances P : ℝ) *
          (#(dispDistSet P g) : ℝ) * ((#(dispDistSet P g) - 1 : ℕ) : ℝ) := by ring

/-- Global Displacement-Normalized Weight Sum Bound: for any finite set `G` of rigid motions all
sharing orientation `b` and any `2 ≤ #P`,
`∑ g ∈ G, motionWeightHigh P b g / #(dispDistSet P g) ≤ 24 * #P * distinctDistances P + (8 * distinctDistances P / (#P * (#P - 1))) * ∑ g ∈ G, (#(dispDistSet P g) - 1)`. -/
theorem sum_motionWeightHigh_div_dispDistSet_le_add_sum_dispDistSet_sub_one
    (P : Finset ℝ²) (G : Finset RigidMotion) (b : Bool)
    (hG : ∀ g ∈ G, g.proper = b) (hP : 2 ≤ #P) :
    ∑ g ∈ G, motionWeightHigh P b g / (#(dispDistSet P g) : ℝ) ≤
      24 * (#P : ℝ) * (distinctDistances P : ℝ) +
        (8 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          ∑ g ∈ G, ((#(dispDistSet P g) - 1 : ℕ) : ℝ) := by
  classical
  have hNpos : 0 < (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) := by
    have h1 : 1 ≤ #P - 1 := by omega
    have h1R : (1 : ℝ) ≤ ((#P - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    have h2R : (2 : ℝ) ≤ (#P : ℝ) := by exact_mod_cast hP
    positivity
  let p : RigidMotion → Prop := fun g => 2 * #(dispDistSet P g) ≤ #(overlapSet P g)
  have hsplit := (Finset.sum_filter_add_sum_filter_not G p
    (fun g => motionWeightHigh P b g / (#(dispDistSet P g) : ℝ))).symm
  have hcoll := sum_motionWeightHigh_div_dispDistSet_on_coll_le P (G.filter p) b
    (fun g hg => hG g (Finset.mem_filter.mp hg).1) hP
    (fun g hg => (Finset.mem_filter.mp hg).2)
  have hlin_term : ∀ g ∈ G.filter (fun g => ¬ p g),
      motionWeightHigh P b g / (#(dispDistSet P g) : ℝ) ≤
        (8 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          ((#(dispDistSet P g) - 1 : ℕ) : ℝ) := by
    intro g hg
    have hlt : #(overlapSet P g) < 2 * #(dispDistSet P g) :=
      not_le.mp (Finset.mem_filter.mp hg).2
    by_cases hD0 : #(dispDistSet P g) = 0
    · simp only [hD0, Nat.cast_zero, div_zero]
      positivity
    · have hDpos : (0 : ℝ) < #(dispDistSet P g) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD0)
      have hmul := mul_motionWeightHigh_le_eight_mul_dispDistSet_of_lt_two_mul P b g hlt
      rw [div_le_iff₀ hDpos, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hNpos]
      linarith
  have hlin_sum : ∑ g ∈ G.filter (fun g => ¬ p g),
      motionWeightHigh P b g / (#(dispDistSet P g) : ℝ) ≤
      (8 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
        ∑ g ∈ G, ((#(dispDistSet P g) - 1 : ℕ) : ℝ) := by
    calc
      ∑ g ∈ G.filter (fun g => ¬ p g), motionWeightHigh P b g / (#(dispDistSet P g) : ℝ)
        ≤ ∑ g ∈ G.filter (fun g => ¬ p g),
            (8 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
              ((#(dispDistSet P g) - 1 : ℕ) : ℝ) := Finset.sum_le_sum hlin_term
      _ = (8 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
            ∑ g ∈ G.filter (fun g => ¬ p g), ((#(dispDistSet P g) - 1 : ℕ) : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (8 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
            ∑ g ∈ G, ((#(dispDistSet P g) - 1 : ℕ) : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Nat.cast_nonneg _)
  linarith

/-- Pointwise Bound on `motionLambdaHigh` via `dispDistSet` and `collPairs`: for every rigid motion `g`,
`#P * (#P - 1) * motionLambdaHigh P b g ≤ 2 * distinctDistances P * (#(dispDistSet P g) - 1) + distinctDistances P * #(collPairs P g)`. -/
theorem mul_motionLambdaHigh_le_two_mul_dispDistSet_sub_one_add_collPairs
    (P : Finset ℝ²) (b : Bool) (g : RigidMotion) :
    (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionLambdaHigh P b g ≤
      2 * (distinctDistances P : ℝ) * ((#(dispDistSet P g) - 1 : ℕ) : ℝ) +
        (distinctDistances P : ℝ) * (#(collPairs P g) : ℝ) := by
  unfold motionLambdaHigh
  by_cases hS0 : #(overlapSet P g) = 0
  · simp only [hS0, Nat.cast_zero, div_zero, mul_zero]
    positivity
  · have hSpos : (0 : ℝ) < #(overlapSet P g) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
    have hmul := mul_motionWeightHigh_le P b g
    have h1 : (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * (motionWeightHigh P b g / (#(overlapSet P g) : ℝ)) ≤
        (distinctDistances P : ℝ) * (2 * ((#(overlapSet P g) - 1 : ℕ) : ℝ)) := by
      rw [mul_div_assoc', div_le_iff₀ hSpos]
      linarith
    have h2nat := two_mul_card_overlapSet_sub_dispDistSet_le_collPairs P g
    have hle_u : #(dispDistSet P g) ≤ #(overlapSet P g) := Finset.card_image_le
    have h3nat : 2 * (#(overlapSet P g) - 1) ≤
        2 * (#(dispDistSet P g) - 1) + #(collPairs P g) := by
      rcases eq_or_lt_of_le (Nat.zero_le #(dispDistSet P g)) with hu0 | hu_pos
      · have hemp : dispDistSet P g = ∅ := Finset.card_eq_zero.mp hu0.symm
        have hov_emp : overlapSet P g = ∅ := Finset.image_eq_empty.mp hemp
        exact (hS0 (Finset.card_eq_zero.mpr hov_emp)).elim
      · omega
    have h3R : 2 * ((#(overlapSet P g) - 1 : ℕ) : ℝ) ≤
        2 * ((#(dispDistSet P g) - 1 : ℕ) : ℝ) + (#(collPairs P g) : ℝ) := by
      exact_mod_cast h3nat
    calc
      (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * (motionWeightHigh P b g / (#(overlapSet P g) : ℝ))
        ≤ (distinctDistances P : ℝ) * (2 * ((#(overlapSet P g) - 1 : ℕ) : ℝ)) := h1
      _ ≤ (distinctDistances P : ℝ) *
            (2 * ((#(dispDistSet P g) - 1 : ℕ) : ℝ) + (#(collPairs P g) : ℝ)) :=
          mul_le_mul_of_nonneg_left h3R (Nat.cast_nonneg _)
      _ = 2 * (distinctDistances P : ℝ) * ((#(dispDistSet P g) - 1 : ℕ) : ℝ) +
            (distinctDistances P : ℝ) * (#(collPairs P g) : ℝ) := by ring

/-- Global `motionLambdaHigh` Sum Bound via `dispDistSet`: for any finite set `G` of rigid motions all
sharing orientation `b` and any `2 ≤ #P`,
`∑ g ∈ G, motionLambdaHigh P b g ≤ 3 * #P * distinctDistances P + (2 * distinctDistances P / (#P * (#P - 1))) * ∑ g ∈ G, (#(dispDistSet P g) - 1)`. -/
theorem sum_motionLambdaHigh_le_three_mul_add_sum_dispDistSet_sub_one
    (P : Finset ℝ²) (G : Finset RigidMotion) (b : Bool)
    (hG : ∀ g ∈ G, g.proper = b) (hP : 2 ≤ #P) :
    ∑ g ∈ G, motionLambdaHigh P b g ≤
      3 * (#P : ℝ) * (distinctDistances P : ℝ) +
        (2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          ∑ g ∈ G, ((#(dispDistSet P g) - 1 : ℕ) : ℝ) := by
  have hNpos : 0 < (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) := by
    have h1 : 1 ≤ #P - 1 := by omega
    have h1R : (1 : ℝ) ≤ ((#P - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    have h2R : (2 : ℝ) ≤ (#P : ℝ) := by exact_mod_cast hP
    positivity
  have hterm : ∀ g ∈ G,
      motionLambdaHigh P b g ≤
        (2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          ((#(dispDistSet P g) - 1 : ℕ) : ℝ) +
        ((distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          (#(collPairs P g) : ℝ) := by
    intro g _
    have hmul := mul_motionLambdaHigh_le_two_mul_dispDistSet_sub_one_add_collPairs P b g
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hNpos]
    linarith
  have hsum_coll : (∑ g ∈ G, (#(collPairs P g) : ℝ)) ≤
      3 * (#P : ℝ) * ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ)) := by
    exact_mod_cast sum_card_collPairs_le P G b hG
  calc
    ∑ g ∈ G, motionLambdaHigh P b g
      ≤ ∑ g ∈ G,
          ((2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
            ((#(dispDistSet P g) - 1 : ℕ) : ℝ) +
          ((distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
            (#(collPairs P g) : ℝ)) := Finset.sum_le_sum hterm
    _ = (2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          (∑ g ∈ G, ((#(dispDistSet P g) - 1 : ℕ) : ℝ)) +
        ((distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          (∑ g ∈ G, (#(collPairs P g) : ℝ)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          (∑ g ∈ G, ((#(dispDistSet P g) - 1 : ℕ) : ℝ)) +
        ((distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          (3 * (#P : ℝ) * ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) := by
        apply add_le_add le_rfl
        exact mul_le_mul_of_nonneg_left hsum_coll (by positivity)
    _ = 3 * (#P : ℝ) * (distinctDistances P : ℝ) *
          (((#P : ℝ) * ((#P - 1 : ℕ) : ℝ)) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) +
        (2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          (∑ g ∈ G, ((#(dispDistSet P g) - 1 : ℕ) : ℝ)) := by ring
    _ = 3 * (#P : ℝ) * (distinctDistances P : ℝ) +
        (2 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          (∑ g ∈ G, ((#(dispDistSet P g) - 1 : ℕ) : ℝ)) := by
        rw [div_self (ne_of_gt hNpos), mul_one]

/-- For any natural numbers `s, u` with `s ≤ 2 * u` and `2 ≤ u`, `s * (s - 1) ≤ 6 * u * (u - 1)`. -/
theorem mul_sub_one_le_six_mul_sub_one_of_le_two_mul {s u : ℕ}
    (hs : s ≤ 2 * u) (hu : 2 ≤ u) :
    s * (s - 1) ≤ 6 * u * (u - 1) := by
  have h2 : s - 1 ≤ 3 * (u - 1) := by omega
  calc
    s * (s - 1) ≤ (2 * u) * (3 * (u - 1)) := Nat.mul_le_mul hs h2
    _ = 6 * u * (u - 1) := by ring

/-- Linear-Regime Total Weight Bound via Displacement-Distance Pairs: for any finite set `G` of
rigid motions all sharing orientation `b` and satisfying `#(overlapSet P g) ≤ 2 * #(dispDistSet P g)`,
and any `2 ≤ #P`,
`∑ g ∈ G, motionWeightHigh P b g ≤ 6 * #P * distinctDistances P + (12 * distinctDistances P / (#P * (#P - 1))) * ∑ g ∈ G, #(dispDistSet P g) * (#(dispDistSet P g) - 1)`. -/
theorem sum_motionWeightHigh_on_lin_le_add_sum_dispDistSet_mul_sub_one
    (P : Finset ℝ²) (G : Finset RigidMotion) (b : Bool)
    (hG : ∀ g ∈ G, g.proper = b) (hP : 2 ≤ #P)
    (hlin : ∀ g ∈ G, #(overlapSet P g) ≤ 2 * #(dispDistSet P g)) :
    ∑ g ∈ G, motionWeightHigh P b g ≤
      6 * (#P : ℝ) * (distinctDistances P : ℝ) +
        (12 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          ∑ g ∈ G, (#(dispDistSet P g) : ℝ) * ((#(dispDistSet P g) - 1 : ℕ) : ℝ) := by
  classical
  have hNpos : 0 < (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) := by
    have h1 : 1 ≤ #P - 1 := by omega
    have h1R : (1 : ℝ) ≤ ((#P - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    have h2R : (2 : ℝ) ≤ (#P : ℝ) := by exact_mod_cast hP
    positivity
  let p : RigidMotion → Prop := fun g => #(dispDistSet P g) ≤ 1
  have hsplit := (Finset.sum_filter_add_sum_filter_not G p (motionWeightHigh P b)).symm
  have hle1 := sum_motionWeightHigh_of_dispDistSet_le_one P (G.filter p) b
    (fun g hg => hG g (Finset.mem_filter.mp hg).1) hP
    (fun g hg => (Finset.mem_filter.mp hg).2)
  have hge2_term : ∀ g ∈ G.filter (fun g => ¬ p g),
      motionWeightHigh P b g ≤
        (12 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          ((#(dispDistSet P g) : ℝ) * ((#(dispDistSet P g) - 1 : ℕ) : ℝ)) := by
    intro g hg
    rcases Finset.mem_filter.mp hg with ⟨hgG, hnot1⟩
    have hu2 : 2 ≤ #(dispDistSet P g) := by dsimp [p] at hnot1; omega
    have hmul := mul_motionWeightHigh_le P b g
    have hnat := mul_sub_one_le_six_mul_sub_one_of_le_two_mul (hlin g hgG) hu2
    have hreal : (#(overlapSet P g) : ℝ) * ((#(overlapSet P g) - 1 : ℕ) : ℝ) ≤
        6 * (#(dispDistSet P g) : ℝ) * ((#(dispDistSet P g) - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hle : (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHigh P b g ≤
        12 * (distinctDistances P : ℝ) *
          ((#(dispDistSet P g) : ℝ) * ((#(dispDistSet P g) - 1 : ℕ) : ℝ)) := by
      calc
        (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHigh P b g
          ≤ 2 * (distinctDistances P : ℝ) *
              ((#(overlapSet P g) : ℝ) * ((#(overlapSet P g) - 1 : ℕ) : ℝ)) := by linarith
        _ ≤ 2 * (distinctDistances P : ℝ) *
              (6 * (#(dispDistSet P g) : ℝ) * ((#(dispDistSet P g) - 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hreal (by positivity)
        _ = 12 * (distinctDistances P : ℝ) *
              ((#(dispDistSet P g) : ℝ) * ((#(dispDistSet P g) - 1 : ℕ) : ℝ)) := by ring
    rw [div_mul_eq_mul_div, le_div_iff₀ hNpos]
    linarith
  have hge2_sum : ∑ g ∈ G.filter (fun g => ¬ p g), motionWeightHigh P b g ≤
      (12 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
        ∑ g ∈ G, (#(dispDistSet P g) : ℝ) * ((#(dispDistSet P g) - 1 : ℕ) : ℝ) := by
    calc
      ∑ g ∈ G.filter (fun g => ¬ p g), motionWeightHigh P b g
        ≤ ∑ g ∈ G.filter (fun g => ¬ p g),
            (12 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
              ((#(dispDistSet P g) : ℝ) * ((#(dispDistSet P g) - 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hge2_term
      _ = (12 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
            ∑ g ∈ G.filter (fun g => ¬ p g),
              (#(dispDistSet P g) : ℝ) * ((#(dispDistSet P g) - 1 : ℕ) : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (12 * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
            ∑ g ∈ G, (#(dispDistSet P g) : ℝ) * ((#(dispDistSet P g) - 1 : ℕ) : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  linarith

/-- Pointwise Collision-Regime Second Moment Bound: for every rigid motion `g` satisfying
`2 * #(dispDistSet P g) ≤ #(overlapSet P g)`,
`(#P * (#P - 1)) ^ 2 * ((motionLambdaHigh P b g) ^ 2 / #(dispDistSet P g)) ≤ 16 * (distinctDistances P) ^ 2 * #(collPairs P g)`. -/
theorem sq_motionLambdaHigh_div_dispDistSet_le_collPairs_on_coll
    (P : Finset ℝ²) (b : Bool) (g : RigidMotion)
    (hcoll : 2 * #(dispDistSet P g) ≤ #(overlapSet P g)) :
    ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ)) ^ 2 *
      ((motionLambdaHigh P b g) ^ 2 / (#(dispDistSet P g) : ℝ)) ≤
      16 * (distinctDistances P : ℝ) ^ 2 * (#(collPairs P g) : ℝ) := by
  unfold motionLambdaHigh
  by_cases hD0 : #(dispDistSet P g) = 0
  · simp only [hD0, Nat.cast_zero, div_zero, mul_zero]
    positivity
  · have hDpos : (0 : ℝ) < #(dispDistSet P g) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD0)
    have hS0 : #(overlapSet P g) ≠ 0 := by omega
    have hSpos : (0 : ℝ) < #(overlapSet P g) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
    have hmul := mul_motionWeightHigh_le P b g
    have hsub_le : ((#(overlapSet P g) - 1 : ℕ) : ℝ) ≤ (#(overlapSet P g) : ℝ) := by
      exact_mod_cast Nat.sub_le (#(overlapSet P g)) 1
    have hlam : (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) *
        (motionWeightHigh P b g / (#(overlapSet P g) : ℝ)) ≤
        2 * (distinctDistances P : ℝ) * (#(overlapSet P g) : ℝ) := by
      rw [mul_div_assoc', div_le_iff₀ hSpos]
      calc
        (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHigh P b g
          ≤ 2 * (distinctDistances P : ℝ) *
              (#(overlapSet P g) : ℝ) * ((#(overlapSet P g) - 1 : ℕ) : ℝ) := hmul
        _ ≤ 2 * (distinctDistances P : ℝ) *
              (#(overlapSet P g) : ℝ) * (#(overlapSet P g) : ℝ) :=
            mul_le_mul_of_nonneg_left hsub_le (by positivity)
    have hnonneg : 0 ≤ (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) *
        (motionWeightHigh P b g / (#(overlapSet P g) : ℝ)) := by
      have : 0 ≤ motionWeightHigh P b g := motionWeightHigh_nonneg P b g
      positivity
    have hsq_lam : (((#P : ℝ) * ((#P - 1 : ℕ) : ℝ)) *
        (motionWeightHigh P b g / (#(overlapSet P g) : ℝ))) ^ 2 ≤
        (2 * (distinctDistances P : ℝ) * (#(overlapSet P g) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hnonneg hlam 2
    have hsq_nat := sq_card_overlapSet_le_four_mul_dispDistSet_mul_collPairs P g hcoll
    have hsq_ov : ((#(overlapSet P g) : ℝ)) ^ 2 ≤
        4 * (#(dispDistSet P g) : ℝ) * (#(collPairs P g) : ℝ) := by
      exact_mod_cast hsq_nat
    rw [mul_div_assoc', div_le_iff₀ hDpos]
    calc
      ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ)) ^ 2 *
          (motionWeightHigh P b g / (#(overlapSet P g) : ℝ)) ^ 2
        = (((#P : ℝ) * ((#P - 1 : ℕ) : ℝ)) *
            (motionWeightHigh P b g / (#(overlapSet P g) : ℝ))) ^ 2 := by ring
      _ ≤ (2 * (distinctDistances P : ℝ) * (#(overlapSet P g) : ℝ)) ^ 2 := hsq_lam
      _ = 4 * (distinctDistances P : ℝ) ^ 2 * ((#(overlapSet P g) : ℝ)) ^ 2 := by ring
      _ ≤ 4 * (distinctDistances P : ℝ) ^ 2 *
            (4 * (#(dispDistSet P g) : ℝ) * (#(collPairs P g) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsq_ov (by positivity)
      _ = 16 * (distinctDistances P : ℝ) ^ 2 * (#(collPairs P g) : ℝ) *
            (#(dispDistSet P g) : ℝ) := by ring

/-- Unconditional Collision-Regime Inverse-Displacement Second Moment Bound: for any finite set `G`
of rigid motions all sharing orientation `b` and satisfying `2 * #(dispDistSet P g) ≤ #(overlapSet P g)`,
and any `2 ≤ #P`,
`∑ g ∈ G, (motionLambdaHigh P b g) ^ 2 / #(dispDistSet P g) ≤ 48 * (distinctDistances P) ^ 2 / (#P - 1)`
(with NO `log #P` factor!). -/
theorem sum_sq_motionLambdaHigh_div_dispDistSet_on_coll_le
    (P : Finset ℝ²) (G : Finset RigidMotion) (b : Bool)
    (hG : ∀ g ∈ G, g.proper = b) (hP : 2 ≤ #P)
    (hcoll : ∀ g ∈ G, 2 * #(dispDistSet P g) ≤ #(overlapSet P g)) :
    ∑ g ∈ G, (motionLambdaHigh P b g) ^ 2 / (#(dispDistSet P g) : ℝ) ≤
      48 * (distinctDistances P : ℝ) ^ 2 / ((#P - 1 : ℕ) : ℝ) := by
  have h1 : 1 ≤ #P - 1 := by omega
  have h1R : (1 : ℝ) ≤ ((#P - 1 : ℕ) : ℝ) := by exact_mod_cast h1
  have h2R : (2 : ℝ) ≤ (#P : ℝ) := by exact_mod_cast hP
  have hNsub_pos : 0 < ((#P - 1 : ℕ) : ℝ) := by positivity
  have hNpos : 0 < (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) := by positivity
  have hNsq_pos : 0 < ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ)) ^ 2 := sq_pos_of_pos hNpos
  have hterm : ∀ g ∈ G,
      (motionLambdaHigh P b g) ^ 2 / (#(dispDistSet P g) : ℝ) ≤
        (16 * (distinctDistances P : ℝ) ^ 2 / (((#P : ℝ) * ((#P - 1 : ℕ) : ℝ)) ^ 2)) *
          (#(collPairs P g) : ℝ) := by
    intro g hg
    have hmul := sq_motionLambdaHigh_div_dispDistSet_le_collPairs_on_coll P b g (hcoll g hg)
    rw [div_mul_eq_mul_div, le_div_iff₀ hNsq_pos]
    linarith
  have hsum_coll : (∑ g ∈ G, (#(collPairs P g) : ℝ)) ≤
      3 * (#P : ℝ) * ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ)) := by
    exact_mod_cast sum_card_collPairs_le P G b hG
  calc
    ∑ g ∈ G, (motionLambdaHigh P b g) ^ 2 / (#(dispDistSet P g) : ℝ)
      ≤ ∑ g ∈ G,
          (16 * (distinctDistances P : ℝ) ^ 2 / (((#P : ℝ) * ((#P - 1 : ℕ) : ℝ)) ^ 2)) *
            (#(collPairs P g) : ℝ) := Finset.sum_le_sum hterm
    _ = (16 * (distinctDistances P : ℝ) ^ 2 / (((#P : ℝ) * ((#P - 1 : ℕ) : ℝ)) ^ 2)) *
          ∑ g ∈ G, (#(collPairs P g) : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ (16 * (distinctDistances P : ℝ) ^ 2 / (((#P : ℝ) * ((#P - 1 : ℕ) : ℝ)) ^ 2)) *
          (3 * (#P : ℝ) * ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_coll (by positivity)
    _ = (48 * (distinctDistances P : ℝ) ^ 2 / ((#P - 1 : ℕ) : ℝ)) *
          (((#P : ℝ) ^ 2 * ((#P - 1 : ℕ) : ℝ)) /
            ((#P : ℝ) ^ 2 * ((#P - 1 : ℕ) : ℝ))) := by
        have hne_sub : ((#P - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hNsub_pos
        have hne_P : (#P : ℝ) ≠ 0 := by positivity
        field_simp
        ring
    _ = 48 * (distinctDistances P : ℝ) ^ 2 / ((#P - 1 : ℕ) : ℝ) := by
        have hpos_den : 0 < (#P : ℝ) ^ 2 * ((#P - 1 : ℕ) : ℝ) := by positivity
        rw [div_self (ne_of_gt hpos_den), mul_one]

/-- Bounded-Displacement Collision Second Moment Bound: for any finite set `G` of rigid motions all
sharing orientation `b` and satisfying `2 * #(dispDistSet P g) ≤ #(overlapSet P g)` and
`(#(dispDistSet P g) : ℝ) ≤ U` (`0 ≤ U`), and any `2 ≤ #P`,
`∑ g ∈ G, (motionLambdaHigh P b g) ^ 2 * #(dispDistSet P g) ≤ 48 * U ^ 2 * (distinctDistances P) ^ 2 / (#P - 1)`. -/
theorem sum_sq_motionLambdaHigh_mul_dispDistSet_on_coll_of_dispDistSet_le
    (P : Finset ℝ²) (G : Finset RigidMotion) (b : Bool)
    (hG : ∀ g ∈ G, g.proper = b) {U : ℝ} (_hU : 0 ≤ U) (hP : 2 ≤ #P)
    (hcoll : ∀ g ∈ G, 2 * #(dispDistSet P g) ≤ #(overlapSet P g))
    (hdisp : ∀ g ∈ G, (#(dispDistSet P g) : ℝ) ≤ U) :
    ∑ g ∈ G, (motionLambdaHigh P b g) ^ 2 * (#(dispDistSet P g) : ℝ) ≤
      48 * U ^ 2 * (distinctDistances P : ℝ) ^ 2 / ((#P - 1 : ℕ) : ℝ) := by
  have hterm : ∀ g ∈ G,
      (motionLambdaHigh P b g) ^ 2 * (#(dispDistSet P g) : ℝ) ≤
        U ^ 2 * ((motionLambdaHigh P b g) ^ 2 / (#(dispDistSet P g) : ℝ)) := by
    intro g hg
    by_cases hD0 : #(dispDistSet P g) = 0
    · simp [hD0]
    · have hDpos : (0 : ℝ) < #(dispDistSet P g) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD0)
      have hUg := hdisp g hg
      have hsq : ((#(dispDistSet P g) : ℝ)) ^ 2 ≤ U ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hDpos) hUg 2
      rw [mul_div_assoc', le_div_iff₀ hDpos]
      calc
        (motionLambdaHigh P b g) ^ 2 * (#(dispDistSet P g) : ℝ) * (#(dispDistSet P g) : ℝ)
          = (motionLambdaHigh P b g) ^ 2 * ((#(dispDistSet P g) : ℝ)) ^ 2 := by ring
        _ ≤ (motionLambdaHigh P b g) ^ 2 * U ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
        _ = U ^ 2 * (motionLambdaHigh P b g) ^ 2 := by ring
  have hdiv := sum_sq_motionLambdaHigh_div_dispDistSet_on_coll_le P G b hG hP hcoll
  calc
    ∑ g ∈ G, (motionLambdaHigh P b g) ^ 2 * (#(dispDistSet P g) : ℝ)
      ≤ ∑ g ∈ G, U ^ 2 * ((motionLambdaHigh P b g) ^ 2 / (#(dispDistSet P g) : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = U ^ 2 * ∑ g ∈ G, (motionLambdaHigh P b g) ^ 2 / (#(dispDistSet P g) : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ U ^ 2 * (48 * (distinctDistances P : ℝ) ^ 2 / ((#P - 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiv (sq_nonneg U)
    _ = 48 * U ^ 2 * (distinctDistances P : ℝ) ^ 2 / ((#P - 1 : ℕ) : ℝ) := by ring

/-- Unconditional Pinned Improper Collision Disjointness Bound (without subtracting `#(overlapSet P gm)`
and with ZERO restriction on `gm.c`!): for any finite set `G` of improper motions
(`∀ gm ∈ G, gm.proper = false`) and any distinct points `p₁, p₃ ∈ P` (`p₁ ≠ p₃`),
`∑ gm ∈ G.filter (fun gm => gm.apply p₁ = p₃), #(collPairs P gm) ≤ 3 * #P * (#P - 1)`. -/
theorem sum_collPairs_given_first_third_le_of_improper
    (P : Finset ℝ²) (G : Finset RigidMotion)
    (hG : ∀ gm ∈ G, gm.proper = false)
    {p₁ p₃ : ℝ²} (hp₁ : p₁ ∈ P) (hp₃ : p₃ ∈ P) (hne13 : p₁ ≠ p₃) :
    ∑ gm ∈ G.filter (fun gm => gm.apply p₁ = p₃), #(collPairs P gm) ≤
      3 * #P * (#P - 1) := by
  classical
  let G13 := G.filter (fun gm => gm.apply p₁ = p₃)
  have hrew : ∀ gm ∈ G13,
      #(collPairs P gm) =
        ∑ p₂ ∈ P, if p₂ ∈ overlapSet P gm then #(dispFiber P gm (dist p₂ (gm.apply p₂))) - 1 else 0 := by
    intro gm _
    rw [card_collPairs_eq_sum_overlapSet P gm, ← Finset.sum_filter]
    congr 1
    ext p₂
    simp only [overlapSet, Finset.mem_filter]
    tauto
  have hinner : ∀ p₂ ∈ P,
      ∑ gm ∈ G.filter (fun gm => gm.apply p₁ = p₃ ∧ p₂ ∈ overlapSet P gm),
        (#(dispFiber P gm (dist p₂ (gm.apply p₂))) - 1) ≤ 3 * (#P - 1) := by
    intro p₂ hp₂
    by_cases hne23 : p₂ ≠ p₃
    · have hle := sum_dispFiber_sub_one_given_triple_le_of_improper P G hG (p₁ := p₁) hne23
      have her₂ : #(P.erase p₂) = #P - 1 := Finset.card_erase_of_mem hp₂
      have her₁ : #(P.erase p₁) = #P - 1 := Finset.card_erase_of_mem hp₁
      omega
    · push Not at hne23
      subst hne23
      have hsub : G.filter (fun gm => gm.apply p₁ = p₂ ∧ p₂ ∈ overlapSet P gm) ⊆
          G.filter (fun gm => gm.apply p₁ = p₂ ∧ p₁ ∈ overlapSet P gm) := by
        intro gm hgm
        simp only [overlapSet, Finset.mem_filter] at hgm ⊢
        refine ⟨hgm.1, hgm.2.1, hp₁, ?_, ?_⟩
        · rw [hgm.2.1]; exact hp₂
        · rw [hgm.2.1]; exact hne13.symm
      have heq_sum : ∑ gm ∈ G.filter (fun gm => gm.apply p₁ = p₂ ∧ p₂ ∈ overlapSet P gm),
          (#(dispFiber P gm (dist p₂ (gm.apply p₂))) - 1) =
          ∑ gm ∈ G.filter (fun gm => gm.apply p₁ = p₂ ∧ p₂ ∈ overlapSet P gm),
            (#(dispFiber P gm (dist p₁ (gm.apply p₁))) - 1) := by
        refine Finset.sum_congr rfl fun gm hgm => ?_
        have hap : gm.apply p₁ = p₂ := (Finset.mem_filter.mp hgm).2.1
        have hdist : dist p₂ (gm.apply p₂) = dist p₁ (gm.apply p₁) := by
          calc
            dist p₂ (gm.apply p₂) = dist (gm.apply p₁) (gm.apply p₂) := by rw [hap]
            _ = dist p₁ p₂ := gm.dist_apply p₁ p₂
            _ = dist p₁ (gm.apply p₁) := by rw [hap]
        rw [hdist]
      rw [heq_sum]
      calc
        ∑ gm ∈ G.filter (fun gm => gm.apply p₁ = p₂ ∧ p₂ ∈ overlapSet P gm),
            (#(dispFiber P gm (dist p₁ (gm.apply p₁))) - 1)
          ≤ ∑ gm ∈ G.filter (fun gm => gm.apply p₁ = p₂ ∧ p₁ ∈ overlapSet P gm),
              (#(dispFiber P gm (dist p₁ (gm.apply p₁))) - 1) :=
            Finset.sum_le_sum_of_subset hsub
        _ ≤ 2 * #(P.erase p₁) + #(P.erase p₁) :=
            sum_dispFiber_sub_one_given_triple_le_of_improper P G hG hne13
        _ = 3 * (#P - 1) := by
            rw [Finset.card_erase_of_mem hp₁]
            ring
  calc
    ∑ gm ∈ G13, #(collPairs P gm)
      = ∑ gm ∈ G13, ∑ p₂ ∈ P,
          (if p₂ ∈ overlapSet P gm then #(dispFiber P gm (dist p₂ (gm.apply p₂))) - 1 else 0) :=
        Finset.sum_congr rfl hrew
    _ = ∑ p₂ ∈ P, ∑ gm ∈ G13,
          (if p₂ ∈ overlapSet P gm then #(dispFiber P gm (dist p₂ (gm.apply p₂))) - 1 else 0) :=
        Finset.sum_comm
    _ = ∑ p₂ ∈ P,
          ∑ gm ∈ G.filter (fun gm => gm.apply p₁ = p₃ ∧ p₂ ∈ overlapSet P gm),
            (#(dispFiber P gm (dist p₂ (gm.apply p₂))) - 1) := by
        refine Finset.sum_congr rfl fun p₂ _ => ?_
        rw [← Finset.sum_filter]
        congr 1
        ext gm
        simp only [G13, Finset.mem_filter, and_assoc]
    _ ≤ ∑ _p₂ ∈ P, 3 * (#P - 1) := Finset.sum_le_sum hinner
    _ = 3 * #P * (#P - 1) := by
        rw [Finset.sum_const, smul_eq_mul]
        ring

/-- Improper Overlap Internal-Distance Lower Bound: for any improper rigid motion `gm` (`gm.proper = false`),
`#(overlapSet P gm) - 1 ≤ 4 * #(dispDistSet P gm) * distinctDistances (overlapSet P gm)`. -/
theorem card_overlapSet_sub_one_le_four_mul_dispDistSet_mul_distinctDistances_of_improper
    (P : Finset ℝ²) {gm : RigidMotion} (himp : gm.proper = false) :
    #(overlapSet P gm) - 1 ≤
      4 * #(dispDistSet P gm) * distinctDistances (overlapSet P gm) := by
  classical
  set S := overlapSet P gm
  by_cases hne : S.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    have hsub : S.erase p₀ ⊆
        (distanceSet S).biUnion (fun r => S.filter (fun p => dist p₀ p = r)) := by
      intro p hp
      rcases Finset.mem_erase.mp hp with ⟨hp_ne, hpS⟩
      rw [Finset.mem_biUnion]
      refine ⟨dist p₀ p, ?_, Finset.mem_filter.mpr ⟨hpS, rfl⟩⟩
      unfold distanceSet
      exact Finset.mem_image.mpr ⟨(p₀, p), Finset.mem_offDiag.mpr ⟨hp₀, hpS, hp_ne.symm⟩, rfl⟩
    calc
      #S - 1 = #(S.erase p₀) := (Finset.card_erase_of_mem hp₀).symm
      _ ≤ #((distanceSet S).biUnion (fun r => S.filter (fun p => dist p₀ p = r))) :=
          Finset.card_le_card hsub
      _ ≤ ∑ r ∈ distanceSet S, #(S.filter (fun p => dist p₀ p = r)) :=
          Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ distanceSet S, 4 * #(dispDistSet P gm) :=
          Finset.sum_le_sum fun r _ =>
            card_filter_internalDist_le_four_mul_dispDistSet_of_improper P himp p₀ r
      _ = 4 * #(dispDistSet P gm) * distinctDistances S := by
          unfold distinctDistances
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Bounded-Overlap Collision Weight Bound: for any finite set `G` of rigid motions all sharing
orientation `b` and satisfying `2 * #(dispDistSet P g) ≤ #(overlapSet P g)` and
`((#(overlapSet P g) - 1 : ℕ) : ℝ) ≤ K`, and any `2 ≤ #P`,
`∑ g ∈ G, motionWeightHigh P b g ≤ 6 * K * #P * distinctDistances P`. -/
theorem sum_motionWeightHigh_on_coll_of_overlapSet_sub_one_le
    (P : Finset ℝ²) (G : Finset RigidMotion) (b : Bool)
    (hG : ∀ g ∈ G, g.proper = b) {K : ℝ} (hK : 0 ≤ K) (hP : 2 ≤ #P)
    (hcoll : ∀ g ∈ G, 2 * #(dispDistSet P g) ≤ #(overlapSet P g))
    (hov : ∀ g ∈ G, ((#(overlapSet P g) - 1 : ℕ) : ℝ) ≤ K) :
    ∑ g ∈ G, motionWeightHigh P b g ≤
      6 * K * (#P : ℝ) * (distinctDistances P : ℝ) := by
  have hNpos : 0 < (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) := by
    have h1 : 1 ≤ #P - 1 := by omega
    have h1R : (1 : ℝ) ≤ ((#P - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    have h2R : (2 : ℝ) ≤ (#P : ℝ) := by exact_mod_cast hP
    positivity
  have hterm : ∀ g ∈ G,
      motionWeightHigh P b g ≤
        (2 * K * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          (#(overlapSet P g) : ℝ) := by
    intro g hg
    have hmul := mul_motionWeightHigh_le P b g
    have hKg := hov g hg
    have hle1 : (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHigh P b g ≤
        2 * K * (distinctDistances P : ℝ) * (#(overlapSet P g) : ℝ) := by
      calc
        (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHigh P b g
          ≤ 2 * (distinctDistances P : ℝ) *
              (#(overlapSet P g) : ℝ) * ((#(overlapSet P g) - 1 : ℕ) : ℝ) := hmul
        _ ≤ 2 * (distinctDistances P : ℝ) * (#(overlapSet P g) : ℝ) * K :=
            mul_le_mul_of_nonneg_left hKg (by positivity)
        _ = 2 * K * (distinctDistances P : ℝ) * (#(overlapSet P g) : ℝ) := by ring
    rw [div_mul_eq_mul_div, le_div_iff₀ hNpos]
    linarith
  have hsum_ov_nat : ∑ g ∈ G, #(overlapSet P g) ≤ 3 * #P * (#P * (#P - 1)) := by
    calc
      ∑ g ∈ G, #(overlapSet P g)
        ≤ ∑ g ∈ G, #(collPairs P g) :=
          Finset.sum_le_sum fun g hg =>
            card_overlapSet_le_collPairs_of_two_mul_dispDistSet_le P g (hcoll g hg)
      _ ≤ 3 * #P * (#P * (#P - 1)) := sum_card_collPairs_le P G b hG
  have hsum_ov : (∑ g ∈ G, (#(overlapSet P g) : ℝ)) ≤
      3 * (#P : ℝ) * ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ)) := by
    exact_mod_cast hsum_ov_nat
  calc
    ∑ g ∈ G, motionWeightHigh P b g
      ≤ ∑ g ∈ G, (2 * K * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          (#(overlapSet P g) : ℝ) := Finset.sum_le_sum hterm
    _ = (2 * K * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          ∑ g ∈ G, (#(overlapSet P g) : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ (2 * K * (distinctDistances P : ℝ) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) *
          (3 * (#P : ℝ) * ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_ov (by positivity)
    _ = 6 * K * (#P : ℝ) * (distinctDistances P : ℝ) *
          (((#P : ℝ) * ((#P - 1 : ℕ) : ℝ)) / ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) := by ring
    _ = 6 * K * (#P : ℝ) * (distinctDistances P : ℝ) := by
        rw [div_self (ne_of_gt hNpos), mul_one]

/-- Quadratic-in-`distinctDistances` Closing Lemma: if for `2 ≤ #P`,
`#P * (#P - 1) ≤ A * #P * distinctDistances P * √(log #P) + B * (distinctDistances P) ^ 2 * log #P`,
then `#P / √(log #P) ≤ (4 * A + 2 * √B) * distinctDistances P`. -/
theorem div_sqrt_log_le_distinctDistances_of_quad_le (P : Finset ℝ²)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hP : 2 ≤ #P)
    (hquad : (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) ≤
      A * (#P : ℝ) * (distinctDistances P : ℝ) * Real.sqrt (Real.log (#P : ℝ)) +
        B * (distinctDistances P : ℝ) ^ 2 * Real.log (#P : ℝ)) :
    (#P : ℝ) / Real.sqrt (Real.log (#P : ℝ)) ≤
      (4 * A + 2 * Real.sqrt B) * (distinctDistances P : ℝ) := by
  let N : ℝ := (#P : ℝ)
  let D : ℝ := (distinctDistances P : ℝ)
  let L : ℝ := Real.sqrt (Real.log N)
  have hN2 : (2 : ℝ) ≤ (#P : ℝ) := by exact_mod_cast hP
  have hDnonneg : 0 ≤ D := Nat.cast_nonneg _
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogN : Real.log (2 : ℝ) ≤ Real.log N := Real.log_le_log (by norm_num) hN2
  have hLpos : 0 < L := Real.sqrt_pos.mpr (lt_of_lt_of_le hlog2 hlogN)
  have hLsq : L ^ 2 = Real.log N := Real.sq_sqrt (le_of_lt (lt_of_lt_of_le hlog2 hlogN))
  have hNsub : (#P : ℝ) ≤ 2 * ((#P - 1 : ℕ) : ℝ) := by
    have hnat : #P ≤ 2 * (#P - 1) := by omega
    exact_mod_cast hnat
  have hN2_le : N ^ 2 ≤ 2 * A * N * (D * L) + 2 * B * (D * L) ^ 2 := by
    have h1 : N ^ 2 ≤ 2 * (N * ((#P - 1 : ℕ) : ℝ)) := by nlinarith
    have h2 : B * D ^ 2 * Real.log N = B * (D * L) ^ 2 := by
      rw [← hLsq]; ring
    linarith
  rw [div_le_iff₀ hLpos]
  change N ≤ (4 * A + 2 * Real.sqrt B) * D * L
  have hsqrtB : 0 ≤ Real.sqrt B := Real.sqrt_nonneg B
  have hDL : 0 ≤ D * L := mul_nonneg hDnonneg (le_of_lt hLpos)
  by_cases hcase : N ≤ 4 * A * (D * L)
  · nlinarith
  · push Not at hcase
    have hsq : N ^ 2 ≤ (2 * Real.sqrt B * (D * L)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hB]
      nlinarith
    have hle : N ≤ 2 * Real.sqrt B * (D * L) := by
      have hnonneg : 0 ≤ 2 * Real.sqrt B * (D * L) := by positivity
      nlinarith [sq_nonneg (N - 2 * Real.sqrt B * (D * L))]
    nlinarith

/-- For every quadruple `q ∈ Q_non_coll_dist P r` with `quadMotion b q = g`, the two endpoints of
`q.1` have distinct displacement distances under `g`. -/
theorem quadMotion_disp_ne_of_mem_Q_non_coll_dist {P : Finset ℝ²} {r : ℝ} (b : Bool)
    {q : (ℝ² × ℝ²) × (ℝ² × ℝ²)} {g : RigidMotion}
    (hq : q ∈ Q_non_coll_dist P r) (hg : quadMotion b q = g) :
    dist q.1.1 (g.apply q.1.1) ≠ dist q.1.2 (g.apply q.1.2) := by
  rcases q with ⟨⟨p₁, p₂⟩, ⟨p₃, p₄⟩⟩
  simp only [Q_non_coll_dist, orderedPairsAtDist, Finset.mem_filter, Finset.mem_product,
    Finset.mem_offDiag] at hq
  rcases hq with ⟨⟨⟨⟨_, _, hp12⟩, hr12⟩, ⟨_, hr34⟩⟩, _, _, hdne⟩
  have hap1 : g.apply p₁ = p₃ := by
    rw [← hg]; exact motionOfSegments_apply_left b hp12 (hr12.trans hr34.symm)
  have hap2 : g.apply p₂ = p₄ := by
    rw [← hg]; exact motionOfSegments_apply_right b hp12 (hr12.trans hr34.symm)
  dsimp only
  rw [hap1, hap2]
  exact hdne

/-- Same-displacement high-multiplicity quadruple weight is identically zero for every rigid motion
`g` and orientation `b`, since `Q_non_coll_dist` excludes same-displacement quadruples. -/
theorem motionWeightHighSameDisp_eq_zero (P : Finset ℝ²) (b : Bool) (g : RigidMotion) :
    motionWeightHighSameDisp P b g = 0 := by
  classical
  unfold motionWeightHighSameDisp motionWeightHighFilter
  refine Finset.sum_eq_zero fun r _ => ?_
  have hemp : (Q_non_coll_dist P r).filter
      (fun q => quadMotion b q = g ∧ dist q.1.1 (g.apply q.1.1) = dist q.1.2 (g.apply q.1.2)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro q hq ⟨hg, heq⟩
    exact quadMotion_disp_ne_of_mem_Q_non_coll_dist b hq hg heq
  simp [hemp]

/-- Diagonal double-fiber high-multiplicity quadruple weight `motionWeightHighFiberPair P b g d d` is
identically zero for every rigid motion `g`, orientation `b`, and distance `d`. -/
theorem motionWeightHighFiberPair_self_eq_zero (P : Finset ℝ²) (b : Bool) (g : RigidMotion) (d : ℝ) :
    motionWeightHighFiberPair P b g d d = 0 := by
  classical
  unfold motionWeightHighFiberPair motionWeightHighFilter
  refine Finset.sum_eq_zero fun r _ => ?_
  have hemp : (Q_non_coll_dist P r).filter
      (fun q => quadMotion b q = g ∧ (dist q.1.1 (g.apply q.1.1) = d ∧ dist q.1.2 (g.apply q.1.2) = d)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro q hq ⟨hg, hd₁, hd₂⟩
    exact quadMotion_disp_ne_of_mem_Q_non_coll_dist b hq hg (hd₁.trans hd₂.symm)
  simp [hemp]

/-- Every active motion `g ∈ activeMotions P b` has at least two distinct displacement distances
(`2 ≤ #(dispDistSet P g)`). -/
theorem two_le_card_dispDistSet_of_mem_activeMotions {P : Finset ℝ²} {b : Bool}
    {g : RigidMotion} (hg : g ∈ activeMotions P b) :
    2 ≤ #(dispDistSet P g) := by
  classical
  unfold activeMotions at hg
  rcases Finset.mem_image.mp hg with ⟨q, hq, hg_eq⟩
  rcases Finset.mem_biUnion.mp hq with ⟨r, _, hqr⟩
  have hfst := fst_mem_orderedPairsAtDist_overlapSet_of_mem_Q_non_coll_dist b hqr
  rw [ hg_eq] at hfst
  have hoff := (Finset.mem_filter.mp hfst).1
  rcases Finset.mem_offDiag.mp hoff with ⟨hp₁, hp₂, _⟩
  have hd₁ : dist q.1.1 (g.apply q.1.1) ∈ dispDistSet P g :=
    Finset.mem_image_of_mem _ hp₁
  have hd₂ : dist q.1.2 (g.apply q.1.2) ∈ dispDistSet P g :=
    Finset.mem_image_of_mem _ hp₂
  have hdne := quadMotion_disp_ne_of_mem_Q_non_coll_dist b hqr hg_eq
  exact Finset.one_lt_card.mpr ⟨_, hd₁, _, hd₂, hdne⟩

/-- Every active motion `g ∈ activeMotions P b` has `2 ≤ #(overlapSet P g)`. -/
theorem two_le_card_overlapSet_of_mem_activeMotions {P : Finset ℝ²} {b : Bool}
    {g : RigidMotion} (hg : g ∈ activeMotions P b) :
    2 ≤ #(overlapSet P g) :=
  (two_le_card_dispDistSet_of_mem_activeMotions hg).trans Finset.card_image_le

/-- Exact Off-Collision Pointwise Weight Bound: for every rigid motion `g`,
`#P * (#P - 1) * motionWeightHigh P b g ≤ 2 * distinctDistances P * (#(overlapSet P g) * (#(overlapSet P g) - 1) - #(collPairs P g))`. -/
theorem mul_motionWeightHigh_le_off_coll (P : Finset ℝ²) (b : Bool) (g : RigidMotion) :
    (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHigh P b g ≤
      2 * (distinctDistances P : ℝ) *
        ((#(overlapSet P g) : ℝ) * ((#(overlapSet P g) - 1 : ℕ) : ℝ) - (#(collPairs P g) : ℝ)) := by
  classical
  have heq : motionWeightHigh P b g =
      motionWeightHighFilter P b g (fun pq => dist pq.1 (g.apply pq.1) ≠ dist pq.2 (g.apply pq.2)) := by
    unfold motionWeightHigh motionWeightHighFilter
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 3
    ext q
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hq, hg⟩ => ⟨hq, hg, quadMotion_disp_ne_of_mem_Q_non_coll_dist b hq hg⟩,
      fun ⟨hq, hg, _⟩ => ⟨hq, hg⟩⟩
  have h1 := mul_motionWeightHighFilter_le P b g
    (fun pq => dist pq.1 (g.apply pq.1) ≠ dist pq.2 (g.apply pq.2))
  rw [← heq] at h1
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (overlapSet P g).offDiag)
    (fun pq : ℝ² × ℝ² => dist pq.1 (g.apply pq.1) = dist pq.2 (g.apply pq.2))
  have hcoll_eq : (overlapSet P g).offDiag.filter
      (fun pq : ℝ² × ℝ² => dist pq.1 (g.apply pq.1) = dist pq.2 (g.apply pq.2)) = collPairs P g := rfl
  have hoff_card : #((overlapSet P g).offDiag) = #(overlapSet P g) * (#(overlapSet P g) - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_one]
  rw [hcoll_eq, hoff_card] at hpart
  have hcast : (#((overlapSet P g).offDiag.filter
      (fun pq : ℝ² × ℝ² => ¬ dist pq.1 (g.apply pq.1) = dist pq.2 (g.apply pq.2))) : ℝ) =
      (#(overlapSet P g) : ℝ) * ((#(overlapSet P g) - 1 : ℕ) : ℝ) - (#(collPairs P g) : ℝ) := by
    have hpartR : (#(collPairs P g) : ℝ) +
        (#((overlapSet P g).offDiag.filter
          (fun pq : ℝ² × ℝ² => ¬ dist pq.1 (g.apply pq.1) = dist pq.2 (g.apply pq.2))) : ℝ) =
        (#(overlapSet P g) : ℝ) * ((#(overlapSet P g) - 1 : ℕ) : ℝ) := by
      exact_mod_cast hpart
    linarith
  calc
    (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHigh P b g
      ≤ 2 * (distinctDistances P : ℝ) *
          (#((overlapSet P g).offDiag.filter
            (fun pq : ℝ² × ℝ² => ¬ dist pq.1 (g.apply pq.1) = dist pq.2 (g.apply pq.2))) : ℝ) := by
        convert h1 using 5
    _ = 2 * (distinctDistances P : ℝ) *
          ((#(overlapSet P g) : ℝ) * ((#(overlapSet P g) - 1 : ℕ) : ℝ) - (#(collPairs P g) : ℝ)) := by
        rw [hcast]

/-- Unconditional Global High-Multiplicity Quadruple Weight Bound: for any finite set `G` of rigid
motions all sharing orientation `b` and any `2 ≤ #P`,
`∑ g ∈ G, motionWeightHigh P b g ≤ 6 * #P * (distinctDistances P) ^ 2`. -/
theorem sum_motionWeightHigh_le_six_mul_card_mul_sq_distinctDistances
    (P : Finset ℝ²) (G : Finset RigidMotion) (b : Bool)
    (hG : ∀ g ∈ G, g.proper = b) (hP : 2 ≤ #P) :
    ∑ g ∈ G, motionWeightHigh P b g ≤
      6 * (#P : ℝ) * (distinctDistances P : ℝ) ^ 2 := by
  classical
  have hNpos : 0 < (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) := by
    have h1 : 1 ≤ #P - 1 := by omega
    have h1R : (1 : ℝ) ≤ ((#P - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    have h2R : (2 : ℝ) ≤ (#P : ℝ) := by exact_mod_cast hP
    positivity
  have hpoint : ∀ g ∈ G,
      (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHigh P b g ≤
        2 * (distinctDistances P : ℝ) *
          ∑ d₁ ∈ distanceSet P, ∑ d₂ ∈ (distanceSet P).erase d₁,
            (#(dispFiber P g d₁) : ℝ) * (#(dispFiber P g d₂) : ℝ) := by
    intro g _
    rw [← sum_motionWeightHighFiberPair_eq_motionWeightHigh P b g, Finset.mul_sum]
    have hsub1 : dispDistSet P g ⊆ distanceSet P := dispDistSet_subset_distanceSet P g
    have hd1 : ∀ d₁ ∈ dispDistSet P g,
        (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) *
          (∑ d₂ ∈ dispDistSet P g, motionWeightHighFiberPair P b g d₁ d₂) ≤
        2 * (distinctDistances P : ℝ) *
          ∑ d₂ ∈ (distanceSet P).erase d₁,
            (#(dispFiber P g d₁) : ℝ) * (#(dispFiber P g d₂) : ℝ) := by
      intro d₁ _
      rw [Finset.mul_sum, Finset.mul_sum]
      have h_erase : ∑ d₂ ∈ dispDistSet P g,
          (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHighFiberPair P b g d₁ d₂ =
          ∑ d₂ ∈ (dispDistSet P g).erase d₁,
            (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHighFiberPair P b g d₁ d₂ := by
        by_cases hm : d₁ ∈ dispDistSet P g
        · rw [← Finset.add_sum_erase _ _ hm, motionWeightHighFiberPair_self_eq_zero, mul_zero, zero_add]
        · rw [Finset.erase_eq_of_notMem hm]
      rw [h_erase]
      have hsub2 : (dispDistSet P g).erase d₁ ⊆ (distanceSet P).erase d₁ :=
        Finset.erase_subset_erase d₁ hsub1
      calc
        ∑ d₂ ∈ (dispDistSet P g).erase d₁,
            (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHighFiberPair P b g d₁ d₂
          ≤ ∑ d₂ ∈ (dispDistSet P g).erase d₁,
              2 * (distinctDistances P : ℝ) *
                ((#(dispFiber P g d₁) : ℝ) * (#(dispFiber P g d₂) : ℝ)) := by
            refine Finset.sum_le_sum fun d₂ _ => ?_
            linarith [mul_motionWeightHighFiberPair_le P b g d₁ d₂]
        _ ≤ ∑ d₂ ∈ (distanceSet P).erase d₁,
              2 * (distinctDistances P : ℝ) *
                ((#(dispFiber P g d₁) : ℝ) * (#(dispFiber P g d₂) : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => by positivity)
    rw [Finset.mul_sum]
    calc
      ∑ d₁ ∈ dispDistSet P g,
          (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) *
            ∑ d₂ ∈ dispDistSet P g, motionWeightHighFiberPair P b g d₁ d₂
        ≤ ∑ d₁ ∈ dispDistSet P g,
            2 * (distinctDistances P : ℝ) *
              ∑ d₂ ∈ (distanceSet P).erase d₁,
                (#(dispFiber P g d₁) : ℝ) * (#(dispFiber P g d₂) : ℝ) :=
          Finset.sum_le_sum hd1
      _ ≤ ∑ d₁ ∈ distanceSet P,
            2 * (distinctDistances P : ℝ) *
              ∑ d₂ ∈ (distanceSet P).erase d₁,
                (#(dispFiber P g d₁) : ℝ) * (#(dispFiber P g d₂) : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun d₁ _ _ => ?_
          exact mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hsum_nat :
      ∑ d₁ ∈ distanceSet P, ∑ d₂ ∈ (distanceSet P).erase d₁,
        ∑ g ∈ G, #(dispFiber P g d₁) * #(dispFiber P g d₂) ≤
      3 * #P * distinctDistances P * (#P * (#P - 1)) := by
    have hd1_nat : ∀ d₁ ∈ distanceSet P,
        ∑ d₂ ∈ (distanceSet P).erase d₁,
          ∑ g ∈ G, #(dispFiber P g d₁) * #(dispFiber P g d₂) ≤
        3 * #P * distinctDistances P * orderedDistMult P d₁ := by
      intro d₁ _
      have hd2_nat : ∀ d₂ ∈ (distanceSet P).erase d₁,
          ∑ g ∈ G, #(dispFiber P g d₁) * #(dispFiber P g d₂) ≤
            3 * #P * orderedDistMult P d₁ := by
        intro d₂ hd₂
        have hne : d₁ ≠ d₂ := (Finset.mem_erase.mp hd₂).1.symm
        exact sum_mul_dispFiber_le_left P G b hG hne
      have hcard_erase : #((distanceSet P).erase d₁) ≤ distinctDistances P :=
        Finset.card_erase_le
      calc
        ∑ d₂ ∈ (distanceSet P).erase d₁,
            ∑ g ∈ G, #(dispFiber P g d₁) * #(dispFiber P g d₂)
          ≤ ∑ _d₂ ∈ (distanceSet P).erase d₁, 3 * #P * orderedDistMult P d₁ :=
            Finset.sum_le_sum hd2_nat
        _ = #((distanceSet P).erase d₁) * (3 * #P * orderedDistMult P d₁) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ distinctDistances P * (3 * #P * orderedDistMult P d₁) :=
            Nat.mul_le_mul_right _ hcard_erase
        _ = 3 * #P * distinctDistances P * orderedDistMult P d₁ := by ring
    calc
      ∑ d₁ ∈ distanceSet P, ∑ d₂ ∈ (distanceSet P).erase d₁,
          ∑ g ∈ G, #(dispFiber P g d₁) * #(dispFiber P g d₂)
        ≤ ∑ d₁ ∈ distanceSet P, 3 * #P * distinctDistances P * orderedDistMult P d₁ :=
          Finset.sum_le_sum hd1_nat
      _ = 3 * #P * distinctDistances P * ∑ d₁ ∈ distanceSet P, orderedDistMult P d₁ := by
          rw [← Finset.mul_sum]
      _ = 3 * #P * distinctDistances P * (#P * (#P - 1)) := by
          rw [sum_orderedDistMult P]
  have hsum_R :
      (∑ g ∈ G, ∑ d₁ ∈ distanceSet P, ∑ d₂ ∈ (distanceSet P).erase d₁,
        (#(dispFiber P g d₁) : ℝ) * (#(dispFiber P g d₂) : ℝ)) ≤
      3 * (#P : ℝ) * (distinctDistances P : ℝ) * ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ)) := by
    have hcomm :
        (∑ g ∈ G, ∑ d₁ ∈ distanceSet P, ∑ d₂ ∈ (distanceSet P).erase d₁,
          (#(dispFiber P g d₁) : ℝ) * (#(dispFiber P g d₂) : ℝ)) =
        ∑ d₁ ∈ distanceSet P, ∑ d₂ ∈ (distanceSet P).erase d₁,
          ∑ g ∈ G, (#(dispFiber P g d₁) : ℝ) * (#(dispFiber P g d₂) : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.sum_comm]
    rw [hcomm]
    exact_mod_cast hsum_nat
  have hmul_sum :
      (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * ∑ g ∈ G, motionWeightHigh P b g ≤
        6 * (#P : ℝ) * (distinctDistances P : ℝ) ^ 2 * ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ)) := by
    rw [Finset.mul_sum]
    calc
      ∑ g ∈ G, (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHigh P b g
        ≤ ∑ g ∈ G, 2 * (distinctDistances P : ℝ) *
            ∑ d₁ ∈ distanceSet P, ∑ d₂ ∈ (distanceSet P).erase d₁,
              (#(dispFiber P g d₁) : ℝ) * (#(dispFiber P g d₂) : ℝ) :=
          Finset.sum_le_sum hpoint
      _ = 2 * (distinctDistances P : ℝ) *
            ∑ g ∈ G, ∑ d₁ ∈ distanceSet P, ∑ d₂ ∈ (distanceSet P).erase d₁,
              (#(dispFiber P g d₁) : ℝ) * (#(dispFiber P g d₂) : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * (distinctDistances P : ℝ) *
            (3 * (#P : ℝ) * (distinctDistances P : ℝ) * ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_R (by positivity)
      _ = 6 * (#P : ℝ) * (distinctDistances P : ℝ) ^ 2 *
            ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ)) := by ring
  nlinarith

/-- Unconditional Distinct-Distances Lower Bound via Quadruple Rigid-Motion Decomposition: for every
finite planar point set `P` with `2 ≤ #P`,
`#P - 1 ≤ 10 * distinctDistances P + 12 * (distinctDistances P) ^ 2`. -/
theorem sub_one_le_ten_mul_distinctDistances_add_twelve_mul_sq
    (P : Finset ℝ²) (hP : 2 ≤ #P) :
    #P - 1 ≤ 10 * distinctDistances P + 12 * (distinctDistances P) ^ 2 := by
  have h1 := card_offDiag_le_ten_mul_distinctDistances_add_two_mul_sum_highMult P
  rw [sum_highMult_Q_non_coll_eq_sum_motionWeightHigh P true] at h1
  have h2 := sum_motionWeightHigh_le_six_mul_card_mul_sq_distinctDistances P
    (activeMotions P true) true (activeMotions_proper P true) hP
  have hPpos : (0 : ℝ) < (#P : ℝ) := by
    have : (2 : ℝ) ≤ (#P : ℝ) := by exact_mod_cast hP
    linarith
  have hR : ((#P - 1 : ℕ) : ℝ) ≤
      10 * (distinctDistances P : ℝ) + 12 * (distinctDistances P : ℝ) ^ 2 := by
    nlinarith
  exact_mod_cast hR

/-- For every finite planar point set `P` with `2 ≤ #P`,
`#P ≤ 23 * (distinctDistances P) ^ 2`. -/
theorem card_le_twenty_three_mul_sq_distinctDistances
    (P : Finset ℝ²) (hP : 2 ≤ #P) :
    #P ≤ 23 * (distinctDistances P) ^ 2 := by
  have h1 := sub_one_le_ten_mul_distinctDistances_add_twelve_mul_sq P hP
  have hD := one_le_distinctDistances_of_two_le_card hP
  have hDsq : 1 ≤ (distinctDistances P) ^ 2 := by nlinarith
  have hDle : distinctDistances P ≤ (distinctDistances P) ^ 2 := by nlinarith
  omega

/-- For every finite planar point set `P` with `2 ≤ #P`,
`√(#P) ≤ 5 * distinctDistances P`. -/
theorem sqrt_card_le_five_mul_distinctDistances
    (P : Finset ℝ²) (hP : 2 ≤ #P) :
    Real.sqrt (#P : ℝ) ≤ 5 * (distinctDistances P : ℝ) := by
  have h1 := card_le_twenty_three_mul_sq_distinctDistances P hP
  have hR : (#P : ℝ) ≤ (5 * (distinctDistances P : ℝ)) ^ 2 := by
    have h23 : (#P : ℝ) ≤ 23 * (distinctDistances P : ℝ) ^ 2 := by exact_mod_cast h1
    nlinarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hR⟩

/-- Unconditional asymptotic lower bound `(fun n : ℕ => √n) =O[atTop] (fun n => minimalDistinctDistances ℝ² n)`
proved via the quadruple rigid-motion framework. -/
theorem isBigO_sqrt_minimalDistinctDistances :
    (fun (n : ℕ) => Real.sqrt (n : ℝ)) =O[Filter.atTop]
      (fun n => (minimalDistinctDistances ℝ² n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨5, Filter.eventually_atTop.mpr ⟨2, fun n hn => ?_⟩⟩
  have hne : {m : ℕ | ∃ P : Finset ℝ², #P = n ∧ distinctDistances P = m}.Nonempty := by
    obtain ⟨P, hP⟩ := exists_finset_card_eq_R2 n
    exact ⟨distinctDistances P, P, hP, rfl⟩
  obtain ⟨P, hPn, hPdist⟩ := Nat.sInf_mem hne
  have hle : Real.sqrt (n : ℝ) ≤ 5 * (minimalDistinctDistances ℝ² n : ℝ) := by
    unfold minimalDistinctDistances
    rw [← hPdist, ← hPn]
    exact sqrt_card_le_five_mul_distinctDistances P (hPn.symm ▸ hn)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hle

/-- For every distance `r : ℝ`, `#(Q_non_coll_dist P r) ≤ (orderedDistMult P r) ^ 2`. -/
theorem card_Q_non_coll_dist_le_sq_orderedDistMult (P : Finset ℝ²) (r : ℝ) :
    #(Q_non_coll_dist P r) ≤ (orderedDistMult P r) ^ 2 := by
  unfold Q_non_coll_dist orderedDistMult
  calc
    #((orderedPairsAtDist P r ×ˢ orderedPairsAtDist P r).filter
        fun q => q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2 ∧ dist q.1.1 q.2.1 ≠ dist q.1.2 q.2.2)
      ≤ #(orderedPairsAtDist P r ×ˢ orderedPairsAtDist P r) := Finset.card_filter_le _ _
    _ = #(orderedPairsAtDist P r) ^ 2 := by rw [Finset.card_product, sq]

/-- Arbitrary-Threshold Quadruple Sum Decomposition (Discovery M): for any finite planar point set
`P` and any positive multiplicity threshold `M₀ > 0`,
`∑ r ∈ distanceSet P, #(Q_non_coll_dist P r) / orderedDistMult P r ≤ M₀ * distinctDistances P + (∑ r ∈ (distanceSet P).filter (fun r => M₀ < orderedDistMult P r), #(Q_non_coll_dist P r)) / M₀`. -/
theorem sum_Q_non_coll_div_le_threshold_mul_distinctDistances_add_div
    (P : Finset ℝ²) {M₀ : ℝ} (hM₀ : 0 < M₀) :
    ∑ r ∈ distanceSet P, (#(Q_non_coll_dist P r) : ℝ) / (orderedDistMult P r : ℝ) ≤
      M₀ * (distinctDistances P : ℝ) +
        (∑ r ∈ (distanceSet P).filter (fun r => M₀ < (orderedDistMult P r : ℝ)),
          (#(Q_non_coll_dist P r) : ℝ)) / M₀ := by
  classical
  let p : ℝ → Prop := fun r => M₀ < (orderedDistMult P r : ℝ)
  have hsplit := (Finset.sum_filter_add_sum_filter_not (distanceSet P) p
    (fun r => (#(Q_non_coll_dist P r) : ℝ) / (orderedDistMult P r : ℝ))).symm
  have hlow_term : ∀ r ∈ (distanceSet P).filter (fun r => ¬ p r),
      (#(Q_non_coll_dist P r) : ℝ) / (orderedDistMult P r : ℝ) ≤ M₀ := by
    intro r hr
    have hnot : (orderedDistMult P r : ℝ) ≤ M₀ := not_lt.mp (Finset.mem_filter.mp hr).2
    by_cases hm0 : orderedDistMult P r = 0
    · simp [hm0, le_of_lt hM₀]
    · have hm_pos : (0 : ℝ) < orderedDistMult P r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      have hsq : (#(Q_non_coll_dist P r) : ℝ) ≤ (orderedDistMult P r : ℝ) ^ 2 := by
        exact_mod_cast card_Q_non_coll_dist_le_sq_orderedDistMult P r
      have hdiv : (#(Q_non_coll_dist P r) : ℝ) / (orderedDistMult P r : ℝ) ≤
          (orderedDistMult P r : ℝ) := by
        rw [div_le_iff₀ hm_pos]
        linarith [sq (orderedDistMult P r : ℝ)]
      exact hdiv.trans hnot
  have hlow_sum : ∑ r ∈ (distanceSet P).filter (fun r => ¬ p r),
      (#(Q_non_coll_dist P r) : ℝ) / (orderedDistMult P r : ℝ) ≤
      M₀ * (distinctDistances P : ℝ) := by
    have hcard : (#((distanceSet P).filter (fun r => ¬ p r)) : ℝ) ≤ (distinctDistances P : ℝ) := by
      exact_mod_cast Finset.card_filter_le (distanceSet P) (fun r => ¬ p r)
    calc
      ∑ r ∈ (distanceSet P).filter (fun r => ¬ p r),
          (#(Q_non_coll_dist P r) : ℝ) / (orderedDistMult P r : ℝ)
        ≤ ∑ _r ∈ (distanceSet P).filter (fun r => ¬ p r), M₀ := Finset.sum_le_sum hlow_term
      _ = (#((distanceSet P).filter (fun r => ¬ p r)) : ℝ) * M₀ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (distinctDistances P : ℝ) * M₀ := mul_le_mul_of_nonneg_right hcard (le_of_lt hM₀)
      _ = M₀ * (distinctDistances P : ℝ) := mul_comm _ _
  have hhigh_term : ∀ r ∈ (distanceSet P).filter p,
      (#(Q_non_coll_dist P r) : ℝ) / (orderedDistMult P r : ℝ) ≤
        (#(Q_non_coll_dist P r) : ℝ) / M₀ := by
    intro r hr
    have hgt : M₀ < (orderedDistMult P r : ℝ) := (Finset.mem_filter.mp hr).2
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hM₀ (le_of_lt hgt)
  have hhigh_sum : ∑ r ∈ (distanceSet P).filter p,
      (#(Q_non_coll_dist P r) : ℝ) / (orderedDistMult P r : ℝ) ≤
      (∑ r ∈ (distanceSet P).filter p, (#(Q_non_coll_dist P r) : ℝ)) / M₀ := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum hhigh_term
  linarith

/-- Arbitrary-Threshold Master Off-Diagonal Bound: for any finite planar point set `P` and any
`M₀ > 0`,
`#P * (#P - 1) ≤ (5 * #P + M₀) * distinctDistances P + (∑ r ∈ (distanceSet P).filter (fun r => M₀ < orderedDistMult P r), #(Q_non_coll_dist P r)) / M₀`. -/
theorem card_offDiag_le_five_mul_add_threshold_mul_distinctDistances_add_div
    (P : Finset ℝ²) {M₀ : ℝ} (hM₀ : 0 < M₀) :
    (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) ≤
      (5 * (#P : ℝ) + M₀) * (distinctDistances P : ℝ) +
        (∑ r ∈ (distanceSet P).filter (fun r => M₀ < (orderedDistMult P r : ℝ)),
          (#(Q_non_coll_dist P r) : ℝ)) / M₀ := by
  have h1 := card_offDiag_le_five_mul_distinctDistances_add_sum_Q_non_coll P
  have h2 := sum_Q_non_coll_div_le_threshold_mul_distinctDistances_add_div P hM₀
  linarith

/-- Super-High-Multiplicity Threshold Closing Lemma (with `M₀ = distinctDistances P * log #P`):
if for `2 ≤ #P`,
`∑ r ∈ (distanceSet P).filter (fun r => distinctDistances P * log #P < orderedDistMult P r), #(Q_non_coll_dist P r) ≤ A * #P * (distinctDistances P) ^ 2 * (log #P) * √(log #P) + B * (distinctDistances P) ^ 3 * (log #P) ^ 2`,
then `#P / √(log #P) ≤ (4 * (10 + A) + 2 * √(1 + B)) * distinctDistances P`. -/
theorem div_sqrt_log_le_distinctDistances_of_sum_superHigh_Q_non_coll_le
    (P : Finset ℝ²) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hP : 2 ≤ #P)
    (hsum : ∑ r ∈ (distanceSet P).filter
        (fun r => (distinctDistances P : ℝ) * Real.log (#P : ℝ) < (orderedDistMult P r : ℝ)),
        (#(Q_non_coll_dist P r) : ℝ) ≤
      A * (#P : ℝ) * (distinctDistances P : ℝ) ^ 2 * Real.log (#P : ℝ) *
        Real.sqrt (Real.log (#P : ℝ)) +
        B * (distinctDistances P : ℝ) ^ 3 * (Real.log (#P : ℝ)) ^ 2) :
    (#P : ℝ) / Real.sqrt (Real.log (#P : ℝ)) ≤
      (4 * (10 + A) + 2 * Real.sqrt (1 + B)) * (distinctDistances P : ℝ) := by
  let N : ℝ := (#P : ℝ)
  let D : ℝ := (distinctDistances P : ℝ)
  let M₀ : ℝ := D * Real.log N
  have hN2 : (2 : ℝ) ≤ (#P : ℝ) := by exact_mod_cast hP
  have hD1 : (1 : ℝ) ≤ (distinctDistances P : ℝ) := by
    exact_mod_cast one_le_distinctDistances_of_two_le_card hP
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogN : 0 < Real.log N := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hN2)
  have hM₀_pos : 0 < M₀ := mul_pos (lt_of_lt_of_le zero_lt_one hD1) hlogN
  have h1 := card_offDiag_le_five_mul_add_threshold_mul_distinctDistances_add_div P hM₀_pos
  have hdiv : (∑ r ∈ (distanceSet P).filter (fun r => M₀ < (orderedDistMult P r : ℝ)),
      (#(Q_non_coll_dist P r) : ℝ)) / M₀ ≤
      A * N * D * Real.sqrt (Real.log N) + B * D ^ 2 * Real.log N := by
    rw [div_le_iff₀ hM₀_pos]
    calc
      ∑ r ∈ (distanceSet P).filter (fun r => M₀ < (orderedDistMult P r : ℝ)),
          (#(Q_non_coll_dist P r) : ℝ)
        ≤ A * N * D ^ 2 * Real.log N * Real.sqrt (Real.log N) +
            B * D ^ 3 * (Real.log N) ^ 2 := hsum
      _ = (A * N * D * Real.sqrt (Real.log N) + B * D ^ 2 * Real.log N) * M₀ := by
          dsimp [M₀]; ring
  have hquad : (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) ≤
      (10 + A) * (#P : ℝ) * (distinctDistances P : ℝ) * Real.sqrt (Real.log (#P : ℝ)) +
        (1 + B) * (distinctDistances P : ℝ) ^ 2 * Real.log (#P : ℝ) := by
    have hlog2_ge : (1 : ℝ) ≤ 2 * Real.log (2 : ℝ) := by
      have : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      linarith
    have hsqrt_ge : 1 ≤ 2 * Real.sqrt (Real.log N) := by
      have hsq : (1 : ℝ) ≤ (2 * Real.sqrt (Real.log N)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hlogN)]
        have : Real.log (2 : ℝ) ≤ Real.log N := Real.log_le_log (by norm_num) hN2
        linarith
      nlinarith [sq_nonneg (2 * Real.sqrt (Real.log N) - 1), Real.sqrt_nonneg (Real.log N)]
    have h5_le : 5 * N * D ≤ 10 * N * D * Real.sqrt (Real.log N) := by
      have hND : 0 ≤ 5 * N * D := by positivity
      calc
        5 * N * D = (5 * N * D) * 1 := (mul_one _).symm
        _ ≤ (5 * N * D) * (2 * Real.sqrt (Real.log N)) :=
          mul_le_mul_of_nonneg_left hsqrt_ge hND
        _ = 10 * N * D * Real.sqrt (Real.log N) := by ring
    have hM₀D : (5 * N + M₀) * D = 5 * N * D + D ^ 2 * Real.log N := by
      dsimp [M₀]; ring
    change N * ((#P - 1 : ℕ) : ℝ) ≤
      (10 + A) * N * D * Real.sqrt (Real.log N) + (1 + B) * D ^ 2 * Real.log N
    linarith
  exact div_sqrt_log_le_distinctDistances_of_quad_le P (by positivity) (by positivity) hP hquad

/-- Threshold Closing Lemma at `M₀ = A * #P * √(log #P)`: if for `2 ≤ #P` and `0 < A`, `0 ≤ B`,
`∑ r ∈ (distanceSet P).filter (fun r => A * #P * √(log #P) < orderedDistMult P r), #(Q_non_coll_dist P r) ≤ B * A * (#P) ^ 2 * distinctDistances P * log #P`,
then `#P / √(log #P) ≤ 4 * (10 + A + B) * distinctDistances P`. -/
theorem div_sqrt_log_le_distinctDistances_of_sum_gt_mul_sqrt_log_le
    (P : Finset ℝ²) {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hP : 2 ≤ #P)
    (hsum : ∑ r ∈ (distanceSet P).filter
        (fun r => A * (#P : ℝ) * Real.sqrt (Real.log (#P : ℝ)) < (orderedDistMult P r : ℝ)),
        (#(Q_non_coll_dist P r) : ℝ) ≤
      B * A * (#P : ℝ) ^ 2 * (distinctDistances P : ℝ) * Real.log (#P : ℝ)) :
    (#P : ℝ) / Real.sqrt (Real.log (#P : ℝ)) ≤
      4 * (10 + A + B) * (distinctDistances P : ℝ) := by
  let N : ℝ := (#P : ℝ)
  let D : ℝ := (distinctDistances P : ℝ)
  let L : ℝ := Real.sqrt (Real.log N)
  let M₀ : ℝ := A * N * L
  have hN2 : (2 : ℝ) ≤ (#P : ℝ) := by exact_mod_cast hP
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) hN2
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogN : 0 < Real.log N := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hN2)
  have hLpos : 0 < L := Real.sqrt_pos.mpr hlogN
  have hM₀_pos : 0 < M₀ := mul_pos (mul_pos hA hNpos) hLpos
  have h1 := card_offDiag_le_five_mul_add_threshold_mul_distinctDistances_add_div P hM₀_pos
  have hdiv : (∑ r ∈ (distanceSet P).filter (fun r => M₀ < (orderedDistMult P r : ℝ)),
      (#(Q_non_coll_dist P r) : ℝ)) / M₀ ≤ B * N * D * L := by
    rw [div_le_iff₀ hM₀_pos]
    have hLsq : L ^ 2 = Real.log N := Real.sq_sqrt (le_of_lt hlogN)
    calc
      ∑ r ∈ (distanceSet P).filter (fun r => M₀ < (orderedDistMult P r : ℝ)),
          (#(Q_non_coll_dist P r) : ℝ)
        ≤ B * A * N ^ 2 * D * Real.log N := hsum
      _ = B * A * N ^ 2 * D * L ^ 2 := by rw [hLsq]
      _ = (B * N * D * L) * M₀ := by dsimp [M₀]; ring
  have hquad : (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) ≤
      (10 + A + B) * (#P : ℝ) * (distinctDistances P : ℝ) * Real.sqrt (Real.log (#P : ℝ)) +
        0 * (distinctDistances P : ℝ) ^ 2 * Real.log (#P : ℝ) := by
    have hlog2_ge : (1 : ℝ) ≤ 2 * Real.log (2 : ℝ) := by
      have : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      linarith
    have hsqrt_ge : 1 ≤ 2 * L := by
      have hsq : (1 : ℝ) ≤ (2 * L) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hlogN)]
        have : Real.log (2 : ℝ) ≤ Real.log N := Real.log_le_log (by norm_num) hN2
        linarith
      nlinarith [sq_nonneg (2 * L - 1), Real.sqrt_nonneg (Real.log N)]
    have h5_le : 5 * N * D ≤ 10 * N * D * L := by
      have hND : 0 ≤ 5 * N * D := by positivity
      calc
        5 * N * D = (5 * N * D) * 1 := (mul_one _).symm
        _ ≤ (5 * N * D) * (2 * L) := mul_le_mul_of_nonneg_left hsqrt_ge hND
        _ = 10 * N * D * L := by ring
    have hM₀D : (5 * N + M₀) * D = 5 * N * D + A * N * D * L := by
      dsimp [M₀]; ring
    change N * ((#P - 1 : ℕ) : ℝ) ≤
      (10 + A + B) * N * D * L + 0 * D ^ 2 * Real.log N
    linarith
  have hres := div_sqrt_log_le_distinctDistances_of_quad_le P
    (by positivity) (le_refl 0) hP hquad
  simpa using hres

/-- Direct Maximum-Multiplicity Closing Lemma: if every distance `r ∈ distanceSet P` has
`orderedDistMult P r ≤ A * #P * √(log #P)` for `2 ≤ #P` and `0 ≤ A`, then
`#P / √(log #P) ≤ 2 * A * distinctDistances P`. -/
theorem div_sqrt_log_le_distinctDistances_of_orderedDistMult_le
    (P : Finset ℝ²) {A : ℝ} (_hA : 0 ≤ A) (hP : 2 ≤ #P)
    (hmult : ∀ r ∈ distanceSet P,
      (orderedDistMult P r : ℝ) ≤ A * (#P : ℝ) * Real.sqrt (Real.log (#P : ℝ))) :
    (#P : ℝ) / Real.sqrt (Real.log (#P : ℝ)) ≤
      2 * A * (distinctDistances P : ℝ) := by
  let N : ℝ := (#P : ℝ)
  let D : ℝ := (distinctDistances P : ℝ)
  let L : ℝ := Real.sqrt (Real.log N)
  have hN2 : (2 : ℝ) ≤ (#P : ℝ) := by exact_mod_cast hP
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) hN2
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogN : 0 < Real.log N := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hN2)
  have hLpos : 0 < L := Real.sqrt_pos.mpr hlogN
  have hNsub : (#P : ℝ) ≤ 2 * ((#P - 1 : ℕ) : ℝ) := by
    have hnat : #P ≤ 2 * (#P - 1) := by omega
    exact_mod_cast hnat
  have hsum : N * ((#P - 1 : ℕ) : ℝ) ≤ A * N * L * D := by
    have h1 : (∑ r ∈ distanceSet P, (orderedDistMult P r : ℝ)) = N * ((#P - 1 : ℕ) : ℝ) := by
      rw [← Nat.cast_sum, sum_orderedDistMult]
      push_cast; rfl
    rw [← h1]
    calc
      ∑ r ∈ distanceSet P, (orderedDistMult P r : ℝ)
        ≤ ∑ _r ∈ distanceSet P, (A * N * L) := Finset.sum_le_sum hmult
      _ = D * (A * N * L) := by
          unfold D distinctDistances
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = A * N * L * D := by ring
  rw [div_le_iff₀ hLpos]
  nlinarith

open Classical in
/-- For every rigid motion `g` and orientation `b`, the total number of quadruples across all
`r ∈ distanceSet P` with `quadMotion b q = g` is at most
`#(overlapSet P g) * (#(overlapSet P g) - 1) - #(collPairs P g)`. -/
theorem sum_card_filter_quadMotion_eq_le_off_coll
    (P : Finset ℝ²) (b : Bool) (g : RigidMotion) :
    ∑ r ∈ distanceSet P, #((Q_non_coll_dist P r).filter (fun q => quadMotion b q = g)) ≤
      #(overlapSet P g) * (#(overlapSet P g) - 1) - #(collPairs P g) := by
  classical
  let S := overlapSet P g
  let P_pair : ℝ² × ℝ² → Prop := fun pq => dist pq.1 (g.apply pq.1) ≠ dist pq.2 (g.apply pq.2)
  let F : ℝ → Finset (ℝ² × ℝ²) := fun r =>
    ((Q_non_coll_dist P r).filter (fun q => quadMotion b q = g)).image Prod.fst
  have hinj : ∀ r ∈ distanceSet P,
      #((Q_non_coll_dist P r).filter (fun q => quadMotion b q = g)) = #(F r) := by
    intro r _
    symm
    apply Finset.card_image_of_injOn
    intro ⟨⟨p₁, p₂⟩, ⟨p₃, p₄⟩⟩ hq₁ ⟨⟨p₁', p₂'⟩, ⟨p₃', p₄'⟩⟩ hq₂ heq
    dsimp only at heq
    injection heq with hp1_eq hp2_eq
    subst hp1_eq hp2_eq
    simp only [Q_non_coll_dist, orderedPairsAtDist, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_product, Finset.mem_offDiag] at hq₁ hq₂
    rcases hq₁ with ⟨⟨⟨⟨⟨_, _, hp12⟩, hr12⟩, ⟨_, hr34⟩⟩, _⟩, hg₁⟩
    rcases hq₂ with ⟨⟨⟨_, ⟨_, hr34'⟩⟩, _⟩, hg₂⟩
    have hap1 : g.apply p₁ = p₃ := by
      rw [← hg₁]; exact motionOfSegments_apply_left b hp12 (hr12.trans hr34.symm)
    have hap2 : g.apply p₂ = p₄ := by
      rw [← hg₁]; exact motionOfSegments_apply_right b hp12 (hr12.trans hr34.symm)
    have hap1' : g.apply p₁ = p₃' := by
      rw [← hg₂]; exact motionOfSegments_apply_left b hp12 (hr12.trans hr34'.symm)
    have hap2' : g.apply p₂ = p₄' := by
      rw [← hg₂]; exact motionOfSegments_apply_right b hp12 (hr12.trans hr34'.symm)
    rw [← hap1, ← hap1', ← hap2, ← hap2']
  have hdisj : (distanceSet P : Set ℝ).PairwiseDisjoint F := by
    intro r₁ _ r₂ _ hne
    change Disjoint (F r₁) (F r₂)
    rw [Finset.disjoint_left]
    intro pq hpq₁ hpq₂
    rcases Finset.mem_image.mp hpq₁ with ⟨q₁, hq₁, rfl⟩
    rcases Finset.mem_image.mp hpq₂ with ⟨q₂, hq₂, heq⟩
    have hr₁ : dist q₁.1.1 q₁.1.2 = r₁ :=
      (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).1).1).2
    have hr₂ : dist q₂.1.1 q₂.1.2 = r₂ :=
      (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).1).1).2
    rw [heq] at hr₂
    exact hne (hr₁.symm.trans hr₂)
  have hsub : (distanceSet P).biUnion F ⊆ S.offDiag.filter P_pair := by
    intro pq hpq
    rcases Finset.mem_biUnion.mp hpq with ⟨r, _, hpqr⟩
    rcases Finset.mem_image.mp hpqr with ⟨q, hq, rfl⟩
    rcases Finset.mem_filter.mp hq with ⟨hq_mem, hg⟩
    have hfst := fst_mem_orderedPairsAtDist_overlapSet_of_mem_Q_non_coll_dist b hq_mem
    rw [hg] at hfst
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hfst).1, quadMotion_disp_ne_of_mem_Q_non_coll_dist b hq_mem hg⟩
  have hpart := Finset.card_filter_add_card_filter_not
    (s := S.offDiag) (fun pq : ℝ² × ℝ² => dist pq.1 (g.apply pq.1) = dist pq.2 (g.apply pq.2))
  have hcoll_eq : S.offDiag.filter
      (fun pq : ℝ² × ℝ² => dist pq.1 (g.apply pq.1) = dist pq.2 (g.apply pq.2)) = collPairs P g := rfl
  have hoff_card : #(S.offDiag) = #S * (#S - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_one]
  rw [hcoll_eq, hoff_card] at hpart
  calc
    ∑ r ∈ distanceSet P, #((Q_non_coll_dist P r).filter (fun q => quadMotion b q = g))
      = ∑ r ∈ distanceSet P, #(F r) := Finset.sum_congr rfl hinj
    _ = #((distanceSet P).biUnion F) := (Finset.card_biUnion hdisj).symm
    _ ≤ #(S.offDiag.filter P_pair) := Finset.card_le_card hsub
    _ = #S * (#S - 1) - #(collPairs P g) := by
        dsimp [P_pair]; omega

/-- Global Unweighted Quadruple-to-Motion Off-Collision Bound: for any finite planar point set `P`
and orientation `b`,
`∑ r ∈ distanceSet P, #(Q_non_coll_dist P r) ≤ ∑ g ∈ activeMotions P b, (#(overlapSet P g) * (#(overlapSet P g) - 1) - #(collPairs P g))`. -/
theorem sum_card_Q_non_coll_dist_le_sum_activeMotions_off_coll
    (P : Finset ℝ²) (b : Bool) :
    ∑ r ∈ distanceSet P, #(Q_non_coll_dist P r) ≤
      ∑ g ∈ activeMotions P b,
        (#(overlapSet P g) * (#(overlapSet P g) - 1) - #(collPairs P g)) := by
  classical
  have hr_eq : ∀ r ∈ distanceSet P,
      #(Q_non_coll_dist P r) =
        ∑ g ∈ activeMotions P b, #((Q_non_coll_dist P r).filter (fun q => quadMotion b q = g)) := by
    intro r hr
    have hsub : (Q_non_coll_dist P r).image (quadMotion b) ⊆ activeMotions P b := by
      intro g hg
      rcases Finset.mem_image.mp hg with ⟨q, hq, rfl⟩
      unfold activeMotions
      exact Finset.mem_image.mpr ⟨q, Finset.mem_biUnion.mpr ⟨r, hr, hq⟩, rfl⟩
    rw [Finset.card_eq_sum_card_image (quadMotion b) (Q_non_coll_dist P r)]
    apply Finset.sum_subset hsub
    intro g _ hg_not
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q hq heq
    exact hg_not (Finset.mem_image.mpr ⟨q, hq, heq⟩)
  calc
    ∑ r ∈ distanceSet P, #(Q_non_coll_dist P r)
      = ∑ r ∈ distanceSet P,
          ∑ g ∈ activeMotions P b, #((Q_non_coll_dist P r).filter (fun q => quadMotion b q = g)) :=
        Finset.sum_congr rfl hr_eq
    _ = ∑ g ∈ activeMotions P b,
          ∑ r ∈ distanceSet P, #((Q_non_coll_dist P r).filter (fun q => quadMotion b q = g)) :=
        Finset.sum_comm
    _ ≤ ∑ g ∈ activeMotions P b,
          (#(overlapSet P g) * (#(overlapSet P g) - 1) - #(collPairs P g)) :=
        Finset.sum_le_sum fun g _ => sum_card_filter_quadMotion_eq_le_off_coll P b g

/-- Off-Collision Active-Motion Closing Lemma: if for `2 ≤ #P`, orientation `b`, and `0 ≤ B`,
`∑ g ∈ activeMotions P b, (#(overlapSet P g) * (#(overlapSet P g) - 1) - #(collPairs P g)) ≤ B * (#P) ^ 2 * distinctDistances P * log #P`,
then `#P / √(log #P) ≤ 4 * (11 + B) * distinctDistances P`. -/
theorem div_sqrt_log_le_distinctDistances_of_sum_activeMotions_off_coll_le
    (P : Finset ℝ²) (b : Bool) {B : ℝ} (hB : 0 ≤ B) (hP : 2 ≤ #P)
    (hsum : ((∑ g ∈ activeMotions P b,
        (#(overlapSet P g) * (#(overlapSet P g) - 1) - #(collPairs P g)) : ℕ) : ℝ) ≤
      B * (#P : ℝ) ^ 2 * (distinctDistances P : ℝ) * Real.log (#P : ℝ)) :
    (#P : ℝ) / Real.sqrt (Real.log (#P : ℝ)) ≤
      4 * (11 + B) * (distinctDistances P : ℝ) := by
  have h1 : ∑ r ∈ (distanceSet P).filter
        (fun r => (1 : ℝ) * (#P : ℝ) * Real.sqrt (Real.log (#P : ℝ)) < (orderedDistMult P r : ℝ)),
        (#(Q_non_coll_dist P r) : ℝ) ≤
      B * (1 : ℝ) * (#P : ℝ) ^ 2 * (distinctDistances P : ℝ) * Real.log (#P : ℝ) := by
    have hsub_nat : ∑ r ∈ (distanceSet P).filter
          (fun r => (1 : ℝ) * (#P : ℝ) * Real.sqrt (Real.log (#P : ℝ)) < (orderedDistMult P r : ℝ)),
          #(Q_non_coll_dist P r) ≤
        ∑ g ∈ activeMotions P b,
          (#(overlapSet P g) * (#(overlapSet P g) - 1) - #(collPairs P g)) :=
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans
        (sum_card_Q_non_coll_dist_le_sum_activeMotions_off_coll P b)
    have hsub_R : ∑ r ∈ (distanceSet P).filter
          (fun r => (1 : ℝ) * (#P : ℝ) * Real.sqrt (Real.log (#P : ℝ)) < (orderedDistMult P r : ℝ)),
          (#(Q_non_coll_dist P r) : ℝ) ≤
        ((∑ g ∈ activeMotions P b,
          (#(overlapSet P g) * (#(overlapSet P g) - 1) - #(collPairs P g)) : ℕ) : ℝ) := by
      exact_mod_cast hsub_nat
    linarith
  have hres := div_sqrt_log_le_distinctDistances_of_sum_gt_mul_sqrt_log_le P zero_lt_one hB hP h1
  linarith

/-- Exact Off-Collision Fiber-Product Identity: for every rigid motion `g` and point set `P`,
`#(overlapSet P g) * (#(overlapSet P g) - 1) - #(collPairs P g) = ∑ d₁ ∈ dispDistSet P g, ∑ d₂ ∈ (dispDistSet P g).erase d₁, #(dispFiber P g d₁) * #(dispFiber P g d₂)`. -/
theorem off_coll_eq_sum_erase_mul_dispFiber
    (P : Finset ℝ²) (g : RigidMotion) :
    #(overlapSet P g) * (#(overlapSet P g) - 1) - #(collPairs P g) =
      ∑ d₁ ∈ dispDistSet P g, ∑ d₂ ∈ (dispDistSet P g).erase d₁,
        #(dispFiber P g d₁) * #(dispFiber P g d₂) := by
  classical
  have h1 := sum_card_dispFiber P g
  have h2 := card_collPairs_eq_sum P g
  have hsq : #(overlapSet P g) * #(overlapSet P g) =
      ∑ d₁ ∈ dispDistSet P g, ∑ d₂ ∈ dispDistSet P g,
        #(dispFiber P g d₁) * #(dispFiber P g d₂) := by
    rw [← h1, Finset.sum_mul_sum]
  have hd1 : ∀ d₁ ∈ dispDistSet P g,
      ∑ d₂ ∈ dispDistSet P g, #(dispFiber P g d₁) * #(dispFiber P g d₂) =
        #(dispFiber P g d₁) * #(dispFiber P g d₁) +
          ∑ d₂ ∈ (dispDistSet P g).erase d₁, #(dispFiber P g d₁) * #(dispFiber P g d₂) := by
    intro d₁ hd₁
    exact (Finset.add_sum_erase _ _ hd₁).symm
  have hsplit : #(overlapSet P g) * #(overlapSet P g) =
      (∑ d₁ ∈ dispDistSet P g, #(dispFiber P g d₁) * #(dispFiber P g d₁)) +
        ∑ d₁ ∈ dispDistSet P g, ∑ d₂ ∈ (dispDistSet P g).erase d₁,
          #(dispFiber P g d₁) * #(dispFiber P g d₂) := by
    rw [hsq, Finset.sum_congr rfl hd1, Finset.sum_add_distrib]
  have hdiag : (∑ d₁ ∈ dispDistSet P g, #(dispFiber P g d₁) * (#(dispFiber P g d₁) - 1)) +
      (∑ d₁ ∈ dispDistSet P g, #(dispFiber P g d₁)) =
      ∑ d₁ ∈ dispDistSet P g, #(dispFiber P g d₁) * #(dispFiber P g d₁) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
    rcases Finset.mem_image.mp hd₁ with ⟨x, hx, rfl⟩
    have hpos : 1 ≤ #(dispFiber P g (dist x (g.apply x))) :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
    rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hpos)]
  rw [← h2, h1] at hdiag
  have hoff : #(overlapSet P g) * (#(overlapSet P g) - 1) + #(overlapSet P g) =
      #(overlapSet P g) * #(overlapSet P g) := by
    rcases Nat.eq_zero_or_pos #(overlapSet P g) with h0 | hpos
    · simp [h0]
    · rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hpos)]
  omega

/-- Unconditional Global Off-Collision Sum Bound: for any finite set `G` of rigid motions all
sharing orientation `b`,
`∑ g ∈ G, (#(overlapSet P g) * (#(overlapSet P g) - 1) - #(collPairs P g)) ≤ 3 * #P * distinctDistances P * (#P * (#P - 1))`. -/
theorem sum_off_coll_le_three_mul_card_mul_distinctDistances_mul_offDiag
    (P : Finset ℝ²) (G : Finset RigidMotion) (b : Bool)
    (hG : ∀ g ∈ G, g.proper = b) :
    ∑ g ∈ G, (#(overlapSet P g) * (#(overlapSet P g) - 1) - #(collPairs P g)) ≤
      3 * #P * distinctDistances P * (#P * (#P - 1)) := by
  classical
  have hpoint : ∀ g ∈ G,
      #(overlapSet P g) * (#(overlapSet P g) - 1) - #(collPairs P g) ≤
        ∑ d₁ ∈ distanceSet P, ∑ d₂ ∈ (distanceSet P).erase d₁,
          #(dispFiber P g d₁) * #(dispFiber P g d₂) := by
    intro g _
    rw [off_coll_eq_sum_erase_mul_dispFiber P g]
    have hsub1 : dispDistSet P g ⊆ distanceSet P := dispDistSet_subset_distanceSet P g
    calc
      ∑ d₁ ∈ dispDistSet P g, ∑ d₂ ∈ (dispDistSet P g).erase d₁,
          #(dispFiber P g d₁) * #(dispFiber P g d₂)
        ≤ ∑ d₁ ∈ dispDistSet P g, ∑ d₂ ∈ (distanceSet P).erase d₁,
            #(dispFiber P g d₁) * #(dispFiber P g d₂) := by
          refine Finset.sum_le_sum fun d₁ _ => ?_
          exact Finset.sum_le_sum_of_subset (Finset.erase_subset_erase d₁ hsub1)
      _ ≤ ∑ d₁ ∈ distanceSet P, ∑ d₂ ∈ (distanceSet P).erase d₁,
            #(dispFiber P g d₁) * #(dispFiber P g d₂) :=
          Finset.sum_le_sum_of_subset hsub1
  have hcomm :
      (∑ g ∈ G, ∑ d₁ ∈ distanceSet P, ∑ d₂ ∈ (distanceSet P).erase d₁,
        #(dispFiber P g d₁) * #(dispFiber P g d₂)) =
      ∑ d₁ ∈ distanceSet P, ∑ d₂ ∈ (distanceSet P).erase d₁,
        ∑ g ∈ G, #(dispFiber P g d₁) * #(dispFiber P g d₂) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm]
  have hd1_nat : ∀ d₁ ∈ distanceSet P,
      ∑ d₂ ∈ (distanceSet P).erase d₁,
        ∑ g ∈ G, #(dispFiber P g d₁) * #(dispFiber P g d₂) ≤
      3 * #P * distinctDistances P * orderedDistMult P d₁ := by
    intro d₁ _
    have hd2_nat : ∀ d₂ ∈ (distanceSet P).erase d₁,
        ∑ g ∈ G, #(dispFiber P g d₁) * #(dispFiber P g d₂) ≤
          3 * #P * orderedDistMult P d₁ := by
      intro d₂ hd₂
      exact sum_mul_dispFiber_le_left P G b hG (Finset.mem_erase.mp hd₂).1.symm
    calc
      ∑ d₂ ∈ (distanceSet P).erase d₁,
          ∑ g ∈ G, #(dispFiber P g d₁) * #(dispFiber P g d₂)
        ≤ ∑ _d₂ ∈ (distanceSet P).erase d₁, 3 * #P * orderedDistMult P d₁ :=
          Finset.sum_le_sum hd2_nat
      _ = #((distanceSet P).erase d₁) * (3 * #P * orderedDistMult P d₁) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ distinctDistances P * (3 * #P * orderedDistMult P d₁) :=
          Nat.mul_le_mul_right _ Finset.card_erase_le
      _ = 3 * #P * distinctDistances P * orderedDistMult P d₁ := by ring
  calc
    ∑ g ∈ G, (#(overlapSet P g) * (#(overlapSet P g) - 1) - #(collPairs P g))
      ≤ ∑ g ∈ G, ∑ d₁ ∈ distanceSet P, ∑ d₂ ∈ (distanceSet P).erase d₁,
          #(dispFiber P g d₁) * #(dispFiber P g d₂) := Finset.sum_le_sum hpoint
    _ = ∑ d₁ ∈ distanceSet P, ∑ d₂ ∈ (distanceSet P).erase d₁,
          ∑ g ∈ G, #(dispFiber P g d₁) * #(dispFiber P g d₂) := hcomm
    _ ≤ ∑ d₁ ∈ distanceSet P, 3 * #P * distinctDistances P * orderedDistMult P d₁ :=
        Finset.sum_le_sum hd1_nat
    _ = 3 * #P * distinctDistances P * ∑ d₁ ∈ distanceSet P, orderedDistMult P d₁ := by
        rw [← Finset.mul_sum]
    _ = 3 * #P * distinctDistances P * (#P * (#P - 1)) := by
        rw [sum_orderedDistMult P]

/-- Unconditional Global Non-Collision Quadruple Count Bound: for every finite planar point set `P`,
`∑ r ∈ distanceSet P, #(Q_non_coll_dist P r) ≤ 3 * #P * distinctDistances P * (#P * (#P - 1))`. -/
theorem sum_card_Q_non_coll_dist_le_three_mul_card_mul_distinctDistances_mul_offDiag
    (P : Finset ℝ²) :
    ∑ r ∈ distanceSet P, #(Q_non_coll_dist P r) ≤
      3 * #P * distinctDistances P * (#P * (#P - 1)) :=
  (sum_card_Q_non_coll_dist_le_sum_activeMotions_off_coll P true).trans
    (sum_off_coll_le_three_mul_card_mul_distinctDistances_mul_offDiag P
      (activeMotions P true) true (activeMotions_proper P true))

/-- Unconditional Global Distance-Multiplicity Second Moment Bound: for every finite planar point
set `P`,
`∑ r ∈ distanceSet P, (orderedDistMult P r) ^ 2 ≤ (5 + 3 * distinctDistances P) * #P * (#P * (#P - 1))`. -/
theorem sum_sq_orderedDistMult_le (P : Finset ℝ²) :
    ∑ r ∈ distanceSet P, (orderedDistMult P r) ^ 2 ≤
      (5 + 3 * distinctDistances P) * #P * (#P * (#P - 1)) := by
  have h1 : ∑ r ∈ distanceSet P, (orderedDistMult P r) ^ 2 ≤
      (∑ r ∈ distanceSet P, 5 * #P * orderedDistMult P r) +
        ∑ r ∈ distanceSet P, #(Q_non_coll_dist P r) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun r _ => sq_orderedDistMult_le_five_mul_add_Q_non_coll_dist P r
  have h2 : ∑ r ∈ distanceSet P, 5 * #P * orderedDistMult P r =
      5 * #P * (#P * (#P - 1)) := by
    rw [← Finset.mul_sum, sum_orderedDistMult P]
  have h3 := sum_card_Q_non_coll_dist_le_three_mul_card_mul_distinctDistances_mul_offDiag P
  linarith

/-- For every rigid motion `g` and point set `P`,
`#(collPairs P g) ≤ #(overlapSet P g) * (#(overlapSet P g) - 1)`. -/
theorem card_collPairs_le_mul_sub_one_overlapSet (P : Finset ℝ²) (g : RigidMotion) :
    #(collPairs P g) ≤ #(overlapSet P g) * (#(overlapSet P g) - 1) := by
  unfold collPairs
  calc
    #((overlapSet P g).offDiag.filter fun q => dist q.1 (g.apply q.1) = dist q.2 (g.apply q.2))
      ≤ #((overlapSet P g).offDiag) := Finset.card_filter_le _ _
    _ = #(overlapSet P g) * (#(overlapSet P g) - 1) := by
        rw [Finset.offDiag_card, Nat.mul_sub_one]

/-- Unconditional Global Overlap Second Moment Bound: for any finite set `G` of rigid motions all
sharing orientation `b`,
`∑ g ∈ G, #(overlapSet P g) * (#(overlapSet P g) - 1) ≤ 3 * (1 + distinctDistances P) * #P * (#P * (#P - 1))`. -/
theorem sum_mul_sub_one_overlapSet_le
    (P : Finset ℝ²) (G : Finset RigidMotion) (b : Bool)
    (hG : ∀ g ∈ G, g.proper = b) :
    ∑ g ∈ G, #(overlapSet P g) * (#(overlapSet P g) - 1) ≤
      3 * (1 + distinctDistances P) * #P * (#P * (#P - 1)) := by
  have heq : ∀ g ∈ G,
      #(overlapSet P g) * (#(overlapSet P g) - 1) =
        (#(overlapSet P g) * (#(overlapSet P g) - 1) - #(collPairs P g)) + #(collPairs P g) :=
    fun g _ => (Nat.sub_add_cancel (card_collPairs_le_mul_sub_one_overlapSet P g)).symm
  have h1 := sum_off_coll_le_three_mul_card_mul_distinctDistances_mul_offDiag P G b hG
  have h2 := sum_card_collPairs_le P G b hG
  calc
    ∑ g ∈ G, #(overlapSet P g) * (#(overlapSet P g) - 1)
      = ∑ g ∈ G,
          ((#(overlapSet P g) * (#(overlapSet P g) - 1) - #(collPairs P g)) + #(collPairs P g)) :=
        Finset.sum_congr rfl heq
    _ = (∑ g ∈ G, (#(overlapSet P g) * (#(overlapSet P g) - 1) - #(collPairs P g))) +
          ∑ g ∈ G, #(collPairs P g) := Finset.sum_add_distrib
    _ ≤ 3 * #P * distinctDistances P * (#P * (#P - 1)) +
          3 * #P * (#P * (#P - 1)) := add_le_add h1 h2
    _ = 3 * (1 + distinctDistances P) * #P * (#P * (#P - 1)) := by ring

/-- Proper-Pinned Agreement Clique Off-Diagonal Partition Bound: for any proper rigid motion `gp`
and any finite set `G_imp` of improper motions (`∀ gm ∈ G_imp, gm.proper = false`),
`∑ gm ∈ G_imp, #(agreementSet P gp gm) * (#(agreementSet P gp gm) - 1) ≤ #(overlapSet P gp) * (#(overlapSet P gp) - 1)`. -/
theorem sum_mul_sub_one_agreementSet_le_left
    (P : Finset ℝ²) (gp : RigidMotion) (G_imp : Finset RigidMotion)
    (hG : ∀ gm ∈ G_imp, gm.proper = false) :
    ∑ gm ∈ G_imp, #(agreementSet P gp gm) * (#(agreementSet P gp gm) - 1) ≤
      #(overlapSet P gp) * (#(overlapSet P gp) - 1) := by
  classical
  let F : RigidMotion → Finset (ℝ² × ℝ²) := fun gm => (agreementSet P gp gm).offDiag
  have hdisj : (G_imp : Set RigidMotion).PairwiseDisjoint F := by
    intro gm₁ hgm₁ gm₂ hgm₂ hne
    change Disjoint (F gm₁) (F gm₂)
    rw [Finset.disjoint_left]
    intro ⟨p₁, p₂⟩ hpq₁ hpq₂
    simp only [F, agreementSet, Finset.mem_offDiag, Finset.mem_filter] at hpq₁ hpq₂
    exact hne (RigidMotion.eq_of_apply_eq
      ((hG gm₁ hgm₁).trans (hG gm₂ hgm₂).symm) hpq₁.2.2
      (hpq₁.1.2.symm.trans hpq₂.1.2) (hpq₁.2.1.2.symm.trans hpq₂.2.1.2))
  have hsub : G_imp.biUnion F ⊆ (overlapSet P gp).offDiag := by
    intro pq hpq
    rcases Finset.mem_biUnion.mp hpq with ⟨gm, _, hpqF⟩
    exact Finset.offDiag_mono (agreementSet_subset_overlapSet_left P gp gm) hpqF
  have hcard : ∀ gm ∈ G_imp,
      #(agreementSet P gp gm) * (#(agreementSet P gp gm) - 1) = #(F gm) := by
    intro gm _
    dsimp [F]
    rw [Finset.offDiag_card, Nat.mul_sub_one]
  calc
    ∑ gm ∈ G_imp, #(agreementSet P gp gm) * (#(agreementSet P gp gm) - 1)
      = ∑ gm ∈ G_imp, #(F gm) := Finset.sum_congr rfl hcard
    _ = #(G_imp.biUnion F) := (Finset.card_biUnion hdisj).symm
    _ ≤ #((overlapSet P gp).offDiag) := Finset.card_le_card hsub
    _ = #(overlapSet P gp) * (#(overlapSet P gp) - 1) := by
        rw [Finset.offDiag_card, Nat.mul_sub_one]

/-- Improper-Pinned Agreement Clique Off-Diagonal Partition Bound: for any improper rigid motion `gm`
and any finite set `G_prop` of proper motions (`∀ gp ∈ G_prop, gp.proper = true`),
`∑ gp ∈ G_prop, #(agreementSet P gp gm) * (#(agreementSet P gp gm) - 1) ≤ #(overlapSet P gm) * (#(overlapSet P gm) - 1)`. -/
theorem sum_mul_sub_one_agreementSet_le_right
    (P : Finset ℝ²) (gm : RigidMotion) (G_prop : Finset RigidMotion)
    (hG : ∀ gp ∈ G_prop, gp.proper = true) :
    ∑ gp ∈ G_prop, #(agreementSet P gp gm) * (#(agreementSet P gp gm) - 1) ≤
      #(overlapSet P gm) * (#(overlapSet P gm) - 1) := by
  classical
  let F : RigidMotion → Finset (ℝ² × ℝ²) := fun gp => (agreementSet P gp gm).offDiag
  have hdisj : (G_prop : Set RigidMotion).PairwiseDisjoint F := by
    intro gp₁ hgp₁ gp₂ hgp₂ hne
    change Disjoint (F gp₁) (F gp₂)
    rw [Finset.disjoint_left]
    intro ⟨p₁, p₂⟩ hpq₁ hpq₂
    simp only [F, agreementSet, Finset.mem_offDiag, Finset.mem_filter] at hpq₁ hpq₂
    exact hne (RigidMotion.eq_of_apply_eq
      ((hG gp₁ hgp₁).trans (hG gp₂ hgp₂).symm) hpq₁.2.2
      (hpq₁.1.2.trans hpq₂.1.2.symm) (hpq₁.2.1.2.trans hpq₂.2.1.2.symm))
  have hsub : G_prop.biUnion F ⊆ (overlapSet P gm).offDiag := by
    intro pq hpq
    rcases Finset.mem_biUnion.mp hpq with ⟨gp, _, hpqF⟩
    exact Finset.offDiag_mono (agreementSet_subset_overlapSet_right P gp gm) hpqF
  have hcard : ∀ gp ∈ G_prop,
      #(agreementSet P gp gm) * (#(agreementSet P gp gm) - 1) = #(F gp) := by
    intro gp _
    dsimp [F]
    rw [Finset.offDiag_card, Nat.mul_sub_one]
  calc
    ∑ gp ∈ G_prop, #(agreementSet P gp gm) * (#(agreementSet P gp gm) - 1)
      = ∑ gp ∈ G_prop, #(F gp) := Finset.sum_congr rfl hcard
    _ = #(G_prop.biUnion F) := (Finset.card_biUnion hdisj).symm
    _ ≤ #((overlapSet P gm).offDiag) := Finset.card_le_card hsub
    _ = #(overlapSet P gm) * (#(overlapSet P gm) - 1) := by
        rw [Finset.offDiag_card, Nat.mul_sub_one]

open Classical in
/-- Joint Proper-Improper Per-Distance Quadruple Bound: for any proper motion `gp`, improper motion
`gm`, and distance `r : ℝ`, the number of quadruples `q ∈ Q_non_coll_dist P r` with
`quadMotion true q = gp` and `quadMotion false q = gm` is at most
`orderedDistMult (agreementSet P gp gm) r`. -/
theorem card_filter_quadMotion_proper_improper_le_orderedDistMult_agreementSet
    (P : Finset ℝ²) (r : ℝ) (gp gm : RigidMotion) :
    #((Q_non_coll_dist P r).filter (fun q => quadMotion true q = gp ∧ quadMotion false q = gm)) ≤
      orderedDistMult (agreementSet P gp gm) r := by
  classical
  let Q_pair := (Q_non_coll_dist P r).filter
    (fun q => quadMotion true q = gp ∧ quadMotion false q = gm)
  have hinj : #Q_pair = #(Q_pair.image Prod.fst) := by
    symm
    apply Finset.card_image_of_injOn
    intro ⟨⟨p₁, p₂⟩, ⟨p₃, p₄⟩⟩ hq₁ ⟨⟨p₁', p₂'⟩, ⟨p₃', p₄'⟩⟩ hq₂ heq
    dsimp only at heq
    injection heq with hp1_eq hp2_eq
    subst hp1_eq hp2_eq
    simp only [Q_pair, Q_non_coll_dist, orderedPairsAtDist, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_product, Finset.mem_offDiag] at hq₁ hq₂
    rcases hq₁ with ⟨⟨⟨⟨⟨_, _, hp12⟩, hr12⟩, ⟨_, hr34⟩⟩, _⟩, hg₁, _⟩
    rcases hq₂ with ⟨⟨⟨_, ⟨_, hr34'⟩⟩, _⟩, hg₂, _⟩
    have hap1 : gp.apply p₁ = p₃ := by
      rw [← hg₁]; exact motionOfSegments_apply_left true hp12 (hr12.trans hr34.symm)
    have hap2 : gp.apply p₂ = p₄ := by
      rw [← hg₁]; exact motionOfSegments_apply_right true hp12 (hr12.trans hr34.symm)
    have hap1' : gp.apply p₁ = p₃' := by
      rw [← hg₂]; exact motionOfSegments_apply_left true hp12 (hr12.trans hr34'.symm)
    have hap2' : gp.apply p₂ = p₄' := by
      rw [← hg₂]; exact motionOfSegments_apply_right true hp12 (hr12.trans hr34'.symm)
    rw [← hap1, ← hap1', ← hap2, ← hap2']
  have hsub : Q_pair.image Prod.fst ⊆ orderedPairsAtDist (agreementSet P gp gm) r := by
    intro pq hpq
    rcases Finset.mem_image.mp hpq with ⟨⟨⟨p₁, p₂⟩, ⟨p₃, p₄⟩⟩, hq, rfl⟩
    rcases Finset.mem_filter.mp hq with ⟨hq_mem, hgp, hgm⟩
    have hfst_p := fst_mem_orderedPairsAtDist_overlapSet_of_mem_Q_non_coll_dist true hq_mem
    rw [hgp] at hfst_p
    rcases Finset.mem_filter.mp hfst_p with ⟨hoff_p, hr12⟩
    rcases Finset.mem_offDiag.mp hoff_p with ⟨hp₁_p, hp₂_p, hp12⟩
    simp only [Q_non_coll_dist, orderedPairsAtDist, Finset.mem_filter, Finset.mem_product,
      Finset.mem_offDiag] at hq_mem
    rcases hq_mem with ⟨⟨_, ⟨_, hr34⟩⟩, _⟩
    have hap1_p : gp.apply p₁ = p₃ := by
      rw [← hgp]; exact motionOfSegments_apply_left true hp12 (hr12.trans hr34.symm)
    have hap2_p : gp.apply p₂ = p₄ := by
      rw [← hgp]; exact motionOfSegments_apply_right true hp12 (hr12.trans hr34.symm)
    have hap1_m : gm.apply p₁ = p₃ := by
      rw [← hgm]; exact motionOfSegments_apply_left false hp12 (hr12.trans hr34.symm)
    have hap2_m : gm.apply p₂ = p₄ := by
      rw [← hgm]; exact motionOfSegments_apply_right false hp12 (hr12.trans hr34.symm)
    simp only [orderedPairsAtDist, agreementSet, Finset.mem_filter, Finset.mem_offDiag]
    exact ⟨⟨⟨hp₁_p, hap1_p.trans hap1_m.symm⟩, ⟨hp₂_p, hap2_p.trans hap2_m.symm⟩, hp12⟩, hr12⟩
  rw [hinj]
  exact Finset.card_le_card hsub

open Classical in
/-- Joint Proper-Improper Global Quadruple Bound: for any proper motion `gp` and improper motion `gm`,
`∑ r ∈ distanceSet P, #((Q_non_coll_dist P r).filter (fun q => quadMotion true q = gp ∧ quadMotion false q = gm)) ≤ #(agreementSet P gp gm) * (#(agreementSet P gp gm) - 1)`. -/
theorem sum_card_filter_quadMotion_proper_improper_le_mul_sub_one_agreementSet
    (P : Finset ℝ²) (gp gm : RigidMotion) :
    ∑ r ∈ distanceSet P,
      #((Q_non_coll_dist P r).filter (fun q => quadMotion true q = gp ∧ quadMotion false q = gm)) ≤
      #(agreementSet P gp gm) * (#(agreementSet P gp gm) - 1) := by
  classical
  let A := agreementSet P gp gm
  have hsub : distanceSet A ⊆ distanceSet P := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨pq, hpq, rfl⟩
    have hoff_p := Finset.offDiag_mono (agreementSet_subset_overlapSet_left P gp gm) hpq
    simp only [overlapSet, Finset.mem_offDiag, Finset.mem_filter] at hoff_p
    exact Finset.mem_image.mpr ⟨pq, Finset.mem_offDiag.mpr ⟨hoff_p.1.1, hoff_p.2.1.1, hoff_p.2.2⟩, rfl⟩
  have hsum_A : ∑ r ∈ distanceSet P, orderedDistMult A r = #A * (#A - 1) := by
    rw [← sum_orderedDistMult A]
    symm
    apply Finset.sum_subset hsub
    intro r _ hr_not
    unfold orderedDistMult orderedPairsAtDist
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro pq hpq hr_eq
    exact hr_not (Finset.mem_image.mpr ⟨pq, hpq, hr_eq⟩)
  calc
    ∑ r ∈ distanceSet P,
        #((Q_non_coll_dist P r).filter (fun q => quadMotion true q = gp ∧ quadMotion false q = gm))
      ≤ ∑ r ∈ distanceSet P, orderedDistMult A r :=
        Finset.sum_le_sum fun r _ =>
          card_filter_quadMotion_proper_improper_le_orderedDistMult_agreementSet P r gp gm
    _ = #A * (#A - 1) := hsum_A

open Classical in
/-- Joint proper-improper high-multiplicity quadruple weight of a pair `(gp, gm)` of rigid motions. -/
noncomputable def motionWeightHighProperImproper
    (P : Finset ℝ²) (gp gm : RigidMotion) : ℝ :=
  ∑ r ∈ highMultDistSet P,
    (#((Q_non_coll_dist P r).filter (fun q => quadMotion true q = gp ∧ quadMotion false q = gm)) : ℝ) /
      (orderedDistMult P r : ℝ)

theorem motionWeightHighProperImproper_nonneg
    (P : Finset ℝ²) (gp gm : RigidMotion) :
    0 ≤ motionWeightHighProperImproper P gp gm := by
  unfold motionWeightHighProperImproper
  exact Finset.sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Summing `motionWeightHighProperImproper P gp gm` over `gm ∈ activeMotions P false` recovers
`motionWeightHigh P true gp`. -/
theorem sum_motionWeightHighProperImproper_eq_left
    (P : Finset ℝ²) (gp : RigidMotion) :
    ∑ gm ∈ activeMotions P false, motionWeightHighProperImproper P gp gm =
      motionWeightHigh P true gp := by
  classical
  unfold motionWeightHighProperImproper motionWeightHigh
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [← Finset.sum_div, ← Nat.cast_sum]
  congr 2
  let Q_gp := (Q_non_coll_dist P r).filter (fun q => quadMotion true q = gp)
  have hr_dist : r ∈ distanceSet P := highMultDistSet_subset_distanceSet P hr
  have hsub : Q_gp.image (quadMotion false) ⊆ activeMotions P false := by
    intro gm hgm
    rcases Finset.mem_image.mp hgm with ⟨q, hq, rfl⟩
    unfold activeMotions
    exact Finset.mem_image.mpr
      ⟨q, Finset.mem_biUnion.mpr ⟨r, hr_dist, (Finset.mem_filter.mp hq).1⟩, rfl⟩
  have hfilt : ∀ gm : RigidMotion,
      (Q_non_coll_dist P r).filter (fun q => quadMotion true q = gp ∧ quadMotion false q = gm) =
        Q_gp.filter (fun q => quadMotion false q = gm) := by
    intro gm
    ext q
    simp only [Q_gp, Finset.mem_filter, and_assoc]
  simp_rw [hfilt]
  rw [Finset.card_eq_sum_card_image (quadMotion false) Q_gp]
  symm
  apply Finset.sum_subset hsub
  intro gm _ hgm_not
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro q hq heq
  exact hgm_not (Finset.mem_image.mpr ⟨q, hq, heq⟩)

/-- Summing `motionWeightHighProperImproper P gp gm` over `gp ∈ activeMotions P true` recovers
`motionWeightHigh P false gm`. -/
theorem sum_motionWeightHighProperImproper_eq_right
    (P : Finset ℝ²) (gm : RigidMotion) :
    ∑ gp ∈ activeMotions P true, motionWeightHighProperImproper P gp gm =
      motionWeightHigh P false gm := by
  classical
  unfold motionWeightHighProperImproper motionWeightHigh
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [← Finset.sum_div, ← Nat.cast_sum]
  congr 2
  let Q_gm := (Q_non_coll_dist P r).filter (fun q => quadMotion false q = gm)
  have hr_dist : r ∈ distanceSet P := highMultDistSet_subset_distanceSet P hr
  have hsub : Q_gm.image (quadMotion true) ⊆ activeMotions P true := by
    intro gp hgp
    rcases Finset.mem_image.mp hgp with ⟨q, hq, rfl⟩
    unfold activeMotions
    exact Finset.mem_image.mpr
      ⟨q, Finset.mem_biUnion.mpr ⟨r, hr_dist, (Finset.mem_filter.mp hq).1⟩, rfl⟩
  have hfilt : ∀ gp : RigidMotion,
      (Q_non_coll_dist P r).filter (fun q => quadMotion true q = gp ∧ quadMotion false q = gm) =
        Q_gm.filter (fun q => quadMotion true q = gp) := by
    intro gp
    ext q
    simp only [Q_gm, Finset.mem_filter]
    tauto
  simp_rw [hfilt]
  rw [Finset.card_eq_sum_card_image (quadMotion true) Q_gm]
  symm
  apply Finset.sum_subset hsub
  intro gp _ hgp_not
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro q hq heq
  exact hgp_not (Finset.mem_image.mpr ⟨q, hq, heq⟩)

/-- Pointwise Joint Proper-Improper High-Multiplicity Quadruple Weight Bound: for any proper motion
`gp` and improper motion `gm`,
`#P * (#P - 1) * motionWeightHighProperImproper P gp gm ≤ 2 * distinctDistances P * #(agreementSet P gp gm) * (#(agreementSet P gp gm) - 1)`. -/
theorem mul_motionWeightHighProperImproper_le
    (P : Finset ℝ²) (gp gm : RigidMotion) :
    (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHighProperImproper P gp gm ≤
      2 * (distinctDistances P : ℝ) *
        (#(agreementSet P gp gm) : ℝ) * ((#(agreementSet P gp gm) - 1 : ℕ) : ℝ) := by
  classical
  unfold motionWeightHighProperImproper
  rw [Finset.mul_sum]
  let A := agreementSet P gp gm
  have hterm : ∀ r ∈ highMultDistSet P,
      (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) *
        ((#((Q_non_coll_dist P r).filter (fun q => quadMotion true q = gp ∧ quadMotion false q = gm)) : ℝ) /
          (orderedDistMult P r : ℝ)) ≤
        2 * (distinctDistances P : ℝ) *
          (#((Q_non_coll_dist P r).filter (fun q => quadMotion true q = gp ∧ quadMotion false q = gm)) : ℝ) := by
    intro r hr
    have hr_dist : r ∈ distanceSet P := highMultDistSet_subset_distanceSet P hr
    have hpos : (0 : ℝ) < orderedDistMult P r := by
      unfold distanceSet at hr_dist
      rcases Finset.mem_image.mp hr_dist with ⟨pq, hpq, rfl⟩
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨pq, Finset.mem_filter.mpr ⟨hpq, rfl⟩⟩)
    have hmult := mul_le_two_mul_distinctDistances_mul_orderedDistMult hr
    calc
      (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) *
          ((#((Q_non_coll_dist P r).filter (fun q => quadMotion true q = gp ∧ quadMotion false q = gm)) : ℝ) /
            (orderedDistMult P r : ℝ))
        = ((#P : ℝ) * ((#P - 1 : ℕ) : ℝ) / (orderedDistMult P r : ℝ)) *
            (#((Q_non_coll_dist P r).filter (fun q => quadMotion true q = gp ∧ quadMotion false q = gm)) : ℝ) := by ring
      _ ≤ (2 * (distinctDistances P : ℝ)) *
            (#((Q_non_coll_dist P r).filter (fun q => quadMotion true q = gp ∧ quadMotion false q = gm)) : ℝ) :=
          mul_le_mul_of_nonneg_right ((div_le_iff₀ hpos).mpr hmult) (Nat.cast_nonneg _)
  have hsum_nat :
      ∑ r ∈ highMultDistSet P,
        #((Q_non_coll_dist P r).filter (fun q => quadMotion true q = gp ∧ quadMotion false q = gm)) ≤
      #A * (#A - 1) :=
    (Finset.sum_le_sum_of_subset (highMultDistSet_subset_distanceSet P)).trans
      (sum_card_filter_quadMotion_proper_improper_le_mul_sub_one_agreementSet P gp gm)
  have hsum_R :
      (∑ r ∈ highMultDistSet P,
        (#((Q_non_coll_dist P r).filter (fun q => quadMotion true q = gp ∧ quadMotion false q = gm)) : ℝ)) ≤
      (#A : ℝ) * ((#A - 1 : ℕ) : ℝ) := by
    exact_mod_cast hsum_nat
  calc
    ∑ r ∈ highMultDistSet P,
        (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) *
          ((#((Q_non_coll_dist P r).filter (fun q => quadMotion true q = gp ∧ quadMotion false q = gm)) : ℝ) /
            (orderedDistMult P r : ℝ))
      ≤ ∑ r ∈ highMultDistSet P,
          2 * (distinctDistances P : ℝ) *
            (#((Q_non_coll_dist P r).filter (fun q => quadMotion true q = gp ∧ quadMotion false q = gm)) : ℝ) :=
        Finset.sum_le_sum hterm
    _ = 2 * (distinctDistances P : ℝ) *
          ∑ r ∈ highMultDistSet P,
            (#((Q_non_coll_dist P r).filter (fun q => quadMotion true q = gp ∧ quadMotion false q = gm)) : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ 2 * (distinctDistances P : ℝ) * ((#A : ℝ) * ((#A - 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_R (by positivity)
    _ = 2 * (distinctDistances P : ℝ) * (#A : ℝ) * ((#A - 1 : ℕ) : ℝ) := by ring

/-- Since `agreementSet P gp gm ⊆ P`, `orderedDistMult (agreementSet P gp gm) r ≤ orderedDistMult P r`. -/
theorem orderedDistMult_agreementSet_le_orderedDistMult
    (P : Finset ℝ²) (gp gm : RigidMotion) (r : ℝ) :
    orderedDistMult (agreementSet P gp gm) r ≤ orderedDistMult P r := by
  refine (Finset.card_le_card ?_).trans (orderedDistMult_overlapSet_le_orderedDistMult P gp r)
  intro pq hpq
  rcases Finset.mem_filter.mp hpq with ⟨hoff, hr⟩
  exact Finset.mem_filter.mpr
    ⟨Finset.offDiag_mono (agreementSet_subset_overlapSet_left P gp gm) hoff, hr⟩

/-- For every proper motion `gp` and improper motion `gm`,
`motionWeightHighProperImproper P gp gm ≤ distinctDistances (agreementSet P gp gm)`. -/
theorem motionWeightHighProperImproper_le_distinctDistances_agreementSet
    (P : Finset ℝ²) (gp gm : RigidMotion) :
    motionWeightHighProperImproper P gp gm ≤
      (distinctDistances (agreementSet P gp gm) : ℝ) := by
  classical
  unfold motionWeightHighProperImproper
  let A := agreementSet P gp gm
  have hterm : ∀ r ∈ highMultDistSet P,
      (#((Q_non_coll_dist P r).filter (fun q => quadMotion true q = gp ∧ quadMotion false q = gm)) : ℝ) /
        (orderedDistMult P r : ℝ) ≤
        if r ∈ distanceSet A then 1 else 0 := by
    intro r _
    split_ifs with hrA
    · have hle1 : #((Q_non_coll_dist P r).filter (fun q => quadMotion true q = gp ∧ quadMotion false q = gm)) ≤
          orderedDistMult P r :=
        (card_filter_quadMotion_proper_improper_le_orderedDistMult_agreementSet P r gp gm).trans
          (orderedDistMult_agreementSet_le_orderedDistMult P gp gm r)
      have hleR : (#((Q_non_coll_dist P r).filter (fun q => quadMotion true q = gp ∧ quadMotion false q = gm)) : ℝ) ≤
          (orderedDistMult P r : ℝ) := by exact_mod_cast hle1
      by_cases hm : orderedDistMult P r = 0
      · simp [hm]
      · have hpos : (0 : ℝ) < orderedDistMult P r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
        exact (div_le_one hpos).mpr hleR
    · have h0 : orderedDistMult A r = 0 := by
        unfold orderedDistMult orderedPairsAtDist
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro pq hpq hr_eq
        exact hrA (Finset.mem_image.mpr ⟨pq, hpq, hr_eq⟩)
      have hle0 := card_filter_quadMotion_proper_improper_le_orderedDistMult_agreementSet P r gp gm
      rw [h0, Nat.le_zero] at hle0
      simp [hle0]
  calc
    ∑ r ∈ highMultDistSet P,
        (#((Q_non_coll_dist P r).filter (fun q => quadMotion true q = gp ∧ quadMotion false q = gm)) : ℝ) /
          (orderedDistMult P r : ℝ)
      ≤ ∑ r ∈ highMultDistSet P, (if r ∈ distanceSet A then (1 : ℝ) else 0) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ r ∈ distanceSet A, (1 : ℝ) := by
        rw [← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun r hr => (Finset.mem_filter.mp hr).2) (fun _ _ _ => zero_le_one)
    _ = (distinctDistances A : ℝ) := by
        unfold distinctDistances
        simp

/-- For any non-translation proper motion `gp` (`gp.proper = true`, `gp.c ≠ 1`) and improper motion
`gm` (`gm.proper = false`),
`#P * (#P - 1) * motionWeightHighProperImproper P gp gm ≤ 4 * distinctDistances P * distinctDistances (overlapSet P gp) * #(agreementSet P gp gm)`. -/
theorem mul_motionWeightHighProperImproper_le_four_mul_distinctDistances_left
    (P : Finset ℝ²) {gp gm : RigidMotion}
    (hprop : gp.proper = true) (hc : gp.c ≠ 1) (himp : gm.proper = false) :
    (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHighProperImproper P gp gm ≤
      4 * (distinctDistances P : ℝ) *
        (distinctDistances (overlapSet P gp) : ℝ) * (#(agreementSet P gp gm) : ℝ) := by
  have h1 := mul_motionWeightHighProperImproper_le P gp gm
  have h2 : ((#(agreementSet P gp gm) - 1 : ℕ) : ℝ) ≤
      2 * (distinctDistances (overlapSet P gp) : ℝ) := by
    exact_mod_cast card_agreementSet_sub_one_le_two_mul_distinctDistances_left P hprop hc himp
  calc
    (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHighProperImproper P gp gm
      ≤ 2 * (distinctDistances P : ℝ) *
          (#(agreementSet P gp gm) : ℝ) * ((#(agreementSet P gp gm) - 1 : ℕ) : ℝ) := h1
    _ ≤ 2 * (distinctDistances P : ℝ) *
          (#(agreementSet P gp gm) : ℝ) * (2 * (distinctDistances (overlapSet P gp) : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 4 * (distinctDistances P : ℝ) *
          (distinctDistances (overlapSet P gp) : ℝ) * (#(agreementSet P gp gm) : ℝ) := by ring

/-- Right-handed version: for any non-translation proper motion `gp` (`gp.proper = true`, `gp.c ≠ 1`)
and improper motion `gm` (`gm.proper = false`),
`#P * (#P - 1) * motionWeightHighProperImproper P gp gm ≤ 4 * distinctDistances P * distinctDistances (overlapSet P gm) * #(agreementSet P gp gm)`. -/
theorem mul_motionWeightHighProperImproper_le_four_mul_distinctDistances_right
    (P : Finset ℝ²) {gp gm : RigidMotion}
    (hprop : gp.proper = true) (hc : gp.c ≠ 1) (himp : gm.proper = false) :
    (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHighProperImproper P gp gm ≤
      4 * (distinctDistances P : ℝ) *
        (distinctDistances (overlapSet P gm) : ℝ) * (#(agreementSet P gp gm) : ℝ) := by
  have h1 := mul_motionWeightHighProperImproper_le P gp gm
  have h2 : ((#(agreementSet P gp gm) - 1 : ℕ) : ℝ) ≤
      2 * (distinctDistances (overlapSet P gm) : ℝ) := by
    exact_mod_cast card_agreementSet_sub_one_le_two_mul_distinctDistances_right P hprop hc himp
  calc
    (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHighProperImproper P gp gm
      ≤ 2 * (distinctDistances P : ℝ) *
          (#(agreementSet P gp gm) : ℝ) * ((#(agreementSet P gp gm) - 1 : ℕ) : ℝ) := h1
    _ ≤ 2 * (distinctDistances P : ℝ) *
          (#(agreementSet P gp gm) : ℝ) * (2 * (distinctDistances (overlapSet P gm) : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 4 * (distinctDistances P : ℝ) *
          (distinctDistances (overlapSet P gm) : ℝ) * (#(agreementSet P gp gm) : ℝ) := by ring

/-- Displacement-Distance Agreement Weight Bound: for any non-translation proper motion `gp`
(`gp.proper = true`, `gp.c ≠ 1`) and improper motion `gm` (`gm.proper = false`),
`#P * (#P - 1) * motionWeightHighProperImproper P gp gm ≤ 16 * distinctDistances P * distinctDistances (overlapSet P gp) * min #(dispDistSet P gp) #(dispDistSet P gm)`. -/
theorem mul_motionWeightHighProperImproper_le_sixteen_mul_dispDistSet_mul_distinctDistances
    (P : Finset ℝ²) {gp gm : RigidMotion}
    (hprop : gp.proper = true) (hc : gp.c ≠ 1) (himp : gm.proper = false) :
    (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHighProperImproper P gp gm ≤
      16 * (distinctDistances P : ℝ) *
        (distinctDistances (overlapSet P gp) : ℝ) *
          ((min #(dispDistSet P gp) #(dispDistSet P gm) : ℕ) : ℝ) := by
  have h1 := mul_motionWeightHighProperImproper_le_four_mul_distinctDistances_left P hprop hc himp
  have h2 : (#(agreementSet P gp gm) : ℝ) ≤
      4 * ((min #(dispDistSet P gp) #(dispDistSet P gm) : ℕ) : ℝ) := by
    exact_mod_cast card_agreementSet_le_four_mul_dispDistSet P hprop hc himp
  calc
    (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHighProperImproper P gp gm
      ≤ 4 * (distinctDistances P : ℝ) *
          (distinctDistances (overlapSet P gp) : ℝ) * (#(agreementSet P gp gm) : ℝ) := h1
    _ ≤ 4 * (distinctDistances P : ℝ) *
          (distinctDistances (overlapSet P gp) : ℝ) *
            (4 * ((min #(dispDistSet P gp) #(dispDistSet P gm) : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 16 * (distinctDistances P : ℝ) *
          (distinctDistances (overlapSet P gp) : ℝ) *
            ((min #(dispDistSet P gp) #(dispDistSet P gm) : ℕ) : ℝ) := by ring

/-- For any non-translation proper motion `gp` (`gp.proper = true`, `gp.c ≠ 1`) and improper motion
`gm` (`gm.proper = false`),
`#(agreementSet P gp gm) ≤ 2 * #(dispDistSet P gp ∩ dispDistSet P gm)`. -/
theorem card_agreementSet_le_two_mul_card_inter_dispDistSet
    (P : Finset ℝ²) {gp gm : RigidMotion}
    (hprop : gp.proper = true) (hc : gp.c ≠ 1) (himp : gm.proper = false) :
    #(agreementSet P gp gm) ≤ 2 * #(dispDistSet P gp ∩ dispDistSet P gm) :=
  card_agreement_le_two_mul_card_inter P hprop hc himp

/-- Shared-Displacement Agreement Weight Bound (left version): for any non-translation proper motion
`gp` (`gp.proper = true`, `gp.c ≠ 1`) and improper motion `gm` (`gm.proper = false`),
`#P * (#P - 1) * motionWeightHighProperImproper P gp gm ≤ 8 * distinctDistances P * distinctDistances (overlapSet P gp) * #(dispDistSet P gp ∩ dispDistSet P gm)`. -/
theorem mul_motionWeightHighProperImproper_le_eight_mul_inter_dispDistSet_left
    (P : Finset ℝ²) {gp gm : RigidMotion}
    (hprop : gp.proper = true) (hc : gp.c ≠ 1) (himp : gm.proper = false) :
    (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHighProperImproper P gp gm ≤
      8 * (distinctDistances P : ℝ) *
        (distinctDistances (overlapSet P gp) : ℝ) *
          (#(dispDistSet P gp ∩ dispDistSet P gm) : ℝ) := by
  have h1 := mul_motionWeightHighProperImproper_le_four_mul_distinctDistances_left P hprop hc himp
  have h2 : (#(agreementSet P gp gm) : ℝ) ≤
      2 * (#(dispDistSet P gp ∩ dispDistSet P gm) : ℝ) := by
    exact_mod_cast card_agreementSet_le_two_mul_card_inter_dispDistSet P hprop hc himp
  calc
    (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHighProperImproper P gp gm
      ≤ 4 * (distinctDistances P : ℝ) *
          (distinctDistances (overlapSet P gp) : ℝ) * (#(agreementSet P gp gm) : ℝ) := h1
    _ ≤ 4 * (distinctDistances P : ℝ) *
          (distinctDistances (overlapSet P gp) : ℝ) *
            (2 * (#(dispDistSet P gp ∩ dispDistSet P gm) : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 8 * (distinctDistances P : ℝ) *
          (distinctDistances (overlapSet P gp) : ℝ) *
            (#(dispDistSet P gp ∩ dispDistSet P gm) : ℝ) := by ring

/-- Shared-Displacement Agreement Weight Bound (right version): for any non-translation proper motion
`gp` (`gp.proper = true`, `gp.c ≠ 1`) and improper motion `gm` (`gm.proper = false`),
`#P * (#P - 1) * motionWeightHighProperImproper P gp gm ≤ 8 * distinctDistances P * distinctDistances (overlapSet P gm) * #(dispDistSet P gp ∩ dispDistSet P gm)`. -/
theorem mul_motionWeightHighProperImproper_le_eight_mul_inter_dispDistSet_right
    (P : Finset ℝ²) {gp gm : RigidMotion}
    (hprop : gp.proper = true) (hc : gp.c ≠ 1) (himp : gm.proper = false) :
    (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHighProperImproper P gp gm ≤
      8 * (distinctDistances P : ℝ) *
        (distinctDistances (overlapSet P gm) : ℝ) *
          (#(dispDistSet P gp ∩ dispDistSet P gm) : ℝ) := by
  have h1 := mul_motionWeightHighProperImproper_le_four_mul_distinctDistances_right P hprop hc himp
  have h2 : (#(agreementSet P gp gm) : ℝ) ≤
      2 * (#(dispDistSet P gp ∩ dispDistSet P gm) : ℝ) := by
    exact_mod_cast card_agreementSet_le_two_mul_card_inter_dispDistSet P hprop hc himp
  calc
    (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) * motionWeightHighProperImproper P gp gm
      ≤ 4 * (distinctDistances P : ℝ) *
          (distinctDistances (overlapSet P gm) : ℝ) * (#(agreementSet P gp gm) : ℝ) := h1
    _ ≤ 4 * (distinctDistances P : ℝ) *
          (distinctDistances (overlapSet P gm) : ℝ) *
            (2 * (#(dispDistSet P gp ∩ dispDistSet P gm) : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 8 * (distinctDistances P : ℝ) *
          (distinctDistances (overlapSet P gm) : ℝ) *
            (#(dispDistSet P gp ∩ dispDistSet P gm) : ℝ) := by ring

/-- Summing `motionWeightHighProperImproper P gp gm` over all active proper and improper motions
recovers `∑ r ∈ highMultDistSet P, #(Q_non_coll_dist P r) / orderedDistMult P r`. -/
theorem sum_sum_motionWeightHighProperImproper_eq_sum_highMult
    (P : Finset ℝ²) :
    ∑ gp ∈ activeMotions P true, ∑ gm ∈ activeMotions P false,
      motionWeightHighProperImproper P gp gm =
    ∑ r ∈ highMultDistSet P, (#(Q_non_coll_dist P r) : ℝ) / (orderedDistMult P r : ℝ) := by
  simp_rw [sum_motionWeightHighProperImproper_eq_left]
  exact (sum_highMult_Q_non_coll_eq_sum_motionWeightHigh P true).symm

/-- Proper-Improper Good/Bad Residual Decomposition Theorem: for any predicate `P_prop` on proper
motions and any predicate `P_imp` on improper motions,
`∑ r ∈ highMultDistSet P, #(Q_non_coll_dist P r) / orderedDistMult P r` is at most the sum of
`motionWeightHigh P true gp` over `P_prop`-good proper motions plus the sum of
`motionWeightHigh P false gm` over `P_imp`-good improper motions plus the joint weight over pairs
`(gp, gm)` where BOTH `¬ P_prop gp` and `¬ P_imp gm` hold simultaneously. -/
theorem sum_highMult_le_good_proper_add_good_improper_add_bad_bad
    (P : Finset ℝ²) (P_prop P_imp : RigidMotion → Prop)
    [DecidablePred P_prop] [DecidablePred P_imp] :
    ∑ r ∈ highMultDistSet P, (#(Q_non_coll_dist P r) : ℝ) / (orderedDistMult P r : ℝ) ≤
      (∑ gp ∈ (activeMotions P true).filter P_prop, motionWeightHigh P true gp) +
        (∑ gm ∈ (activeMotions P false).filter P_imp, motionWeightHigh P false gm) +
        ∑ gp ∈ (activeMotions P true).filter (fun gp => ¬ P_prop gp),
          ∑ gm ∈ (activeMotions P false).filter (fun gm => ¬ P_imp gm),
            motionWeightHighProperImproper P gp gm := by
  rw [← sum_sum_motionWeightHighProperImproper_eq_sum_highMult P]
  have hsplit_p := (Finset.sum_filter_add_sum_filter_not (activeMotions P true) P_prop
    (fun gp => ∑ gm ∈ activeMotions P false, motionWeightHighProperImproper P gp gm)).symm
  have hgood_p : ∑ gp ∈ (activeMotions P true).filter P_prop,
      ∑ gm ∈ activeMotions P false, motionWeightHighProperImproper P gp gm =
      ∑ gp ∈ (activeMotions P true).filter P_prop, motionWeightHigh P true gp := by
    refine Finset.sum_congr rfl fun gp _ => ?_
    exact sum_motionWeightHighProperImproper_eq_left P gp
  have hbad_p : ∑ gp ∈ (activeMotions P true).filter (fun gp => ¬ P_prop gp),
      ∑ gm ∈ activeMotions P false, motionWeightHighProperImproper P gp gm =
      (∑ gp ∈ (activeMotions P true).filter (fun gp => ¬ P_prop gp),
        ∑ gm ∈ (activeMotions P false).filter P_imp, motionWeightHighProperImproper P gp gm) +
      ∑ gp ∈ (activeMotions P true).filter (fun gp => ¬ P_prop gp),
        ∑ gm ∈ (activeMotions P false).filter (fun gm => ¬ P_imp gm),
          motionWeightHighProperImproper P gp gm := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun gp _ => ?_
    exact (Finset.sum_filter_add_sum_filter_not (activeMotions P false) P_imp
      (fun gm => motionWeightHighProperImproper P gp gm)).symm
  have hgood_m : ∑ gp ∈ (activeMotions P true).filter (fun gp => ¬ P_prop gp),
      ∑ gm ∈ (activeMotions P false).filter P_imp, motionWeightHighProperImproper P gp gm ≤
      ∑ gm ∈ (activeMotions P false).filter P_imp, motionWeightHigh P false gm := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun gm _ => ?_
    rw [← sum_motionWeightHighProperImproper_eq_right P gm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun gp _ _ => motionWeightHighProperImproper_nonneg P gp gm)
  linarith

/-- Joint Collision Elimination Theorem: if all active motions of `P` satisfy
`((#(overlapSet P g) - 1 : ℕ) : ℝ) ≤ K` (`0 ≤ K`, `2 ≤ #P`), then
`∑ r ∈ highMultDistSet P, #(Q_non_coll_dist P r) / orderedDistMult P r` is at most
`12 * K * #P * distinctDistances P` plus the joint weight over pairs `(gp, gm)` where BOTH `gp` and
`gm` lie in the linear-displacement regime `#(overlapSet P g) ≤ 2 * #(dispDistSet P g)`. -/
theorem sum_highMult_le_twelve_mul_add_linear_proper_improper
    (P : Finset ℝ²) {K : ℝ} (hK : 0 ≤ K) (hP : 2 ≤ #P)
    (hov_p : ∀ gp ∈ activeMotions P true, ((#(overlapSet P gp) - 1 : ℕ) : ℝ) ≤ K)
    (hov_m : ∀ gm ∈ activeMotions P false, ((#(overlapSet P gm) - 1 : ℕ) : ℝ) ≤ K) :
    ∑ r ∈ highMultDistSet P, (#(Q_non_coll_dist P r) : ℝ) / (orderedDistMult P r : ℝ) ≤
      12 * K * (#P : ℝ) * (distinctDistances P : ℝ) +
        ∑ gp ∈ (activeMotions P true).filter (fun g => #(overlapSet P g) ≤ 2 * #(dispDistSet P g)),
          ∑ gm ∈ (activeMotions P false).filter (fun g => #(overlapSet P g) ≤ 2 * #(dispDistSet P g)),
            motionWeightHighProperImproper P gp gm := by
  let P_coll : RigidMotion → Prop := fun g => 2 * #(dispDistSet P g) ≤ #(overlapSet P g)
  let P_lin : RigidMotion → Prop := fun g => #(overlapSet P g) ≤ 2 * #(dispDistSet P g)
  have h1 := sum_highMult_le_good_proper_add_good_improper_add_bad_bad P P_coll P_coll
  have hp_coll := sum_motionWeightHigh_on_coll_of_overlapSet_sub_one_le P
    ((activeMotions P true).filter P_coll) true
    (fun g hg => activeMotions_proper P true g (Finset.mem_filter.mp hg).1)
    hK hP
    (fun g hg => (Finset.mem_filter.mp hg).2)
    (fun g hg => hov_p g (Finset.mem_filter.mp hg).1)
  have hm_coll := sum_motionWeightHigh_on_coll_of_overlapSet_sub_one_le P
    ((activeMotions P false).filter P_coll) false
    (fun g hg => activeMotions_proper P false g (Finset.mem_filter.mp hg).1)
    hK hP
    (fun g hg => (Finset.mem_filter.mp hg).2)
    (fun g hg => hov_m g (Finset.mem_filter.mp hg).1)
  have hsub_p : (activeMotions P true).filter (fun g => ¬ P_coll g) ⊆
      (activeMotions P true).filter P_lin := by
    intro g hg
    simp only [P_coll, P_lin, Finset.mem_filter] at hg ⊢
    exact ⟨hg.1, by omega⟩
  have hsub_m : (activeMotions P false).filter (fun g => ¬ P_coll g) ⊆
      (activeMotions P false).filter P_lin := by
    intro g hg
    simp only [P_coll, P_lin, Finset.mem_filter] at hg ⊢
    exact ⟨hg.1, by omega⟩
  have hbad_le :
      ∑ gp ∈ (activeMotions P true).filter (fun g => ¬ P_coll g),
        ∑ gm ∈ (activeMotions P false).filter (fun g => ¬ P_coll g),
          motionWeightHighProperImproper P gp gm ≤
      ∑ gp ∈ (activeMotions P true).filter P_lin,
        ∑ gm ∈ (activeMotions P false).filter P_lin,
          motionWeightHighProperImproper P gp gm := by
    calc
      ∑ gp ∈ (activeMotions P true).filter (fun g => ¬ P_coll g),
          ∑ gm ∈ (activeMotions P false).filter (fun g => ¬ P_coll g),
            motionWeightHighProperImproper P gp gm
        ≤ ∑ gp ∈ (activeMotions P true).filter (fun g => ¬ P_coll g),
            ∑ gm ∈ (activeMotions P false).filter P_lin,
              motionWeightHighProperImproper P gp gm := by
          refine Finset.sum_le_sum fun gp _ => ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub_m
            (fun gm _ _ => motionWeightHighProperImproper_nonneg P gp gm)
      _ ≤ ∑ gp ∈ (activeMotions P true).filter P_lin,
            ∑ gm ∈ (activeMotions P false).filter P_lin,
              motionWeightHighProperImproper P gp gm :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_p
            (fun gp _ _ => Finset.sum_nonneg fun gm _ =>
              motionWeightHighProperImproper_nonneg P gp gm)
  dsimp only [P_lin] at hbad_le
  linarith

/-- Master Off-Diagonal Joint Collision-Eliminated Bound: if all active motions of `P` satisfy
`((#(overlapSet P g) - 1 : ℕ) : ℝ) ≤ K` (`0 ≤ K`, `2 ≤ #P`), then
`#P * (#P - 1) ≤ (10 + 24 * K) * #P * distinctDistances P + 2 * ∑ gp ∈ G_lin^+, ∑ gm ∈ G_lin^-, motionWeightHighProperImproper P gp gm`. -/
theorem card_offDiag_le_ten_mul_add_twenty_four_mul_add_two_mul_linear_proper_improper
    (P : Finset ℝ²) {K : ℝ} (hK : 0 ≤ K) (hP : 2 ≤ #P)
    (hov_p : ∀ gp ∈ activeMotions P true, ((#(overlapSet P gp) - 1 : ℕ) : ℝ) ≤ K)
    (hov_m : ∀ gm ∈ activeMotions P false, ((#(overlapSet P gm) - 1 : ℕ) : ℝ) ≤ K) :
    (#P : ℝ) * ((#P - 1 : ℕ) : ℝ) ≤
      (10 + 24 * K) * (#P : ℝ) * (distinctDistances P : ℝ) +
        2 * ∑ gp ∈ (activeMotions P true).filter (fun g => #(overlapSet P g) ≤ 2 * #(dispDistSet P g)),
          ∑ gm ∈ (activeMotions P false).filter (fun g => #(overlapSet P g) ≤ 2 * #(dispDistSet P g)),
            motionWeightHighProperImproper P gp gm := by
  have h1 := card_offDiag_le_ten_mul_distinctDistances_add_two_mul_sum_highMult P
  have h2 := sum_highMult_le_twelve_mul_add_linear_proper_improper P hK hP hov_p hov_m
  linarith

end Erdos89
