import Submission.Multiplicity

/-!
# Reduction to exactly three incident points

Finite subsampling reduces every fixed bounded multiplicity to exactly three.
Consequently the original uniform little-o assertion is equivalent to the same
little-o assertion for circles containing exactly three configuration points.
This proves an equivalence only, not either little-o assertion. This module does
not import `Submission.Spec` or assume its targets.
-/

open Filter
open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos104Structure

/-- At cutoff three, the qualifying condition means exactly three points. -/
lemma mem_boundedCircles_three {P : Finset ℝ²} {s : Sphere ℝ²} :
    s ∈ boundedCircles P 3 ↔ s.radius = 1 ∧ (pointsOn P s).card = 3 := by
  rw [mem_boundedCircles, mem_circleFinset]
  change (s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard) ∧
    (pointsOn P s).card ≤ 3 ↔ _
  rw [← card_pointsOn]
  constructor
  · rintro ⟨⟨hu, hlo⟩, hhi⟩
    exact ⟨hu, Nat.le_antisymm hhi hlo⟩
  · rintro ⟨hu, hc⟩
    exact ⟨⟨hu, hc.ge⟩, hc.le⟩

open Classical in
/-- Fix three witnesses on a qualifying circle and vary all points off it.
This gives at least `2^(|P|-k)` subsets on which this circle has exactly three
incident points, where `k` is its original multiplicity. -/
lemma exactThree_subsets_card_lower (P : Finset ℝ²) (s : Sphere ℝ²)
    (hs : s ∈ circleFinset P) :
    2 ^ (P.card - (pointsOn P s).card) ≤
      (P.powerset.filter (fun Q => s ∈ boundedCircles Q 3)).card := by
  classical
  have hs' := mem_circleFinset.mp hs
  have hthree : 3 ≤ (pointsOn P s).card := by
    simpa only [card_pointsOn] using hs'.2
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hthree
  have hTP : T ⊆ P := hT.trans (Finset.filter_subset _ _)
  have hd (U : Finset ℝ²) (hU : U ∈ (P \ pointsOn P s).powerset) :
      Disjoint T U := by
    apply Finset.disjoint_left.mpr
    intro p hp hpU
    exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hU hpU)).2 (hT hp)
  have hmap : Set.MapsTo (fun U : Finset ℝ² => T ∪ U)
      ((P \ pointsOn P s).powerset : Set (Finset ℝ²))
      (P.powerset.filter (fun Q => s ∈ boundedCircles Q 3)) := by
    intro U hU
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.union_subset hTP
      ((Finset.mem_powerset.mp hU).trans Finset.sdiff_subset)), ?_⟩
    apply mem_boundedCircles_three.mpr
    refine ⟨hs'.1, ?_⟩
    have heq : pointsOn (T ∪ U) s = T := by
      ext p
      simp only [pointsOn, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hpT | hpU, hps⟩
        · exact hpT
        · have hp := Finset.mem_sdiff.mp (Finset.mem_powerset.mp hU hpU)
          exact False.elim (hp.2 (Finset.mem_filter.mpr ⟨hp.1, hps⟩))
      · intro hp
        exact ⟨Or.inl hp, (Finset.mem_filter.mp (hT hp)).2⟩
    rw [heq, hTc]
  have hinj : Set.InjOn (fun U : Finset ℝ² => T ∪ U)
      ((P \ pointsOn P s).powerset : Set (Finset ℝ²)) := by
    intro U hU V hV h
    calc
      U = (T ∪ U) \ T := (Finset.union_sdiff_cancel_left (hd U hU)).symm
      _ = (T ∪ V) \ T := congrArg (fun W => W \ T) h
      _ = V := Finset.union_sdiff_cancel_left (hd V hV)
  have h := Finset.card_le_card_of_injOn _ hmap hinj
  rw [Finset.card_powerset, Finset.card_sdiff_of_subset
    (show pointsOn P s ⊆ P from Finset.filter_subset _ _)] at h
  exact h

/-- Finite subsampling: bounded-multiplicity circles in `P` are bounded by
`2^K` times the exactly-three count in a single subset of `P`. -/
theorem boundedCard_le_pow_mul_exactThree_subsample (P : Finset ℝ²) (K : ℕ)
    (hK : K ≤ P.card) :
    ∃ Q ⊆ P, (boundedCircles P K).card ≤ 2 ^ K * (boundedCircles Q 3).card := by
  classical
  obtain ⟨Q, hQ, hmax⟩ := Finset.exists_max_image P.powerset
    (fun Q => (boundedCircles Q 3).card) P.powerset_nonempty
  refine ⟨Q, Finset.mem_powerset.mp hQ, ?_⟩
  have hsum : (boundedCircles P K).card * 2 ^ (P.card - K) ≤
      2 ^ P.card * (boundedCircles Q 3).card := calc
    _ = ∑ s ∈ boundedCircles P K, 2 ^ (P.card - K) := by simp
    _ ≤ ∑ s ∈ boundedCircles P K,
        (P.powerset.filter (fun R => s ∈ boundedCircles R 3)).card := by
      apply Finset.sum_le_sum
      intro s hs
      obtain ⟨hs, hk⟩ := mem_boundedCircles.mp hs
      exact (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ))
        (Nat.sub_le_sub_left hk P.card)).trans (exactThree_subsets_card_lower P s hs)
    _ = ∑ R ∈ P.powerset,
        ((boundedCircles P K).filter (fun s => s ∈ boundedCircles R 3)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := boundedCircles P K) (t := P.powerset)
        (fun s R => s ∈ boundedCircles R 3)
    _ ≤ ∑ R ∈ P.powerset, (boundedCircles R 3).card := by
      apply Finset.sum_le_sum
      intro R _
      exact Finset.card_le_card (fun s hs => (Finset.mem_filter.mp hs).2)
    _ ≤ ∑ R ∈ P.powerset, (boundedCircles Q 3).card :=
      Finset.sum_le_sum hmax
    _ = _ := by simp
  apply Nat.le_of_mul_le_mul_right (c := 2 ^ (P.card - K)) _ (by positivity)
  calc
    _ ≤ 2 ^ P.card * (boundedCircles Q 3).card := hsum
    _ = (2 ^ K * (boundedCircles Q 3).card) * 2 ^ (P.card - K) := by
      have hpow : 2 ^ P.card = 2 ^ K * 2 ^ (P.card - K) := by
        rw [← pow_add, Nat.add_sub_of_le hK]
      rw [hpow]
      ring

/-- An eventual exactly-three estimate extends to every configuration with
an additive `N²` error, using the elementary quadratic bound for small sets. -/
lemma exactThree_bound_with_error (δ : ℝ) (hδ : 0 ≤ δ) (N : ℕ)
    (hN : ∀ Q : Finset ℝ², N ≤ Q.card →
      ((boundedCircles Q 3).card : ℝ) ≤ δ * (Q.card : ℝ) ^ 2)
    (Q : Finset ℝ²) :
    ((boundedCircles Q 3).card : ℝ) ≤ δ * (Q.card : ℝ) ^ 2 + (N : ℝ) ^ 2 := by
  by_cases hQ : N ≤ Q.card
  · exact (hN Q hQ).trans (le_add_of_nonneg_right (sq_nonneg _))
  · have hsmall : (Q.card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (by omega : Q.card ≤ N)
    calc
      _ ≤ ((circles Q).ncard : ℝ) := Nat.cast_le.mpr (boundedCard_le_count Q 3)
      _ ≤ (Q.card : ℝ) ^ 2 / 3 := count_le_sq_div_three Q
      _ ≤ (N : ℝ) ^ 2 := by
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg Q.card) hsmall 2
        nlinarith [sq_nonneg (Q.card : ℝ)]
      _ ≤ δ * (Q.card : ℝ) ^ 2 + (N : ℝ) ^ 2 :=
        le_add_of_nonneg_left (mul_nonneg hδ (sq_nonneg _))

/-- Exactly-three uniform little-o implies the same little-o estimate for every
fixed multiplicity cutoff. The subsample need not be large: the additive error
lemma handles this without changing the exponent or the desired bound. -/
theorem bounded_multiplicity_of_exactThree
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ Q : Finset ℝ²,
      N ≤ Q.card → ((boundedCircles Q 3).card : ℝ) ≤ ε * (Q.card : ℝ) ^ 2) :
    ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ P : Finset ℝ²,
      L ≤ P.card → ((boundedCircles P K).card : ℝ) ≤ ε * (P.card : ℝ) ^ 2 := by
  intro K ε hε
  let b : ℝ := 2 ^ K
  have hb : 0 < b := by dsimp [b]; positivity
  let δ : ℝ := ε / (2 * b)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N, hN⟩ := h δ hδ
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * b * (N : ℝ) ^ 2 / ε)
  refine ⟨max K (max M 1), fun P hP => ?_⟩
  have hKP : K ≤ P.card := by omega
  have hMP : (M : ℝ) ≤ (P.card : ℝ) := by
    exact_mod_cast (by omega : M ≤ P.card)
  have h1P : (1 : ℝ) ≤ (P.card : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ P.card)
  have hconst : b * (N : ℝ) ^ 2 ≤ (ε / 2) * (P.card : ℝ) ^ 2 := by
    have hM' := (div_lt_iff₀ hε).mp hM
    have hlinear := mul_le_mul_of_nonneg_right hMP hε.le
    have hsq : (P.card : ℝ) ≤ (P.card : ℝ) ^ 2 := by nlinarith
    have hquadratic := mul_le_mul_of_nonneg_right hsq hε.le
    nlinarith
  have hcoeff : b * δ = ε / 2 := by
    dsimp [δ]
    field_simp
  obtain ⟨Q, hQP, hbound⟩ := boundedCard_le_pow_mul_exactThree_subsample P K hKP
  have hboundR : ((boundedCircles P K).card : ℝ) ≤
      b * ((boundedCircles Q 3).card : ℝ) := by
    dsimp only [b]
    exact_mod_cast hbound
  have hQP' : (Q.card : ℝ) ≤ (P.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hQP
  have hQ : ((boundedCircles Q 3).card : ℝ) ≤
      δ * (P.card : ℝ) ^ 2 + (N : ℝ) ^ 2 := calc
    _ ≤ δ * (Q.card : ℝ) ^ 2 + (N : ℝ) ^ 2 :=
      exactThree_bound_with_error δ hδ.le N hN Q
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg Q.card) hQP' 2) hδ.le) le_rfl
  calc
    _ ≤ b * ((boundedCircles Q 3).card : ℝ) := hboundR
    _ ≤ b * (δ * (P.card : ℝ) ^ 2 + (N : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hQ hb.le
    _ = (ε / 2) * (P.card : ℝ) ^ 2 + b * (N : ℝ) ^ 2 := by
      rw [mul_add, ← mul_assoc, hcoeff]
    _ ≤ (ε / 2) * (P.card : ℝ) ^ 2 + (ε / 2) * (P.card : ℝ) ^ 2 :=
      add_le_add le_rfl hconst
    _ = ε * (P.card : ℝ) ^ 2 := by ring

/-- The original uniform little-o estimate is equivalent to precisely the same
uniform bound restricted to circles containing exactly three points. This is
only a reduction; the exactly-three estimate is still a hypothesis. -/
theorem uniform_bound_iff_exactThree :
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset ℝ²,
      N ≤ P.card → ((circles P).ncard : ℝ) ≤ ε * (P.card : ℝ) ^ 2) ↔
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset ℝ²,
      N ≤ P.card → ((boundedCircles P 3).card : ℝ) ≤ ε * (P.card : ℝ) ^ 2 := by
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun P hP =>
      (Nat.cast_le.mpr (boundedCard_le_count P 3)).trans (hN P hP)⟩
  · intro h
    exact uniform_bound_iff_bounded_multiplicity.mpr (bounded_multiplicity_of_exactThree h)

/-- Reduction of the original maximum-count formulation to the same uniform
little-o estimate for exactly-three circles, not a proof of that estimate. -/
theorem formulation_iff_exactThree :
    ((fun n : ℕ => ((sSup (possible n) : ℕ) : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2)) ↔
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset ℝ²,
      N ≤ P.card → ((boundedCircles P 3).card : ℝ) ≤ ε * (P.card : ℝ) ^ 2 :=
  formulation_iff_uniform_bound.trans uniform_bound_iff_exactThree

end Erdos104Structure
