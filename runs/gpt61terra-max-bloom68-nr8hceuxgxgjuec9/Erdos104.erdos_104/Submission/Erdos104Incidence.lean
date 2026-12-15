import Submission.Erdos104Sampling

/-!
# An endpoint incidence reformulation of Erdős problem 104

The conjecture is equivalent to the uniform estimate `I(P,C) ≤ 2|C| + o(|P|²)`
for arbitrary finite families of distinct unit circles.  This file proves the
finite weighted pair-counting estimate and the equivalence; it does not prove
the missing endpoint incidence estimate.
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos104Research

open Classical in
noncomputable def circleDegree (P : Finset ℝ²) (s : Sphere ℝ²) : ℕ :=
  (P.filter (fun p => p ∈ s)).card

noncomputable def circleIncidence (P : Finset ℝ²) (C : Finset (Sphere ℝ²)) : ℕ :=
  ∑ s ∈ C, circleDegree P s

noncomputable def circleExcess (P : Finset ℝ²) (C : Finset (Sphere ℝ²)) : ℕ :=
  ∑ s ∈ C, (circleDegree P s - 2)

open Classical in
lemma pair_degree_at_most_two (C : Finset (Sphere ℝ²))
    (hC : ∀ s ∈ C, s.radius = 1) (p q : ℝ²) (hpq : p ≠ q) :
    (C.bipartiteBelow pairIncidence (p,q)).card ≤ 2 := by
  classical
  have hsub : ((C.bipartiteBelow pairIncidence (p,q) : Finset (Sphere ℝ²)) : Set (Sphere ℝ²))
      ⊆ pairCircles p q := by
    intro s hs
    have hx : s ∈ C ∧ pairIncidence s (p,q) := by
      simpa only [Finset.mem_coe, Finset.mem_bipartiteBelow] using hs
    exact mem_pairCircles (hC s hx.1) hx.2.1 hx.2.2
  have hc := (Set.ncard_le_ncard hsub (pairCircles_small p q hpq).1).trans
    (pairCircles_small p q hpq).2
  rw [Set.ncard_coe_finset] at hc
  exact hc

/-- Total ordered pairs of points sharing a unit circle, with multiplicity, are bounded by
    twice the number of ordered pairs of distinct points. -/
lemma sum_pair_degrees_le (P : Finset ℝ²) (C : Finset (Sphere ℝ²))
    (hC : ∀ s ∈ C, s.radius = 1) :
    (∑ s ∈ C, circleDegree P s * (circleDegree P s - 1)) ≤
      2 * (P.card * P.card - P.card) := by
  classical
  have hid : ∀ s ∈ C, (P.offDiag.bipartiteAbove pairIncidence s).card =
      circleDegree P s * (circleDegree P s - 1) := by
    intro s hs
    rw [incidence_above_eq_offDiag, Finset.offDiag_card]
    simp only [circleDegree, Nat.mul_sub_one]
  calc
    (∑ s ∈ C, circleDegree P s * (circleDegree P s - 1)) =
        ∑ s ∈ C, (P.offDiag.bipartiteAbove pairIncidence s).card := by
      apply Finset.sum_congr rfl
      intro s hs
      exact (hid s hs).symm
    _ = ∑ pq ∈ P.offDiag, (C.bipartiteBelow pairIncidence pq).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow pairIncidence
    _ ≤ ∑ _pq ∈ P.offDiag, 2 := by
      apply Finset.sum_le_sum
      rintro ⟨p,q⟩ hpq
      exact pair_degree_at_most_two C hC p q (Finset.mem_offDiag.mp hpq).2.2
    _ = 2 * (P.card * P.card - P.card) := by simp [Finset.offDiag_card, mul_comm]

/-- Incidences are at most two per circle plus the excess above two. -/
lemma incidence_le_two_add_excess (P : Finset ℝ²) (C : Finset (Sphere ℝ²)) :
    circleIncidence P C ≤ 2 * C.card + circleExcess P C := by
  classical
  unfold circleIncidence circleExcess
  calc
    (∑ s ∈ C, circleDegree P s) ≤ ∑ s ∈ C, (2 + (circleDegree P s - 2)) := by
      apply Finset.sum_le_sum
      intro s hs
      omega
    _ = 2 * C.card + ∑ s ∈ C, (circleDegree P s - 2) := by simp [Finset.sum_add_distrib, mul_comm]

/-- The excess-incidence bound, uniformly in the family `C` and cutoff `K`. -/
lemma excess_pair_cutoff (P : Finset ℝ²) (C : Finset (Sphere ℝ²)) (K : ℕ)
    (hC : ∀ s ∈ C, s.radius = 1) :
    K * circleExcess P C ≤ K * K * Erdos104.unitCircleCount P +
      2 * (P.card * P.card - P.card) := by
  classical
  let A := C.filter (fun s => 3 ≤ circleDegree P s)
  have hA : A ⊆ richFinset P := by
    intro s hs
    have hs' := Finset.mem_filter.mp hs
    apply (mem_richFinset_filter_iff P s).mpr
    exact ⟨hC s hs'.1, hs'.2⟩
  have hcard : A.card ≤ Erdos104.unitCircleCount P := by
    exact (Finset.card_le_card hA).trans_eq (card_richFinset P)
  have hlocal : ∀ s ∈ C,
      K * (circleDegree P s - 2) ≤
        (if 3 ≤ circleDegree P s then K*K else 0) +
          circleDegree P s * (circleDegree P s - 1) := by
    intro s hs
    let d := circleDegree P s
    change K * (d - 2) ≤ (if 3 ≤ d then K*K else 0) + d * (d-1)
    by_cases hd : 3 ≤ d
    · simp only [hd, if_true]
      by_cases hsmall : d ≤ K + 2
      · have hsub : d - 2 ≤ K := by omega
        have hm := Nat.mul_le_mul_left K hsub
        omega
      · have hk : K ≤ d := by omega
        have hdsub : d - 2 ≤ d - 1 := by omega
        have hm := Nat.mul_le_mul hk hdsub
        omega
    · simp only [hd, if_false, zero_add]
      have : d - 2 = 0 := by omega
      simp [this]
  have hsum : K * circleExcess P C ≤
      (∑ s ∈ C, (if 3 ≤ circleDegree P s then K*K else 0)) +
        ∑ s ∈ C, circleDegree P s * (circleDegree P s - 1) := by
    unfold circleExcess
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hlocal
  have hfirst : (∑ s ∈ C, (if 3 ≤ circleDegree P s then K*K else 0)) =
      K*K*A.card := by
    simp [A, Finset.sum_ite, mul_comm]
  rw [hfirst] at hsum
  calc
    K * circleExcess P C ≤ K*K*A.card +
        ∑ s ∈ C, circleDegree P s * (circleDegree P s - 1) := hsum
    _ ≤ K*K*Erdos104.unitCircleCount P + 2*(P.card*P.card-P.card) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hcard) (sum_pair_degrees_le P C hC)

lemma excess_pair_cutoff_real (P : Finset ℝ²) (C : Finset (Sphere ℝ²)) (K : ℕ)
    (hC : ∀ s ∈ C, s.radius = 1) :
    (K : ℝ) * (circleExcess P C : ℝ) ≤
      (K : ℝ)^2 * (Erdos104.unitCircleCount P : ℝ) + 2 * (P.card : ℝ)^2 := by
  have hn := (excess_pair_cutoff P C K hC).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)) _)
  have hr := (Nat.cast_le (α := ℝ)).2 hn
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, pow_two] using hr

/-- Every rich circle contributes at least three incidences. -/
lemma incidence_rich_lower (P : Finset ℝ²) :
    3 * Erdos104.unitCircleCount P ≤ circleIncidence P (richFinset P) := by
  classical
  rw [← card_richFinset P]
  unfold circleIncidence
  calc
    3 * (richFinset P).card = ∑ _s ∈ richFinset P, 3 := by simp [mul_comm]
    _ ≤ ∑ s ∈ richFinset P, circleDegree P s := by
      apply Finset.sum_le_sum
      intro s hs
      exact (mem_richFinset_filter_iff P s).mp hs |>.2

/-- The conjecture is *equivalent* to the uniform endpoint incidence estimate
    `I(P,C) ≤ 2|C| + o(|P|²)` for arbitrary finite unit-circle families. -/
theorem incidence_uniform_iff_littleO :
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ P : Finset ℝ², P.card = n →
      ∀ C : Finset (Sphere ℝ²), (∀ s ∈ C, s.radius = 1) →
        (circleIncidence P C : ℝ) ≤ 2 * (C.card : ℝ) + ε * (n : ℝ)^2) ↔
    ((fun n : ℕ => (Erdos104.maxUnitCircleCount n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ => (n : ℝ)^2)) := by
  constructor
  · intro h
    apply uniform_iff_littleO.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, ?_⟩
    intro n hn P hc
    have hC : ∀ s ∈ richFinset P, s.radius = 1 := by
      intro s hs
      exact ((mem_richFinset P s).mp hs).1
    have hi := hN n hn P hc (richFinset P) hC
    have hl : (3 : ℝ) * (Erdos104.unitCircleCount P : ℝ) ≤
        (circleIncidence P (richFinset P) : ℝ) := by
      exact_mod_cast incidence_rich_lower P
    rw [card_richFinset] at hi
    linarith
  · intro ht ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (4 / ε)
    have hKr : (0 : ℝ) < (K : ℝ) := lt_trans (by positivity) hK
    let δ : ℝ := ε / (2 * (K : ℝ))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨N, hN⟩ := (uniform_iff_littleO.mp ht) δ hδ
    refine ⟨N, ?_⟩
    intro n hn P hc C hC
    have hm : (Erdos104.unitCircleCount P : ℝ) ≤ δ * (n : ℝ)^2 := hN n hn P hc
    have he := excess_pair_cutoff_real P C K hC
    rw [hc] at he
    have hi : (circleIncidence P C : ℝ) ≤
        2 * (C.card : ℝ) + (circleExcess P C : ℝ) := by
      exact_mod_cast incidence_le_two_add_excess P C
    have hcoef1 : (K : ℝ)^2 * δ = ε * (K : ℝ) / 2 := by
      dsimp [δ]
      field_simp
    have hcoef2 : 2 ≤ ε * (K : ℝ) / 2 := by
      have hx : 4 < ε * (K : ℝ) := by
        simpa only [mul_comm] using (div_lt_iff₀ hε).mp hK
      linarith
    have hscaled := mul_le_mul_of_nonneg_left hm (sq_nonneg (K : ℝ))
    have hcoefn := mul_le_mul_of_nonneg_right hcoef2 (sq_nonneg (n : ℝ))
    have hgoal : (K : ℝ) * (circleExcess P C : ℝ) ≤
        (K : ℝ) * (ε * (n : ℝ)^2) := by
      nlinarith [he, hscaled, hcoefn, hcoef1]
    have hex : (circleExcess P C : ℝ) ≤ ε * (n : ℝ)^2 :=
      le_of_mul_le_mul_left hgoal hKr
    linarith

end Erdos104Research
