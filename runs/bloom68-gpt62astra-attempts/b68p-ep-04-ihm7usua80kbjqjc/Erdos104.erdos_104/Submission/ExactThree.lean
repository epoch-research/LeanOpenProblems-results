import FormalConjecturesUtil
import Submission.PairGeometry
import Submission.PairCounting

/-!
# Reducing rich unit circles to exact-three unit circles

Count incidences between light circles and subsets of the given point set on which
those circles contain exactly three points. Heavy circles are controlled separately
by the ordered-pair bound.
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos104.ExactThree

/-- The unit circles containing at least `r` points of `P`. -/
abbrev richCircles (P : Finset ℝ²) (r : ℕ) : Set (Sphere ℝ²) :=
  richObjectsIn P {s : Sphere ℝ² | s.radius = 1} (fun s p ↦ p ∈ s) r

/-- The unit circles containing exactly three points of `P`. -/
abbrev exactThreeCircles (P : Finset ℝ²) : Set (Sphere ℝ²) :=
  {s | s.radius = 1 ∧ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard = 3}

noncomputable def exactThreeCount (P : Finset ℝ²) : ℕ := (exactThreeCircles P).ncard

private theorem rich_finite (P : Finset ℝ²) {r : ℕ} (hr : 2 ≤ r) :
    (richCircles P r).Finite :=
  richObjectsIn_finite P _ _ hr @unitSpheresThroughPair_finite

private theorem exact_subset_rich (P : Finset ℝ²) : exactThreeCircles P ⊆ richCircles P 3 :=
  fun _ hs ↦ ⟨hs.1, hs.2.ge⟩

theorem exactThreeCircles_finite (P : Finset ℝ²) : (exactThreeCircles P).Finite :=
  (rich_finite P (by decide : 2 ≤ 3)).subset (exact_subset_rich P)

/-- Fix three witnesses satisfying `p`. Each subset of the points not satisfying `p`
can be adjoined to the witnesses, giving a different subset retaining exactly three. -/
theorem many_exact_three_subsets {α : Type*} (P : Finset α) (p : α → Prop) [DecidablePred p]
    {K : ℕ} (h₃ : 3 ≤ (P.filter p).card) (hK : (P.filter p).card ≤ K) :
    2 ^ (P.card - K) ≤ (P.powerset.filter fun Q ↦ (Q.filter p).card = 3).card := by
  classical
  obtain ⟨W, hW, hW₃⟩ := Finset.exists_subset_card_eq h₃
  let O := P.filter fun x ↦ ¬p x
  have hO : P.card - K ≤ O.card := by
    have : (P.filter p).card + O.card = P.card := Finset.card_filter_add_card_filter_not p
    omega
  have hOn : ∀ x ∈ W, p x := fun _ hx ↦ (Finset.mem_filter.mp (hW hx)).2
  have hFilters (A : Finset α) (hA : A ∈ O.powerset) :
      (W ∪ A).filter p = W ∧ (W ∪ A).filter (fun x ↦ ¬p x) = A := by
    have hOff : ∀ x ∈ A, ¬p x := fun _ hx ↦
      (Finset.mem_filter.mp ((Finset.mem_powerset.mp hA) hx)).2
    constructor
    · rw [Finset.filter_union, Finset.filter_true_of_mem hOn, Finset.filter_false_of_mem hOff,
          Finset.union_empty]
    · have hNotOff : ∀ x ∈ W, ¬¬p x := fun x hx hn ↦ hn (hOn x hx)
      rw [Finset.filter_union, Finset.filter_false_of_mem hNotOff, Finset.filter_true_of_mem hOff,
          Finset.empty_union]
  calc
    2 ^ (P.card - K) ≤ 2 ^ O.card := Nat.pow_le_pow_right (by decide) hO
    _ = O.powerset.card := (Finset.card_powerset O).symm
    _ ≤ _ := by
      apply Finset.card_le_card_of_injOn (fun A ↦ W ∪ A)
      · intro A hA
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
        · exact Finset.union_subset (hW.trans (Finset.filter_subset _ _))
            ((Finset.mem_powerset.mp hA).trans (Finset.filter_subset _ _))
        · rw [(hFilters A hA).1, hW₃]
      · intro A hA B hB h
        exact (hFilters A hA).2.symm.trans
          ((congrArg (Finset.filter fun x ↦ ¬p x) h).trans (hFilters B hB).2)

private theorem incident_ncard_eq {α : Type*} (P : Finset α) (p : α → Prop) [DecidablePred p] :
    {x ∈ (P : Set α) | p x}.ncard = (P.filter p).card := by
  simp only [← Set.ncard_coe_finset, Finset.coe_filter, Finset.mem_coe]

/-- For some `Q ⊆ P`, the exact-three count on `Q` controls all light circles on `P`,
that is, circles with at least three but fewer than `K` points. -/
theorem exists_subset_light_le (P : Finset ℝ²) (K : ℕ) :
    ∃ Q ⊆ P, (richCircles P 3 \ richCircles P K).ncard ≤ 2 ^ K * exactThreeCount Q := by
  classical
  have hL : (richCircles P 3 \ richCircles P K).Finite := (rich_finite P (by decide)).sdiff
  let keeps (s : Sphere ℝ²) (Q : Finset ℝ²) := (Q.filter fun x ↦ x ∈ s).card = 3
  obtain ⟨Q, hQ, hmax⟩ := P.powerset.exists_max_image exactThreeCount P.powerset_nonempty
  refine ⟨Q, Finset.mem_powerset.mp hQ, ?_⟩
  have habove (s : Sphere ℝ²) (hs : s ∈ hL.toFinset) :
      2 ^ (P.card - K) ≤ (P.powerset.bipartiteAbove keeps s).card := by
    have hmem := hL.mem_toFinset.mp hs
    have h₃ : 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard := hmem.1.2
    have hK : {p ∈ (P : Set ℝ²) | p ∈ s}.ncard < K :=
      lt_of_not_ge fun h ↦ hmem.2 ⟨hmem.1.1, h⟩
    rw [incident_ncard_eq] at h₃ hK
    exact many_exact_three_subsets P (fun x ↦ x ∈ s) h₃ hK.le
  have hbelow (A : Finset ℝ²) (hA : A ∈ P.powerset) :
      (hL.toFinset.bipartiteBelow keeps A).card ≤ exactThreeCount Q := by
    apply le_trans _ (hmax A hA)
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard _ (exactThreeCircles_finite A)
    intro s hs
    obtain ⟨hLmem, hkeep⟩ := (Finset.mem_bipartiteBelow keeps).mp hs
    exact ⟨(hL.mem_toFinset.mp hLmem).1.1, (incident_ncard_eq A (fun x ↦ x ∈ s)).trans hkeep⟩
  have h := Finset.card_mul_le_card_mul keeps habove hbelow
  rw [← Set.ncard_eq_toFinset_card _ hL, Finset.card_powerset] at h
  apply Nat.le_of_mul_le_mul_right (c := 2 ^ (P.card - K)) _ (by positivity)
  calc
    _ ≤ 2 ^ P.card * exactThreeCount Q := h
    _ ≤ 2 ^ (K + (P.card - K)) * exactThreeCount Q :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = _ := by rw [pow_add]; ac_rfl

/-- If at least half of the rich circles are light, a subset recovers a fraction
of at least `1 / 2^(K+1)` of the entire rich count as exact-three circles. -/
theorem exists_subset_of_half_light (P : Finset ℝ²) (K : ℕ)
    (h : (richCircles P 3).ncard ≤ 2 * (richCircles P 3 \ richCircles P K).ncard) :
    ∃ Q ⊆ P, (richCircles P 3).ncard ≤ 2 ^ (K + 1) * exactThreeCount Q := by
  obtain ⟨Q, hQ, hL⟩ := exists_subset_light_le P K
  refine ⟨Q, hQ, h.trans ?_⟩
  calc
    _ ≤ 2 * (2 ^ K * exactThreeCount Q) := Nat.mul_le_mul_left 2 hL
    _ = _ := by rw [pow_succ]; ac_rfl

/-- Heavy unit circles are bounded by counting ordered pairs of distinct points. -/
theorem heavy_orderedPair_bound (P : Finset ℝ²) {K : ℕ} (hK : 2 ≤ K) :
    K * (K - 1) * (richCircles P K).ncard ≤ 2 * (P.card * (P.card - 1)) :=
  richObjectsIn_orderedPair_bound P _ _ hK @unitSpheresThroughPair_finite
    @unitSpheresThroughPair_ncard_le_two

private theorem pairs_le_sq (n : ℕ) : n * (n - 1) ≤ n ^ 2 := by
  rw [sq]
  exact Nat.mul_le_mul_left n (Nat.sub_le n 1)

/-- A bound valid even for the small subsets to which the asymptotic hypothesis
need not apply. -/
theorem exactThreeCount_le_sq (Q : Finset ℝ²) : exactThreeCount Q ≤ Q.card ^ 2 := by
  have h : 3 * (richCircles Q 3).ncard ≤ Q.card * (Q.card - 1) :=
    three_mul_richObjectsIn_ncard_le Q _ _ @unitSpheresThroughPair_finite
      @unitSpheresThroughPair_ncard_le_two
  calc
    exactThreeCount Q ≤ (richCircles Q 3).ncard :=
      Set.ncard_le_ncard (exact_subset_rich Q) (rich_finite Q (by decide))
    _ ≤ Q.card * (Q.card - 1) := by omega
    _ ≤ Q.card ^ 2 := pairs_le_sq _

/-- Uniform subquadratic growth for exact-three unit circles implies the same
natural-number criterion for *all* unit circles containing at least three points. -/
theorem uniform_rich_of_uniform_exactThree
    (hexact : ∀ k : ℕ, ∃ N : ℕ, ∀ Q : Finset ℝ²,
      N ≤ Q.card → k * exactThreeCount Q ≤ Q.card ^ 2) :
    ∀ k : ℕ, ∃ N : ℕ, ∀ P : Finset ℝ²,
      N ≤ P.card → k * (richCircles P 3).ncard ≤ P.card ^ 2 := by
  intro k
  let K := 2 * k + 3
  have hK : 3 ≤ K := by dsimp [K]; omega
  let c := k * 2 ^ (K + 1)
  obtain ⟨N, hN⟩ := hexact c
  refine ⟨c * N ^ 2, fun P hP ↦ ?_⟩
  by_cases hlight : (richCircles P 3).ncard ≤ 2 * (richCircles P 3 \ richCircles P K).ncard
  · obtain ⟨Q, hQP, hQ⟩ := exists_subset_of_half_light P K hlight
    calc
      k * (richCircles P 3).ncard ≤ k * (2 ^ (K + 1) * exactThreeCount Q) :=
        Nat.mul_le_mul_left k hQ
      _ = c * exactThreeCount Q := (Nat.mul_assoc ..).symm
      _ ≤ P.card ^ 2 := by
        by_cases hlarge : N ≤ Q.card
        · exact (hN Q hlarge).trans (Nat.pow_le_pow_left (Finset.card_le_card hQP) 2)
        · calc
            c * exactThreeCount Q ≤ c * N ^ 2 := Nat.mul_le_mul_left c
              ((exactThreeCount_le_sq Q).trans (Nat.pow_le_pow_left (by omega) 2))
            _ ≤ P.card := hP
            _ ≤ P.card ^ 2 := by simpa only [sq] using Nat.le_mul_self P.card
  · have hsub : richCircles P K ⊆ richCircles P 3 := fun _ hs ↦ ⟨hs.1, hK.trans hs.2⟩
    have hsplit := Set.ncard_sdiff_add_ncard_of_subset hsub (rich_finite P (by decide))
    have hheavy : (richCircles P 3).ncard ≤ 2 * (richCircles P K).ncard := by omega
    apply Nat.le_of_mul_le_mul_left (c := 2) _ (by decide)
    calc
      2 * (k * (richCircles P 3).ncard) ≤ 2 * (k * (2 * (richCircles P K).ncard)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left k hheavy)
      _ = (2 * k * 2) * (richCircles P K).ncard := by ac_rfl
      _ ≤ K * (K - 1) * (richCircles P K).ncard := Nat.mul_le_mul_right _
        (Nat.mul_le_mul (by dsimp [K]; omega) (by omega))
      _ ≤ 2 * (P.card * (P.card - 1)) := heavy_orderedPair_bound P (by omega)
      _ ≤ 2 * P.card ^ 2 := Nat.mul_le_mul_left 2 (pairs_le_sq _)

end Erdos104.ExactThree
