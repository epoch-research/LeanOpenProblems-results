import Submission.PrimitiveGeometry
import Submission.FixedChord

/-!
# Energy of marked primitive paths

For a middle point `p` and an endpoint `x`, `legCenters C W p x` is the finset of possible
centers on that leg. Its cardinality is at most two, and summing it over `x` gives twice
the marked degree of `p`. Multiplying two leg counts only overcounts paths: not every
pair of legs has to form a primitive path.

`SelectedStars.energy_le` bounds the total by `12 * C.card * P.card`.
`SelectedStars.card_primitiveBetween_le` bounds each endpoint multiplicity by `4 * P.card`;
`SelectedStars.richPairs_density` uses this cap to turn cubic energy into a positive
density of endpoint pairs of linear multiplicity.
-/

open scoped EuclideanGeometry

namespace Erdos104.PrimitiveGeometry

noncomputable section

/-- Total number of marked primitive paths, summed over ordered distinct endpoints. -/
def energy (P C : Finset ℝ²) (W : ℝ² → Finset ℝ²) : ℕ :=
  ∑ z ∈ P.offDiag, (primitiveBetween P C W z.1 z.2).card

/-- Centers marking both `p` and `x` on a nondegenerate leg. This is empty for `x = p`. -/
def legCenters (C : Finset ℝ²) (W : ℝ² → Finset ℝ²) (p x : ℝ²) : Finset ℝ² :=
  (centersAt C W p).filter fun c ↦ x ∈ (W c).erase p

variable {P C : Finset ℝ²} {W : ℝ² → Finset ℝ²}

@[simp] theorem mem_legCenters {p x c : ℝ²} : c ∈ legCenters C W p x ↔
    c ∈ C ∧ p ∈ W c ∧ x ≠ p ∧ x ∈ W c := by
  simp [legCenters, centersAt, and_assoc]

/-- A nondegenerate leg constrains its center to two distinct unit circles. -/
theorem SelectedStars.card_legCenters_le_two (A : SelectedStars P C W) (p x : ℝ²) :
    (legCenters C W p x).card ≤ 2 := by
  by_cases h : p = x
  · subst x; simp [legCenters]
  · refine (Finset.card_le_card ?_).trans (FixedChord.commonNeighbors_card_le_two C h 1 1)
    intro c hc
    obtain ⟨hcC, hp, _, hx⟩ := mem_legCenters.mp hc
    exact Finset.mem_filter.mpr ⟨hcC, (dist_comm ..).trans (A.unit c hcC p hp),
      (dist_comm ..).trans (A.unit c hcC x hx)⟩

private theorem sum_card_centersAt_eq (hW : ∀ c ∈ C, W c ⊆ P) :
    ∑ x ∈ P, (centersAt C W x).card = ∑ c ∈ C, (W c).card := by
  let r (c x : ℝ²) := x ∈ W c
  calc
    _ = ∑ c ∈ C, (P.bipartiteAbove r c).card :=
      (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := C) (t := P) r).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun c hc ↦ congrArg Finset.card ?_
      ext x
      exact (Finset.mem_bipartiteAbove r).trans ⟨And.right, fun hx ↦ ⟨hW c hc hx, hx⟩⟩

/-- The marked degrees sum to three incidences per center. -/
theorem SelectedStars.sum_card_centersAt (A : SelectedStars P C W) :
    ∑ p ∈ P, (centersAt C W p).card = 3 * C.card := calc
  _ = ∑ c ∈ C, (W c).card := sum_card_centersAt_eq A.subset
  _ = ∑ _c ∈ C, 3 := Finset.sum_congr rfl A.card_three
  _ = _ := by simp [Nat.mul_comm]

/-- Each center marking `p` gives exactly two choices of a different marked point `x`. -/
theorem SelectedStars.sum_card_legCenters (A : SelectedStars P C W) (p : ℝ²) :
    ∑ x ∈ P, (legCenters C W p x).card = 2 * (centersAt C W p).card := calc
  _ = ∑ c ∈ centersAt C W p, ((W c).erase p).card :=
    sum_card_centersAt_eq (W := fun c ↦ (W c).erase p) fun c hc ↦
      (Finset.erase_subset ..).trans (A.subset c (Finset.mem_filter.mp hc).1)
  _ = ∑ _c ∈ centersAt C W p, 2 := by
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    obtain ⟨hcC, hp⟩ := Finset.mem_filter.mp hc
    rw [Finset.card_erase_of_mem hp, A.card_three c hcC]
  _ = _ := by simp [Nat.mul_comm]

/-- The marked degree of every middle point is at most the number of points. -/
theorem SelectedStars.card_centersAt_le (A : SelectedStars P C W) (p : ℝ²) :
    (centersAt C W p).card ≤ P.card := by
  have h : ∑ x ∈ P, (legCenters C W p x).card ≤ P.card * 2 :=
    P.sum_le_card_nsmul _ 2 fun x _ ↦ A.card_legCenters_le_two p x
  rw [A.sum_card_legCenters] at h
  omega

/-- For a fixed middle, the two centers lie in the product of the two leg finsets. -/
theorem card_primitiveBetween_le_sum_legCenters (x y : ℝ²) :
    (primitiveBetween P C W x y).card ≤
      ∑ p ∈ P, (legCenters C W p x).card * (legCenters C W p y).card := by
  let F (p : ℝ²) := ({p} : Finset ℝ²) ×ˢ (legCenters C W p x ×ˢ legCenters C W p y)
  have hsub : primitiveBetween P C W x y ⊆ P.biUnion F := by
    rintro ⟨p, c, d⟩ hw
    obtain ⟨hp, hc, hd, hpc, hpd, hxc, hyd, hxp, hyp, _⟩ := mem_primitiveBetween.mp hw
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,
      Finset.mem_product.mpr ⟨mem_legCenters.mpr ⟨hc, hpc, hxp, hxc⟩,
        mem_legCenters.mpr ⟨hd, hpd, hyp, hyd⟩⟩⟩⟩
  calc
    _ ≤ (P.biUnion F).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ P, (F p).card := Finset.card_biUnion_le
    _ = _ := by simp [F]

/-- Uniform cap for arbitrary endpoints, including coincident endpoints. -/
theorem SelectedStars.card_primitiveBetween_le (A : SelectedStars P C W) (x y : ℝ²) :
    (primitiveBetween P C W x y).card ≤ 4 * P.card := calc
  _ ≤ _ := card_primitiveBetween_le_sum_legCenters x y
  _ ≤ P.card * 4 := P.sum_le_card_nsmul _ 4 fun p _ ↦
    Nat.mul_le_mul (A.card_legCenters_le_two p x) (A.card_legCenters_le_two p y)
  _ = _ := Nat.mul_comm ..

/-- Summing over all endpoint pairs costs at most four paths per ordered pair of
marked centers at the middle. No independence assumption on the two legs is used. -/
theorem SelectedStars.energy_le_four_mul_sum_sq (A : SelectedStars P C W) :
    energy P C W ≤ 4 * ∑ p ∈ P, (centersAt C W p).card ^ 2 := by
  let L (p x : ℝ²) := (legCenters C W p x).card
  calc
    energy P C W ≤ ∑ z ∈ P.offDiag, ∑ p ∈ P, L p z.1 * L p z.2 :=
      Finset.sum_le_sum fun z _ ↦ card_primitiveBetween_le_sum_legCenters z.1 z.2
    _ ≤ ∑ z ∈ P ×ˢ P, ∑ p ∈ P, L p z.1 * L p z.2 :=
      Finset.sum_le_sum_of_subset fun z hz ↦ Finset.mem_product.mpr
        ⟨(Finset.mem_offDiag.mp hz).1, (Finset.mem_offDiag.mp hz).2.1⟩
    _ = ∑ p ∈ P, (∑ x ∈ P, L p x) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_product, sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change (∑ x ∈ P, (legCenters C W p x).card) ^ 2 = _
      rw [A.sum_card_legCenters]; ring

/-- Absolute upper bound for marked primitive energy. -/
theorem SelectedStars.energy_le (A : SelectedStars P C W) :
    energy P C W ≤ 12 * C.card * P.card := calc
  _ ≤ _ := A.energy_le_four_mul_sum_sq
  _ ≤ 4 * ∑ p ∈ P, (centersAt C W p).card * P.card :=
    Nat.mul_le_mul_left _ (Finset.sum_le_sum fun p _ ↦ by
      rw [sq]; exact Nat.mul_le_mul_left _ (A.card_centersAt_le p))
  _ = _ := by rw [← Finset.sum_mul, A.sum_card_centersAt]; ring

/-- Ordered distinct endpoint pairs with *more than* `B` marked primitive paths. -/
def richPairs (P C : Finset ℝ²) (W : ℝ² → Finset ℝ²) (B : ℕ) : Finset (ℝ² × ℝ²) :=
  P.offDiag.filter fun z ↦ B < (primitiveBetween P C W z.1 z.2).card

@[simp] theorem mem_richPairs {B : ℕ} {z : ℝ² × ℝ²} : z ∈ richPairs P C W B ↔
    z.1 ∈ P ∧ z.2 ∈ P ∧ z.1 ≠ z.2 ∧ B < (primitiveBetween P C W z.1 z.2).card := by
  simp [richPairs, and_assoc]

/-- Above a threshold `B`, each rich pair can account for at most `4 * P.card` paths. -/
theorem SelectedStars.energy_le_threshold_add (A : SelectedStars P C W) (B : ℕ) :
    energy P C W ≤ B * P.offDiag.card + 4 * P.card * (richPairs P C W B).card := by
  let f (z : ℝ² × ℝ²) := (primitiveBetween P C W z.1 z.2).card
  calc
    energy P C W ≤ ∑ z ∈ P.offDiag, (B + if B < f z then 4 * P.card else 0) := by
      refine Finset.sum_le_sum fun z _ ↦ ?_
      by_cases hz : B < f z
      · rw [if_pos hz]
        exact (A.card_primitiveBetween_le z.1 z.2).trans (Nat.le_add_left ..)
      · simpa only [if_neg hz, Nat.add_zero] using le_of_not_gt hz
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp [richPairs, f, Nat.mul_comm]

/-- Write `n = P.card`. Energy at least `n³/k` forces at least `n²/(8k)` ordered
pairs to support more than `n/(2k)` paths each (`k > 0`). The inequality also holds
for an empty configuration. -/
theorem SelectedStars.richPairs_density (A : SelectedStars P C W) {k : ℕ}
    (h : P.card ^ 3 ≤ k * energy P C W) :
    P.card ^ 2 ≤ 8 * k * (richPairs P C W (P.card / (2 * k))).card := by
  let n := P.card
  let B := n / (2 * k)
  let r := (richPairs P C W B).card
  change n ^ 2 ≤ 8 * k * r
  by_cases hn : n = 0
  · simp [hn]
  have hoff : P.offDiag.card ≤ n ^ 2 := by rw [Finset.offDiag_card, sq]; exact Nat.sub_le ..
  have hB : 2 * k * B ≤ n := by
    simpa only [B, Nat.mul_comm (2 * k)] using Nat.div_mul_le_self n (2 * k)
  have hlow : 2 * k * B * P.offDiag.card ≤ n ^ 3 := calc
    _ ≤ n * n ^ 2 := Nat.mul_le_mul hB hoff
    _ = _ := by ring
  have htot : 2 * n ^ 3 ≤ n ^ 3 + 8 * k * r * n := calc
    2 * n ^ 3 ≤ 2 * (k * energy P C W) := Nat.mul_le_mul_left 2 h
    _ = (2 * k) * energy P C W := (Nat.mul_assoc ..).symm
    _ ≤ (2 * k) * (B * P.offDiag.card + 4 * n * r) :=
      Nat.mul_le_mul_left _ (A.energy_le_threshold_add B)
    _ = 2 * k * B * P.offDiag.card + 8 * k * r * n := by ring
    _ ≤ _ := Nat.add_le_add_right hlow _
  have hc : n ^ 3 ≤ 8 * k * r * n := by omega
  rw [pow_succ n 2] at hc
  exact Nat.le_of_mul_le_mul_right hc (Nat.pos_of_ne_zero hn)

end

end Erdos104.PrimitiveGeometry
