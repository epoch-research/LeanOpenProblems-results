import Submission.Proof.PoleLayerBasic

/-!
# Two summable capacities on the same ticks

In doubled units the integral of `u` is exactly twice the sum of polar heights.
The integral of the ordered off-diagonals of all endpoint classes is at most
twice the sum of contacts of *distinct physical pins*. The square of a singleton
class is not summable this way and is never charged.
-/

namespace Audit104.PoleLayer.Model
open Finset
open scoped Classical
noncomputable section

variable {P E V K : Type*} {T : Table P E} (D : Model T V K)

/-- Interchange two finite counts of incidences. -/
theorem sum_card_filter_swap {A B : Type*} (s : Finset A) (t : Finset B) (p : A → B → Prop)
    [∀ a b, Decidable (p a b)] :
    ∑ a ∈ s, (t.filter (p a)).card = ∑ b ∈ t, (s.filter (fun a ↦ p a b)).card := by
  simp only [card_filter]
  exact sum_comm

variable [Fintype V]
/-- A finite truncation above all paying layers, computed from the data. -/
def top := (univ : Finset V).sup fun v ↦ T.hubs.sup (D.pole v)
def layers := (univ : Finset V) ×ˢ range (2 * D.top)

theorem pole_le_top (v : V) {p : P} (hp : p ∈ T.hubs) : D.pole v p ≤ D.top :=
  (le_sup (f := D.pole v) hp).trans (le_sup (f := fun w ↦ T.hubs.sup (D.pole w)) (mem_univ v))

theorem count_ticks (f : V × ℕ → Prop) [DecidablePred f] :
    (D.layers.filter f).card = ∑ v, ((range (2 * D.top)).filter fun k ↦ f (v,k)).card := by
  simp only [card_filter, layers, sum_product]

/-- Actual one-coordinate polar heights and actual ordered contact budget. -/
def hubTotal := ∑ p ∈ T.hubs, ∑ v, D.pole v p
def pairTotal := ∑ ij ∈ T.ends.offDiag, ∑ v, D.contact v ij.1 ij.2

/-- Pole part of (2), before any uniform height cap. -/
theorem sum_u : ∑ l ∈ D.layers, D.u l = 2 * D.hubTotal := by
  unfold u polar hubTotal
  rw [sum_card_filter_swap D.layers T.hubs (fun l p ↦ l.2 < 2 * D.pole l.1 p), mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [D.count_ticks, mul_sum]
  apply sum_congr rfl
  intro v _
  have h : ((range (2 * D.top)).filter fun k ↦ k < 2 * D.pole v p) = range (2 * D.pole v p) := by
    ext k
    have ht := D.pole_le_top v hp
    simp only [mem_filter, mem_range]
    omega
  simp only [h, card_range]

/-- Ordered pairs of different physical endpoints that agree at this tick. -/
def collisions (l : V × ℕ) := T.ends.offDiag.filter fun ij ↦ D.label l ij.1 = D.label l ij.2

/-- Scalar-contact part of (2). Truncation may drop contact above the top pole. -/
theorem sum_collisions_le : ∑ l ∈ D.layers, (D.collisions l).card ≤ 2 * D.pairTotal := by
  unfold collisions pairTotal
  rw [sum_card_filter_swap, mul_sum]
  apply sum_le_sum
  intro ij hij
  obtain ⟨hi, hj, hne⟩ := mem_offDiag.mp hij
  rw [D.count_ticks, mul_sum]
  apply sum_le_sum
  intro v _
  rw [← card_range (2 * D.contact v ij.1 ij.2)]
  exact card_le_card fun k hk ↦ mem_range.mpr
    ((D.label_spec (v,k) ij.1 hi ij.2 hj hne).1 (mem_filter.mp hk).2)

omit [Fintype V] in
theorem sum_c (l : V × ℕ) : ∑ b ∈ D.keys l, D.c l b = T.ends.card :=
  (card_eq_sum_card_image (D.label l) T.ends).symm

omit [Fintype V] in
theorem sum_class_pairs (l : V × ℕ) :
    ∑ b ∈ D.keys l, (D.cluster l b).offDiag.card = (D.collisions l).card := by
  have h (b : K) : (D.cluster l b).offDiag = (D.collisions l).filter
      (fun ij ↦ D.label l ij.1 = b) := by
    ext ij
    simp only [cluster, collisions, mem_offDiag, mem_filter]
    grind
  simp_rw [h]
  exact (card_eq_sum_card_fiberwise (fun ij hij ↦ mem_image_of_mem (D.label l)
    (mem_offDiag.mp (mem_filter.mp hij).1).1)).symm

/-- Charge only nonsingletons. This costs `c²+cu`, *not* `(c+u)²`. -/
def cost (l : V × ℕ) (b : K) : ℕ :=
  if 2 ≤ D.c l b then D.c l b * (D.c l b + D.u l) else 0

omit [Fintype V] in
theorem layer_cost_le (l : V × ℕ) :
    ∑ b ∈ D.keys l, D.cost l b ≤ 2 * (D.collisions l).card + T.ends.card * D.u l := by
  rw [← D.sum_class_pairs, ← D.sum_c l, mul_sum, sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro b _
  unfold cost
  split_ifs with hc
  · rw [mul_add, offDiag_card]
    apply Nat.add_le_add_right
    change D.c l b * D.c l b ≤ 2 * (D.c l b * D.c l b - D.c l b)
    have h := Nat.mul_le_mul_right (D.c l b) hc
    omega
  · exact Nat.zero_le _

/-- Summable upper bound in tick units; `pairTotal` counts ordered distinct pairs. -/
def budget := 4 * D.pairTotal + 2 * T.ends.card * D.hubTotal

theorem total_cost_le_budget : ∑ l ∈ D.layers, ∑ b ∈ D.keys l, D.cost l b ≤ D.budget := calc
  _ ≤ ∑ l ∈ D.layers, (2 * (D.collisions l).card + T.ends.card * D.u l) :=
    sum_le_sum fun l _ ↦ D.layer_cost_le l
  _ = 2 * (∑ l ∈ D.layers, (D.collisions l).card) + T.ends.card * (2 * D.hubTotal) := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, D.sum_u]
  _ ≤ 2 * (2 * D.pairTotal) + T.ends.card * (2 * D.hubTotal) := by gcongr; exact D.sum_collisions_le
  _ = D.budget := by unfold budget; ring

/-- A block is large when **either** size reaches `L`, regardless of aspect ratio. -/
def largeKeys (L : ℕ) (l : V × ℕ) := (D.keys l).filter fun b ↦ L ≤ max (D.c l b) (D.u l)

variable [Fintype E]
/-- Mass in large blocks, counting each paying site at each of its paying ticks. -/
def largeMass (L : ℕ) := ∑ l ∈ D.layers, ∑ b ∈ D.largeKeys L l, D.m l b

/-- Summed ordinary-envelope tail. No one-place error is paid per place or per key. -/
theorem largeMass_le {F : ℕ → ℝ} (hop : D.OnePlace F) {L : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hF : ∀ N ≥ L, F N ≤ δ^2 * (N : ℝ)^2) : (D.largeMass L : ℝ) ≤ δ * D.budget := by
  have hblock (l : V × ℕ) (b : K) (hb : b ∈ D.largeKeys L l) : (D.m l b : ℝ) ≤ δ * D.cost l b := by
    by_cases h : (D.block l b).Nonempty
    · obtain ⟨e, he⟩ := h
      simpa only [cost, if_pos (D.two_le_c he), Nat.cast_mul, Nat.cast_add] using
        D.m_le_tail_cost hop hδ hF l b (mem_filter.mp hb).2
    · simp only [m, not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero]
      positivity
  have hlayer (l : V × ℕ) : ((∑ b ∈ D.largeKeys L l, D.m l b : ℕ) : ℝ) ≤
      δ * (∑ b ∈ D.keys l, D.cost l b : ℕ) := calc
    _ ≤ ∑ b ∈ D.largeKeys L l, δ * D.cost l b := by rw [Nat.cast_sum]; exact sum_le_sum (hblock l)
    _ = δ * (∑ b ∈ D.largeKeys L l, D.cost l b : ℕ) := by rw [Nat.cast_sum, mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (sum_le_sum_of_subset (filter_subset ..))) hδ
  calc
    (D.largeMass L : ℝ) ≤ ∑ l ∈ D.layers, δ * (∑ b ∈ D.keys l, D.cost l b : ℕ) := by
      unfold largeMass
      rw [Nat.cast_sum]
      exact sum_le_sum fun l _ ↦ hlayer l
    _ = δ * (∑ l ∈ D.layers, ∑ b ∈ D.keys l, D.cost l b : ℕ) := by rw [Nat.cast_sum, mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr D.total_cost_le_budget) hδ

end
end Audit104.PoleLayer.Model
