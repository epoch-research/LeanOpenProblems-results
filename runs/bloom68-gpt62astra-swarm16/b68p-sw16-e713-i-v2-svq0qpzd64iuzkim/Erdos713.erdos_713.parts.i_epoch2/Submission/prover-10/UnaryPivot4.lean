import Submission.RichMass4
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

/-!
# Unary dart sampling at a rich pivot

Sample a row `v` with mass proportional to `sigma J v a`, then sample an outgoing dart
uniformly at `v`. A vertex of degree zero has zero `sigma`, so `sum_weight_row` holds even
when the pivot has zero total mass. `sum_weight_mul_fst` expresses its pushforward on tests.

For palettes of size at most `s` and label load at most `L` oriented darts,
`sum_weight_collision_le` bounds the probability of hitting a fixed dart's palette by
`s * L * Δ / (Plo * dlo)`. `sum_pair_collision_le` gives the same bound for independent
darts at two (possibly equal) pivots.
-/

namespace E713.UnaryPivot

open Finset RichMass
open scoped Classical

variable {V : Type*} [Fintype V] (J : SimpleGraph V) [dJ : DecidableRel J.Adj]

/-- The weight of the oriented dart `t` at pivot `a`. Both divisions are in `ℝ`. -/
noncomputable def weight (a : V) (t : J.Dart) : ℝ :=
  (sigma J t.fst a : ℝ) / mass J a / J.degree t.fst

theorem weight_nonneg (a : V) (t : J.Dart) : 0 ≤ weight J a t :=
  div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem weight_pos_iff {a : V} (ha : 0 < mass J a) (t : J.Dart) :
    0 < weight J a t ↔ 0 < sigma J t.fst a := by
  rw [weight, div_pos_iff_of_pos_right (Nat.cast_pos.mpr t.adj.degree_pos_left),
    div_pos_iff_of_pos_right (Nat.cast_pos.mpr ha), Nat.cast_pos]

/-- The outgoing fiber over `v` has exactly its prescribed row mass, including isolated `v`. -/
theorem sum_weight_row [DecidableEq V] (a v : V) :
    (∑ t : J.Dart with t.fst = v, weight J a t) = (sigma J v a : ℝ) / mass J a := by
  calc
    _ = ∑ _t ∈ univ.filter (fun t : J.Dart ↦ t.fst = v),
          (sigma J v a : ℝ) / mass J a / J.degree v :=
      sum_congr rfl fun t ht ↦ by rw [weight, (mem_filter.mp ht).2]
    _ = (J.degree v : ℝ) * ((sigma J v a : ℝ) / mass J a / J.degree v) := by
      rw [sum_const, nsmul_eq_mul, J.dart_fst_fiber_card_eq_degree]
    _ = _ := by
      by_cases hd : J.degree v = 0
      · have hs : sigma J v a = 0 := Nat.eq_zero_of_not_pos fun h ↦
          (J.degree_eq_zero_iff_notMem_support v).mp hd (by apply sigma_pos_support; exact h)
        simp [hs]
      · rw [mul_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hd)]

/-- Denominator-free row identity, in indicator form for `E713.RichSelect.choose_leaders`.
It also holds at a zero-mass pivot: every summand of the natural total mass is then zero. -/
theorem mass_mul_sum_weight_row (a v : V) :
    (mass J a : ℝ) * (∑ t : J.Dart, if t.fst = v then weight J a t else 0) = sigma J v a := by
  rw [← sum_filter, sum_weight_row J a v]
  by_cases ha : mass J a = 0
  · have hs : sigma J v a ≤ mass J a := single_le_sum (f := fun x ↦ sigma J x a)
        (fun _ _ ↦ Nat.zero_le _) (mem_univ v)
    have hz : sigma J v a = 0 := Nat.eq_zero_of_le_zero (ha ▸ hs)
    simp [ha, hz]
  · rw [mul_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr ha)]

/-- Push any real-valued test on the first endpoint through the unary sampler. -/
theorem sum_weight_mul_fst (a : V) (f : V → ℝ) :
    (∑ t : J.Dart, weight J a t * f t.fst) = ∑ v, ((sigma J v a : ℝ) / mass J a) * f v := by
  rw [← sum_fiberwise univ (fun t : J.Dart ↦ t.fst) (fun t ↦ weight J a t * f t.fst)]
  refine sum_congr rfl fun v _ ↦ ?_
  calc
    _ = ∑ t : J.Dart with t.fst = v, weight J a t * f v :=
      sum_congr rfl fun t ht ↦ by rw [(mem_filter.mp ht).2]
    _ = _ := by rw [← sum_mul, sum_weight_row J a v]

/-- For independent darts, a cost on the ordered pair of first endpoints can be evaluated
using just the two vertex marginals. No positivity assumption on the cost is needed. -/
theorem sum_weight_mul_pair_fst (a b : V) (f : V → V → ℝ) :
    (∑ t : J.Dart, ∑ u : J.Dart, weight J a t * weight J b u * f t.fst u.fst) =
      ∑ x, ∑ y, ((sigma J x a : ℝ) / mass J a) * ((sigma J y b : ℝ) / mass J b) * f x y := by
  calc
    _ = ∑ t : J.Dart, weight J a t * ∑ u : J.Dart, weight J b u * f t.fst u.fst := by
      simp only [mul_sum, mul_assoc]
    _ = ∑ x, ((sigma J x a : ℝ) / mass J a) * ∑ y, ((sigma J y b : ℝ) / mass J b) * f x y := by
      simp_rw [sum_weight_mul_fst J b]
      exact sum_weight_mul_fst J a (fun x ↦ ∑ y, ((sigma J y b : ℝ) / mass J b) * f x y)
    _ = _ := by simp only [mul_sum, mul_assoc]

/-- At a positive-mass pivot the weights are normalized. -/
theorem sum_weight {a : V} (ha : 0 < mass J a) : ∑ t : J.Dart, weight J a t = 1 := by
  have h := sum_weight_mul_fst J a (fun _ ↦ 1)
  simp only [mul_one, ← sum_div, ← Nat.cast_sum] at h
  exact h.trans (div_self (Nat.cast_ne_zero.mpr ha.ne'))

/-- Pointwise cap using real thresholds, requiring the degree floor only on `J.support`. -/
theorem weight_le {a : V} {Plo dlo Δ : ℝ} (hP0 : 0 < Plo) (hd0 : 0 < dlo)
    (hP : Plo ≤ (mass J a : ℝ)) (hd : ∀ v ∈ J.support, dlo ≤ (J.degree v : ℝ))
    (hΔ : (J.maxDegree : ℝ) ≤ Δ) (t : J.Dart) : weight J a t ≤ Δ / (Plo * dlo) := by
  -- `sigma_le_maxDegree` may use classical adjacency decisions internally.
  obtain rfl := Subsingleton.elim dJ (fun u v ↦ Classical.propDecidable (J.Adj u v))
  rw [weight, div_div]
  exact div_le_div₀ ((Nat.cast_nonneg _).trans hΔ)
    ((Nat.cast_le.mpr (sigma_le_maxDegree J t.fst a)).trans hΔ) (mul_pos hP0 hd0)
    (mul_le_mul hP (hd t.fst t.adj.mem_support_left) hd0.le (Nat.cast_nonneg _))

/-- Every hit on `T` is accounted for by some label in `T`. The load counts darts,
without identifying a dart with its reverse. -/
theorem card_palette_hits_le {W : Type*} [DecidableEq W] (P : J.Dart → Finset W) {L : ℕ}
    (hL : ∀ w, #{t : J.Dart | w ∈ P t} ≤ L) (T : Finset W) :
    #{t : J.Dart | ¬ Disjoint T (P t)} ≤ T.card * L := by
  let D (w : W) := univ.filter fun t : J.Dart ↦ w ∈ P t
  calc
    _ ≤ #(T.biUnion D) := by
      apply card_le_card
      intro t ht
      obtain ⟨w, hw, ht'⟩ := not_disjoint_iff.mp (mem_filter.mp ht).2
      exact mem_biUnion.mpr ⟨w, hw, mem_filter.mpr ⟨mem_univ t, ht'⟩⟩
    _ ≤ _ := card_biUnion_le_card_mul T D L fun w _ ↦ hL w

/-- Zero for disjoint palettes and one otherwise. Fixing the classical decision here makes
this definitionally the `penalty (Disjoint S T)` used by the independent-slot interface. -/
noncomputable def overlapIndicator {W : Type*} (S T : Finset W) : ℝ :=
  letI := Classical.propDecidable (Disjoint S T)
  if Disjoint S T then 0 else 1

@[simp] theorem overlapIndicator_eq {W : Type*} (S T : Finset W) [Decidable (Disjoint S T)] :
    overlapIndicator S T = if Disjoint S T then 0 else 1 := by
  by_cases h : Disjoint S T <;> simp [overlapIndicator, h]

section Palette

variable {a : V} {Plo dlo Δ : ℝ} (hP0 : 0 < Plo) (hd0 : 0 < dlo)
    (hP : Plo ≤ (mass J a : ℝ)) (hd : ∀ v ∈ J.support, dlo ≤ (J.degree v : ℝ))
    (hΔ : (J.maxDegree : ℝ) ≤ Δ)
include hP0 hd0 hP hd hΔ

/-- A set of at most `N` darts has mass at most `N` times the pointwise cap. -/
theorem sum_weight_le_of_card_le (S : Finset J.Dart) {N : ℕ} (hN : S.card ≤ N) :
    (∑ t ∈ S, weight J a t) ≤ (N : ℝ) * Δ / (Plo * dlo) := by
  have hC : 0 ≤ Δ / (Plo * dlo) :=
    div_nonneg ((Nat.cast_nonneg _).trans hΔ) (mul_pos hP0 hd0).le
  calc
    _ ≤ (S.card : ℝ) * (Δ / (Plo * dlo)) := by
      simpa only [nsmul_eq_mul] using
        sum_le_card_nsmul S (weight J a) _ (fun t _ ↦ weight_le J hP0 hd0 hP hd hΔ t)
    _ ≤ (N : ℝ) * (Δ / (Plo * dlo)) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) hC
    _ = _ := (mul_div_assoc _ _ _).symm

variable {W : Type*} [DecidableEq W] (P : J.Dart → Finset W) {s L : ℕ}

/-- Occupancy of a fixed label: only darts bearing the label contribute. -/
theorem sum_weight_mem_palette_le (hL : ∀ w, #{t : J.Dart | w ∈ P t} ≤ L) (w : W) :
    (∑ t : J.Dart with w ∈ P t, weight J a t) ≤ (L : ℝ) * Δ / (Plo * dlo) :=
  sum_weight_le_of_card_le J hP0 hd0 hP hd hΔ _ (hL w)

/-- A fixed set of at most `s` labels is hit with mass at most `s * L` times the dart cap. -/
theorem sum_weight_hits_le (hL : ∀ w, #{t : J.Dart | w ∈ P t} ≤ L) (T : Finset W)
    (hs : T.card ≤ s) :
    (∑ t : J.Dart with ¬ Disjoint T (P t), weight J a t) ≤ (s : ℝ) * L * Δ / (Plo * dlo) := by
  have hN := (card_palette_hits_le J P hL T).trans (Nat.mul_le_mul_right L hs)
  simpa only [Nat.cast_mul] using sum_weight_le_of_card_le J hP0 hd0 hP hd hΔ _ hN

/-- Collision against the palette of any fixed dart `t₀`, including `t₀` itself. -/
theorem sum_weight_collision_le (hs : ∀ t, (P t).card ≤ s)
    (hL : ∀ w, #{t : J.Dart | w ∈ P t} ≤ L) (t₀ : J.Dart) :
    (∑ t : J.Dart with ¬ Disjoint (P t₀) (P t), weight J a t) ≤
      (s : ℝ) * L * Δ / (Plo * dlo) :=
  sum_weight_hits_le J hP0 hd0 hP hd hΔ P hL (P t₀) (hs t₀)

/-- Two independent unary darts collide with the same upper bound. Only normalization
is needed for the first pivot `b`; the cap is required just for the second pivot `a`. -/
theorem sum_pair_collision_le {b : V} (hb : 0 < mass J b) (hs : ∀ t, (P t).card ≤ s)
    (hL : ∀ w, #{t : J.Dart | w ∈ P t} ≤ L) :
    (∑ u : J.Dart, ∑ t : J.Dart,
        weight J b u * weight J a t * overlapIndicator (P u) (P t)) ≤
      (s : ℝ) * L * Δ / (Plo * dlo) := by
  let C : ℝ := (s : ℝ) * L * Δ / (Plo * dlo)
  calc
    _ = ∑ u : J.Dart, weight J b u * ∑ t : J.Dart with ¬ Disjoint (P u) (P t), weight J a t := by
      refine sum_congr rfl fun u _ ↦ ?_
      rw [sum_filter, mul_sum]
      exact sum_congr rfl fun t _ ↦ by by_cases h : Disjoint (P u) (P t) <;> simp [h]
    _ ≤ ∑ u : J.Dart, weight J b u * C := sum_le_sum fun u _ ↦
      mul_le_mul_of_nonneg_left (sum_weight_collision_le J hP0 hd0 hP hd hΔ P hs hL u)
        (weight_nonneg J b u)
    _ = _ := by rw [← sum_mul, sum_weight J hb, one_mul]

end Palette
end E713.UnaryPivot
