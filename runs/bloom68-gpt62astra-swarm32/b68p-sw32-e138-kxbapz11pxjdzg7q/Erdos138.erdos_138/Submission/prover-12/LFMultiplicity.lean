import FormalConjecturesUtil

/-! # Transferring mask counts from distinct keys to occurrences

Filtering by a predicate on the keys preserves the fiber cap. Thus the number of
selected occurrences lies between the number of selected keys and that number
times the cap, even when the index set or the selected color class is empty.
-/

namespace Erdos138.LF

variable {ι α : Type*} [DecidableEq α]

/-- Each key has at most `m` occurrences among the indices in `I`. -/
abbrev FiberCap (I : Finset ι) (a : ι → α) (m : ℕ) : Prop :=
  ∀ x : α, (I.filter (fun i => a i = x)).card ≤ m

/-- It suffices to verify the cap at keys occurring in the image. -/
theorem fiberCap_iff_on_image (I : Finset ι) (a : ι → α) (m : ℕ) :
    FiberCap I a m ↔ ∀ x ∈ I.image a, (I.filter (fun i => a i = x)).card ≤ m := by
  refine ⟨fun h x _ => h x, ?_⟩
  intro h x
  by_contra! hbig
  have hx : x ∈ I.image a := (Finset.fiber_card_ne_zero_iff_mem_image I a x).mp
    (Nat.ne_of_gt ((Nat.zero_le m).trans_lt hbig))
  exact (not_lt_of_ge (h x hx)) hbig

/-- Restricting the index set cannot increase any fiber size. -/
theorem FiberCap.mono {I J : Finset ι} {a : ι → α} {m : ℕ}
    (hm : FiberCap I a m) (hJ : J ⊆ I) : FiberCap J a m := fun x =>
  (Finset.card_le_card (Finset.filter_subset_filter (fun i => a i = x) hJ)).trans (hm x)

/-- In particular, for `m = 2`, the image has between half and all the indices' cardinality. -/
theorem image_card_bounds_of_cap (I : Finset ι) (a : ι → α) {m : ℕ} (hm : FiberCap I a m) :
    (I.image a).card ≤ I.card ∧ I.card ≤ m * (I.image a).card := by
  refine ⟨Finset.card_image_le, ?_⟩
  calc
    I.card = ∑ x ∈ I.image a, (I.filter (fun i => a i = x)).card :=
      Finset.card_eq_sum_card_image a I
    _ ≤ ∑ _x ∈ I.image a, m := Finset.sum_le_sum fun x _ => hm x
    _ = m * (I.image a).card := by simp [Nat.mul_comm]

/-- The same two bounds hold after selecting keys by any decidable predicate. -/
theorem image_filter_card_bounds_of_cap (I : Finset ι) (a : ι → α) {m : ℕ} (hm : FiberCap I a m)
    (p : α → Prop) [DecidablePred p] :
    ((I.image a).filter p).card ≤ (I.filter (fun i => p (a i))).card ∧
      (I.filter (fun i => p (a i))).card ≤ m * ((I.image a).filter p).card := by
  simpa only [Finset.filter_image] using
    image_card_bounds_of_cap (I.filter (fun i => p (a i))) a (hm.mono (Finset.filter_subset _ I))

/-- Boolean mask counts: counting occurrences rather than distinct masked keys costs at most `m`. -/
theorem image_color_card_bounds_of_cap (I : Finset ι) (a : ι → α) {m : ℕ} (hm : FiberCap I a m)
    (c : α → Bool) (b : Bool) :
    ((I.image a).filter (fun x => c x = b)).card ≤ (I.filter (fun i => c (a i) = b)).card ∧
      (I.filter (fun i => c (a i) = b)).card ≤ m * ((I.image a).filter (fun x => c x = b)).card :=
  image_filter_card_bounds_of_cap I a hm (fun x => c x = b)

/-- A `δ/4` margin on distinct keys gives a `δ/8` margin on occurrences for the same bit.
This pointwise statement can be applied to both bits of a mask; no positivity assumption is needed. -/
theorem mask_occurrence_lower (I : Finset ι) (a : ι → α) (h₂ : FiberCap I a 2) (c : α → Bool)
    {δ : ℝ} {b : Bool}
    (hl : δ * (I.image a).card / 4 ≤ (((I.image a).filter (fun x => c x = b)).card : ℝ)) :
    δ * I.card / 8 ≤ ((I.filter (fun i => c (a i) = b)).card : ℝ) := by
  rcases le_or_gt 0 δ with hδ | hδ
  · have hcard : (I.card : ℝ) ≤ 2 * ((I.image a).card : ℝ) := by
      exact_mod_cast (image_card_bounds_of_cap I a h₂).2
    have hbit : (((I.image a).filter (fun x => c x = b)).card : ℝ) ≤
        ((I.filter (fun i => c (a i) = b)).card : ℝ) := by
      exact_mod_cast (image_color_card_bounds_of_cap I a h₂ c b).1
    linarith only [mul_le_mul_of_nonneg_left hcard hδ, hl, hbit]
  · exact (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hδ.le (Nat.cast_nonneg I.card)) (by norm_num)).trans
        (Nat.cast_nonneg _)

/-- A whole-number cap on distinct selected keys transfers to occurrences at any fiber cap. -/
theorem mask_occurrence_upper_nat (I : Finset ι) (a : ι → α) {m : ℕ} (hm : FiberCap I a m)
    (c : α → Bool) {U : ℕ} {b : Bool} (hu : ((I.image a).filter (fun x => c x = b)).card ≤ U) :
    (I.filter (fun i => c (a i) = b)).card ≤ m * U :=
  (image_color_card_bounds_of_cap I a hm c b).2.trans (Nat.mul_le_mul_left _ hu)

/-- If at most `U` distinct keys flip, at most `2*U` occurrences flip (`b = true`).
The same bound holds for either bit, with the real threshold supplied by a sparse-mask bound. -/
theorem mask_occurrence_upper (I : Finset ι) (a : ι → α) (h₂ : FiberCap I a 2) (c : α → Bool)
    {U : ℝ} {b : Bool} (hu : (((I.image a).filter (fun x => c x = b)).card : ℝ) ≤ U) :
    ((I.filter (fun i => c (a i) = b)).card : ℝ) ≤ 2 * U := by
  have hbit : ((I.filter (fun i => c (a i) = b)).card : ℝ) ≤
      2 * (((I.image a).filter (fun x => c x = b)).card : ℝ) := by
    exact_mod_cast (image_color_card_bounds_of_cap I a h₂ c b).2
  exact hbit.trans (mul_le_mul_of_nonneg_left hu (by norm_num))

end Erdos138.LF
