import Submission.Basic

/-! Truncating products and bounding the elementary symmetric sums in the error. -/

noncomputable section
namespace E821
open Finset

variable {α : Type} [DecidableEq α]

/-- Terms using `d` on exactly `j` indices and `c` elsewhere. -/
private def layer {R : Type} [CommSemiring R] (s : Finset α) (c d : α → R) (j : ℕ) : R :=
  ∑ S ∈ s.powersetCard j, (∏ i ∈ s \ S, c i) * (∏ i ∈ S, d i)

private lemma layer_zero {R : Type} [CommSemiring R] (s : Finset α) (c d : α → R) :
    layer s c d 0 = ∏ i ∈ s, c i := by simp [layer]

private lemma layer_insert {R : Type} [CommSemiring R] {s : Finset α} {x : α}
    (hx : x ∉ s) (c d : α → R) (j : ℕ) :
    layer (insert x s) c d (j + 1) =
      c x * layer s c d (j + 1) + d x * layer s c d j := by
  have hn {k : ℕ} {S : Finset α} (hS : S ∈ s.powersetCard k) : x ∉ S :=
    fun h => hx ((mem_powersetCard.mp hS).1 h)
  have hd : Disjoint (s.powersetCard (j + 1)) ((s.powersetCard j).image (insert x)) := by
    refine disjoint_left.mpr ?_
    intro S hS h
    obtain ⟨T, _, rfl⟩ := mem_image.mp h
    exact hn hS (mem_insert_self _ _)
  have hi : Set.InjOn (insert x) (↑(s.powersetCard j) : Set (Finset α)) := by
    intro S hS T hT h
    simpa only [erase_insert (hn hS), erase_insert (hn hT)] using
      congrArg (fun U : Finset α => U.erase x) h
  unfold layer
  rw [powersetCard_succ_insert hx, sum_union hd, sum_image hi, mul_sum, mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl ?_)
  · intro S hS
    rw [insert_sdiff_of_notMem _ (hn hS), prod_insert (by simp [hx]), mul_assoc]
  · intro S hS
    rw [insert_sdiff_insert, sdiff_insert_of_notMem hx, prod_insert (hn hS), mul_left_comm]

private lemma elem_insert {s : Finset α} {x : α} (hx : x ∉ s) (w : α → ℝ) (j : ℕ) :
    (∑ S ∈ (insert x s).powersetCard (j + 1), ∏ i ∈ S, w i) =
      (∑ S ∈ s.powersetCard (j + 1), ∏ i ∈ S, w i) +
        w x * ∑ S ∈ s.powersetCard j, ∏ i ∈ S, w i := by
  simpa [layer] using layer_insert hx (fun _ => 1) w j

private def truncProd (s : Finset α) (f c : α → ℂ) (j : ℕ) : ℂ :=
  ∑ r ∈ range j, layer s c (fun i => f i - c i) r

private lemma truncProd_insert {s : Finset α} {x : α} (hx : x ∉ s) (f c : α → ℂ) (j : ℕ) :
    truncProd (insert x s) f c (j + 1) =
      c x * truncProd s f c (j + 1) + (f x - c x) * truncProd s f c j := by
  unfold truncProd
  rw [sum_range_succ', sum_range_succ']
  simp only [layer_insert hx, sum_add_distrib, ← mul_sum, layer_zero, prod_insert hx]
  ring

theorem prod_cut (s : Finset α) (f c : α → ℂ) (hf : ∀ i ∈ s, ‖f i‖ ≤ 1)
    (hc : ∀ i ∈ s, ‖c i‖ ≤ 1) (j : ℕ) :
    ‖(∏ i ∈ s, f i) - ∑ r ∈ range j, ∑ S ∈ s.powersetCard r,
      (∏ i ∈ s \ S, c i) * (∏ i ∈ S, (f i - c i))‖ ≤
      ∑ S ∈ s.powersetCard j, ∏ i ∈ S, ‖f i - c i‖ := by
  change ‖(∏ i ∈ s, f i) - truncProd s f c j‖ ≤ _
  induction s using Finset.induction_on generalizing j with
  | empty =>
    have he (k : ℕ) : powersetCard (k + 1) (∅ : Finset α) = ∅ :=
      powersetCard_eq_empty.mpr (by simp)
    cases j <;> simp [truncProd, layer, sum_range_succ', he]
  | @insert x s hx ih =>
    cases j with
    | zero =>
      simpa [truncProd] using prod_le_one (fun i _ => norm_nonneg (f i)) hf
    | succ j =>
      specialize ih (fun i hi => hf i (mem_insert_of_mem hi))
        (fun i hi => hc i (mem_insert_of_mem hi))
      -- The two errors have cutoffs differing by one.
      have split (p u v : ℂ) : f x * p - (c x * u + (f x - c x) * v) =
          c x * (p - u) + (f x - c x) * (p - v) := by ring
      rw [prod_insert hx, truncProd_insert hx, elem_insert hx, split]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      exact add_le_add
        ((mul_le_of_le_one_left (norm_nonneg _) (hc x (mem_insert_self _ _))).trans (ih (j + 1)))
        (mul_le_mul_of_nonneg_left (ih j) (norm_nonneg _))

private lemma factorial_step (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℕ) :
    a ^ (j + 1) / ((j + 1).factorial : ℝ) + b * (a ^ j / (j.factorial : ℝ)) ≤
      (b + a) ^ (j + 1) / ((j + 1).factorial : ℝ) := by
  have h := pow_add_mul_le_add_pow ha (b := b) (by positivity) (j + 1)
  rw [add_comm b a]
  refine le_trans ?_ (div_le_div_of_nonneg_right h (by positivity))
  rw [add_div, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_assoc,
    mul_div_mul_left _ _ (by positivity), ← mul_div_assoc, mul_comm b]

theorem elem_le (s : Finset α) (w : α → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (j : ℕ) :
    (∑ S ∈ s.powersetCard j, ∏ i ∈ S, w i) ≤ (∑ i ∈ s, w i)^j / (j.factorial : ℝ) := by
  induction s using Finset.induction_on generalizing j with
  | empty =>
    have he (k : ℕ) : powersetCard (k + 1) (∅ : Finset α) = ∅ :=
      powersetCard_eq_empty.mpr (by simp)
    cases j <;> simp [he]
  | @insert x s hx ih =>
    cases j with
    | zero => simp
    | succ j =>
      have hw' : ∀ i ∈ s, 0 ≤ w i := fun i hi => hw i (mem_insert_of_mem hi)
      have hwx := hw x (mem_insert_self _ _)
      rw [elem_insert hx, sum_insert hx]
      exact (add_le_add (ih hw' (j + 1)) (mul_le_mul_of_nonneg_left (ih hw' j) hwx)).trans
        (factorial_step _ _ (sum_nonneg hw') hwx j)

end E821
