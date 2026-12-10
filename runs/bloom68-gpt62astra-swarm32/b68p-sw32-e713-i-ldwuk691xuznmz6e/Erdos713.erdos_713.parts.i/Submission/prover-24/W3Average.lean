import Submission.W3Base

/-! # Counting the normalized two-swap word

Fix a base label `e` and write `t i = (f e)⁻¹ * f i`. A raw violation at
`(d,e,x,a)` is exactly a disagreement of `t a * t d` and `(t d)⁻¹ * t a`
at `x`. Thus the count of raw violations is a *sum* (not just an upper bound)
of the Hamming errors of the normalized families. All counts are unscaled.
-/

namespace Erdos713.W3

open Finset
open scoped Classical

variable {X : Type*}

/-- Normalize on the output side; `Equiv.trans` lists maps in evaluation order. -/
def normalize (f : X → Equiv.Perm X) (e i : X) : Equiv.Perm X :=
  (f i).trans (f e).symm

@[simp] theorem normalize_apply (f : X → Equiv.Perm X) (e i x : X) :
    normalize f e i x = (f e).symm (f i x) := rfl

@[simp] theorem normalize_symm_apply (f : X → Equiv.Perm X) (e i x : X) :
    (normalize f e i).symm x = (f i).symm (f e x) := rfl

@[simp] theorem normalize_self (f : X → Equiv.Perm X) (e : X) :
    normalize f e e = Equiv.refl X := Equiv.self_trans_symm _

/-- At each point the valid labels still have pairwise distinct outputs. The
validity predicate itself is unchanged, so there is no loss of good cells. -/
theorem normalize_latin {f : X → Equiv.Perm X} {ok : X → X → Prop}
    (h : Latin f ok) (e : X) : Latin (normalize f e) ok := by
  intro x a b ha hb hab
  exact h ha hb ((f e).symm.injective hab)

theorem normalize_injOn {f : X → Equiv.Perm X} {ok : X → X → Prop}
    (h : Latin f ok) (e x : X) :
    Set.InjOn (fun a => normalize f e a x) {a | ok a x} :=
  fun _ ha _ hb hab => normalize_latin h e ha hb hab

/-- Cancel the *same* output permutation on the two sides of the raw word. -/
theorem violation_iff_normalized (f : X → Equiv.Perm X) (d e x a : X) :
    violation f d e x a ↔
      normalize f e a (normalize f e d x) ≠ (normalize f e d).symm (normalize f e a x) := by
  simp only [violation, normalize_apply, normalize_symm_apply, Equiv.apply_symm_apply, ne_eq,
    (f e).symm_apply_eq]

variable [Fintype X]

/-- Unnormalized Hamming distance: the number of points at which the maps differ. -/
noncomputable def ham (u v : Equiv.Perm X) : ℕ := cnt (fun x => u x ≠ v x)

/-- The complementary number of points at which the maps agree. -/
noncomputable def agree (u v : Equiv.Perm X) : ℕ := cnt (fun x => u x = v x)

theorem ham_eq_sum (u v : Equiv.Perm X) :
    ham u v = ∑ x, if u x = v x then 0 else 1 := by
  simp only [ham, cnt, card_filter]
  apply sum_congr rfl
  intro x _
  by_cases h : u x = v x <;> simp [h]

theorem agree_add_ham (u v : Equiv.Perm X) : agree u v + ham u v = Fintype.card X := by
  simpa only [agree, ham, cnt, card_univ] using
    (@card_filter_add_card_filter_not _ univ (fun x => u x = v x)
      (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _))

/-- Total mutual-inversion error over ordered label pairs and input points. -/
noncomputable def lawErr (t : X → Equiv.Perm X) : ℕ :=
  ∑ a, ∑ d, ham (t a * t d) ((t d)⁻¹ * t a)

theorem lawErr_eq_cnt_words (t : X → Equiv.Perm X) :
    lawErr t = cnt (fun p : X × X × X => t p.1 (t p.2.1 p.2.2) ≠ (t p.2.1).symm (t p.1 p.2.2)) := by
  simp only [lawErr, ham, cnt, card_filter, Fintype.sum_prod_type]
  rfl

/-- A label pair whose Hamming error exceeds `r` accounts for at least `r+1`
pointwise disagreements. Counts *words*, not distinct resulting permutations. -/
theorem bad_pair_count_le (t : X → Equiv.Perm X) (r : ℕ) :
    (r + 1) * cnt (fun p : X × X => r < ham (t p.1 * t p.2) ((t p.2)⁻¹ * t p.1)) ≤ lawErr t := by
  let w (p : X × X) := ham (t p.1 * t p.2) ((t p.2)⁻¹ * t p.1)
  change (r + 1) * cnt (fun p => r < w p) ≤ _
  rw [show lawErr t = ∑ p, w p by simp only [Fintype.sum_prod_type]; rfl]
  simp only [cnt, card_filter, mul_sum]
  apply sum_le_sum
  intro p _
  by_cases h : r < w p
  · simp only [if_pos h, mul_one]
    exact Nat.succ_le_of_lt h
  · simp [h]

private theorem sum_cnt_flip {Y : Type*} [Fintype Y] (P : X → Y → Prop) :
    (∑ x, cnt (P x)) = ∑ y, cnt (fun x => P x y) := by
  simp only [cnt, card_filter]
  exact sum_comm

/-- Exact change of counting coordinates at a *fixed* base label. -/
theorem err_slice_eq_lawErr (f : X → Equiv.Perm X) (e : X) :
    (∑ d, ∑ x, cnt (fun a => violation f d e x a)) = lawErr (normalize f e) := by
  calc
    _ = ∑ d, ∑ a, cnt (fun x => violation f d e x a) :=
      sum_congr rfl (fun d _ => sum_cnt_flip (fun x a => violation f d e x a))
    _ = ∑ a, ∑ d, cnt (fun x => violation f d e x a) := sum_comm
    _ = _ := by
      refine sum_congr rfl (fun a _ => sum_congr rfl (fun d _ => ?_))
      change cnt (fun x => violation f d e x a) =
        cnt (fun x => normalize f e a (normalize f e d x) ≠
          (normalize f e d).symm (normalize f e a x))
      simp only [violation_iff_normalized]

/-- The normalized errors partition the raw count by the choice of base label. -/
theorem err_eq_sum_lawErr (f : X → Equiv.Perm X) :
    err f = ∑ e, lawErr (normalize f e) := by
  unfold err
  rw [sum_comm]
  exact sum_congr rfl (fun e _ => err_slice_eq_lawErr f e)

/-- Group-word form of the full error, summed over all ordered label triples. -/
theorem err_eq_sum_word_ham (f : X → Equiv.Perm X) :
    err f = ∑ a, ∑ d, ∑ e, ham (f e * (f d)⁻¹ * f a) (f a * (f e)⁻¹ * f d) := by
  let W (a d e : X) := ham (f e * (f d)⁻¹ * f a) (f a * (f e)⁻¹ * f d)
  have h (d e : X) : (∑ x, cnt (fun a => violation f d e x a)) = ∑ a, W a d e := by
    rw [sum_cnt_flip (fun x a => violation f d e x a)]
    refine sum_congr rfl (fun a _ => ?_)
    exact congrArg cnt (funext (fun x => propext ne_comm))
  calc
    err f = ∑ d, ∑ e, ∑ a, W a d e := by simp only [err, h]
    _ = ∑ d, ∑ a, ∑ e, W a d e := sum_congr rfl (fun _ _ => sum_comm)
    _ = ∑ a, ∑ d, ∑ e, W a d e := sum_comm

/-- Raw count in the exact indicator convention of trilinear reconstruction:
first the three label sums, then an equality test at a point. -/
theorem err_eq_sum_word (f : X → Equiv.Perm X) :
    err f = ∑ a, ∑ d, ∑ e, ∑ x,
      if f e ((f d).symm (f a x)) = f a ((f e).symm (f d x)) then 0 else 1 := by
  rw [err_eq_sum_word_ham]
  simp only [ham_eq_sum]
  rfl

/-- Filter-card form of the raw error, in `Rigidity.W6Data.errCount` order.
`congr` also identifies the deciders used by `cnt` and by the explicit filter. -/
theorem err_eq_sum_word_filter (f : X → Equiv.Perm X) :
    err f = ∑ d, ∑ e, ∑ x, (univ.filter fun a =>
      f a ((f e)⁻¹ (f d x)) ≠ f e ((f d)⁻¹ (f a x))).card := by
  unfold err
  refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => sum_congr rfl fun x _ => ?_
  unfold cnt violation
  congr

/-- Valid domains of the completed permutations; this requires no decider in
applications and agrees with the predicate `ok` at every point. -/
noncomputable def validDomain (ok : X → X → Prop) (a : X) : Finset X := univ.filter (ok a)

@[simp] theorem mem_validDomain {ok : X → X → Prop} {a x : X} : x ∈ validDomain ok a ↔ ok a x := by
  simp [validDomain]

/-- Missing-cell convention with one domain per label, as used by the
trilinear reconstruction. -/
theorem miss_eq_sum_column_holes (ok : X → X → Prop) :
    miss ok = ∑ a, (validDomain ok a)ᶜ.card := by
  unfold miss
  rw [sum_cnt_flip (fun x a => ¬ ok a x)]
  apply sum_congr rfl
  intro a _
  apply congrArg Finset.card
  ext x
  simp [validDomain]

/-- Sharp (division-free) finite averaging, without any assumption on the raw error. -/
theorem exists_normalized_mul_card_le_err [Nonempty X] (f : X → Equiv.Perm X) :
    ∃ e, lawErr (normalize f e) * Fintype.card X ≤ err f := by
  obtain ⟨e, _, he⟩ := exists_min_image univ (fun i => lawErr (normalize f i)) univ_nonempty
  refine ⟨e, ?_⟩
  rw [err_eq_sum_lawErr]
  calc
    _ = ∑ _ : X, lawErr (normalize f e) := by simp [Nat.mul_comm]
    _ ≤ _ := sum_le_sum he

/-- A single base with total normalized disagreement at most `n`; only a bound
on the total raw count is required, not bounds on special label triples. -/
theorem exists_normalized_law_le [Nonempty X] (f : X → Equiv.Perm X) {n : ℕ}
    (h : err f ≤ n * Fintype.card X) : ∃ e, lawErr (normalize f e) ≤ n := by
  obtain ⟨e, he⟩ := exists_normalized_mul_card_le_err f
  exact ⟨e, Nat.le_of_mul_le_mul_right (he.trans h) Fintype.card_pos⟩

/-- Pointwise-count form, keeping the same valid cells and choosing the base once. -/
theorem exists_normalized_latin [Nonempty X] {f : X → Equiv.Perm X} {ok : X → X → Prop}
    (hl : Latin f ok) {n : ℕ} (h : err f ≤ n * Fintype.card X) :
    ∃ e, Latin (normalize f e) ok ∧
      (∑ a, ∑ d, cnt (fun x => normalize f e a (normalize f e d x) ≠
        (normalize f e d).symm (normalize f e a x))) ≤ n := by
  obtain ⟨e, he⟩ := exists_normalized_law_le f h
  exact ⟨e, normalize_latin hl e, he⟩

/-- If the raw violation fraction is at most `δ`, so is the normalized fraction
at some base. Cross-multiplication avoids real-valued finite distributions. -/
theorem exists_normalized_density_le [Nonempty X] (f : X → Equiv.Perm X) {δ : ℝ}
    (h : (err f : ℝ) ≤ δ * (Fintype.card X : ℝ) ^ 4) :
    ∃ e, (lawErr (normalize f e) : ℝ) ≤ δ * (Fintype.card X : ℝ) ^ 3 := by
  obtain ⟨e, he⟩ := exists_normalized_mul_card_le_err f
  refine ⟨e, le_of_mul_le_mul_right ?_ (Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) < Fintype.card X)⟩
  calc
    _ ≤ (err f : ℝ) := by exact_mod_cast he
    _ ≤ δ * (Fintype.card X : ℝ) ^ 4 := h
    _ = _ := by ring

end Erdos713.W3
