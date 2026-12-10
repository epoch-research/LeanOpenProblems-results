import Submission.OrderAPI

/-! # Counting row tests and extending the partial bijections

All averages below are finite rational sums. Rows and columns are extended
separately; the extensions need not form a Latin square.
-/

namespace Cap713.OrderDecode
open Finset Equiv
open scoped Classical
noncomputable section

abbrev P (w : ℕ) := Perm (Fin w)

/-- The fraction of failed tests allowed by the decoding theorem. -/
def β : ℚ := 1 / 10^16

/-- Uniform average on one copy of the common alphabet. -/
def mean {w : ℕ} (f : Fin w → ℚ) : ℚ := (∑ i, f i) / w
scoped notation3 "𝕄 " (...) ", " r:60:(scoped f => mean f) => r

/-- Rational indicator of an event. -/
def bit (p : Prop) : ℚ := if p then 1 else 0

theorem bit_nonneg (p : Prop) : 0 ≤ bit p := by simp [bit]; split <;> norm_num

theorem bit_mono {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  by_cases hp : p
  · simp [bit, hp, h hp]
  · by_cases hq : q <;> simp [bit, hp, hq]

theorem bit_or (p q : Prop) : bit (p ∨ q) ≤ bit p + bit q := by
  by_cases hp : p <;> by_cases hq : q <;> norm_num [bit, *]

theorem bit_not (p : Prop) : bit (¬p) = 1 - bit p := by
  by_cases hp : p <;> simp [bit, hp]

variable {w : ℕ}

theorem mean_congr {f g : Fin w → ℚ} (h : ∀ i, f i = g i) : mean f = mean g :=
  congrArg mean (funext h)

theorem mean_mono {f g : Fin w → ℚ} (h : ∀ i, f i ≤ g i) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (by positivity)

theorem mean_nonneg {f : Fin w → ℚ} (h : ∀ i, 0 ≤ f i) : 0 ≤ mean f :=
  div_nonneg (sum_nonneg (fun i _ => h i)) (by positivity)

theorem mean_const (hw : 0 < w) (a : ℚ) : (𝕄 _ : Fin w, a) = a := by
  simp [mean, nsmul_eq_mul, mul_div_cancel_left₀, Nat.ne_of_gt hw]

theorem mean_add (f g : Fin w → ℚ) : (𝕄 i, f i + g i) = mean f + mean g := by
  simp only [mean, sum_add_distrib, add_div]

theorem mean_sub (f g : Fin w → ℚ) : (𝕄 i, f i - g i) = mean f - mean g := by
  simp only [mean, sum_sub_distrib, sub_div]

theorem mean_scale (c : ℚ) (f : Fin w → ℚ) : (𝕄 i, c * f i) = c * mean f := by
  simp only [mean, ← mul_sum, mul_div_assoc]

theorem mean_comm (f : Fin w → Fin w → ℚ) : (𝕄 i, 𝕄 j, f i j) = 𝕄 j, 𝕄 i, f i j := by
  simp only [mean, ← sum_div]; rw [sum_comm]

theorem mean_perm (e : P w) (f : Fin w → ℚ) : (𝕄 i, f (e i)) = mean f := by
  exact congrArg (· / (w:ℚ)) (Equiv.sum_comp e f)

theorem exists_le_mean (hw : 0 < w) (f : Fin w → ℚ) : ∃ i, f i ≤ mean f := by
  obtain ⟨i, _, hi⟩ := univ.exists_min_image f ⟨⟨0, hw⟩, mem_univ _⟩
  exact ⟨i, (mean_const hw (f i)).symm.le.trans (mean_mono (fun j => hi j (mem_univ _)))⟩

theorem sum_bit {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (∑ i, bit (p i)) = (#{i | p i} : ℕ) := by
  simp only [bit, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply sum_congr rfl; intro i _; by_cases h : p i <;> simp [h]

theorem mean_bit (p : Fin w → Prop) [DecidablePred p] :
    (𝕄 i, bit (p i)) = (#{i | p i} : ℕ) / (w : ℚ) := by rw [mean, sum_bit]

theorem mean3_bit (p : Fin w × Fin w × Fin w → Prop) [DecidablePred p] :
    (𝕄 i, 𝕄 j, 𝕄 x, bit (p (i,j,x))) = (#{t | p t} : ℕ) / (w : ℚ)^3 := by
  have hs := sum_bit p
  rw [Fintype.sum_prod_type] at hs
  simp_rw [Fintype.sum_prod_type (fun t : Fin w × Fin w => _)] at hs
  simp only [mean, ← sum_div, ← hs, div_div]; ring

/-- A rational average failure bound, directly from the natural-number test count. -/
theorem failure_bound (hw : 0 < w) (T : Table w)
    (h : (10^16-1)*w^3 ≤ 10^16*T.tests) :
    (𝕄 i, 𝕄 j, 𝕄 x, bit (¬T.Pass i j x)) ≤ β := by
  let p (t : Fin w × Fin w × Fin w) := T.Pass t.1 t.2.1 t.2.2
  have ht : T.tests + #{t | ¬p t} = w^3 := by
    simpa only [Table.tests, p, card_univ, Fintype.card_prod, Fintype.card_fin, pow_succ,
      pow_zero, one_mul, mul_assoc] using card_filter_add_card_filter_not (s := univ) p
  have hn : 10^16 * #{t | ¬p t} ≤ w^3 := by norm_num at h ⊢; omega
  have hq : (10:ℚ)^16 * (#{t | ¬p t} : ℕ) ≤ (w:ℚ)^3 := by exact_mod_cast hn
  rw [mean3_bit (fun t => ¬p t)]
  unfold β
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
  linarith

/-- Complete a single partial injection, with no constraint on the other completions. -/
theorem extend_cells (f : Fin w → Option (Fin w))
    (inj : ∀ {x y s}, f x = some s → f y = some s → x = y) :
    ∃ r : P w, ∀ x s, f x = some s → r x = s := by
  let A := {x : Fin w // ∃ s, f x = some s}
  let g (x : A) := x.property.choose
  have hg (x : A) : f x.val = some (g x) := x.property.choose_spec
  have hi : Function.Injective g := by
    intro x y h
    exact Subtype.ext (inj ((hg x).trans (congrArg some h)) (hg y))
  obtain ⟨r, hr⟩ := Perm.exists_extending_pair Subtype.val g Subtype.val_injective hi
  refine ⟨r, fun x s hs => ?_⟩
  let a : A := ⟨x, s, hs⟩
  exact (hr a).trans (Option.some.inj ((hg a).symm.trans hs))

/-- Independent row and column completions of the original cells. -/
theorem completions (T : Table w) : ∃ r c : Fin w → P w,
    (∀ i x s, T.cell i x = some s → r i x = s) ∧
    (∀ i x s, T.cell i x = some s → c x i = s) := by
  choose r hr using fun i => extend_cells (T.cell i) (fun h g => T.row_inj h g)
  choose c hc using fun x => extend_cells (fun i => T.cell i x) (fun h g => T.col_inj h g)
  exact ⟨r, c, hr, fun i x => hc x i⟩

/-- The row and column extensions can disagree only at a hole. Every test
whose first corner is a hole fails, for every choice of the second row. -/
theorem disagreement_bound (hw : 0 < w) {T : Table w} {r c : Fin w → P w}
    (hr : ∀ i x s, T.cell i x = some s → r i x = s)
    (hc : ∀ i x s, T.cell i x = some s → c x i = s)
    (hf : (𝕄 i, 𝕄 j, 𝕄 x, bit (¬T.Pass i j x)) ≤ β) :
    (𝕄 i, 𝕄 x, bit (r i x ≠ c x i)) ≤ β := by
  refine le_trans ?_ hf
  calc
    _ = 𝕄 i, 𝕄 _j : Fin w, 𝕄 x, bit (r i x ≠ c x i) := by simp only [mean_const hw]
    _ ≤ _ := by
      apply mean_mono; intro i; apply mean_mono; intro j; apply mean_mono; intro x
      apply bit_mono; intro h ht
      obtain ⟨_, u, _, _, _, hi, _⟩ := ht
      exact h ((hr i x u hi).trans (hc i x u hi).symm)

/-- A passed test swaps the two columns under the relative row permutation. -/
theorem pass_square {T : Table w} {r : Fin w → P w}
    (hr : ∀ i x s, T.cell i x = some s → r i x = s)
    {i j x} (ht : T.Pass i j x) :
    ((r i)⁻¹ * r j) (((r i)⁻¹ * r j) x) = x := by
  obtain ⟨y, u, v, _, _, hix, hjy, hiy, hjx⟩ := ht
  have h₁ : r j x = r i y := (hr j x v hjx).trans (hr i y v hiy).symm
  have h₂ : r j y = r i x := (hr j y u hjy).trans (hr i x u hix).symm
  simp only [Perm.mul_apply, Perm.inv_def, h₁, Equiv.symm_apply_apply, h₂]

end
end Cap713.OrderDecode
