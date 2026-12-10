import FormalConjecturesUtil

/-!
# Integer boundary strips for a horizontal translation

A horizontal shift by `s` changes the integer linear form `a*x + b*y` by `a*s`.
A point where window membership changes is therefore in a strip at one of the two
endpoints. To count a strip, record the value of the form and one coordinate that
together determine the point. Only the original point needs to lie in `iSquare C`.
-/

namespace E773.Grid1

/-- The integer points of the closed square `[-C,C]²`. -/
def iSquare (C : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(C : ℤ)) C ×ˢ Finset.Icc (-(C : ℤ)) C

/-- One window coordinate after clearing the denominator `p`. -/
def bandWindow (a b p : ℤ) (N : ℕ) (z : ℤ × ℤ) : Prop :=
  0 < a * z.1 + b * z.2 ∧ a * z.1 + b * z.2 ≤ (N : ℤ) * p

instance decidableBandWindow (a b p : ℤ) (N : ℕ) (z : ℤ × ℤ) :
    Decidable (bandWindow a b p N z) := by
  unfold bandWindow
  infer_instance

@[simp] theorem mem_iSquare {C : ℕ} {z : ℤ × ℤ} :
    z ∈ iSquare C ↔
      (-(C : ℤ) ≤ z.1 ∧ z.1 ≤ C) ∧ (-(C : ℤ) ≤ z.2 ∧ z.2 ≤ C) := by
  simp [iSquare]

/-- Membership agrees with the real window for coefficients `a/p`, `b/p` when `p > 0`. -/
theorem bandWindow_iff_real (a b p : ℤ) (N : ℕ) (z : ℤ × ℤ) (hp : 0 < p) :
    bandWindow a b p N z ↔
      0 < (a : ℝ) / p * z.1 + (b : ℝ) / p * z.2 ∧
        (a : ℝ) / p * z.1 + (b : ℝ) / p * z.2 ≤ N := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hlin : (a : ℝ) / p * z.1 + (b : ℝ) / p * z.2 =
      ((a * z.1 + b * z.2 : ℤ) : ℝ) / p := by push_cast; ring
  rw [hlin, lt_div_iff₀ hp', zero_mul, div_le_iff₀ hp', bandWindow]
  norm_cast

/-- A strip of half-width `W` in the integer numerator, restricted to the square. -/
def gridStrip (a b m : ℤ) (C W : ℕ) : Finset (ℤ × ℤ) :=
  (iSquare C).filter (fun z => |a * z.1 + b * z.2 - m| ≤ (W : ℤ))

@[simp] theorem mem_gridStrip {a b m : ℤ} {C W : ℕ} {z : ℤ × ℤ} :
    z ∈ gridStrip a b m C W ↔ z ∈ iSquare C ∧ |a * z.1 + b * z.2 - m| ≤ W :=
  Finset.mem_filter

private theorem card_centered_Icc (C : ℕ) :
    (Finset.Icc (-(C : ℤ)) C).card = 2 * C + 1 := by
  rw [Int.card_Icc]
  omega

/-- The count is uniform in the center and in the nonzero integer coefficient. -/
theorem card_gridStrip (a b m : ℤ) (C W : ℕ) (hab : a ≠ 0 ∨ b ≠ 0) :
    (gridStrip a b m C W).card ≤ (2 * C + 1) * (2 * W + 1) := by
  let f (z : ℤ × ℤ) : ℤ × ℤ := (if a = 0 then z.1 else z.2, a * z.1 + b * z.2 - m)
  have hf : Function.Injective f := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ e
    by_cases ha : a = 0
    · have hb : b ≠ 0 := hab.resolve_left (by simp [ha])
      obtain ⟨hx, hy⟩ : x = x' ∧ b * y = b * y' := by simpa [f, ha] using e
      exact Prod.ext hx (mul_left_cancel₀ hb hy)
    · obtain ⟨hy, h⟩ : y = y' ∧ a * x + b * y = a * x' + b * y' := by simpa [f, ha] using e
      subst y'
      exact Prod.ext (mul_left_cancel₀ ha (add_right_cancel h)) rfl
  calc
    (gridStrip a b m C W).card ≤
        ((Finset.Icc (-(C : ℤ)) C) ×ˢ Finset.Icc (-(W : ℤ)) W).card := by
      refine Finset.card_le_card_of_injOn f ?_ hf.injOn
      intro z hz
      obtain ⟨hbox, hstrip⟩ := mem_gridStrip.mp hz
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_Icc.mpr (abs_le.mp hstrip)⟩
      dsimp only [f]
      split
      · exact (Finset.mem_product.mp hbox).1
      · exact (Finset.mem_product.mp hbox).2
    _ = _ := by rw [Finset.card_product, card_centered_Icc, card_centered_Icc]

/-- A window flip puts the unshifted linear form within `W` of `0` or `N*p`. -/
theorem bandWindow_flip_mem (a b p : ℤ) (N W : ℕ) (s : ℤ) {z : ℤ × ℤ}
    (hc : |a * s| ≤ (W : ℤ))
    (hz : ¬ (bandWindow a b p N z ↔ bandWindow a b p N (z.1 + s, z.2))) :
    |a * z.1 + b * z.2| ≤ W ∨ |a * z.1 + b * z.2 - (N : ℤ) * p| ≤ W := by
  have hshift : a * (z.1 + s) + b * z.2 = (a * z.1 + b * z.2) + a * s := by ring
  simp only [bandWindow, hshift] at hz
  simp only [abs_le] at hc ⊢
  omega

/-- The two endpoint strips cover the flip set without restricting the shifted point. -/
theorem bandWindow_flip_subset (a b p : ℤ) (C N W : ℕ) (s : ℤ) (hc : |a * s| ≤ (W : ℤ)) :
    (iSquare C).filter (fun z => ¬ (bandWindow a b p N z ↔ bandWindow a b p N (z.1 + s, z.2))) ⊆
      gridStrip a b 0 C W ∪ gridStrip a b ((N : ℤ) * p) C W := by
  intro z hz
  obtain ⟨hbox, hflip⟩ := Finset.mem_filter.mp hz
  rcases bandWindow_flip_mem a b p N W s hc hflip with hlo | hhi
  · exact Finset.mem_union_left _ (mem_gridStrip.mpr ⟨hbox, by simpa using hlo⟩)
  · exact Finset.mem_union_right _ (mem_gridStrip.mpr ⟨hbox, hhi⟩)

/-- Cardinality of the horizontal symmetric difference for one window coordinate.
When `a = 0`, the flip set is empty, so no nondegeneracy hypothesis is needed. -/
theorem card_bandWindow_flip (a b p : ℤ) (C N W : ℕ) (s : ℤ) (hc : |a * s| ≤ (W : ℤ)) :
    ((iSquare C).filter (fun z => ¬ (bandWindow a b p N z ↔
      bandWindow a b p N (z.1 + s, z.2)))).card ≤ 2 * (2 * C + 1) * (2 * W + 1) := by
  by_cases ha : a = 0
  · subst a
    simp [bandWindow]
  calc
    _ ≤ _ := Finset.card_le_card (bandWindow_flip_subset a b p C N W s hc)
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add (card_gridStrip a b 0 C W (Or.inl ha))
        (card_gridStrip a b ((N : ℤ) * p) C W (Or.inl ha))
    _ = _ := by ring

/-- Denominator-scaled form: `|a| ≤ D` and a shift of size at most `W` suffice. -/
theorem card_bandWindow_flip_of_shift (a b : ℤ) (D C N W : ℕ) (s : ℤ)
    (ha : |a| ≤ (D : ℤ)) (hs : |s| ≤ (W : ℤ)) :
    ((iSquare C).filter (fun z => ¬ (bandWindow a b D N z ↔
      bandWindow a b D N (z.1 + s, z.2)))).card ≤ 2 * (2 * C + 1) * (2 * (D * W) + 1) := by
  apply card_bandWindow_flip
  rw [abs_mul, Nat.cast_mul]
  exact mul_le_mul ha hs (abs_nonneg _) (Nat.cast_nonneg _)

/-- For two filters of the same finite set, only flips contribute to the sum difference.
This form can also be applied to conjunctions of window coordinates. -/
theorem norm_sum_filter_sub_sum_filter_le_card_flip {ι E : Type*} [SeminormedAddCommGroup E]
    (S : Finset ι) (P Q : ι → Prop) [DecidablePred P] [DecidablePred Q]
    (f : ι → E) {B : ℝ} (hf : ∀ z ∈ S, ‖f z‖ ≤ B) :
    ‖(∑ z ∈ S.filter P, f z) - ∑ z ∈ S.filter Q, f z‖ ≤
      ((S.filter (fun z => ¬ (P z ↔ Q z))).card : ℝ) * B := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ z ∈ S, if ¬ (P z ↔ Q z) then B else 0 := by
      apply norm_sum_le_of_le
      intro z hz
      by_cases hP : P z <;> by_cases hQ : Q z <;> simp [hP, hQ, hf z hz]
    _ = _ := by rw [← Finset.sum_filter]; simp [nsmul_eq_mul]

/-- Bound the error in a sum when its single window coordinate is shifted horizontally.
For a complex exponential with norm at most one, take `B = 1`. -/
theorem norm_sum_bandWindow_sub_sum_shift_le {E : Type*} [SeminormedAddCommGroup E]
    (a b p : ℤ) (C N W : ℕ) (s : ℤ) (hc : |a * s| ≤ (W : ℤ))
    (f : ℤ × ℤ → E) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ z ∈ iSquare C, ‖f z‖ ≤ B) :
    ‖(∑ z ∈ (iSquare C).filter (bandWindow a b p N), f z) -
        ∑ z ∈ (iSquare C).filter (fun z => bandWindow a b p N (z.1 + s, z.2)), f z‖ ≤
      ((2 * (2 * C + 1) * (2 * W + 1) : ℕ) : ℝ) * B := by
  refine (norm_sum_filter_sub_sum_filter_le_card_flip (iSquare C) _ _ f hf).trans ?_
  apply mul_le_mul_of_nonneg_right _ hB
  exact_mod_cast card_bandWindow_flip a b p C N W s hc

end E773.Grid1
