import FormalConjecturesUtil

/-!
# Finite planar configurations separated by a high translation

A finite configuration can be translated to the right of another one and above
all of its nonvertical secants, with the reverse secant condition for the
translated configuration. Only pairs with increasing first coordinates enter
these conditions, so no distinct-coordinate assumption is needed.

Adapted from prover-31's shared lower-bound development.
-/

namespace Erdos107.LowerGeometry

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The signed, doubled area of an ordered triangle. -/
def orient (a b c : ℝ²) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- Translation by the vector with coordinates `(X, Y)`. -/
def shift (X Y : ℝ) (p : ℝ²) : ℝ² := p + !₂[X, Y]

@[simp] theorem shift_apply_zero (X Y : ℝ) (p : ℝ²) :
    (shift X Y p) 0 = p 0 + X := rfl

@[simp] theorem shift_apply_one (X Y : ℝ) (p : ℝ²) :
    (shift X Y p) 1 = p 1 + Y := rfl

/-- Translation does not identify distinct points. -/
theorem shift_injective (X Y : ℝ) : Function.Injective (shift X Y) := by
  intro p q h
  exact add_right_cancel h

/-- Simultaneously translating three points preserves their orientation. -/
@[simp] theorem orient_shift (X Y : ℝ) (a b c : ℝ²) :
    orient (shift X Y a) (shift X Y b) (shift X Y c) = orient a b c := by
  simp only [orient, shift_apply_zero, shift_apply_one]
  ring

/-- The dependence on the height of the third point is linear. -/
theorem orient_shift_right (X Y : ℝ) (a b c : ℝ²) :
    orient a b (shift X Y c) =
      orient a b (shift X 0 c) + (b 0 - a 0) * Y := by
  simp only [orient, shift_apply_zero, shift_apply_one]
  ring

/-- Translating the last two points has the opposite dependence on height. -/
theorem orient_shift_pair (X Y : ℝ) (a b c : ℝ²) :
    orient a (shift X Y b) (shift X Y c) =
      orient a (shift X 0 b) (shift X 0 c) - (c 0 - b 0) * Y := by
  simp only [orient, shift_apply_zero, shift_apply_one]
  ring

/-- Every finite family of real thresholds has a strict common upper bound. -/
private theorem exists_strict_bound {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∃ t : ℝ, ∀ i ∈ s, f i < t := by
  classical
  obtain ⟨t, ht⟩ := (s.image f).bddAbove
  refine ⟨t + 1, ?_⟩
  intro i hi
  exact lt_of_le_of_lt (ht (Finset.mem_image_of_mem f hi)) (lt_add_one t)

/-- Translate `B` to the right of `A`, above every positively ordered secant of
`A`, and so that `A` lies below every positively ordered secant of translated
`B`. Empty configurations and repeated first coordinates are allowed. -/
theorem exists_high_shift (A B : Finset ℝ²) :
    ∃ X Y : ℝ,
      (∀ a ∈ A, ∀ b ∈ B, a 0 < (shift X Y b) 0) ∧
      (∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b ∈ B,
        a₁ 0 < a₂ 0 → 0 < orient a₁ a₂ (shift X Y b)) ∧
      (∀ a ∈ A, ∀ b₁ ∈ B, ∀ b₂ ∈ B,
        b₁ 0 < b₂ 0 → orient a (shift X Y b₁) (shift X Y b₂) < 0) := by
  classical
  obtain ⟨X, hX⟩ := exists_strict_bound (A.product B)
    (fun p => p.1 0 - p.2 0)
  obtain ⟨Y₁, hY₁⟩ := exists_strict_bound ((A.product A).product B)
    (fun p => -orient p.1.1 p.1.2 (shift X 0 p.2) / (p.1.2 0 - p.1.1 0))
  obtain ⟨Y₂, hY₂⟩ := exists_strict_bound (A.product (B.product B))
    (fun p => orient p.1 (shift X 0 p.2.1) (shift X 0 p.2.2) /
      (p.2.2 0 - p.2.1 0))
  refine ⟨X, max Y₁ Y₂, ?_, ?_, ?_⟩
  · intro a ha b hb
    have h := hX (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩)
    simp only [shift_apply_zero]
    linarith
  · intro a₁ ha₁ a₂ ha₂ b hb hab
    have hcoeff : 0 < a₂ 0 - a₁ 0 := sub_pos.mpr hab
    have hbound : -orient a₁ a₂ (shift X 0 b) / (a₂ 0 - a₁ 0) < max Y₁ Y₂ :=
      lt_of_lt_of_le
        (hY₁ ((a₁, a₂), b)
          (Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ha₁, ha₂⟩, hb⟩))
        (le_max_left _ _)
    have hprod := (div_lt_iff₀ hcoeff).mp hbound
    rw [orient_shift_right]
    nlinarith only [hprod]
  · intro a ha b₁ hb₁ b₂ hb₂ hbb
    have hcoeff : 0 < b₂ 0 - b₁ 0 := sub_pos.mpr hbb
    have hbound :
        orient a (shift X 0 b₁) (shift X 0 b₂) / (b₂ 0 - b₁ 0) < max Y₁ Y₂ :=
      lt_of_lt_of_le
        (hY₂ (a, (b₁, b₂))
          (Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨hb₁, hb₂⟩⟩))
        (le_max_right _ _)
    have hprod := (div_lt_iff₀ hcoeff).mp hbound
    rw [orient_shift_pair]
    nlinarith only [hprod]

end Erdos107.LowerGeometry
