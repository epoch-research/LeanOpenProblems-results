import FormalConjecturesUtil

/-!
# Independent reductions for affine avoidance

The predicate below is the measurable positive-Lebesgue-measure witness predicate.
These lemmas make no assumption that every infinite pattern is avoidable.
-/

open Set MeasureTheory

namespace Erdos120Reduction

/-- A measurable set of positive Lebesgue measure contains no nonconstant affine copy of `A`. -/
def Avoidable (A : Set ℝ) : Prop := ∃ E : Set ℝ,
  MeasurableSet E ∧ 0 < volume E ∧ ∀ a b : ℝ, a ≠ 0 → ¬ .image (fun x => a * x + b) A ⊆ E

/-- Avoiding a subset is enough to avoid the whole pattern. -/
theorem of_subset {A B : Set ℝ} (hBA : B ⊆ A) (hB : Avoidable B) :
    Avoidable A := by
  obtain ⟨E, hE, hpos, havoid⟩ := hB
  refine ⟨E, hE, hpos, ?_⟩
  intro a b ha hsub
  exact havoid a b ha ((Set.image_mono hBA).trans hsub)

/-- The interval `[0, 1]` is an explicit witness for any unbounded pattern. -/
theorem unbounded_witness_Icc {A : Set ℝ}
    (hA : ∀ R : ℝ, ∃ x ∈ A, R < |x|) :
    MeasurableSet (Set.Icc (0 : ℝ) 1) ∧ 0 < volume (Set.Icc (0 : ℝ) 1) ∧
      ∀ a b : ℝ, a ≠ 0 → ¬ (fun x => a * x + b) '' A ⊆ Set.Icc (0 : ℝ) 1 := by
  refine ⟨measurableSet_Icc, by simp, ?_⟩
  intro a b ha hsub
  have haabs : 0 < |a| := abs_pos.mpr ha
  obtain ⟨x, hx, hxlarge⟩ := hA ((1 + |b|) / |a|)
  have hxI : 0 ≤ a * x + b ∧ a * x + b ≤ 1 := hsub ⟨x, hx, rfl⟩
  have hxabs : |a * x + b| ≤ 1 := abs_le.mpr ⟨by linarith [hxI.1], hxI.2⟩
  have hmul : |a| * |x| ≤ 1 + |b| := calc
    |a| * |x| = |a * x| := (abs_mul a x).symm
    _ = |(a * x + b) + (-b)| := by congr 1; ring
    _ ≤ |a * x + b| + |-b| := abs_add_le _ _
    _ = |a * x + b| + |b| := by rw [abs_neg]
    _ ≤ 1 + |b| := add_le_add hxabs le_rfl
  have hlarge : 1 + |b| < |x| * |a| := (div_lt_iff₀ haabs).mp hxlarge
  nlinarith

/-- An unbounded pattern is avoidable, with witness `[0, 1]`. -/
theorem of_unbounded {A : Set ℝ}
    (hA : ∀ R : ℝ, ∃ x ∈ A, R < |x|) : Avoidable A :=
  ⟨Set.Icc (0 : ℝ) 1, unbounded_witness_Icc hA⟩

/-- The unbounded-pattern result in the standard bornological formulation. -/
theorem of_not_isBounded {A : Set ℝ} (hA : ¬ Bornology.IsBounded A) :
    Avoidable A := by
  apply of_unbounded
  intro R
  by_contra hR
  apply hA
  rw [isBounded_iff_forall_norm_le]
  refine ⟨R, ?_⟩
  intro x hx
  have hxle : |x| ≤ R := le_of_not_gt (fun hxgt => hR ⟨x, hx, hxgt⟩)
  simpa only [Real.norm_eq_abs] using hxle

/-- Replacing the pattern by a fixed nonconstant affine image preserves avoidability. -/
theorem affine_image_iff {A : Set ℝ} (c d : ℝ) (hc : c ≠ 0) :
    Avoidable ((fun x => c * x + d) '' A) ↔ Avoidable A := by
  constructor
  · rintro ⟨E, hE, hpos, havoid⟩
    refine ⟨E, hE, hpos, ?_⟩
    intro a b ha hsub
    apply havoid (a / c) (b - a / c * d) (div_ne_zero ha hc)
    rintro y ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    have heq : a / c * (c * x + d) + (b - a / c * d) = a * x + b := by
      field_simp
      ring
    change a / c * (c * x + d) + (b - a / c * d) ∈ E
    rw [heq]
    exact hsub ⟨x, hx, rfl⟩
  · rintro ⟨E, hE, hpos, havoid⟩
    refine ⟨E, hE, hpos, ?_⟩
    intro a b ha hsub
    apply havoid (a * c) (a * d + b) (mul_ne_zero ha hc)
    rintro y ⟨x, hx, rfl⟩
    have heq : (a * c) * x + (a * d + b) = a * (c * x + d) + b := by ring
    change (a * c) * x + (a * d + b) ∈ E
    rw [heq]
    exact hsub ⟨c * x + d, ⟨x, hx, rfl⟩, rfl⟩

/-- By inner regularity of Lebesgue measure, the witness can be chosen compact. -/
theorem iff_exists_compact {A : Set ℝ} :
    Avoidable A ↔ ∃ K : Set ℝ, IsCompact K ∧ 0 < volume K ∧
      ∀ a b : ℝ, a ≠ 0 → ¬ (fun x => a * x + b) '' A ⊆ K := by
  constructor
  · rintro ⟨E, hE, hpos, havoid⟩
    obtain ⟨K, hKE, hK, hposK⟩ := hE.exists_lt_isCompact hpos
    exact ⟨K, hK, hposK, fun a b ha hsub => havoid a b ha (hsub.trans hKE)⟩
  · rintro ⟨K, hK, hpos, havoid⟩
    exact ⟨K, hK.isClosed.measurableSet, hpos, havoid⟩

/-- If a closed host contains an affine image of a pattern, it contains the image of its closure. -/
theorem affine_image_closure_subset {A K : Set ℝ} (hK : IsClosed K) (a b : ℝ)
    (h : (fun x => a * x + b) '' A ⊆ K) :
    (fun x => a * x + b) '' closure A ⊆ K := by
  exact (image_closure_subset_closure_image
    (show Continuous (fun x : ℝ => a * x + b) by fun_prop)).trans (closure_minimal h hK)

/-- Passing to the topological closure of the pattern preserves avoidability. -/
theorem closure_iff {A : Set ℝ} : Avoidable (closure A) ↔ Avoidable A := by
  constructor
  · intro h
    obtain ⟨K, hK, hpos, havoid⟩ := iff_exists_compact.mp h
    refine iff_exists_compact.mpr ⟨K, hK, hpos, ?_⟩
    intro a b ha hsub
    exact havoid a b ha (affine_image_closure_subset hK.isClosed a b hsub)
  · exact of_subset subset_closure

/-- It suffices to establish avoidability for all countably infinite patterns. -/
theorem all_infinite_of_countable
    (h : ∀ A : Set ℝ, A.Countable → A.Infinite → Avoidable A) :
    ∀ A : Set ℝ, A.Infinite → Avoidable A := by
  intro A hA
  obtain ⟨B, hBA, hBcount, hBinf⟩ := hA.exists_subset_countable_infinite
  exact of_subset hBA (h B hBcount hBinf)

end Erdos120Reduction
