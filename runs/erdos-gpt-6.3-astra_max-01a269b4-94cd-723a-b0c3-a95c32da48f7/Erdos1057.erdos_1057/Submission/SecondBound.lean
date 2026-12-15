import Submission.Absorb

/-! # Grouped Cauchy after absorbing the label

The cost separates the norm of coefficients, the diagonal and correlations
between two products at specified nonzero shifts. The sets `S`, `F`, `H`
may be enlarged to remove restrictions on the kernel in the second norm.
-/

namespace Erdos1057.Dispersion
open Finset

noncomputable section

abbrev Outer := Index × ℤ

def key (u : Outer) : Key := makeKey u.1 u.2

/-- Enlarged set for the second Cauchy inequality and ranges of the two shifts. -/
structure Frame (Z : Finset Pair) where
  S : Finset Key
  F : Finset Pair
  H : Finset ℤ
  hS : ∀ s ∈ S, s.2 ∈ F ∧ s.2.1 ≠ 0
  hH : ∀ s ∈ S, ∀ z ∈ Z, ∀ w ∈ Z, incident s z → incident s w → z ≠ w → lag z w ∈ H

variable {Z : Finset Pair} (V : Frame Z)

/-- Combine the coefficients at fixed `d, c*r, f, r mod f`. -/
def grouped (D : Finset Outer) (b : Outer → ℝ) (s : Key) :=
  ∑ u ∈ D with off u.1 u.2 ∧ key u = s, b u

def Frame.first (D : Finset Outer) (b : Outer → ℝ) :=
  ∑ s ∈ V.S, (grouped D b s)^2

def Frame.second (g : Pair → ℝ) :=
  squareDiagonal V.S Z g + ∑ fa ∈ V.F, ∑ h ∈ V.H, |correlation V.S Z g fa h|

def Frame.cost (D : Finset Outer) (b : Outer → ℝ) (g : Pair → ℝ) :=
  Real.sqrt (V.first D b * V.second g)

def offSum (M : Finset ℤ) (D : Finset Outer) (Z : Finset Pair)
    (b : Outer → ℝ) (g : Pair → ℝ) :=
  ∑ u ∈ D, ∑ z ∈ Z, ∑ m ∈ M, if rowMatch m u.2 u.1 z then b u * g z else 0

structure Valid (M : Finset ℤ) (D : Finset Outer) : Prop where
  hne : ∀ u ∈ D, u.2 ≠ 0 ∧ u.1.1.1 ≠ u.1.1.2
  cover : ∀ u ∈ D, off u.1 u.2 → key u ∈ V.S
  rows : ∀ u ∈ D, ∀ z ∈ Z, ∀ m, rowMatch m u.2 u.1 z → m ∈ M

variable {M : Finset ℤ} {D : Finset Outer}

lemma off_eq (h : Valid V M D) (b : Outer → ℝ) (g : Pair → ℝ) :
    offSum M D Z b g = ∑ s ∈ V.S, grouped D b s * kernel Z g s := by
  let D' := D.filter fun u => off u.1 u.2
  have h₁ : offSum M D Z b g = ∑ u ∈ D', b u * kernel Z g (key u) := by
    unfold D' offSum
    rw [sum_filter]
    refine sum_congr rfl fun u hu => ?_
    obtain ⟨hq,hne⟩ := h.hne u hu
    by_cases hp : off u.1 u.2
    · rw [if_pos hp,kernel,mul_sum]
      refine sum_congr rfl fun z hz => ?_
      rw [row_elimination M hq hne (h.rows u hu z hz)]
      by_cases ht : incident (makeKey u.1 u.2) z <;> simp [hp,key,ht]
    · rw [if_neg hp]
      refine sum_eq_zero fun z hz => ?_
      rw [row_elimination M hq hne (h.rows u hu z hz)]
      simp [hp]
  rw [h₁, ← sum_fiberwise_of_maps_to (s := D') (t := V.S) (g := key)
    (fun u hu => h.cover u (mem_filter.mp hu).1 (mem_filter.mp hu).2)]
  refine sum_congr rfl fun s _ => ?_
  unfold D' grouped
  rw [sum_mul, filter_filter]
  refine sum_congr rfl fun u hu => ?_
  rw [(mem_filter.mp hu).2.2]

lemma Frame.second_bound (g : Pair → ℝ) :
    ∑ s ∈ V.S, (kernel Z g s)^2 ≤ V.second g := by
  rw [square_expansion _ _ _ V.F V.H V.hS V.hH]
  exact add_le_add le_rfl (sum_le_sum fun _ _ => sum_le_sum fun _ _ => le_abs_self _)

/-- The original off-diagonal estimate requires only the grouped coefficient
norm, the second diagonal and the fixed-lag correlations. -/
theorem off_bound (h : Valid V M D) (b : Outer → ℝ) (g : Pair → ℝ) :
    |offSum M D Z b g| ≤ V.cost D b g := by
  rw [off_eq V h]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_left
    (V.second_bound g) (sum_nonneg fun _ _ => sq_nonneg _))

end
end Erdos1057.Dispersion
