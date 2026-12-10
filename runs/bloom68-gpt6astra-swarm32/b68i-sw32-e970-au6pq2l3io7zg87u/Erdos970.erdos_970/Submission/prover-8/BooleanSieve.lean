import FormalConjecturesUtil

/-!
# A finite Boolean sieve criterion

This file contains only generic finite-incidence infrastructure. A weighted polynomial
that is nonpositive on every nonempty hit set yields an empty row whenever its expected
total exceeds the weighted intersection-count errors. No arithmetic counting results or
asymptotic estimates are assumed or proved here.
-/

open scoped BigOperators

namespace JacobsthalBooleanSieve

variable {α β : Type*} [DecidableEq α]

/-- The number of rows whose hit set contains `D`. -/
def incidenceCount (I : Finset β) (H : β → Finset α) (D : Finset α) : ℕ :=
  (I.filter fun x => D ⊆ H x).card

/-- Double-count the weighted incidences between rows and subsets of their hit sets. -/
theorem sum_powerset_eq_sum_incidence
    (P : Finset α) (I : Finset β) (H : β → Finset α) (w : Finset α → ℝ)
    (hH : ∀ x ∈ I, H x ⊆ P) :
    (∑ x ∈ I, ∑ D ∈ (H x).powerset, w D) =
      ∑ D ∈ P.powerset, w D * (incidenceCount I H D : ℝ) := by
  have hfilter (x : β) (hx : x ∈ I) :
      (P.powerset.filter fun D => D ⊆ H x) = (H x).powerset := by
    ext D
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨And.right, fun hD => ⟨hD.trans (hH x hx), hD⟩⟩
  calc
    (∑ x ∈ I, ∑ D ∈ (H x).powerset, w D) =
        ∑ x ∈ I, ∑ D ∈ P.powerset, if D ⊆ H x then w D else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [← Finset.sum_filter, hfilter x hx]
    _ = ∑ D ∈ P.powerset, ∑ x ∈ I, if D ⊆ H x then w D else 0 :=
      Finset.sum_comm
    _ = ∑ D ∈ P.powerset, w D * (incidenceCount I H D : ℝ) := by
      apply Finset.sum_congr rfl
      intro D hD
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, incidenceCount, mul_comm]

/-- Intersection-count errors give a coefficient-weighted bound on the total error.
No sign conditions on the coefficients or densities are needed. -/
theorem weighted_incidence_error_le
    (P : Finset α) (I : Finset β) (H : β → Finset α)
    (w μ ε : Finset α → ℝ)
    (hcount : ∀ D ∈ P.powerset,
      |(incidenceCount I H D : ℝ) - (I.card : ℝ) * μ D| ≤ ε D) :
    |(∑ D ∈ P.powerset, w D * (incidenceCount I H D : ℝ)) -
      (I.card : ℝ) * (∑ D ∈ P.powerset, w D * μ D)| ≤
      ∑ D ∈ P.powerset, |w D| * ε D := by
  calc
    |(∑ D ∈ P.powerset, w D * (incidenceCount I H D : ℝ)) -
        (I.card : ℝ) * (∑ D ∈ P.powerset, w D * μ D)| =
        |∑ D ∈ P.powerset,
          w D * ((incidenceCount I H D : ℝ) - (I.card : ℝ) * μ D)| := by
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro D hD
      ring
    _ ≤ ∑ D ∈ P.powerset,
        |w D * ((incidenceCount I H D : ℝ) - (I.card : ℝ) * μ D)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ D ∈ P.powerset, |w D| * ε D := by
      apply Finset.sum_le_sum
      intro D hD
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hcount D hD) (abs_nonneg (w D))

/-- A positive main term larger than all weighted incidence errors forces an empty row.
The error tolerance may depend on the subset `D`. -/
theorem exists_empty_of_weighted_error_bound
    (P : Finset α) (I : Finset β) (H : β → Finset α)
    (w μ ε : Finset α → ℝ)
    (hH : ∀ x ∈ I, H x ⊆ P)
    (hminorant : ∀ T : Finset α, T ⊆ P → T.Nonempty →
      (∑ D ∈ T.powerset, w D) ≤ 0)
    (hcount : ∀ D ∈ P.powerset,
      |(incidenceCount I H D : ℝ) - (I.card : ℝ) * μ D| ≤ ε D)
    (hmain : (∑ D ∈ P.powerset, |w D| * ε D) <
      (I.card : ℝ) * (∑ D ∈ P.powerset, w D * μ D)) :
    ∃ x ∈ I, H x = ∅ := by
  by_contra hnone
  have hnonempty : ∀ x ∈ I, (H x).Nonempty := by
    intro x hx
    apply Finset.nonempty_iff_ne_empty.mpr
    intro hempty
    exact hnone ⟨x, hx, hempty⟩
  have hnonpos : (∑ D ∈ P.powerset, w D * (incidenceCount I H D : ℝ)) ≤ 0 := by
    rw [← sum_powerset_eq_sum_incidence P I H w hH]
    apply Finset.sum_nonpos
    intro x hx
    exact hminorant (H x) (hH x hx) (hnonempty x hx)
  have herror := weighted_incidence_error_le P I H w μ ε hcount
  have hlower := neg_le_of_abs_le herror
  linarith

/-- Unit intersection-count errors can be paid for by the coefficient `ℓ¹` norm. -/
theorem exists_empty_of_unit_incidence_error
    (P : Finset α) (I : Finset β) (H : β → Finset α)
    (w μ : Finset α → ℝ)
    (hH : ∀ x ∈ I, H x ⊆ P)
    (hminorant : ∀ T : Finset α, T ⊆ P → T.Nonempty →
      (∑ D ∈ T.powerset, w D) ≤ 0)
    (hcount : ∀ D ∈ P.powerset,
      |(incidenceCount I H D : ℝ) - (I.card : ℝ) * μ D| ≤ 1)
    (hmain : (∑ D ∈ P.powerset, |w D|) <
      (I.card : ℝ) * (∑ D ∈ P.powerset, w D * μ D)) :
    ∃ x ∈ I, H x = ∅ := by
  apply exists_empty_of_weighted_error_bound P I H w μ (fun _ => 1) hH hminorant hcount
  simpa only [mul_one] using hmain

end JacobsthalBooleanSieve
