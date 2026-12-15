import Mathlib

/-!
# The exact finite local mean behind Gallagher's singular-series averaging

For a finite residue space `α` and a `k`-tuple of residues, let `ν` be the
number of occupied classes.  Averaging `1 - ν/|α|`, after the standard local
normalization by `(1 - 1/|α|)^k`, gives *exactly* 1.  The proof is by
finite double counting and does not assume anything about the primes.

We also prove the exact product identity for independent residue spaces.
Turning this into Gallagher's full mean-value theorem still requires the CRT,
control of incomplete boxes, and the tail of the infinite Euler product.
-/

open Finset
open scoped BigOperators

namespace GPY.SingularLocal

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Residue classes occupied by an ordered `k`-tuple. -/
noncomputable def occupied (k : ℕ) (x : Fin k → α) : Finset α :=
  Finset.univ.image x

/-- Number of unoccupied classes, as a real number. -/
noncomputable def freeClasses (k : ℕ) (x : Fin k → α) : ℝ :=
  (Fintype.card α : ℝ) - ((occupied k x).card : ℝ)

/-- Indicator count of the unoccupied classes. -/
theorem freeClasses_eq_indicator (k : ℕ) (x : Fin k → α) :
    freeClasses k x = ∑ a : α, if ∀ i, x i ≠ a then (1 : ℝ) else 0 := by
  classical
  have hsub : (occupied k x).card ≤ Fintype.card α := Finset.card_le_univ _
  have hcomp : ((occupied k x)ᶜ.card : ℝ) = freeClasses k x := by
    rw [Finset.card_compl, Nat.cast_sub hsub]
    rfl
  rw [← hcomp]
  simp only [Finset.sum_boole]
  congr 2
  ext a
  simp [occupied]

/-- For any fixed residue there are exactly `(|α|-1)^k` tuples avoiding it. -/
theorem sum_tuples_avoiding (k : ℕ) (a : α) :
    (∑ x : Fin k → α, if ∀ i, x i ≠ a then (1 : ℝ) else 0) =
      ((Fintype.card α : ℝ) - 1) ^ k := by
  classical
  have hbase : (∑ b : α, if b ≠ a then (1 : ℝ) else 0) =
      (Fintype.card α : ℝ) - 1 := by
    calc
      _ = ∑ b : α, ((1 : ℝ) - if b = a then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro b hb
        by_cases hb' : b = a <;> simp [hb']
      _ = _ := by simp [Finset.sum_sub_distrib]
  calc
    _ = ∑ x : Fin k → α, ∏ i, (if x i ≠ a then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Fintype.prod_boole]
      split_ifs <;> rfl
    _ = _ := by
      simpa only [hbase] using
        (Fintype.sum_pow (fun b : α => if b ≠ a then (1 : ℝ) else 0) k).symm

/-- The total number of pairs `(tuple, unoccupied residue)` is
`|α| (|α|-1)^k`. -/
theorem sum_freeClasses (k : ℕ) :
    (∑ x : Fin k → α, freeClasses k x) =
      (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) ^ k := by
  classical
  simp_rw [freeClasses_eq_indicator]
  rw [Finset.sum_comm]
  simp_rw [sum_tuples_avoiding]
  simp

/-- The local factor `(1 - ν/p)/(1 - 1/p)^k`; the definitions use the
finite residue space rather than requiring primality of `p`. -/
noncomputable def localFactor (k : ℕ) (x : Fin k → α) : ℝ :=
  (freeClasses k x / (Fintype.card α : ℝ)) /
    (1 - 1 / (Fintype.card α : ℝ)) ^ k

/-- The total of the local factors is exactly the number of ordered tuples. -/
theorem sum_localFactor (k : ℕ) (hα : 2 ≤ Fintype.card α) :
    (∑ x : Fin k → α, localFactor k x) = (Fintype.card α : ℝ) ^ k := by
  classical
  have hp : (Fintype.card α : ℝ) ≠ 0 := by
    have : (0 : ℝ) < Fintype.card α := by exact_mod_cast (show 0 < Fintype.card α by omega)
    exact ne_of_gt this
  have hp1 : (Fintype.card α : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < Fintype.card α := by exact_mod_cast (show 1 < Fintype.card α by omega)
    linarith
  unfold localFactor
  rw [← Finset.sum_div, ← Finset.sum_div, sum_freeClasses]
  have hr : 1 - 1 / (Fintype.card α : ℝ) =
      ((Fintype.card α : ℝ) - 1) / (Fintype.card α : ℝ) := by
    field_simp
    <;> ring
  rw [hr, div_pow]
  field_simp

/-- The normalized uniform mean is exactly 1, including tuples with
repeated coordinates and inadmissible local configurations. -/
theorem mean_localFactor (k : ℕ) (hα : 2 ≤ Fintype.card α) :
    (∑ x : Fin k → α, localFactor k x) / (Fintype.card α : ℝ) ^ k = 1 := by
  rw [sum_localFactor k hα]
  have hp : (Fintype.card α : ℝ) ≠ 0 := by
    have : (0 : ℝ) < Fintype.card α := by exact_mod_cast (show 0 < Fintype.card α by omega)
    exact ne_of_gt this
  exact div_self (pow_ne_zero _ hp)

/-- The product of local factors has exact mean 1 when the finite residue
coordinates are independently uniform. -/
theorem sum_independent_factors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → Type*) [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (k : ℕ) (hA : ∀ i, 2 ≤ Fintype.card (A i)) :
    (∑ x : ∀ i, Fin k → A i, ∏ i, localFactor k (x i)) =
      ∏ i, (Fintype.card (A i) : ℝ) ^ k := by
  classical
  rw [← Fintype.prod_sum]
  apply Finset.prod_congr rfl
  intro i hi
  exact sum_localFactor k (hA i)

#print axioms freeClasses_eq_indicator
#print axioms sum_tuples_avoiding
#print axioms sum_freeClasses
#print axioms sum_localFactor
#print axioms mean_localFactor
#print axioms sum_independent_factors

end GPY.SingularLocal
